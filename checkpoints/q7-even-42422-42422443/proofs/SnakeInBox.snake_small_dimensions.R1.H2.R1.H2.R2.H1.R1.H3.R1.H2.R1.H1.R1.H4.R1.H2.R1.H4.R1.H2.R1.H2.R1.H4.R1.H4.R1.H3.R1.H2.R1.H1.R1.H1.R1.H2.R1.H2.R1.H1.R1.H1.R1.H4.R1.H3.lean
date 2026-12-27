import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s27986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561319755860) (lf 57349) (lf 57349)) (node (lf 3825541129) (lf 864786791067549742) (lf 3825541129) (lf 3825541129)) (node (lf 8929188018558074372242) (lf 1098983324385181746) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147509) (lf 7231925408891845099558) (lf 8121147509) (lf 8121147509))) (node (node (lf 13624270987) (lf 7896071233846752313360) (lf 13624270987) (lf 13624270987)) (node (lf 1387172460663029780) (lf 12483231802) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 121510733373595) (lf 7674512142180183867400) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034753) (lf 8117396152626348228658) (lf 8658034753) (lf 8658034753))) (node (node (lf 7748434236364146507923) (lf 864793387331960856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516151) (lf 138552827412566) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1044916484389896204) (lf 7852630117) (lf 7852630117)) (node (lf 3522869) (lf 945863681135755332) (lf 3522869) (lf 3522869))) (node (node (lf 270363) (lf 8855301932278463594524) (lf 270363) (lf 270363)) (node (lf 59928820162635) (lf 81370235961356) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194287) (lf 882786895388868628) (lf 16175194287) (lf 16175194287)) (lf 3178857))) (node (node (node (lf 872488965) (lf 6420169578360718196752) (lf 872488965) (lf 872488965)) (node (lf 1433739) (lf 963865983540887598) (lf 1433739) (lf 1433739)) (node (lf 7852433477) (lf 107759388057668) (lf 7852433477) (lf 7852433477)) (node (lf 16980599003) (lf 945853783786012720) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154239499) (lf 79172890886160) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 936823494652854280) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 9002920932959310135346) (lf 3293449) (lf 3293449))) (node (node (lf 116558702747780) (lf 14362001432) (lf 116558702747780) (lf 116558702747780)) (node (lf 581699) (lf 981902372551442508) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 7248150540) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 9003002010946742485066) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 85769960652828) (lf 1269903) (lf 1269903)) (node (lf 59928551661581) (lf 747678908379611156) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991730552880) (lf 8560090972305744085012) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 756683907336044560) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688745) (lf 1080959576134516782) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 1098989367538212938) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599029) (lf 945863679390810160) (lf 16980599029) (lf 16980599029))) (node (node (lf 26939175837705) (lf 9298140877041540218896) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639529) (lf 8855392024062220468288) (lf 8120639529) (lf 8120639529)) (node (lf 778327) (lf 7305739390291907379208) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 7748515317645549535288) (lf 3375389) (lf 3375389))) (node (node (lf 3825410069) (lf 116556286296088) (lf 3825410069) (lf 3825410069)) (node (lf 125357547602052) (lf 981897976518230094) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789404841) (lf 101162317971468) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244363) (lf 1044956067077619804) (lf 3244363) (lf 3244363))) (node (node (lf 1319057) (lf 102265856147496) (lf 1319057) (lf 1319057)) (node (lf 1712209) (lf 81371108990996) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 882786898073387028) (lf 16443662547) (lf 16443662547)) (lf 3441021))) (node (node (node (lf 9740061023700435124228) (lf 819734302119346192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11289920815357227327506) (lf 1080963973643862070) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1108003719927611542) (lf 666607512983797768) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 115457138689183988937637950) (lf 990906273405468720) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 114359947894920) (lf 819750793317302296) (lf 114359947894920) (lf 114359947894920)) (node (lf 1414197357364863002) (lf 983116) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 8560280143281303289912) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 8043564128240474112028) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 860285394489851912) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 1044949469739221004) (lf 1925323) (lf 1925323)) (lf 3342675)) (node (node (lf 819750800968704134) (lf 92367030419496) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 102158438020456222141603906) (lf 127550328922160) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461525) (lf 8117513229723985657876) (lf 139104664461525) (lf 139104664461525)) (lf 107214597963800)))) (node (node (node (node (lf 155659) (lf 756683904919994384) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 8855301942174068244526) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241820755) (lf 891817741928415288) (lf 6241820755) (lf 6241820755)) (node (lf 8121131113) (lf 8560172046994641551398) (lf 8121131113) (lf 8121131113))) (node (node (lf 15944059559947) (lf 9298023783451228373008) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407855638) (lf 1080966172667117626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990912328639266970) (lf 747672308155727880) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105585) (lf 7453367409167124955186) (lf 2105585) (lf 2105585))) (node (node (lf 1946361877) (lf 1080966172666970136) (lf 1946361877) (lf 1946361877)) (node (lf 1564855) (lf 16107110512) (lf 1564855) (lf 1564855)) (node (lf 958565) (lf 882796790993436684) (lf 958565) (lf 958565)) (node (lf 3506487) (lf 9003002007648207601732) (lf 3506487) (lf 3506487))) (node (node (lf 221207) (lf 113260167282716) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 105015708942348) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 945837291111579668) (lf 16040911023) (lf 16040911023)) (lf 3342697))) (node (node (node (lf 1409392645) (lf 85771570872336) (lf 1409392645) (lf 1409392645)) (node (lf 128655344124042) (lf 1135002771931103278) (lf 128655344124042) (lf 128655344124042)) (node (lf 51132995510293) (lf 945864779774967878) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 1098976173398310960) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745239183) (lf 9298086833846011674640) (lf 11745239183) (lf 11745239183)) (node (lf 3825655849) (lf 12885884992) (lf 3825655849) (lf 3825655849)) (node (lf 12839492372788973043740) (lf 74774038839304) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293453) (lf 9002947954557074407474) (lf 3293453) (lf 3293453))) (node (node (lf 3691192343) (lf 16912449560) (lf 3691192343) (lf 3691192343)) (node (lf 1630403) (lf 1080983764853276748) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 936846584397053964) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 8560235120479169036368) (lf 3227973) (lf 3227973))) (node (node (lf 1564815) (lf 7896161312436369653788) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465358) (lf 801722103908155412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 7305739396888977145876) (lf 140753663541480) (lf 140753663541480)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 6715398548333900709904) (lf 11208302727) (lf 11208302727)) (node (lf 35737416572945) (lf 105565330604086) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098995421161226388) (lf 1098992666073096272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249050845) (lf 1098986069003108400) (lf 17249050845) (lf 17249050845))) (node (node (lf 82208726765350394861289480) (lf 783712100156669976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 66524816023577) (lf 963875881427320896) (lf 66524816023577) (lf 66524816023577)) (node (lf 17181671632) (lf 8560117987306438590472) (lf 17181671632) (lf 17181671632)) (node (lf 3490077) (lf 9002893914660080746552) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 131949449314328) (lf 1269787) (lf 1269787)) (node (lf 12027736550504854511682) (lf 8855401042256591503444) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080992019110461608) (lf 936856480001851404) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408207)) (node (node (lf 1368103) (lf 8855301938875533361192) (lf 1368103) (lf 1368103)) (node (lf 62127843418129) (lf 882796792805621798) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315731) (lf 8560181044298291658772) (lf 16846315731) (lf 16846315731)) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 9297978747454954586128) (lf 92918464454789) (lf 92918464454789)) (node (lf 133053390700723) (lf 8855419040162426601526) (lf 133053390700723) (lf 133053390700723)) (node (lf 8120868889) (lf 882780298318807048) (lf 8120868889) (lf 8120868889)) (node (lf 2105535) (lf 990907372917112880) (lf 2105535) (lf 2105535))) (node (node (lf 5570224147) (lf 95662612267032) (lf 5570224147) (lf 5570224147)) (node (lf 1532059) (lf 119860592590926) (lf 1532059) (lf 1532059)) (node (lf 1925351) (lf 1044909887589253128) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 9003056044246666379320) (lf 3359023) (lf 3359023))) (node (node (lf 51129237020685) (lf 819740899189112860) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233317385855918146) (lf 891817738707189768) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314408036) (lf 1098993765584617484) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277145)) (node (node (lf 1035927981531652230) (lf 7822239238048180518958) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102158438020456222074355730) (lf 882810542271004722) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 134706416615636) (lf 9003001981259928535060) (lf 134706416615636) (lf 134706416615636)) (lf 113262784528408)))) (node (node (node (node (lf 1204357) (lf 864770297587499024) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 113261375242286) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132995625029) (lf 891820491177246788) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121032761) (lf 8560226090190170095654) (lf 8121032761) (lf 8121032761))) (node (node (lf 9887580933094851559428) (lf 117657408552976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669491) (lf 8855392020763685584954) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 8117315064743311228936) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 8560172053591711318066) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 105558217064472) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11806492703664705568816) (lf 963883575726948428) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443547845) (lf 101158828245004) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 8560280150977884684358) (lf 3440955) (lf 3440955))) (node (node (lf 778263) (lf 131951865233436) (lf 778263) (lf 778263)) (node (lf 51132727140421) (lf 111057050353676) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856946281) (lf 1098959680723877908) (lf 62129856946281) (lf 62129856946281)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 7895909104260166680592) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 8855392014166615818286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206611) (lf 108864469827654) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329366109) (lf 936849882931986480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706439) (lf 954842293893496848) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 963875879145537600) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 7305712368694143107080) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 8560280139982768406578) (lf 3440913) (lf 3440913))) (node (node (lf 14429642899) (lf 131948912148504) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565911115702338) (lf 1135039055815114828) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1908841) (lf 97863783038988) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 9003002014245277368400) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 9298140883638609985564) (lf 4362346525) (lf 4362346525)) (node (lf 114912858300559) (lf 909832138022010900) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663492304) (lf 8117396136133673811988) (lf 140753663492304) (lf 140753663492304)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 783705505100316688) (lf 11208417415) (lf 11208417415)) (node (lf 11215908654132681310224) (lf 12214435894) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839151127) (lf 1044956066809110620) (lf 5839151127) (lf 5839151127)) (node (lf 1056887) (lf 1044943972181000240) (lf 1056887) (lf 1056887))) (node (node (lf 82209907429036952849072136) (lf 954848888546885656) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105565532897448) (lf 1080969471739166784) (lf 105565532897448) (lf 105565532897448)) (node (lf 17181573280) (lf 7674728314962298044424) (lf 17181573280) (lf 17181573280)) (node (lf 3490079) (lf 8560199078488010473528) (lf 3490079) (lf 3490079))) (node (node (lf 6107144219) (lf 756690504405811228) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768159698950) (lf 1080981566367072342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1098986069003108364) (lf 1925227) (lf 1925227)) (lf 3211601)) (node (node (lf 10847144912192706764806) (lf 117659019165736) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1513271052884099088) (lf 107758515421232) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2007157) (lf 8560199058696801173524) (lf 2007157) (lf 2007157)) (lf 3473791))) (node (node (node (lf 92368171745412) (lf 7822257235954015617040) (lf 92368171745412) (lf 92368171745412)) (node (lf 466995) (lf 864793388137316410) (lf 466995) (lf 466995)) (node (lf 51133398278219) (lf 1098953083653816328) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 1044956066809086000) (lf 2023663) (lf 2023663))) (node (node (lf 10403094675) (lf 1135002771930857496) (lf 10403094675) (lf 10403094675)) (node (lf 1532061) (lf 117661971955796) (lf 1532061) (lf 1532061)) (node (lf 1925315) (lf 801722100888010764) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 8560199085085080240196) (lf 3178801) (lf 3178801))) (node (node (lf 10478164982626875817996) (lf 837755297698627612) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 99740291233317385788735498) (lf 945830694914506760) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314358860) (lf 127550597431308) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3539291)) (node (node (lf 2751782921) (lf 9297978763947629002798) (lf 2751782921) (lf 2751782921)) (node (lf 133605361361107) (lf 936846585403932722) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 801731996492890150) (lf 8121147447) (lf 8121147447)) (lf 107214061633582)))) (node (node (node (node (lf 1204363) (lf 963849490866044944) (lf 1204363) (lf 1204363)) (node (lf 127555698237606) (lf 131953073193006) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135158293) (lf 945863680263340100) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 828760191729549360) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887797112474236461060) (lf 138548129792016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 135801968418983) (lf 1080966173204283450) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 828737101985349640) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293443) (lf 9002902918560800620594) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 105561169854488) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526433) (lf 981901273039798348) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 114354578391052) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 936859780415881290) (lf 3408193) (lf 3408193))) (node (node (lf 1319063) (lf 954848888547278876) (lf 1319063) (lf 1319063)) (node (lf 51132727140365) (lf 127556167467020) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 7453286327881157722132) (lf 62129454063665) (lf 62129454063665)) (lf 3408241))) (node (node (node (lf 13221666949) (lf 9297861653864642740240) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 9298122879135705120814) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 945866978798223434) (lf 134704470319253) (lf 134704470319253)) (node (lf 14020102025499227553884) (lf 1098979471933243440) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9346855575561) (lf 963849493148254224) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543145) (lf 1135012667535753280) (lf 4362543145) (lf 4362543145)) (node (lf 14832803997) (lf 8560090965708674318344) (lf 14832803997) (lf 14832803997)) (node (lf 3293461) (lf 1098976173398786098) (lf 3293461) (lf 3293461))) (node (node (lf 963870385950048390) (lf 963883575726948376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943859833552900) (lf 8855401038958056620110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 936849882931986444) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293511) (lf 8560280157574954451026) (lf 3293511) (lf 3293511))) (node (node (lf 10805813393) (lf 95668786282536) (lf 10805813393) (lf 10805813393)) (node (lf 936862535504150670) (lf 945837291984273428) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7986896979) (lf 7453367392674450538516) (lf 7986896979) (lf 7986896979)) (lf 3219847))) (node (node (node (lf 1122313) (lf 8855220860888101011472) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (node (lf 135254360342726) (lf 127550597431391) (lf 135254360342726) (lf 135254360342726)) (node (lf 1007711) (lf 990902974870536240) (lf 1007711) (lf 1007711))) (node (node (lf 87970662170760) (lf 864783491727163416) (lf 87970662170760) (lf 87970662170760)) (node (lf 1531963) (lf 14227767372) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 8560199052099731406856) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 8560226100085774745656) (lf 3227941) (lf 3227941))) (node (node (lf 14698127515) (lf 7084333436405832597532) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 1135039055815180400) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 1044946171204288524) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 100616656707719) (lf 138549740404776) (lf 100616656707719) (lf 100616656707719)) (node (lf 16174948497) (lf 114355585286192) (lf 16174948497) (lf 16174948497)) (node (lf 8121131093) (lf 8117504222524730900500) (lf 8121131093) (lf 8121131093)) (lf 954870333050617872))) (node (node (node (lf 1006739467) (lf 9297996761853464100880) (lf 1006739467) (lf 1006739467)) (node (lf 7852154901) (lf 116560715481146) (lf 7852154901) (lf 7852154901)) (node (lf 121510733439179) (lf 6789068426640514777096) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 1099005860212703280) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161207443) (lf 954863182198259736) (lf 14161207443) (lf 14161207443)) (node (lf 2072733) (lf 138552693194836) (lf 2072733) (lf 2072733)) (node (lf 7315726437) (lf 909808493555515404) (lf 7315726437) (lf 7315726437)) (node (lf 3326257) (lf 8560226106682844512324) (lf 3326257) (lf 3326257))) (node (node (lf 121506572230805) (lf 105563585773596) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053955576127045770) (lf 74774039224328) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 747678909252026388) (lf 7449731119) (lf 7449731119)) (lf 3514795)) (node (node (lf 57727112241161) (lf 8043618181331607306286) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092909203) (lf 1044932977064927282) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 990883183661023270) (lf 16577781975) (lf 16577781975)) (lf 14228676692))))) (node (node (node (node (node (lf 90117) (lf 1135023667417153620) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 7822284274044454305838) (lf 7046897705) (lf 7046897705)) (node (lf 8929206032956583854226) (lf 1098976173398679602) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147497) (lf 9002812839971183280166) (lf 8121147497) (lf 8121147497))) (node (node (lf 1269899) (lf 8043645186436697161744) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 8559955857719852957704) (lf 138003542139035) (lf 138003542139035)) (node (lf 8657969217) (lf 828760195219259442) (lf 8657969217) (lf 8657969217))) (node (node (lf 1220629) (lf 12482723864) (lf 1220629) (lf 1220629)) (node (lf 516143) (lf 131956025983066) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 81371108376588) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 9002956971651933814852) (lf 3359031) (lf 3359031))) (node (node (lf 270359) (lf 864776898415689756) (lf 270359) (lf 270359)) (node (lf 44535388921869) (lf 91265840758796) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 891794094777827348) (lf 16040943823) (lf 16040943823)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 6715317483540607893520) (lf 1409359877) (lf 1409359877)) (node (lf 1925295) (lf 981880382318805038) (lf 1925295) (lf 1925295)) (node (lf 5704818709) (lf 1098986074036666436) (lf 5704818709) (lf 5704818709)) (node (lf 16846315739) (lf 990889780730806320) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 1134986279256686608) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 117660629778496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 945830694041813000) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326217) (lf 8117504239017405317170) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 14630469656) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 1080981565829988428) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 134148203610124) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 1044946171472969802) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 1134992876326453276) (lf 1564827) (lf 1564827)) (node (lf 59929625468941) (lf 81370236190740) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507192074449) (lf 801722104780570644) (lf 132507192074449) (lf 132507192074449)) (lf 3195253))) (node (node (node (lf 4765048839) (lf 8855193839290336739344) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 9298239972726016966702) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653364932) (lf 945870277333106768) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599005) (lf 990899676335603760) (lf 16980599005) (lf 16980599005))) (node (node (lf 44531361882121) (lf 1080943083460100112) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639513) (lf 954868682172563520) (lf 8120639513) (lf 8120639513)) (node (lf 778319) (lf 7453313342881852227592) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 8117450199120411656248) (lf 3391773) (lf 3391773))) (node (node (lf 2214797321) (lf 1135023662652096536) (lf 2214797321) (lf 2214797321)) (node (lf 1026937276495052932) (lf 9298140911126400680014) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388457) (lf 1098979471933243404) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260747) (lf 9003056064037875679324) (lf 3260747) (lf 3260747))) (node (node (lf 1581217) (lf 837761897721184296) (lf 1581217) (lf 1581217)) (node (lf 62127843434573) (lf 1098983322371915796) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662515) (lf 9002893894868871446548) (lf 16443662515) (lf 16443662515)) (lf 3473789))) (node (node (node (lf 9740061028098481635332) (lf 7822239221555506102288) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102816619585683) (lf 100063611813942) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120885333) (lf 74770012012552) (lf 8120885333) (lf 8120885333)) (node (lf 2105595) (lf 1044949469739221040) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 837765192095219736) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 16912449612) (lf 1532083) (lf 1532083)) (node (lf 1925349) (lf 936823496532164616) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 990893080339775544) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 8855220867485170778140) (lf 14698373275) (lf 14698373275)) (node (lf 50033081294923) (lf 860288693024784392) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930667) (lf 114356457701388) (lf 68727060930667) (lf 68727060930667)) (lf 3178841)) (node (node (lf 1035927981531660455) (lf 1134999473396219944) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102157552558725185994768402) (lf 7248535600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980628) (lf 945837292856688660) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 107214866432024)))) (node (node (node (node (lf 9518817189505810874372) (lf 783705503086870544) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 57728185999369) (lf 864786794020339758) (lf 57728185999369) (lf 57728185999369)) (node (lf 5704933445) (lf 105015709368376) (lf 5704933445) (lf 5704933445)) (node (lf 8121131065) (lf 8560199068592405823526) (lf 8121131065) (lf 8121131065))) (node (node (lf 42333143932939) (lf 9664299024) (lf 42333143932939) (lf 42333143932939)) (node (lf 93696104730989123407757334) (lf 102262635069498) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020867820241050) (lf 6789149491433807593480) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17248952513) (lf 7674728338052042227762) (lf 17248952513) (lf 17248952513))) (node (node (lf 46731190542357) (lf 102262634922008) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564847) (lf 138554572243056) (lf 1564847) (lf 1564847)) (node (lf 827461) (lf 1044926379994693644) (lf 827461) (lf 827461)) (node (lf 3522871) (lf 1044942872938086468) (lf 3522871) (lf 3522871))) (node (node (lf 221199) (lf 116558702215196) (lf 221199) (lf 221199)) (node (lf 59929625469003) (lf 101161445556236) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 990873288056373268) (lf 16040714415) (lf 16040714415)) (lf 3178861))) (node (node (node (lf 106501) (lf 702640711807500304) (lf 106501) (lf 106501)) (node (lf 1433647) (lf 8043708253324154880046) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 990900776048754758) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 882806686598234160) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 7896161305839299887120) (lf 13892722831) (lf 13892722831)) (node (lf 3825655833) (lf 138551351017536) (lf 3825655833) (lf 3825655833)) (node (lf 12839492372788570325020) (lf 1098953083654111240) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3326221) (lf 8117513246216660074546) (lf 3326221) (lf 3326221))) (node (node (lf 5838675991) (lf 113254932774936) (lf 5838675991) (lf 5838675991)) (node (lf 1663171) (lf 119854821228620) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 945853783786012684) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 9002956978249003581520) (lf 3260741) (lf 3260741))) (node (node (lf 855771900466610318) (lf 8855392004271011168284) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 100949364644900102929432590) (lf 882786897200971796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507124957392) (lf 7453313349478921994260) (lf 132507124957392) (lf 132507124957392)) (lf 3375481))) (node (node (node (lf 13355786375) (lf 6862972500923845558288) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 864791189114060854) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653250196) (lf 990907373118521426) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549853) (lf 936857579513495600) (lf 16980549853) (lf 16980549853))) (node (node (lf 82209907356971112272592904) (lf 864776894657298456) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279021593) (lf 8855419045659984740416) (lf 66524279021593) (lf 66524279021593)) (node (lf 14765654176) (lf 828737105475076104) (lf 14765654176) (lf 14765654176)) (node (lf 3522845) (lf 7674737348549831868472) (lf 3522845) (lf 3522845))) (node (node (lf 1946378259) (lf 1135039055815114776) (lf 1946378259) (lf 1946378259)) (node (lf 12027664488512300269574) (lf 963886876543598676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108541542568) (lf 990899676335603724) (lf 128108541542568) (lf 128108541542568)) (lf 3490127)) (node (node (lf 10846928735012546469894) (lf 11274911784) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1513271052884099148) (lf 1098969576328912934) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16846315699) (lf 891794097328144404) (lf 16846315699) (lf 16846315699)) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 7084387473004291375120) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133053122240658) (lf 1080963974181027894) (lf 133053122240658) (lf 133053122240658)) (node (lf 189124053745748) (lf 909801896485683208) (lf 189124053745748) (lf 189124053745748)) (node (lf 2056439) (lf 1044950569250865200) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 954858784151683096) (lf 5570256915) (lf 5570256915)) (node (lf 2056379) (lf 131955220676686) (lf 2056379) (lf 2056379)) (node (lf 1990887) (lf 9003056017858387312648) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 1098979471933669432) (lf 3457327) (lf 3457327))) (node (node (lf 10477894764999764770828) (lf 8855256896282189807644) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99739700883462732043010058) (lf 909832137216704520) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429734148749317144652) (lf 1044956066809085964) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359067)) (node (node (lf 1384489) (lf 7896026214343152943150) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 882803389875388466) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 1044916484659019796) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 13087211544)))) (node (node (node (node (lf 1597573) (lf 9663873040) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 116559910174766) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045651) (lf 891820484734795844) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 936839989206581286) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9887797105876965343236) (lf 119856431841296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107859607) (lf 954865383637680186) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 8560036922513145774088) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195139) (lf 882803390747803698) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 927847081589604376) (lf 117108525670547) (lf 117108525670547)) (node (lf 11806492703664705568800) (lf 981897974504865868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134155989721284) (lf 107756703318028) (lf 134155989721284) (lf 134155989721284)) (node (lf 3506491) (lf 9003056051943247773766) (lf 3506491) (lf 3506491))) (node (node (lf 778255) (lf 10469965852) (lf 778255) (lf 778255)) (node (lf 59928820162629) (lf 114355585286156) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695761) (lf 6789203541226405904404) (lf 62129722695761) (lf 62129722695761)) (lf 3342701))) (node (node (node (lf 565253) (lf 8043483056850111528976) (lf 565253) (lf 565253)) (node (lf 11142328850567594819598) (lf 954858786567913518) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510330785941) (lf 108858899685446) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419804) (lf 990893079265738800) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892968591) (lf 9298113855443775946768) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 981890277923455040) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766869) (lf 7453286321284087955464) (lf 139103053766869) (lf 139103053766869)) (node (lf 3457297) (lf 9003001997752602951730) (lf 3457297) (lf 3457297))) (node (node (lf 12282159239) (lf 8053686296) (lf 12282159239) (lf 12282159239)) (node (lf 11953868503918561476612) (lf 138546787582028) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66528037642281) (lf 1098976173398310924) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 1044949470007853136) (lf 3211591) (lf 3211591))) (node (node (lf 2214797329) (lf 1080949680529866780) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967751) (lf 909808494965243924) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 8560117993903508357140) (lf 1990771) (lf 1990771)) (lf 3473785))) (node (node (node (lf 13355901063) (lf 7822203192758487072784) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333678120) (lf 116560447045686) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 118211661586583) (lf 120953527591004) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056863) (lf 108858899480624) (lf 1056863) (lf 1056863))) (node (node (lf 82209907429036952849055752) (lf 1080949679992307736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12886417590) (lf 9298239982621621616704) (lf 12886417590) (lf 12886417590)) (node (lf 843877) (lf 882780301003620360) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 909828287046959160) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 756690507358601244) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 9298239994716249522262) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 1044943972181000204) (lf 7449976939) (lf 7449976939)) (lf 3244369)) (node (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174948559) (lf 108864469516336) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 909808495837659156) (lf 68727597867093) (lf 68727597867093)) (lf 3539327))) (node (node (node (lf 92368641532038) (lf 8043618164838932889616) (lf 92368641532038) (lf 92368641532038)) (node (lf 3825623061) (lf 8855301948771138011194) (lf 3825623061) (lf 3825623061)) (node (lf 67626072694859) (lf 6124985639985762959368) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023615) (lf 120953527566384) (lf 2023615) (lf 2023615))) (node (node (lf 12013707411) (lf 864791188308672536) (lf 12013707411) (lf 12013707411)) (node (lf 2072763) (lf 119860995244116) (lf 2072763) (lf 2072763)) (node (lf 1990851) (lf 828743699054886924) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 909834884116725828) (lf 3211569) (lf 3211569))) (node (node (lf 10478164980977407000588) (lf 8855274910680699322396) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 129207314800843) (lf 990866691188293640) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 1099005860212703244) (lf 1957999) (lf 1957999)) (lf 3244381)) (node (node (lf 7046766631) (lf 7084387489496965791790) (lf 7046766631) (lf 7046766631)) (node (lf 120410819158163) (lf 945860937054306354) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 828753594659766310) (lf 7986667575) (lf 7986667575)) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 1080943082922508304) (lf 1597587) (lf 1597587)) (node (lf 127554691580040) (lf 11677925422) (lf 127554691580040) (lf 127554691580040)) (node (lf 6241820741) (lf 990899676537126980) (lf 6241820741) (lf 6241820741)) (node (lf 8255135803) (lf 882803388063301680) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 963849490866470928) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 9298239979323086733370) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 882780298319101960) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 7748542335944778924082) (lf 3326211) (lf 3326211))) (node (node (lf 116558702747794) (lf 622616) (lf 116558702747794) (lf 116558702747794)) (node (lf 17248559289) (lf 1080980466318344268) (lf 17248559289) (lf 17248559289)) (node (lf 7449927751) (lf 115454224236556) (lf 7449927751) (lf 7449927751)) (node (lf 3440961) (lf 9002947967751213940810) (lf 3440961) (lf 3440961))) (node (node (lf 1319055) (lf 963856087936237596) (lf 1319055) (lf 1319055)) (node (lf 59928820162573) (lf 127550328922124) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225898279995991999184976) (lf 7674647256766074994708) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3457393))) (node (node (node (lf 107762072748165) (lf 6420223621556246741008) (lf 107762072748165) (lf 107762072748165)) (node (lf 1071961176664227982) (lf 8855419035764380090414) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 990902975072010314) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050675347548) (lf 891820483057057840) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26939175854093) (lf 9298122862643030704144) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543129) (lf 7896134310629814681664) (lf 4362543129) (lf 4362543129)) (node (lf 16980353181) (lf 801715507710803976) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 7305793459875714990136) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 981897974504865816) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 963883578008715342) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196222757368004648) (lf 945857082320945164) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342663) (lf 9003002015344788996178) (lf 3342663) (lf 3342663))) (node (node (lf 12953329821) (lf 783718699239850024) (lf 12953329821) (lf 12953329821)) (node (lf 1071971074416656526) (lf 990873288258060308) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7718199347) (lf 7674728321559367811092) (lf 7718199347) (lf 7718199347)) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 783705508053106704) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959873587) (lf 12214796342) (lf 3959873587) (lf 3959873587)) (node (lf 118211594469526) (lf 1099005865245966440) (lf 118211594469526) (lf 118211594469526)) (node (lf 974959) (lf 111057922768944) (lf 974959) (lf 974959))) (node (node (lf 936836693155233928) (lf 11274616856) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1414164371814629402) (lf 14362001484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 942183) (lf 909801898767892488) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 936849884811231288) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 95667980976156) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 74773166129160) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958123) (lf 111057922768908) (lf 1958123) (lf 1958123)) (lf 3195219)) (node (node (lf 127005875314855) (lf 954855485617045544) (lf 127005875314855) (lf 127005875314855)) (node (lf 131955422773392) (lf 115455096930352) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389566549) (lf 8560226080294565445652) (lf 8389566549) (lf 8389566549)) (lf 107212048367632))) (node (node (node (lf 1812045835) (lf 105562780467216) (lf 1812045835) (lf 1812045835)) (node (lf 466965) (lf 117660227125306) (lf 466965) (lf 466965)) (node (lf 138003542139091) (lf 7231790284410349322248) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 134148204101680) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013756563) (lf 1080963973643681816) (lf 12013756563) (lf 12013756563)) (node (lf 138551351525532) (lf 119861129461846) (lf 138551351525532) (lf 138551351525532)) (node (lf 7852597349) (lf 936830091722391564) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 936856481880997956) (lf 3162419) (lf 3162419))) (node (node (lf 10805813397) (lf 864776895462899740) (lf 10805813397) (lf 10805813397)) (node (lf 1053962173196812426) (lf 1098953083654234120) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 9002758786880050085908) (lf 16175194347) (lf 16175194347)) (lf 3162467)) (node (node (lf 3825606697) (lf 837765196256067630) (lf 3825606697) (lf 3825606697)) (node (lf 133605361344659) (lf 105015306715186) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 1044926379994775590) (lf 16577781943) (lf 16577781943)) (lf 14362894422))))) (node (node (node (node (node (lf 90119) (lf 138551552344184) (lf 90119) (lf 90119)) (node (lf 7046766601) (lf 7896071250339426730030) (lf 7046766601) (lf 7046766601)) (node (lf 8929206034056095482002) (lf 882810542673657912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295481) (lf 8560118003799113007142) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13624369291) (lf 8855301925681393827856) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 954865381221695546) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 666607518889443336) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050865) (lf 9002839868166017318962) (lf 17249050865) (lf 17249050865))) (node (node (lf 1677893651) (lf 102259682131992) (lf 1677893651) (lf 1677893651)) (node (lf 1581247) (lf 14630715482) (lf 1581247) (lf 1581247)) (node (lf 893029) (lf 1098959680723648524) (lf 893029) (lf 893029)) (node (lf 3408183) (lf 8560280149878373056580) (lf 3408183) (lf 3408183))) (node (node (lf 270351) (lf 9298023790048298139676) (lf 270351) (lf 270351)) (node (lf 51132458688581) (lf 105015306240012) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 909808493555744788) (lf 16040943791) (lf 16040943791)) (lf 3260777))) (node (node (node (lf 73733) (lf 6862891436130552741904) (lf 73733) (lf 73733)) (node (lf 1532043) (lf 1080959575597350958) (lf 1532043) (lf 1532043)) (node (lf 7852433429) (lf 1098986069003329604) (lf 7852433429) (lf 7852433429)) (node (lf 16846315707) (lf 1044932977064558640) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956875) (lf 8043708236831480463376) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 119859653066816) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043788) (lf 990866690986606600) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3178765) (lf 8560226096787239862322) (lf 3178765) (lf 3178765))) (node (node (lf 1677910035) (lf 16107044888) (lf 1677910035) (lf 1677910035)) (node (lf 680003) (lf 117655797940300) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 828760191729549324) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 9003056054142271029322) (lf 3178821) (lf 3178821))) (node (node (lf 1237135) (lf 927827293198991388) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 801722101760671764) (lf 1695823) (lf 1695823)) (node (lf 141303419314385) (lf 9002812830075578630164) (lf 141303419314385) (lf 141303419314385)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 756683910288834576) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446959) (lf 1135002771931463726) (lf 62126769446959) (lf 62126769446959)) (node (lf 990909030104334484) (lf 990906273606893648) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224719069) (lf 1044942872669356080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 44533509398541) (lf 9298239956233342550032) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953443865) (lf 9298113881832055013440) (lf 35737953443865) (lf 35737953443865)) (node (lf 17248788689) (lf 7674674271766769500168) (lf 17248788689) (lf 17248788689)) (node (lf 3440925) (lf 8560172056890246201400) (lf 3440925) (lf 3440925))) (node (node (lf 3825410057) (lf 117655797940248) (lf 3825410057) (lf 3825410057)) (node (lf 1026937276495052932) (lf 1080977168320561230) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033582820) (lf 891820483057057804) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342667) (lf 1098999263142969436) (lf 3342667) (lf 3342667))) (node (node (lf 335877) (lf 105564391079976) (lf 335877) (lf 335877)) (node (lf 44535523155985) (lf 1098959680724262932) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880275) (lf 7453376399873705295892) (lf 16577880275) (lf 16577880275)) (lf 3506557))) (node (node (node (lf 9740061028098951421956) (lf 8043600150440423374864) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 133603213631667) (lf 1135007169977614390) (lf 133603213631667) (lf 133603213631667)) (node (lf 5839167513) (lf 801715503818178568) (lf 5839167513) (lf 5839167513)) (node (lf 2105591) (lf 114356457701424) (lf 2105591) (lf 2105591))) (node (node (lf 3422724115) (lf 864786790262095896) (lf 3422724115) (lf 3422724115)) (node (lf 12550824091) (lf 116562057658446) (lf 12550824091) (lf 12550824091)) (node (lf 1990885) (lf 9002947931467330224136) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 9003002001051137835064) (lf 3309863) (lf 3309863))) (node (node (lf 8043618171440365453450) (lf 783712105122873372) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829174317131) (lf 882810539452432392) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722712141) (lf 1098992666072973324) (lf 62129722712141) (lf 62129722712141)) (lf 3211609)) (node (node (lf 1035923583082487942) (lf 1080956277599633448) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 102158438002440724053245970) (lf 134148203995184) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908754148) (lf 9002956945263654748180) (lf 138554908754148) (lf 138554908754148)) (lf 107215269134360)))) (node (node (node (node (lf 1106053) (lf 819734300642705424) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582280) (lf 9298023799943902789678) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7852433491) (lf 101162318291000) (lf 7852433491) (lf 7852433491)) (node (lf 8658034793) (lf 7748569350945473429542) (lf 8658034793) (lf 8658034793))) (node (node (lf 42333143965709) (lf 113259361976336) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957927) (lf 1135009369000869946) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820175514) (lf 7231871349203642138632) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105537) (lf 7748515314347014651954) (lf 2105537) (lf 2105537))) (node (node (lf 5704458261) (lf 1135009369000722456) (lf 5704458261) (lf 5704458261)) (node (lf 1581121) (lf 16912449656) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1098969576328445964) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 1098986069003436100) (lf 3359035) (lf 3359035))) (node (node (lf 778267) (lf 117658213859356) (lf 778267) (lf 778267)) (node (lf 51132458688525) (lf 107758515421196) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 1044916484390125588) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 7600761199080276983824) (lf 4630618117) (lf 4630618117)) (node (lf 11142112670088899641358) (lf 927837188803641390) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 64327135043605) (lf 1044943978019749958) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 891813885987192880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222795) (lf 8043735258429244735504) (lf 11745222795) (lf 11745222795)) (node (lf 8120639543) (lf 927847081589702720) (lf 8120639543) (lf 8120639543)) (node (lf 14832853205) (lf 6789203534629336137736) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 8560235103986494619698) (lf 3375377) (lf 3375377))) (node (node (lf 5838921751) (lf 116553870311448) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 1135026961187029068) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 990889780730806284) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 8560280156475442823248) (lf 3293509) (lf 3293509))) (node (node (lf 2214830105) (lf 954848890963263516) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300615) (lf 891817739512496148) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541456) (lf 7674674278363839266836) (lf 140753663541456) (lf 140753663541456)) (lf 3408249))) (node (node (node (lf 11208351879) (lf 7084333429808762830864) (lf 11208351879) (lf 11208351879)) (node (lf 62125695639569) (lf 8855301946572114755638) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 1044950569250971730) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975708) (lf 945864778902454320) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 82209907429028706310520840) (lf 10469212184) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 106115288719529) (lf 981890279936835648) (lf 106115288719529) (lf 106115288719529)) (node (lf 17181671584) (lf 9002839845076273135624) (lf 17181671584) (lf 17181671584)) (node (lf 3359007) (lf 891813888537444408) (lf 3359007) (lf 3359007))) (node (node (lf 1946378251) (lf 138546787581976) (lf 1946378251) (lf 1946378251)) (node (lf 12027736546106338197510) (lf 1080980466855444564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957033582760) (lf 1044942872669356044) (lf 131957033582760) (lf 131957033582760)) (lf 3539279)) (node (node (lf 10847144912193109426215) (lf 113260972589096) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1513254010252525584) (lf 105015306240048) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16309182643) (lf 9002902902068126203924) (lf 16309182643) (lf 16309182643)) (lf 3408255))) (node (node (node (lf 79174032212100) (lf 102264245534736) (lf 79174032212100) (lf 79174032212100)) (node (lf 133053390676114) (lf 9298239977124063477814) (lf 133053390676114) (lf 133053390676114)) (node (lf 189121772027928) (lf 1044909887320064008) (lf 189121772027928) (lf 189121772027928)) (node (lf 2056431) (lf 115455969345584) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 1080959575597105176) (lf 5570453523) (lf 5570453523)) (node (lf 16845856947) (lf 13825409102) (lf 16845856947) (lf 16845856947)) (node (lf 1892547) (lf 1098953083654602760) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 7674755369545411149892) (lf 3506479) (lf 3506479))) (node (node (lf 85837127537679366701088780) (lf 819740902141902876) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291179273090748661770) (lf 909801897895477256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314408012) (lf 120953527566348) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3391835)) (node (node (lf 3288670247) (lf 8043600166933097791534) (lf 3288670247) (lf 3288670247)) (node (lf 133605092925651) (lf 891817741525762098) (lf 133605092925651) (lf 133605092925651)) (node (lf 138554908639444) (lf 9003056024455457079316) (lf 138554908639444) (lf 138554908639444)) (lf 138551552344088)))) (node (node (node (node (lf 1138823) (lf 79169937670160) (lf 1138823) (lf 1138823)) (node (lf 128105521160329) (lf 117659421818926) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995624981) (lf 909834883244310596) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 9002947947960004640806) (lf 2056315) (lf 2056315))) (node (node (lf 9887797112474236461066) (lf 131951059927056) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 135802102669479) (lf 8855419042361449857082) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 9002758780282980319240) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 9002893911361545863218) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 954868679756480536) (lf 117108525670533) (lf 117108525670533)) (node (lf 11806492703664705503264) (lf 1135020364117164108) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1892455) (lf 108856349163532) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1098987168515063878) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 138548935098396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535388872717) (lf 115455096930316) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695729) (lf 7231925398996240449556) (lf 62129722695729) (lf 62129722695729)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 8855139796094808195088) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 9298113871936450363438) (lf 11745419407) (lf 11745419407)) (node (lf 134704470319301) (lf 1098987173548294214) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020102025499227619436) (lf 1044936275599491120) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7600842263877932630150) (lf 8043744265628499492880) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772715033) (lf 1080969471202000960) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 7748434226463977652232) (lf 121510733455517) (lf 121510733455517)) (node (lf 3490065) (lf 1044932977333436466) (lf 3490065) (lf 3490065))) (node (node (lf 14429642887) (lf 138546787221528) (lf 14429642887) (lf 14429642887)) (node (lf 11953940561512599404548) (lf 7896161339924160348238) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 882806686598234124) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227975) (lf 9003056057440805912656) (lf 3227975) (lf 3227975))) (node (node (lf 4362346521) (lf 9298239962830412316700) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 936853735786283028) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 828743702544842772) (lf 7852679251) (lf 7852679251)) (lf 3539321))) (node (node (node (lf 13356032135) (lf 7895990169053459496976) (lf 13356032135) (lf 13356032135)) (node (lf 11216124826914795094032) (lf 117659958689846) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116164759) (lf 1098999263142862940) (lf 135804116164759) (lf 135804116164759)) (node (lf 1007735) (lf 1098987168514752560) (lf 1007735) (lf 1007735))) (node (node (lf 114908697059465) (lf 85769960259608) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416630952) (lf 1135012667536113728) (lf 12416630952) (lf 12416630952)) (node (lf 876645) (lf 9002893888271801679880) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 9002920936257845018680) (lf 3178789) (lf 3178789))) (node (node (lf 10537361555) (lf 6715398554930970476572) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 1135024762164019286) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255283307) (lf 936859778536783884) (lf 8255283307) (lf 8255283307)) (lf 3293521)) (node (node (lf 96218610196615) (lf 131952670539816) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027448465) (lf 111063492804656) (lf 14027448465) (lf 14027448465)) (node (lf 8389599349) (lf 9002920916466635718676) (lf 8389599349) (lf 8389599349)) (lf 878307490117713936))) (node (node (node (lf 92368641532036) (lf 8855274904083629555728) (lf 92368641532036) (lf 92368641532036)) (node (lf 417813) (lf 864793391090106426) (lf 417813) (lf 417813)) (node (lf 104576584825608357357961242) (lf 666607514862911496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 1098999263142838320) (lf 1958079) (lf 1958079))) (node (node (lf 14161191059) (lf 12214255640) (lf 14161191059) (lf 14161191059)) (node (lf 1581213) (lf 131955623329876) (lf 1581213) (lf 1581213)) (node (lf 1089999768121016514) (lf 882786895388639244) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244337) (lf 9002920942854914785348) (lf 3244337) (lf 3244337))) (node (node (lf 10478164982626875768844) (lf 837755300651417628) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1053962173398212802) (lf 1044940126038065160) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 134148204101644) (lf 7584211023) (lf 7584211023)) (lf 3277149)) (node (node (lf 57727649128487) (lf 102266258800686) (lf 57727649128487) (lf 57727649128487)) (node (lf 133604958691475) (lf 990889780932476978) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880279) (lf 882796790993518630) (lf 16577880279) (lf 16577880279)) (lf 13087801408)))) (node (node (node (node (lf 873778601320824964) (lf 79172890460176) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 127555698237576) (lf 138550143057966) (lf 127555698237576) (lf 127555698237576)) (node (lf 7852499029) (lf 1044942878508122180) (lf 7852499029) (lf 7852499029)) (node (lf 16980599027) (lf 909824986230177840) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 981863889644388368) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 12885524544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556749) (lf 891787497708060680) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178761) (lf 8117477217419641045042) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 13825064984) (lf 116558232961156) (lf 116558232961156)) (node (lf 1153027620231119008) (lf 116556286296140) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 120952453464076) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 8560280153176907939914) (lf 3473729) (lf 3473729))) (node (node (lf 1564833) (lf 981870486714155036) (lf 1564833) (lf 1564833)) (node (lf 59929625468997) (lf 7248535564) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991999184944) (lf 7748434233061047418900) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3482023))) (node (node (node (lf 1105927) (lf 7084306408210998558736) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 981880384332185646) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330671253) (lf 1044946171204460618) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025498824900700) (lf 909834881834975280) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 44531361898509) (lf 8855419019271705673744) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120705081) (lf 8043708263219759530048) (lf 8120705081) (lf 8120705081)) (node (lf 1135028616763703452) (lf 9002812823478508863496) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3424537) (lf 7453367412465659838520) (lf 3424537) (lf 3424537))) (node (node (lf 1677910025) (lf 113257751363608) (lf 1677910025) (lf 1677910025)) (node (lf 125358554259650) (lf 9298122896727891165262) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282196226605860044840) (lf 990893079265738764) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162443) (lf 1044950569519480914) (lf 3162443) (lf 3162443))) (node (node (lf 1319069) (lf 8855220874082240544808) (lf 1319069) (lf 1319069)) (node (lf 1071971074416623758) (lf 1044940126843371540) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577896691) (lf 7748515297854340235284) (lf 16577896691) (lf 16577896691)) (lf 3391869))) (node (node (node (lf 79790579942186610048679940) (lf 9297942718657935556624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7717969971) (lf 138550679928886) (lf 7717969971) (lf 7717969971)) (node (lf 135254360342678) (lf 1099005860212703327) (lf 135254360342678) (lf 135254360342678)) (node (lf 974943) (lf 1098989367538040880) (lf 974943) (lf 974943))) (node (node (lf 114358941237384) (lf 92364077334552) (lf 114358941237384) (lf 114358941237384)) (node (lf 1414197357364863026) (lf 14630469708) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 942187) (lf 9002920909869565952008) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 9002947957855609290808) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 783712102170083356) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 860268901815189512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 1098989367538040844) (lf 16846250187) (lf 16846250187)) (lf 3227987)) (node (node (lf 100617059360903) (lf 981877083783921704) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 120952655151152) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 936830093601931284) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1135014318145765392))) (node (node (node (lf 5033271307) (lf 864770298393133072) (lf 5033271307) (lf 5033271307)) (node (lf 958521) (lf 119859250413626) (lf 958521) (lf 958521)) (node (lf 121510733439131) (lf 7305577260705321746440) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067521) (lf 7231952437086679138354) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161240211) (lf 100063611633688) (lf 14161240211) (lf 14161240211)) (node (lf 532543) (lf 131955757547606) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 945837291111350284) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 9002947964452679057476) (lf 3375413) (lf 3375413))) (node (node (lf 14832345237) (lf 7822284264148849655836) (lf 14832345237) (lf 14832345237)) (node (lf 8634058124478159274122) (lf 1098953083654496264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 801722100888240148) (lf 16175194343) (lf 16175194343)) (lf 3195235)) (node (node (lf 3288670217) (lf 9297996778346138517550) (lf 3288670217) (lf 3288670217)) (node (lf 8929206034056162730178) (lf 97863783407666) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 91266713255974) (lf 16577650871) (lf 16577650871)) (lf 1597560))))) (node (node (node (node (node (lf 155655) (lf 702640708586242064) (lf 155655) (lf 155655)) (node (lf 31339370061833) (lf 8043645202929371578414) (lf 31339370061833) (lf 31339370061833)) (node (lf 1744981) (lf 882806688410271800) (lf 1744981) (lf 1744981)) (node (lf 8658034805) (lf 7674728331454972461094) (lf 8658034805) (lf 8658034805))) (node (node (lf 1663115) (lf 864770301345923088) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407855654) (lf 963872580610654266) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020867820241098) (lf 9002677715489687502856) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105597) (lf 7305793456577180106802) (lf 2105597) (lf 2105597))) (node (node (lf 1946329107) (lf 954865381221548056) (lf 1946329107) (lf 1946329107)) (node (lf 1564859) (lf 138553095848026) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 91262686642188) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 990899677409542212) (lf 3424567) (lf 3424567))) (node (node (lf 778273) (lf 10469605404) (lf 778273) (lf 778273)) (node (lf 59928551710789) (lf 97862910623756) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 936830091722620948) (lf 16040911055) (lf 16040911055)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 7084252365015470014480) (lf 4630585349) (lf 4630585349)) (node (lf 1925307) (lf 95665565302830) (lf 1925307) (lf 1925307)) (node (lf 64327672045637) (lf 909835982755938374) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 97863783039024) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956871) (lf 927820696129224720) (lf 9731956871) (lf 9731956871)) (node (lf 4362543159) (lf 131954281152576) (lf 4362543159) (lf 4362543159)) (node (lf 12839352759550854397980) (lf 1044909887320358920) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3244301) (lf 936846586276347954) (lf 3244301) (lf 3244301))) (node (node (lf 1677910023) (lf 983064) (lf 1677910023) (lf 1677910023)) (node (lf 1614019) (lf 1135024762163740748) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 882803388063301644) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 1098989367538319434) (lf 3195205) (lf 3195205))) (node (node (lf 1564823) (lf 9298086840443081441308) (lf 1564823) (lf 1564823)) (node (lf 44535523139655) (lf 860285395295158292) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731804368) (lf 7231952420594004721684) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342709))) (node (node (node (lf 10134560903) (lf 9297915697060171284496) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688721) (lf 837769591349788726) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269653364884) (lf 114356457824336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249050869) (lf 107759387836464) (lf 17249050869) (lf 17249050869))) (node (node (lf 44533509398537) (lf 1134986279257047056) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524816023593) (lf 8855401031261475225664) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832771233) (lf 8117396129536604045320) (lf 14832771233) (lf 14832771233)) (node (lf 3473693) (lf 882806689282687032) (lf 3473693) (lf 3473693))) (node (node (lf 84626873552489231146975240) (lf 1135024762163740696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 909834881834975244) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359055) (lf 1099005860212736104) (lf 3359055) (lf 3359055))) (node (node (lf 160535408869380) (lf 864783492532666408) (lf 160535408869380) (lf 160535408869380)) (node (lf 62127843434513) (lf 860288695038050342) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 7674737328758622568468) (lf 16577880243) (lf 16577880243)) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 819734305072136208) (lf 92918464454791) (lf 92918464454791)) (node (lf 102266796662930) (lf 8855392018564662329398) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120885273) (lf 828737101985054728) (lf 8120885273) (lf 8120885273)) (node (lf 2105583) (lf 1098992666072973360) (lf 2105583) (lf 2105583))) (node (node (lf 5570207763) (lf 11677319192) (lf 5570207763) (lf 5570207763)) (node (lf 16845856947) (lf 117661569302606) (lf 16845856947) (lf 16845856947)) (node (lf 1876163) (lf 9002956938666584981512) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 1044936275868319800) (lf 3424553) (lf 3424553))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 882780300131205128) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727060930637) (lf 1044950569250865164) (lf 68727060930637) (lf 68727060930637)) (lf 3227993)) (node (node (lf 1035927981128999046) (lf 6863008546213539004462) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102158438020455122562727954) (lf 882803388063408178) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138554908754132) (lf 990873289130475540) (lf 138554908754132) (lf 138554908754132)) (lf 1597464)))) (node (node (node (node (lf 1138821) (lf 837748699420622864) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 11677564974) (lf 101716168335497) (lf 101716168335497)) (node (lf 5704933397) (lf 1098979471933562936) (lf 5704933397) (lf 5704933397)) (node (lf 70926621024313) (lf 8117504232420335550502) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 42333143932933) (lf 116557896908816) (lf 42333143932933) (lf 42333143932933)) (node (lf 101717107957911) (lf 8043708259921224646714) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020317460381850) (lf 7674593206973476683784) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162371) (lf 8117450195821876772914) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 12885426200) (lf 5704491029) (lf 5704491029)) (node (lf 11806208975238511067168) (lf 954876376337989708) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638241477) (lf 97859890708492) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 9002947965552190685254) (lf 3391803) (lf 3391803))) (node (node (lf 188431) (lf 119857237147676) (lf 188431) (lf 188431)) (node (lf 59928551710733) (lf 108858027065356) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 81371108605972) (lf 1974385) (lf 1974385)) (lf 3244397))) (node (node (node (lf 172037) (lf 7822122127965194256400) (lf 172037) (lf 172037)) (node (lf 11142328850567662002190) (lf 9298086850338686091310) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 121510330785989) (lf 1044943972181205062) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072701) (lf 909828284765110320) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 8855391997673941401616) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 954868679756578880) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353243) (lf 7231925392399170682888) (lf 16980353243) (lf 16980353243)) (node (lf 3408145) (lf 9002956961756329164850) (lf 3408145) (lf 3408145))) (node (node (lf 12282159251) (lf 117653516156952) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 131949449314380) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1044932977064558604) (lf 15503777959) (lf 15503777959)) (node (lf 3342661) (lf 990906274479308880) (lf 3342661) (lf 3342661))) (node (node (lf 2214830097) (lf 981870488727535644) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967755) (lf 891794096455729172) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731804368) (lf 7748461254658811691028) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3424633))) (node (node (node (lf 13355835527) (lf 95667175669776) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446929) (lf 864791192066850870) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151175) (lf 115455969452114) (lf 5839151175) (lf 5839151175)) (node (lf 1056891) (lf 990900775847247920) (lf 1056891) (lf 1056891))) (node (node (lf 82209907429036952849072140) (lf 85767007469592) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105565532897448) (lf 9298140903429819285568) (lf 105565532897448) (lf 105565532897448)) (node (lf 140752254009504) (lf 7453367386077380771848) (lf 140752254009504) (lf 140752254009504)) (node (lf 3440927) (lf 9002902921859335503928) (lf 3440927) (lf 3440927))) (node (node (lf 3959660571) (lf 92369446043676) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 9298239993616737894484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033566376) (lf 107759387836428) (lf 131957033566376) (lf 131957033566376)) (lf 3178833)) (node (node (lf 10847144907794660253702) (lf 116559507521576) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12396716465226540220432) (lf 105015708942384) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9224480056519836713138) (lf 7748542319452104507412) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441023))) (node (node (node (lf 756683911430455428) (lf 837748700628860944) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1089973376620322962) (lf 105565599039546) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 74774038544392) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 1098993765584617520) (lf 2056383) (lf 2056383))) (node (node (lf 10134659219) (lf 95665565057048) (lf 10134659219) (lf 10134659219)) (node (lf 1581243) (lf 138552290541646) (lf 1581243) (lf 1581243)) (node (lf 1990891) (lf 81367081844748) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 8117477227315245695044) (lf 3522863) (lf 3522863))) (node (node (lf 10478164982626875818004) (lf 102265050841116) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99740291233316286277107722) (lf 936823495659749384) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788191944845590604) (lf 1098999263142838284) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490139)) (node (node (lf 3825541159) (lf 819750797746552878) (lf 3825541159) (lf 3825541159)) (node (lf 118211795902611) (lf 909832140035276850) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 1098959680724369428) (lf 8121147479) (lf 8121147479)) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 954842291477086224) (lf 1204359) (lf 1204359)) (node (lf 101166412513416) (lf 119858445107246) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158341) (lf 936856481008582724) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 1098969576329019430) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887797112474035109892) (lf 9664659472) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 100617327796375) (lf 981886981401952314) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 801715503818473480) (lf 68725718605901) (lf 68725718605901)) (node (lf 3285391) (lf 8117459203021131530290) (lf 3285391) (lf 3285391))) (node (node (lf 85771907383428) (lf 1080969471201902616) (lf 85771907383428) (lf 85771907383428)) (node (lf 96718788228421268019740704) (lf 963886874261880908) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274567) (lf 111055640854540) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 8560226109981379395658) (lf 3375425) (lf 3375425))) (node (node (lf 1319067) (lf 927827290380402716) (lf 1319067) (lf 1319067)) (node (lf 59929625501773) (lf 120952655151116) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722499121) (lf 7305712375291212873748) (lf 62129722499121) (lf 62129722499121)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 702640714760290320) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 8855401021365870575662) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 1098987168514957382) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025499227619420) (lf 101162317971504) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1187857) (lf 8855401004873196158992) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 105561169952832) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353237) (lf 8117369107938839773192) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 9003056040948131495986) (lf 3522833) (lf 3522833))) (node (node (lf 14429905047) (lf 954876376337989656) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565910645915652) (lf 8043744299713359953998) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 909828284765110284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260743) (lf 1098992666073202768) (lf 3260743) (lf 3260743))) (node (node (lf 4362346513) (lf 7084333443002902364200) (lf 4362346513) (lf 4362346513)) (node (lf 1071971074416656582) (lf 936830092729516052) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852679219) (lf 9002839851673342902292) (lf 7852679219) (lf 7852679219)) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 8043564121643404345360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11216124835161333628944) (lf 119858981978166) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 135804116066455) (lf 127556167499880) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007727) (lf 936859778536783920) (lf 1007727) (lf 1007727))) (node (node (lf 114909770817673) (lf 1134992876326060056) (lf 114909770817673) (lf 114909770817673)) (node (lf 12886417576) (lf 13825065036) (lf 12886417576) (lf 12886417576)) (node (lf 942181) (lf 9002902895471056437256) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 8117504242315940200504) (lf 3195173) (lf 3195173))) (node (node (lf 10537361547) (lf 6862972507520915324956) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575865442498) (lf 1135026961187274842) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742795) (lf 990902974870536204) (lf 7315742795) (lf 7315742795)) (lf 3342673)) (node (node (lf 127005338443943) (lf 11275272232) (lf 127005338443943) (lf 127005338443943)) (node (lf 132505178595473) (lf 114354578513968) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121131109) (lf 7748569341049868779540) (lf 8121131109) (lf 8121131109)) (lf 13087408144))) (node (node (node (lf 1138699) (lf 837748703581650960) (lf 1138699) (lf 1138699)) (node (lf 958515) (lf 12482871354) (lf 958515) (lf 958515)) (node (lf 104576584825608357357895706) (lf 6567707497755597504520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058960071049406) (lf 127550597431344) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12013723795) (lf 100060658843672) (lf 12013723795) (lf 12013723795)) (node (lf 2072769) (lf 14228062292) (lf 2072769) (lf 2072769)) (node (lf 1876069) (lf 891794094777597964) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 8117504248913009967172) (lf 3309873) (lf 3309873))) (node (node (lf 10537361557) (lf 9297996768450533867548) (lf 10537361557) (lf 10537361557)) (node (lf 981897982089117834) (lf 105012488142856) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 747678905225494548) (lf 7584210991) (lf 7584210991)) (lf 3318163)) (node (node (lf 57728185999399) (lf 7822257252446690033710) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 1044940128856637490) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 936839987327270950) (lf 16577880247) (lf 16577880247)) (lf 107215269593152)))) (node (node (node (node (lf 1089541) (lf 1134986279256260624) (lf 1089541) (lf 1089541)) (node (lf 1532079) (lf 954858784151928878) (lf 1532079) (lf 1532079)) (node (lf 6241820693) (lf 1044942872669577284) (lf 6241820693) (lf 6241820693)) (node (lf 16980599019) (lf 936846584397054000) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 1080943082922934288) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 113262583201856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995575837) (lf 909801896485978120) (lf 51132995575837) (lf 51132995575837)) (node (lf 3211529) (lf 8560199075189475590194) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 14227767320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 565315) (lf 1135023662652096588) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 127550328537100) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 990902975944425546) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 1080949679992700956) (lf 1269911) (lf 1269911)) (node (lf 51132458639373) (lf 134148203995148) (lf 51132458639373) (lf 51132458639373)) (node (lf 111225898279995991998988336) (lf 8117369114535909539860) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539313))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (node (lf 26941189333009) (lf 9298140893534214635566) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206549) (lf 111057922941002) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067245789) (lf 936856480001851440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 26939175854089) (lf 981863891657768976) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825541145) (lf 927847084408291392) (lf 3825541145) (lf 3825541145)) (node (lf 778331) (lf 7231952413996934955016) (lf 778331) (lf 778331)) (node (lf 3490073) (lf 7674728341350577111096) (lf 3490073) (lf 3490073))) (node (node (lf 1677893641) (lf 1080980466318344216) (lf 1677893641) (lf 1677893641)) (node (lf 116561454579844) (lf 8855419053356566134862) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282196226605860028456) (lf 1044936275599491084) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195211) (lf 1098993765584830546) (lf 3195211) (lf 3195211))) (node (node (lf 12953329809) (lf 100066832859176) (lf 12953329809) (lf 12953329809)) (node (lf 1071970524325265550) (lf 1044916484390510612) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846332147) (lf 8560172037099036901396) (lf 16846332147) (lf 16846332147)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 100065222246416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7718002739) (lf 963870381587398710) (lf 7718002739) (lf 7718002739)) (node (lf 135254360244374) (lf 134148204101727) (lf 135254360244374) (lf 135254360244374)) (node (lf 909407) (lf 945870276460675120) (lf 909407) (lf 909407))) (node (node (lf 114359947894926) (lf 927833887449874456) (lf 114359947894926) (lf 114359947894926)) (node (lf 11585104751532957909018) (lf 16107044940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13060808272824844976194) (lf 8117504215927661133832) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3326245) (lf 9002956965054864048184) (lf 3326245) (lf 3326245))) (node (node (lf 12550627467) (lf 7822203199355556839452) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 666607518017028104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 990906273405468684) (lf 2056427) (lf 2056427)) (lf 3277139)) (node (node (lf 127005875364007) (lf 1080956277062467624) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 127556167467056) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664576213) (lf 9002947938064399990804) (lf 139104664576213) (lf 139104664576213)) (lf 107214061027352))) (node (node (node (lf 1171595) (lf 7822284257551779889168) (lf 1171595) (lf 1171595)) (node (lf 958485) (lf 131953878499386) (lf 958485) (lf 958485)) (node (lf 138003542139083) (lf 7453151213295266594824) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 7305739413381651562546) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 1135007169977434136) (lf 14161436819) (lf 14161436819)) (node (lf 516155) (lf 14362280022) (lf 516155) (lf 516155)) (node (lf 860261) (lf 990873288056143884) (lf 860261) (lf 860261)) (node (lf 3424565) (lf 8117513256112264724548) (lf 3424565) (lf 3424565))) (node (node (lf 990879889489084564) (lf 8043645193033766928412) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535388921925) (lf 105013292728332) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194319) (lf 828743699055116308) (lf 16175194319) (lf 16175194319)) (lf 3309923)) (node (node (lf 7046832169) (lf 105564793733166) (lf 7046832169) (lf 7046832169)) (node (lf 8043744303020015894674) (lf 1098976173398417458) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1112522164304265398) (lf 1098969576328527910) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 116561319460940))))))
set_option maxRecDepth 524288 in
private def p27986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ade39186b6832b1de40ca46c98ef21b223a5c7790e951c563bc876e8d6b1de435a46bf8ef21afa005c71500151be638a86f88dbf1c5436f46ab8e2a1aaa351c7150d451a663bb86988eab1ddc3aa46a98eee1aa23cdc79d0f351bae3ce86ea8dff1ec437f47a58f7e1ef23b6c7bf0ed91c3e3df870e8ef71f2c3bd469b8f961a6a3b5c7cb0ed51d1e3e587468e1b1f2c38647038f961c0a3cac7950f491dd63ca87748ed31e543b447738f521dca3a9c7a90ea51d063d487408deb1ea437a46a78f521a9a3b2c7b90ec91d463dc87508de71ee437946d38f6e1b4a347c7b70d1d1d663db87588cc31f4433047c98fa619823bfc7cd0cc11df63e786608ef71f2433044df8efa137a369c77b09bd1b463bf84de832b1b440ca46cf8da60652366c6cf03291a6e366819480171a6c00546998d32002a349c69300151a3e347800aa04b00e421e834485b70bfc16d42df85fe0b7a170c2ff05c111d625f84748757130c1d5436b86460daa1b7c32306dd0da6191836887cf0c941f34343864e0d0a18ec1c306393fee1968ffaa04706fc7e44fab837a3eaa7d6c2ff1f593e8e1908fa286830c9c1a041218616048219fc327067d0d161938344867b0c9c19e437d86560df21bbc32b06ed0dd61958374853b0c2414e42a186120a82151c30905450ff619683fc880b0cb420243ff865a0ffa1aec32906b90a6e184829a853f0c2414f435b86520d6a1abc32906ad0d66194835886f30cac1bc437b86560dea201c32d08050d7e194835e9f070c247c1475f80721d7a810c50d0bc91af63d886bca03f03d408f501d80620cda80dc4eb0bc91b9e3d886e68e0f1ec43835019809a06aa80bc5810b51405602d8c9886bf0154297835ea02702bc056801c866f0c7c19b4dbd896e133215ac40d084a10846de42af856a0abc46d82b1137d0abe16282ae856b243c52482b5138910061968400a02306c4807c14f02dd403605281aa8d971c8c3654343806e0d0a805c5250a9540262be857b09e91ebe3d887aea00f14942a34d5d870e0e846ae50059b86103c78150038cca19ac32644018b9a1002800c32d064e1122200c0ff08013ffe499808d10393ff6195856109e93fee07a84029ff3005c0354ff78a5a14a433b4ff5848e282a7f9c32d01ea10027f8c32d08010abe47a82af121d3fbe3c386a18eee1a827f6c52503c53fae33c85d50c6d3fa60dc80de84770c2c11d4fe789fa14ea2c2c5890b0a13d27f2c145027e33ca18ec68d0639355e6ab8fe51a960e1c6b64fe59aae3f941c28d4e9fcb0e2c6abcd5b1aae0e746a34fe388ce3f8650d8aa90486225a7efcfdf1932030c6884fdf818a031c6334fdd9afe04fc64c4fdb8cf618da7ecc38d07123c1a7ebc02d1fa53f562f385c108893f4e28183388e5b1ddc39646b98eee1ae235dc7150d753f4627484eb0c593d5e2978f569f9f043c0b74fcd87aa02ac1dd4fcb8aee0c0c123809d045d1e663de87bf0f313f2605480de9f8f19f41894fc5863e0e4c28183348df71a347e240e18f6e1bea06ec0e103360372426c241049621327e2c1c309a1036e05580da9f8714242828f0c9f8307c46fa4fbf9f7e3bec2838f369f7f14042818efc85130c041444fbd8d3e1c9a7ddc02706693ee67ae801d02aa06aa374c7cb0dd13ede0f88d768d871efc3614faf8c3e187427a4f199bee07c46504eed9cca0e1c72b4d559aaa3bec7d78eec9aab35541c483871ac5355678c83a11aa93ed6182831c9f67062c0674fb182a211da7d7c38f070e35227b5c0b31ed53cbe31183f109153bde77b8efb073e358a77bc39d074635226afcd5f1e5e0e8477b4fad8c36054c16f4629860e18a42bd86769f5712e4266434180720d027d4c1c306393e9e2e680ff04d53e9605481bf01b13e8e28e8043069d3e860e38f9f80c23e7636b869f8f721a7a7cdc5810b593e66342864c9f2b0e6c7ca4f978f1e1b627cac0c30b260f3a7c9c205038d3e4631883a30add3e3e010839b0186024a7c6c6910e493e2e0ff81c69f13155c2b54f87866a15bc7c2c7290f1f1ea43c74f838bfa04dc14f473d8e7a1edc3924f818b1e0f6a7bfc015001e01b27bec73d0f6e1b527bdc02d0a16071a7bcc5cb0c5609b27bbc5fd026e11727bac57f0b593dce0cd8199047619c415041218b0208ea08dc621091501d60908011023501ce03a800d00e53dc61958f708ae3149410882930adb01440f344d58ae213542b645b19eda045a2d5c5ab0cce16c27b8c561010e0de27b7c4d90a713db607880ef03553dae2c583ba9ec7162c1df47398eee1ce23cbc6610b421f243e587968e631edc39e46918d221cc23afc3271ec51a5e34b875e8f07145c1a646958d2a1e0a399c6950e653da63048d229ecf15bc39e87b70f151b8e3dc86e29ec714447b14f65864e143c1a04f6388820d0a7b0c32706811b863db86e09ebf146429d46b38f3a1aca7aec131026a00727adc133025e00727acc09d048603427abc05503cd3d5638687cb0f750c5617e8314949f03cc13545ed80ce01a400e45e78bda13942f348f39eaa293c16182ad11e5293e7aa8a4f055624627aac2bd054e0aec47e4f5381e63d462e1826a9d7b3d4476983a11d793d461c783891d8d3d3e14682d290970914127884a9e9b013402881aa9e970914127885a86670c7c21183329e930094017802b18c1) (q (ReplayFast.packedGroup 6 0x18447754a8f8c32185c5474f1f85fe18642ba877a9ddf04dc23040fd9aae1f2c77783a11e3d03e607e80f9035543ce01b8070a1e30fac22c50ef825204ac52f50eb836a43aa876c1bd0972132a875c67d05760c4a874c309059a1de2873c67d0c2e125c83b50e58962133a870c58b01660ef2867c17b1ed943363878718a0a3186c8284fcb836e3f2c34186e90e2e0c5a24ac151092a3f3a2a6c54d09c2153a7d9c1af0d6a1b247d945f3825a17cc0ca87090511432e1f5845c8177053c17f81af219605ac05d80c10d9b1b3435e8146a1971b1436086bd0d3602fc0a34a9395260574133418f831e0bd45545081807e07427d6c58b219d3e460d282a295273e9c8708268863b1a34266418f831e2adc4438ad11306159c04684a30cf606bc3e38a751526221c4c181af15a219ec55b808d0792420418e4a93848e0c7610f8a0a831f063c18e883711422a4c17788769527128c2b3867b0c32053c31c87c50d9220744b6c109035a05ba18ec2ef0639254e30b8638863b063c34689531f221a342668305063a0a9433d862f152626844ba896d0ace186412d86390f821eec37f870d1f5a26bc25685e7135a176c8654a938cf606bc8668567011a1f1c485810902ea1b243e286390c7a43142ed84ad152543364998a6315163ffe084825b1f8f18640a782df13cb42fc0b74953831e1a347c88952938709dc6554953860a0c74166895313860934545897512160f2404681af0212016c0698fc702e9270e126867b0c32270c4d088d50792159c0d9805b0c721f143dd86b50e1a41c406849c3849a0c1418e82a50cf606bc0a7904913863ffc49985670f8d270e0d7810900b605bc36286c70d7a1acc866814692a719ec4f08953138606bc2b3808d0f8d063e46189b3165e063c1778a98831f128c04681af060a053c30c81710d8a1b0436386bd0e1a1acc16f825b14d60c7415282cd12922794084805b028e063c37d83c101953de61368f790b9a122a871c66b0bee17f47f9848aa1c3172c24550df806a01b214dc12f053505560aa811302fd437612d8faca1b7096c16f50d5825a435286cc0f304cd435e09b845ea1ab130417f85f304b60a24385c70b0f91434e04f809d1459077611d81d503ba0b52868d0130475433e059823aa19b063c06850cb935a235403a810d1b220a04126824712a6259485c82ef12da096c4ba50c9802e045a863c5db021e37a23a6c6cf0e99431630c8617152d430e0688fc702dd42e61668fb50cca199c85c50c18d9605c285fc6c90e251f1e0a786190f8e05c285ec6cb0c6d42ee38a8712a173074c11d81a5054142de1f58f76a16b024c82ec6ab0e5d041e083905ca1671a5439350b1806a3e2c00e50af806e0cfa856c52b06b942ae1ee844888a31c540a88617032a114423a50a981e60472776ceed1c7d429e0e0868709a1429627184ef0bd1401680283a888ef1c5423b4315862a428e0b890a18d921c7a84fc09f019d42768358336a103159c84044bb8d0e12ea84dc68909a142663428f9aa0631a1c818415782aa055c2f6507b829e41ea84bc15502ae00723a4c76d0e9142563558792a1270e2472350918bea19da847c363211b15e41d4508b8b8e19da117c579045d422629d90878d2a1b5a842c04b00d9420e2af8228a10302742bb86b6a0ff053c0b8507d8cfa0c52802d005019d41ee30c82e0a0f319f483bc3150c7241d63d28718a0e7074c15081a502413fa60558fe8a0e3062c170506f83861332836c18b20b541ae36f872ea0d312bc26650678c360d8c23b506580d20372831cf5b0541418605183aaa0bf0f04264505d829605ba82dc3152066033a82cc79f0b3d41062b3867b0946054430b83630c72410423b50578ed61b023e3c6390d971b2c3e3505582a6186c170505382e23f1c067505182a611da827c0a91fd13ece7d98170a09b14940f244bb837a12ec267504b837a1342824c3c10df5411e0ac848ca08b14bc1ae504382a2126c30b8476a0831c543e2503f9f2e15ba81ec1630c56123281dc10b02dd40e6338845ea06f06c481ac683062940ce35a871ea06312ec81345a18f361682817ce43072a3472816c3931a251e7e390879ea057070426650298382134235fc6bf0e3d409e0de84cca00b1d1c3564fd98af208c27ebc5230a953f4e287833c9f8f1acc3634fc18d2e1caa7ddc61708e93ec62ba859a9f530c1418e4f91892213327c5c045008e06aa35bc0cf0b3e1adc3cf4f878c2e1e727b9c09f01a13d6607f85cd04d93bde0068017023d357e3d2863c909b0c7c7c347d3856a40123e8c1fd1f811f3e2808f908f9b3bdc6af47cb871e3f623dfc3a11fad1ef6126884c8f730bf47e347b7863e3f4a3d8c31f1f751ea634585ac8f3b12fc7d84783833a3dca3bcc6891f511dde19087828edf13fc7c5431785fa0c5a117c303045d0dc619183708e4706dc7ac434986420d221a7c321069d0a2e180828a84630c0c118422d860608b21b6c32306d90a1e180828685bb0bfc16e4233860608ca189c2fd06250c4617e8310861f0bf41874335863e0cd2199c03106650cc618f833086730c7c19c43e5864a0f921a5c32106950d36190834c86a30c841a843e1864a0f821f4c32507d10f8e19283e288ef12fc23b43a989860ea2367c7230d9d1c8639187208e171c8c38547018e461c02377c7230ddd) (ReplayFast.packedGroup 6 0x71c36b86950e62455c19285b504ee366c8bd8d970acb145c3698ad90aca14e28bdc4e106b630b41d28d99223301f42ab9118a2f311bc1f05177990e139413b916f18ed343613f8d0ca2eb145c020834ca2d70a340f350818a324202686c4e509ee007c008916b18e2343413a8d32a2e7145c29d4d0d84f634346a1517187aa0d6a686c20504d60a0c1468d0d0a3200fc0e886e38dc6071a8b5c4e5002245ac13a8cbd22df0b8c136516d84f609ac1468ccca2bb45741a4516b81ce13dc00f8205038e1b7435c86a1027e2b64032808d022145a61c78ad8a2cf1ddc8aecbb107c5455e1cd8ad8a2330e3c1b6509d851a09aa7b3c56715e9316e27284e10022003462d8ded1ece11341ae844f1b913d9e57883dd1eee09dc1358da09ddf09fc6b94c5b923e04fc13f8cea98af103c2068dec986b0e8419a4c318bfa3bba616c4e309c20eb41ad801506f1308e03e8557071e3d9c1b64c1d805600946344c118a1600cc0e34c0b83da071a371c6e30dad302623c8ffa980b00cc87d4bfb83620c523dac0ed0b760f9a390c7210f692fde340831697db138c27785e297d30ce47c2856a97bf00641334bd5860e0c2486c4bcd89de09a25e3cf970ad52eb628b85930a712e9e2cc8538970b01f41b64b638a2e14e25b0c2470ad50976123824f11c903965e380e504ba2d8c5d3803306120c2c29281e9007a3fb40f582130a1609c45ba8b61179a2eb45c24ba7974e2f545b1830918463d4c1388be8974f2d8c13d827116ea2e9a5eac27d16c52e26019909d038d2d9601383371f7a01825b1c30906163fb40f582110426455c6028b630a1600cc0e386dd0d4230245e78b8900822d9212ec0e504ba13fc2858c1c84bb039412e8bc6823305f408c4bd38d2a14da5bbc24f048e280a5b4c04100c52d9606080608b230c2418288f305a6301212fc4ef0bc9097612e8b7504be45745ba915706120c2c13b803317da16445fd425f84ee2fa212ec25d04be455c184830b16ca2da45ba8bfb006616462c881e103d6071c0f585170dae1a5429c859517991646019804916c208142c881c696eb0c1c184830b16d709a413384eb002e07a25b2c30706122d925b4c3070612308c89c8be896cb2fb489c8c3484bf0c1c1848c5b22722fda12ec25d183a097c5ba9157185a01040198bdf03fa071c36e86a100c203045cc425f8066315c88c81eb038e1b74396833507422e6212ecbd304ba2d9488c820f04e2301212ec25d16ee446410782711815097612e916700662da45b5911903d62f5212ec033063e2da41c3855704ba097c3684b69a2ae0c2418585150a2e07a40248b6884bf1cb419a425d860e0c2412f825d148d2f4e1029157200a30445e98c30a0d741ac19a4bd38066455c0e386dd0dae1a843968695066e45a42ca8bd2a2d30c2418585390a7e14540f4803d08d2018a8b0c4e903d1164601386dd0e5a1ec47e283a1070e1642802c517008200948b045918a2e010436a86dd0dae1a4435086950eee018c03085390366027c2ca85912009459e183830b22cb1584043822897ab071c36b8bd50d2a458e2ca8538a2c3071c36a86dd0dae1a443508695069e018c233853a81cb2f1c072830b061213840f484e3002a0c1c1858228a2bf421c29c515d84ee2fda8acc60915c13e764998bef97de298a7c0c01106892fce274837897df0ac45dec2b7156d03965e39159067a03947b04bb5869e136c1f24bb18d2e1cda5d6c0c11f412dfe7ce81c696bb04fc03140e5a2ae0c1c184830b001a003c008801f007200dc0f081e903d613a427585150a4a09bc5bf80e5175a09d45f640e581ca2ef45da8b5d09fe01040e386d50dba1b5c34886a10d2a0d34030853903470e9405b8f8081cb0c1c184826f01ca09d45b040e5860e0c2413781a306f62ec403e804106420c1c184826f17de1a44347834f01ce0394226840517e5068e0d1827517ee30048adc13f0c12249a5f7c6d5038e09d427f8bf697632ec413a8bee96ff2dfc13a8b84a2b30f04334819d09a1068e33781a3086a10ec245515786120c2c8aac52f00aa07a28a9c01503d145462878340a29f1b5436e86d90e621aa43c7836d01260f1c2b5514d8a1e40928a5c07d0dba1aa404b5149875a3dc28a3c51706914516025835ca28701f404b514181fe1734137513f8a1e447a2b4c78f0ad144f63538092a27713e42ca856aa273170c1345137a12a025a89ac01902391a9e35386d8a267101c7e951318b8244be28685e8a25b1b5c34a86d90f1e13fc2ca856b09b214da895c30506120b4a894c51700820d3a893c5bb01da0f92892c309060a23ca891c035224310e407a811c978f0c2418282d311e62f1a88fc0371ec144762888342a23717047fd511986120c2c88bc04903c1426e1e9909aa22b0bfc30c877aa2271c0c38b508b80660cc4835d06b038d0fe6275835b07f211822e5c5cb2115444630c8638a21f088400e510d811a06bc0b841d78476088c0eb84f4a217199422f510983820f6484d508d81464232315c6650ce216a20b1c1630c56122a883c0a5014e0072882d033062d022e045814d02e1440e0a7861905bd44062fd82a28f8f128c3e350ff8e1e1dfa87ece7703fa33a287dc50b066d43e687c820503fa38d287ccc9903fe332287bcf5d08bd0a2e15b81290be20a2a87ad0f51dce182c7a350f58c12))) (q (q (ReplayFast.packedGroup 6 0x171a2a4c3870a910f9e27c83e6a25b07fc89650c78942431a8dfc421236146f601581c698fb00b463e501d89fa40727e5c24f1f95423e051908ea0cf054c83351b98a1646e28ddc68b1f69466609991989f2700947c9508183f242021a1c511068530760198c1ca1cb06f4872507d836241f23dfc6871b790c7e18f87be8ef30c143bc511b8872446a8dcc033066946de0cb81a101bd46d60fd90f8a367108c19b51b18a0e0cda8d7c47906f5435e2fe90d6a35b147c2908676a35717c414451a982b2122a8d3c1bd09954696338866d0b9e40228d1c05306b146860cf819902fd0fe600b813107f1467e10a8072a33b149c1ad519b809e06aa8ccc1d9054146568ca8275232f09fc75451959bbe09dc6cd5193a32609dc13a8dcca327365c13f8e98a323464475b827f1b41464613b82751bd9463e2e5826ca31b02ac0d5518b836206dc0da8806a3131dcc3ae497d91aa04344d6491592fa043c084891492fb232c086897ca30f096c1404dd99bb209fc79845838b0613d28c2c66d0775439e04f83c70aea0eaa18ec1c3063941fe333866d0c9911de24b861712a6439c3e2818108ed31fe0d8907e87ff31fc1ff5183889e449a7f3d0b31fcd46062e08404a2ff0124036517d8a2210ec1a2517b8e721b728bcc13f123d45de079811e839b08ac0e6516d851a09a25d3c4ff03fe2e9a8b4c40d1695458e30485dc8ac7158c29a51578c6217725a7c5d9169d453e00c8116a1ff03cc08b476f80561dba844d089038d430e0d790c2a1bb1cc488c4f9389fe3e4a83bc4ff038d41b61c48334a0bb417419a45eb8c9617aa3a6c74d0751411602480709fb7170c7cac0f304d93e3e1468f529f03170c8b74d798a22447a1a6c0430a3a0d3263fc4e51f0131f61c48338958b2b145a782451469316e2e1826c97d341d431a4b7b8b861792117c0a3045d1e2e3b287268ef7168418b471d8c3643fc86e46d18d060c422d0c5a10e391a9683a86368b8f0084060806596fe01922dcc28305a916ce0258358862b128c1e4808d035e19ec127906d062915be26983368a9f19f430b90768a93155c2818be88a2b01548224343886a0d0a0fbc61103ee14ea1f3c20922c50f7e1f3827f07bd073e02181ce87bf0f9c01b803908e20f9c01b803907be09f463c43df807200dc1ef83e70a1216d46868407003e00440068515038e1b543ac83e5089a113c63e835d09d645ba28ac1eb0a9245ac28a454989d609ac14685158a9231ca1efc3e7006e00e400f800d01da039c63b83df0daa142413e8c79038e07ac63a876f03da320c639852522d50f7e0078039006e145407380ed18ee00241f38d0d002200341ee87310eb232148b784eb0b8e153c1bd8c7f0aae0e3c88c836f074a0f7c1ad845915b5153e2da8407006e00e4006846f07c211341ae8d788a9307b463a451587ce13bc01b8039002245bc23844738e1e0b7a238c27704fe31da1f3c0eb006e00e400f8011001a321c676850507ce1b540e38c5b19d607ac8058c9503da32aa1f3c0370072321c0738d0d080e11c466e8011001e1d6413a8cbd0ac20dec23783e70b6645ba238c03719da00dc01c8c8701d6007c008800d0a0a11c4239838f0daa1b647c787310f1e068c672447380fa0e3c28280e70aae0c9462d81c719d607ac2a7858f0ad61e2c347854b0a4a148c64a804319ad11c61c785570a0a01f45bd8b7d064a1a9435586a90e621e4c36e911906de15ac2b78c5b038e11c4239858f0cf615d47ed8ceb03d615243dd85150ef616e43684f8f80fa155c8a74dcb8a460d6a6e2c2e3051a099a6bcc44f18f93436075833c99ef18242354c5b89fe071c13a827b03d607cc65e8ccd192a0a348b68c5789d6079a5d6c5dd0ace14d23bbc56106f5159627c8bad0927421c0e340eb806e00e400f800f001a144419d850f06ca103c07541a38aae0e3c88c8367034615aa1b3c07d071e024a075c36718ad01ee19280eb00f61a3a1b3c367081a321a1b3c4e309ee13841b384930aca10346ea820506f2071c1d286d50dba1a443aa91751b9a0eb47ca8dde8acb37bc6e985b5040a3e4c1bd83790daa1b7423783a50d221d6435091751b960d741d6844d1bba0fa4061800700c1124e249840d1bdd124e1c7855700fa08140e386d50dba1b6439886a90f1e44641b78f8f0126025c2b5856f074a11bc24980b702ce163c31783db097a37621b3c40d1a090d9627184f709c2007c008800f001a0c941ee8c5b1a1a45dc1b28d031a0a16d41b386d50d221d642b28cf90aae1b4c28b8cf706ba09dc67884e5002245f22b2c37b06f211bc1d283e122ea11341ae8cf686cf081427b81c686cb139427184f709c20c942b28def0b6a08141b38dcb15b20d9436a81c686cb145c34886d322ea0d941d283791ba50d9e10285b506ba113413b8da3038e0d9c36a8dd30eb245e41bd4367840a16d419281c70daa1d6456c83e106ce1b4c28c8d7904fa09ac1468db48acb139427184f709c245ec8ab8205038e1b5434885651bbe45a46ea8379075a0e948ba8dcc8acb08140e386d70d2a1b5419285b50eee45a42b283dd1b8a0d748becf7704d51dde2da8205038e1b7435086d50eb21a441bd837908de0e941f383e1000e11341ae877700c203046c1517b89ee45ec36a8f92a2f71d64271917b1b4a1ed48b4846f06f637528bdc4f7040a) (ReplayFast.packedGroup 6 0x56a564d2fb25c2019c8ce805925b24ae467492f905e64bf40d686670ce234c45058abf14ea0c0c26180a3029e1b34091812b08be2b2297ec2a5256f156c95b52f9a5c24bec03482fb09db13b4338855b044a0b8c97c92b6a5f7070405583d501bd4be610782d31eb60a8a698c1ad25ee1c6c38f86bd0d9240ac0a384911a614bde3418312a5eb0a7c979c20f05454bc604192e2a56f4adc2c6852904314bbe3408312a5834b0454e524387123702674d2d902124ae2670cce10b3216546714ce199c2165c674497da48625f2941d28325b709dc6d151cda39a0af496d52ed80823e860128fa0a5d7014495852e18cce40a488492e107aa4ada974c6750b614b9e234846715e14b9648f892108c6249a970c3d522124b82971c55b04514b8633a866d0cce086c7fb92bea5bf003c11452dd8a4e0d5a8ecc19923b14b6e15d92d9a5b2252295ac4e1256928ce561824514654ae695c8982a5b3246412288eea5af4b1c4bc52d5921e091447352d391fe096c48652d1836206d446982451191490e921810f12814b3e2ec85d512854b36095812914a943de93890f6a1ab24a4490890321aa23d2965d2bb15514b26340868316114b1e4c8824512b54b1657a824514254b0e5518aa908c62a82960cadf048a283a95fc55b0b194af650d824516114aee1228a1aa573259412289b2a56f19d43368667235a49ec95ac4e30b192a5e0a8814f152d4ace2f0907ea14706c492790a102d513c60d890a3249d13b627684f0a56319d4336866725594abe006800f0169013e027835aa55b3fdc0f452ab839208ca954c46914614a260cc92888faf15f42bf867108d2119c3eb888f251e2242953c3f7234928e62338a38a54b4a3c50a52a393e227b4946c6170936054494652a1896e284a94fc46915814a763338faaa53711a45504ab389362aca8c3cfab247d2bae2518ae08e032bac53f8b0b14b2130c17f8619230e19e438050d58c3219e486a43f1895a0fc40b15299896e0c7294bc4c32229218e2348862a52b1d2c38f4c8f83fa323a927c1b106251bf68c3825b249e1bf2949c4eb09de1632948c7a51fd54a3e93a9008a51b05bc365c6cb1fd54a2e0b7816b07320e348464133853e0a7409981e4a513069406f43ed87da1172930c4a124c11ece33f85d50ace1ecc30944f189e21632943c14f1f9d4a162ef864ca507163c6f7859524f637b2940c2a324ff3d647bb527d89423f1a93dc51f0a8949e616680988b07161c2c15277821e0234682527587da49ce22e8459026a0d6a938c32d0652116285cc2cd217249be0e98782a4db186c0a98474a4d7192c2f350ab820642aa380c5f10e0149a63dd8feaa46b117c91a8458a4cf2c342ec8af8a4cb17645995263a0ce1d263a4908ea4c318dc92fc6cb02dd497630c82dca4b71c1c14452598f96355a92bc1ff03da324a6afc67921d617546af5113a226471410d525588d221fa929c5e123a9494608581728e17130c09485f10e151c7625f871ca49f1c3416e524d826e0a8a925c08d019549260ff8f349357042408689aaa48f04ac05d470b84b6186433c870b23551c76180871ca48b074c10c4cb984ee32e2921c10912f949060cb848aa47f2c2491ec46915e948ee25b844aa4731b0c0b9523785a6086291ac131080548ce1a390d6a45f07fc9175231833e0a8a34fc12923551a4e030869f0d2548be0fe8ce08f5b1e943d6522d895e1232915c21b03a648a6169821c9fdf3fbc5b1522787aa40a2032c02500c9489607d81aa9abf357c38c52239ee23af675e8d411a6a0e1c69b52218436074c169521f8a1a143c66a4cd999d233641c78c6ca43b14741a8521b870e1eda7cfc0251f2601047cf5219826e0a8290bc01700d941ae019906a8ad315a436c41cf8a3a073a90ac19909a1484e2318fa2a42303ec8f5520f8de61b5c0e3520d83621ee2905c1c101b11db63b68718a41300ac00192078d4e071a902cc8504ea32ea6f5ceb504ea37aa8ffc109028d11c62388c8704ea32f2641d1ff19053df633384cc82eb3df41b7417382e606040ba51fd8baa19ec36286c90f5e1f147f5863d0caa47f2901c02f038d48061e084d0a3ff09d465c4d31831205ba0a6c2771a61052e0a5814d0d3147f62ca8612a3f7246c54e82c915c1056e0ad85eca3f347e416182ad101947e643382ab103947de8fb82c3055a23ea8fbca6b055625228fac4ad063947ce7ac82a2a3e300dc03651ef91b604244a751ed80aa0792145c681036a0a2a8eac66d0cce47525acc5d5238d2d3e2ea8b4e831f063c5ac47018e021f228f5c2e504d947a640f84691165479e1f58442a3cb043c6d24efb8b2a3bea8f1c00f002a01c28f0c5710355477e3df8074a3bb3e143db47398dca1ce47d15113876601541ad4b6580822d92145c28b22260c4a8edc691069d473e0be80748f67473c3d951d9834a03628ebc71f02121b240ba4fef9fde01828eac4b70c9902660df8fb4812b1aa41b340038132000c04a51d1804e47428e9c04b1b9547460308fbd0f61473e3cd859aa39b2b441618916a39708dc2c651c9832e068406c51c79e1a3c9c1c48d74a38b012c1ad51c3805a152204bc009012d47060dc80d888ef19f423b41d78b0a075a2f9c4c10be5077605781dca0b706dc82d484d8a0621322b2c02b0ac9455e2809156a0db00b483645c783fa)) (q (ReplayFast.packedGroup 6 0x6cc461818f0e3a4adc2ea880f12b2042494684671596281485b80750bce2b0493b8ab4901f06cc12189630212119c234928d140a28c485b8a3a8e3b097446181b3049e091c4be89590baa0424233928d140a281c85b80750bce2ddc93b8a008d9b128481d419182be230c0c7928f0e3a2b440c891cd106a1c7c364815f1186097444284671a620424179887520221244406419182be0974461819124aa057c0c7825d0e3a230c25b880e8323057c0c7871d05e60644366825d02122b44461928f24fa1c7c36490110922203e90e880d8cce435c264852707664afa38ec15f04ba4ae4461818f20321c7441a8469021222bc9468467117a42dc698471da57219c43668109251a119c69881370e3a220c23490cb10fd1c769808ac68d9b48944134191909621aa0c7c15f0ae633a417782f70d9a063c38e9187060217c4156880d11a624244a5825b0c3219e40c8480d848e232447188f104b61864881831d0e1a1244934471d83661c74406896b14da04242ea928d14d247d403a85e714ce49dc530480d8366091c4aa89e713e20424161814f254647d44f484a123fa3f3a38ec57306020adc2f8871d101a26d44b986790efb096c30c869f0e0a1c1c387877d031a0b7a406c1b30212201c54d8469251a2a448fa8a94900f042409482b7100d1c762f885730cfe091c406895708d2257c8fa871d12c1203612382b7036620342348109251a0c7424891fd02de053c4fb84ad13f1203609482b713fa0424403c25b029e02ec34f865908e711cc382418f96fe063c9528a6a831f0c3440382470386063a403c129055627ec4b28a4504b6042488180bb0e22197492d46cd8ae647e47e386cd10362034403880f103e19fc18085f104b618640c8d1030e221c3c383877f032246aa366cfc70d9a208c43481ad02124a3443291f510c51b367e391f9105e20d443a86cd118920be2b98fc70be247e433f8469063a47a4438882f104a12b438e883290e312440d6810923fa4a340b7814f10e212b443951118ace44428f4c5f123d221e4256871d11813f1e5bf8867106e21dc46381ad02123f1a980c567048a357c2518820a5ff0664266529384ce005c94952fd892e498a97cc491097218dc30c89f6a08f12c482352eb859a0872974c46715454b862518a9ca3af119c86b8aa28293256c34081b70212475c8518491029205442468a16a3af475c9274ab395662ae296cd0d725af119c44852d5843a0a4c10d52d182be225a5a2c4b724a62d1480452cb8b32165c7a34ac7958e2142429c2f504ba230c2348fab10a51f9616987e4a5634ac456052b9836a06b441352b792fa090c52152b1848628c2501c24f048e280a7ffc1ad1ffd214e429887ea50b3b643048edc90a722bc12288529f8f096c18e84911f8d406694288888fcb087410c804925611f6e3f287da8ceb19d4975901903d14ad655b8243144d260e4c1824312c92b56522824315a94a9612389eea5430b0c12e5293816a13b293ed24f244b0914410521d88ce3d2a7f1c2c3121d2d1e07f840295a712bc3264ad195a2221c161881095a30aec15e881c941b15fc3388fe308d21fbc9124981968e2b424acc981048e25624becad3048e28324a6c24311cd1fde021921c8feb25f446a8941129a242c0d7825b24f91fc62ea85d911651f963fb82430fe11f7e3f282430fbd1fbe3f782430fe9280e2348a02a51f1a0433f8884a50b217412288c4a507239c93cc243121d4896550928f154547ae2bf86710fde4a945094ff59436090c55446cd8baa1b32674cff5168f33a45a34ff582be2b4643d8ad111293d2e5028d319a622152563c24510f92816502824704862b1a502ca05049e28da698c881048a22da48cc919048623ba568c245109d230e4618d3115a2090c5204d319e963fd2461cd311185461e47d824711c12dfe4a488ef048e2072405cb7f00c509768c3825d1022091440551cd910a493c41a5187922e206c12188eca01b204c492824711cd34c67a5888699d3093c12389fe96b303d42214b479432090c5534b458cda199c9424a998cea087410d82d305262a640d5415fa212057a54cc2e925e126ce2a185aa8e034b5449246fd8cea19c415181ab09da47aa366c1090c321bf2276c67501ef03dc912415fa5c201a4333815f05ea06fc04c927905ee0bbc10a8ce922ca4b8c0d2801925d2099c27692fb25264ad488f85e5124a249c8c8859512522d6448d44ed837e199c1778ce90246026415282f705ea01642b992fb25264ad488f85e509da26cc36685d50e0204244c846cd936a290c5a386cd153526ce4d98a4115321b345a244eda5c60064133916509da46442ca92830212261c5ac899489db46442ca92830212264a0afc4ed124a13b4698815e9d8b03548144d318cce461a276d2d502be4bec94992e100ce46743338671259640ac7d584b1246a4b9a0afc15f239a057c9708d3125f6070403484ed19d134c65848059024634c449246cd85fe053c0d6810909861b32698caa725a24bbc38d86bd23fe4b5a0afd2fb25fa057c96a4ac995923b9a0afd2f905e607040af8ce98cea4b8c978900c82bf4b84091815f25f24bec1798059256e0b4c09b92d7154629bc4ff8a9f035a053c08484c105fe1b3605186cc82bf057c96a4ac99a7e0e84762415fa5f22b24122866708d24a84815415b82be) (ReplayFast.packedGroup 6 0x13fc7a34825905e209410181ef192520964128cc8905f080410281f11c0920b627f85050a163c2a413c52903c920960f98c8a904716d42db8cb4904339242128d80901f20844078ca6904308140f88dfa903f080c653481b827e362a407c20503e63222406c9b9138a09144ea47f5953a0b1448d47f38fe63c342068f008fe7102c2108f3e8fe317345a347ef805e31ea3f6cad90fd7246c2348ae08fd32c2491e89248fcb164c56f47e387020e4c71e45a18d06168481b47e196120acc52c47df9a820e0c76947dd8786423a3edc151029e29f23ebd2e525ce2bdc2328afe8f9719c4293927325b91b9634183168ceb142c83545f385660b2447b459f8d06167a07fc0ff089115f630c814f24be18e2278ca9720f60b8430d8b56896733340608d4288e715641d7837487f311cc8d5418fa356057e0c482de829712cc326414982920bd40a5890f0296253433a414b831e052417a867507f213c40de857d02be052c2f98a0c81fb355c07e87cb07460e7c77944f1831e19d40a482f905ea15fc0af880f1036207c95a8a0b029629d427892fd15990fe633a814905ea1fbc372818f029219d412182f9037a0bd42bf857d0af615cc0a592df0be63d8427a84f106ea0fe450786810fae027c1e285d521d611a438f87190e961e941d492f924b11f5e5478a2b0efb43ac24b92910e310fe627886670ce228e45148a2f147e3eac1fc8363146a179c08e85d9021a3752372c18f029219d412182f905ea15fc0af8573101e206c869881f256a43ac38f874b075213c41b18a3c8ceb057c4098149031e0bd40de92d1029617cc0af87d689e3199c1f8c4b1204d052e178814982920bdc0a4818f0cea0fc448c877d0fbe2d140a586e5029e243c15e824309e223a424f88ea89e3090c34088e9011a13c21f8c6750fb61f740c7857d02be283412183f08fbb1f6c0c78149029615fc2be86710a8626cc92985f32226066422f92e68fb7063c0a4857b02964b7c33a857f02be1f6c4c18b45021201d43ee8345256a02346818cf5073a0e1c67f8cf9095e0dd23eec18f0af64b7c4d985f3098e459419f92b5011a355a33ac15f1026057c0c792d10fae4b440c7815f0afe15f42a189b322264b643f245f3831e057c2a192e300fe3dfc54c414b85e605260a5818f02921fc487482ef0ef20a940af81c30cea239c2bf87dd119a19c42bd857d0afe0c0c04e85f30fd615cc86a87f30fd21f8c3f687e08fe715fc2be857b0ae619c427a927500ea179c8d283f7097a431c49b88f9120e1fb6261880c8be71fac46b87ed11fe24340d792d309ea053c2f9894724ea01d42f38943259e47923f5c7eb11aa23f448584f5035e1fd412d814f24ea17cc4a247f182924a0c0a5477d9196090c46446e59202090c471414b8292057c4094149831e0524874877905de0a940a586e50fe215cc4b38679060217c43be896e8fe3052c4ca46e59326052e0c7814902961b943f88671031e15f42bf82ef104204240d98467251a057c87481c30fba15ec33a8a550fe6295c27a91f507ee179c8d24821821206cc233928d08d2201c53d8a7d24e60fac53c47f185de43a438547dd84ce0064949470b94ba201c54146e5831e15fc0a490e905de1de4152814b21a62bb426186fb021206cc1e0831d09222a040a780bb02de04a409e86c714c61acc925414b831e05243bc82a505de43a42bf815f0ae6052c41b8821107220b4411882506061c2a0a5c15f031e15fc0a490e905de052c0e187d70ceb15f42a192f125c619d47bf821a829706b442d88c7114e219c43b83030146130c094814f04b606543899102829305240af882912f2090c4ad414982be063c2be81490dca052c50688268fab34e40608cc48dcb0524413818f0afe15f42a189b30fca444c8eb4149904e052c0c7857f0cda05221f8c4690afa119c8f5414984860b247b88149011a283a1d5c4ad0919052e413818f0afe15f42bd815f0ce21f740a583ab0faa13d4233888124ea49521d5cad108d20bec1d5832d00260c9c00d84f30fb2045c2f28448875706b43dc871b0dfe11a42bf857d0af619c427a85d50212119c140928d04b20eac93a85e7254e22b21d5c8ab07e222d20a5c8270fba057c568818f0afe15f40f584e70a8626cc3f283c122260bec17182250296119c86b888082970a0c0d685730ce20bf43dc871f0e2e1d2c374888d09861fc41d58321109e08cc0e480430a3a0a8c0e881231eb61b940ca801f02951fc6051884e8fbb057c5688827035a063c2bf857d0af619c444487dd10ba22a497780a30212119c38d871f0e2e22ec37f86c90dd220bc27a92750bce1fc44598281092a096495388c0905f063c2b986710a861f9409b82fb05c64aac15148279fea4b4240fc3c52569206e4538a2d04862afa407cad5118d203630c86790be2096c3bf870f2205064602181d0831f06440af8667031e0bd412e88c3101a11a47d592b0901b0bd4461929d140506460af866710a6063e0c781910e3b0b347d4419182be230c12e881b103e4a7c0c8818f0e3a207c4ac881b02be097408488c3058620341798f4b101e29ca40fc81b02be09744618191031e1c741218467140a4aa4406c4b71019206e0af825d118606440c7871d049e091c4ac8a0302be097408488c3058612dc179880d13e63d2c407c4c1248d1c760af825d0322)))) (q (q (q (ReplayFast.packedGroup 6 0x141c06543f59f86032a01dc1a5034200ec1fa84bd1002404c27a83fb02010fd6800844920260fd427a447da04a142450241538b023ea40e1868b05ea0bbc18e830502a6143c19e8f61095a003c008918f02ca281c2878fa9034a08d416a91010a95054e34582f505ee16047d481c32136266418e868f060a054c2b8852509e212f423e81ab015e28340f3447d8a4a15c423e848308b619dc14a900b09ca17fa278cfa90ae20bd4177831d03860c142568221046a06ac0b280f108eb03e4224416f852a19da0a9c6fb0386426c17a82ef05ee0c7424883c122121a3c082822b0b1e0c34090809b12e613dc4f284ad019705bc2ea90c50196280c4508a8b165641ec54b88030e26040c38a844907ba11d2065c4f1019626944d7815312e913c645f88a710ee20dc83390bb09e105be0b786c70196230443c88a90c36054435946c792ee26c44d3861b02a7054c359d06721760b82065c1af011a09fc0b986c70d66032c3c980ce82df268c59688a3151a06bc0a7861b05c21c4c364871502de42ac23a4a19829e41ec85f910c941b435c3eb497392e60bdc347810513cb499c2ed85d515ed25ce34582ef05ee0c7418284ad12e6152a402c94f00b62332401c1af029e279483d48019002200c2ec88049003176c2ea8800940f47840904a0588e209fc13b87931af9280e2ea89a093ef39cc72c838f1a3917262e485c50ced27ce2fa86770b921182378cb1f0baa2c72347c58103861a2c18285bf04a614348978dbd0bc9094e3459016820b1a2c082901683bb1dbc0ff86d90dea094a0e2d1b913f60f2a082c1c503ba3ea4345858f1f360f4c1ec89991e2a0414347919f19d91a3e115858f061a142c3c94105864208ac1868f0d227e143c4f98d750682010401080c11ee237bc793807d03fa094c37886f70d1e1a84082805c838b1a2c0e28f9b07b207747d4822b0b1e0c342828793233e27ce90f8cd5067a3d8463883df19ce10bc18e4793804a1e4a0e2c68b1f360f4c1ec81c3038a13324cccdcb0a46013c02a81208f2707f437cd20f04a51b8e29281e6838b0774115858f05ee0bbc17a8f7113ee07146ae8a76838b357418681c50922228459981af20f61c4c3649287163a12b44f941c58922266426a87930df2094c0f586e3080e07124fbcf711aba261a4f9c14f0c3241ec4cc8713165622843648715035e05c48e1879c838b278c26a87910e5a07143db46e389221b8c53b8987092227cc59988a120f606bc38986c9250d27ce2488ae3133319e430c907b1eaa18da371cb1f13322a1458e85498c3241ec7aa8fea83bb1a2c2c78f9b202e0f4c0ee84e30a1e14347248e7b006627cc4fb84ad080e0dd42a48e5c83bb1a2c2c081c3060a07742df85e51b7a17a20eec68b1f360f4c80b8fa90b0208ac73d8a0303d608541088541195607746ff835b0a0a009472a86e3039d280e3458f9b07b2280c0398caa940739ec3458f9b07b20f4c5018e49067a3d84691800f13fa0e8c1c78e751cba12b41bb4a039cf61a2c7cd83d913fa0e8469149fd9116272c02d891a93f71d4c39445bf8b7e16f433b49f98422402a4fbc2f70d163e6c80b926b1a463f4c73d8e49005a0e842818ad9066a208420587250e5e1ca473787310d561e3c0be84bd08f2068c72e49f38d1641ba051c0a31fb1279e0db89e693e307043468fb493d312dc26449e7a20a0342372c24f0dc927261e989bd8afe1a242d749b788a6014c1ae49b589c2139493992350806005c1ad483b907626f44218243139122f673a841b1c9122d645a8203117926ce2958676930746b42a2497d92ae15324b9cfd1235920ee4b9824f048a20ea4b9c9b7048e20f24b5c5150476162c96e4963803a404c024823a92c307b40fd8e0492bf112c8c0844492b3441406747ad8f5a18d24abc2170a4a15124a6c4eb0a89252e0db80cb20660c4a214c4291c8639d42168d8a916b22d471a46a580720cfa1fcc67d0d4a43aa0c1c55d06e906060c1818107f1057e38d87170e0e1c340af8288928f19b433185a8928b19b4331890b0b51250e93f8f82926f04dc86b8f77118a47ca48cc66d0cc616b2486c22f211a1d2c376490b8a82150c7d749098d0641641884907806e4112480c1fd119123fe020859509f208247f748f9804646ca2adc4fd20d914a62ad852891d706cc95c43ed8bea0fb2471c62124591a7e15b869e91af15e483048d5804e46fa464c5052379231e2fe9218918b14bc8f64451897e11423a6c4c30e9922f60f78dfa87670ecc8ce48b583e637ca459c39b070234da440ce371c560e8468848399aaa22041c9839b0702351a3fac7f5107122b645688af915e0e4c1cd8d34915f34e41d08ebe915b3b6c76383951a81222630586111cf1220e008801700e12086410842108463642440c88107060e5477948819a9e0dfc6ad487f809646723e9c7d3056a108c2058de4901b203443f8a19047a2a9a43fc241049627fa35fc6bf061d21d6024882690e7067c24548718ee61ca2435c399073e38fa214c4291b22109c6c04429885610a472440db83820f5406d484b81520362407c84b101d167e2cf86e48a5314a48e54869a1fa219e1028ca890cb167c81a479f884e0ce22cfc79f0b3d218e207841f1e75214e212841d081a3782425c1fd24ad20e646e89e10592271a41ac201191120ce2848e7a905f) (ReplayFast.packedGroup 6 0x2a662c183b7077a0dcc0d2815309e92a5e2bf927a952b067c0d29185091d2a4622d8459034a19c41de4a8fa1420c4a53dc4bf09822bea4f4c68713d129a653483cb00d6130c25f84c1078229ec33386890d0e2bec5748b03160e2b741de856706a6151462c4a7b94d20f0425f902914e729ac26184bf15d215fc30d83ba94db12fc5798b0508d2248a535cb0314d62b72534c3c10336134434484c3097e29a45748add015629ae1e4889294d312fc5814a678842307a4d7c4c3098226ba52ac8ab07922d22522cb25164e174c58b4a3f87023082518c39506fe2e42313caed0ba62bba311c6230c4e13d2514c039068926be59a8b3b0ba62cf2454cbb106951e3628389ae8f1722ec2e988b88ea71a142d643cb8d1e1e343c585930986130451f8a29115228c41cb8609083a0f2c3a9846a9453130460c8609081a28a423548a9947e01ac34788a9084a10348128bb891531a3c03588a90ec61d644d3902504fe2ee2518cc4b081a28c251fc78d0b2628fc29883c10a6928fe3c6868f0f160e6c5c6878d07360e5c0358b97147b10bc19e478b89f61e2a51cc341088d28d626184c116751d4e3a98766946328c46254a299002269a502c42516bd200e2128bba8f1b1a3c260878d18a61074304846b10061d8c3ac89a7189e01ac5148437140928a61a2803914091e36401806b0d1e13048128bc10c12109423587630eb21e3419e48038d1e13ec5148803173928c64d3875b0eca22a2516c02d06d61cf419a47518ede2f8a39fc68709910f4626183810f260f2c3a8873e80d71a3c03583d1145922a62608cf68a6b130c45443d187a214d419f8039145f09fc5c04535973a12fc26084070a6a1d644d38b95085e2e5c1cb8adb07d62b7229ac40709821d8c67b43d189ee0f4429a8be28f1b101c21789a7189d14d6261859307360f2c3a887550f1a1e1c2b584d509b2175429a4a2d80d6143c3478c5917360e6c5168a2f18a212946268a31086e2efc0b489869463143c5178c51145a31641cd8a3100722efc2158ad894630e6c2528c4d04fe407c5df4a2f8a1e28b413f8277177e2fe401c843d22ed28b662c839b18b212fc1e08be10b56165c5948a2b8962469a514cb8d17a20f4626185990ede03141e849fb8ede2f42035c06b0d1e139413f827717562fac4d8c0f322dd25de2ed8c228e9f45ec4d24369898612fc2cc83cb0e9e1d54398878706d213645d3478b87261e2a401c3950f171304210860906621e2c23543cd8a62144a1b5c4c3097e0daa035c68f09ca01ac4d8872512ee1cc41e68b7907261e4c01988bf16da2dc423c8a2904fe2d7a1e6c7270ea2130c4018393079a13dc395876913f6016c83549fb8842130423649b189ee26c401387b11f8a26f24d8cb7900663f124bbc72b0eea25dc5bc8b730726109c460497788421cac3ba84f710060e4c4608977018e2f72401c9bd1006031c5f1406b8d1e01ac1c984e509ee130c26089b1007a012c21083310e4a1cac34887310eb21dd41a58793134e23046148c271856281c4fd4a2988663fea4d8c9b121be27ea503c4331811230625f88c093f701ac1c981c50b2e09fc5d1406b936226f48dc87250e5e1b7c34889fb00d6281613f8bc080d700d45ce8f7b03d601aa4fdc4c3098200f402589fa935f105c4d74a039f820cda4fdc34b186526c621089b0937b0e545ce49b1816e13dc4bb839507262e724d7c3371f82269e25f84c10b6a0f824bbc4c3079a27ec19844a5897e13042da8413094a46241f044a5897e18c420984a4917f12fc26084170b6a22fc3db48c18c62129245fcfc107c120de260813f081e11b44b988018eb21d8a347c68f18be0e6c5cf47578ed21cda347c68f181e200413d8bc48d1f1a3c3ab4793898612fc2ab83688eaf1e4c4608c5c8d1f1e4c62e883716fa1a3c3ab479390022f1441b8b7d0046130c3c981eb04222f945e580c7007e0f3403086a30ead1e4e41b8b7d098622fc39a87530f260f3245fc8bf184a143c26089f90a962f2c2918fa3186d20de45f8c25006e20dc7b28c5c906f25dc3a78691106e1d543c387510f1a22fc612803718be164c27c89a70a7207ac03849a798be13e426c856a934b130c260914692ef130c1e680b71182467c62e48bf90022f1426184c108460ccc397872b0e4e1b7c3b4875108da0f340a0813f016e303c5be919f18ba22fc5cf436b80fa0daa4bac169094d25ce25f84c101ce0f8a460c4c3079616645f248bf8ede2f9243bc689099120064008c2518be21dc01c84c307823d842878c5d0b2622a656f89bd15ad229e020834a90ef21dc4008c2510f310f4352487798aa0e5c62f48038986200a41bc4c3098200f4025834b186d200e8dc89fb079920065f2850b098620048dc81c50e4e1d441e6824d20d520061c98c5e87a30f443a986d8838b130c0e24793818e2f923bbc55706dd1c562858c0a8d8f008403046b38e761a3e36f8f928c37021c3bb43fb80aa0fea2ffc6670779133e344857f099e066c1de44f19e9a07a225ec27f04ee365223ec2771a5900ee345803b202d0fee297835a87eb016c49441538bf2117a082c4e909c6152a01dc5811f52070c84d86fb063a442434781050d16163c186830505ee0bbc17a822302a6085410882cd0a82150c090803b0197172c134403b813612441e0822b08fa00ec8e784ad07ea)) (q (ReplayFast.packedGroup 6 0x63c3dd8637092217c43d5861302be06043dc82830e0e0a1c34f81f30b5e0724298831d246d16be18e88d88b4f1a2c2d44181855a096c0c0418f8e061c340c744a18616162433b43d198ca09dc63841c5a01216ba035c06b078207141e884a107ef16f428884cb032e0fdc29ac5c1086a178a250c1c500d60f44256832a87a3071403583d106d310ec19541c5838a130c25f836915d10f4626181c5097e0f0437d8abd00d6174432c81870ca6132c26481c112761a2434388a516822cfc5a1824f059214d418b43698782071403585d10cb2130c0c681870ca616f43138721032e0da41fb84a107a20fac2d34369838a01ac2e88659098606340c3865306d11c86313806b078216f40e285d10cb2130c0c681870ca6132c1b4c4ad06d2169a313c3c114560714261898887a30f042de86fb038a01ac2e88659098606340c3865309822aec59e893907962cd425684c9146a1a2416483d1167114d629a8be88b7b1a1c25784c88b4f2c5449583cb161d0fde245866309910eee257811a86d30da44de8c2082c30584565436987360e4c5c642b3a18218da0e2c1c50d1a1a1c34484c105660da41dd8b2315622c9c03585d10cb2061c32984c1125e0b241e8c53517d24bba1ddc3bb038a198c03583c107a212b42658197091610d425043d1838a1a1c2de436985660eec0e286870d12199c03584c107822d445aa8b250792159c45c81c11f9a132c23c84ad06d22d2a159c3bb038a1a1c34486270cca01ac1e08a310bc60cac1598af716122b842d38b0c856701ac31381c50d0e0f041dd86651462178c344832b0d1a174432c818d030e194c15983d1234e128439043d180d614342e88659031a061c329849109621c841fb83d115f21b345504721930e2b8c48d83cb15b10ace0358627038a1a1c1e083bb0cca28c42f1868d0d1201ac286832b23f60fdc25084791eee0f4452982b315410eee0e283bb0e4212fc346892305922a9232ec50d0a890eee0e2868d0d0e1c8403585d10cb212fc0c38653154a2c1c3c5851115ba0eec366453580d6174432e81870ca6164c2cb85348f1701ac31381c50d0e1792390c4bf16091a3e0e084ca8c4f189c3478a7a8d9b18dc83a92ee8d1f0714346862700d6170433283c108ba3ddc0cc84cb14da01ac25f83c108760b4c4798add115e3032322d28908b9189e0e283c10cc601ac2e086270916065c2654627895a189a1b4c369189e1d7c2078bc08c4f189c0e243d180d60cac1b487eb07a21fa2313c06b0c8a179a0e2c627016e417c25f83c109a2066c0e284ad14e507161e08627038a28fc56c4627a0be12fc1e08627095a40a44494627838a0f04814888e8b7b179c03545a787ee159c1b441c5838a169c1e090e500d6174432c818d030e194c26084c9095e263449083cb1601169e53d81c5838a066c9004535862e1c8430944a18776306c1c98c528797128485e86cc87770e441cb8c2086e714342f141c5838a12fc1e090291eea29aa195c511067907160e283c107760f2c1e083bd06a60eec1b9832b00d6189c27a8a550b7a069c22e43cb880e01ac1e085110a1a169c1b483cb183e164c3f443cb80d614441b4850d07820e4c29a8593099211e42058c4c86d33084205841b189e11e462941c587820f2c1b481c50c4f11e426443d18726164c60f436980d60f041e585c10ce249c42c141c580d6144428683f706d2071460a8c1f0b260f420e2c6270f2630f42c981c48c4f1cc439291b886d30fdc035850d187e31641b48be287ef01ac28888ba879719c4548845d076a2a52035c3c10d1e01ac1e58a691062132426884ad0336189c1fb8803067a0eec54b8a6687ef189c1e0883109a206740cd819914d2132425690290f1601ac3ec8a450ffe0fda3ecc7d907ef26bc52a86710b060fdc22e4a558c4619dc1dd85f506e613d2522c627078220c453484c9095a28fe1e48f7515e9189e53483c11062132425684c315ca1a3c53483c11062132425784c30c4d20c61e08a690f16199451888310d0e1a3c261862715c928c625690cb0332132a418c78b14d201ac4188341067a12b41f5844690631e2c5348831095a479a418c3c100d629a43c5866524e226bc3448545106126be2758353153120c6035868914d21a1c1e0868f07961e2c333883118b222de57c8f6715b120c62038803076e0d4c19e854514cd1e2e534868f098613041e0878b1062199c344868716762d545a88b250792159c45c81c11f9a132c23c84ad22d2313a418c4c309822b9c53483c1099212b42608af1078213440cd8a69099212b482590290df601ac34784c110620cf45608f6b077615fc7a588b7117728c451f8c14916f06340c384c11562266c497907d21421b32418c3c114d2132425784c116011e2e534806b0d1e130c26083c1135e20c42e9878b09921344257819b167a200c1dd478b8d1e20c42e989af14d201ac26184c10d121a1c59e8b270f163f34401c803158120c653484c10782291425689e90992469c265868903822b6c260883107922bf2418c4c1117622dc41885670946314a522c4c115e126be534868f09820f0433384c9205212bc2568a45135e15fc52a878b8ba61e2c1e48b5295a310945df4803880e0d1401c841d100611e4212840d17712b2e0ae801c958f10744014ac1884210742068c1b08f2306254dc00f229d) (ReplayFast.packedGroup 6 0xd44700807b1b2a3a441f9821104f639f21f9c3a1007a3a4403d83511c0214946ca854b04fe28fa1a8c03d07420e6c745838f1d120d441d88f7086a30e8401e83f31d0e010c23f838f1d120e8c7478561010e46bc74683a50a3a386c0f688c90daa1a44227835088ff00f41d0838f1ee23a221f9c03d07423a441cd8e8b0b220e8c747838f1d120eb46e5801500a60ddc24084c7035501ee1d0803d00f63a421b2c08107620dda03dc3a1007a0e3c744861b007a0e841d18e8f00f60cee2588074830713ac272854481d711fc0c1407b87420e6c01e8e8b07463a3c1c78e89080e10fc2198e951d1a16d403d8caf0fb23a1c22780eb02ba3802075c38f074200f474480eb074a3dc20aec0350092084c03840eb871e0e8401e8e890a3a010c1a887370d2e0f84237861a80f70e8401e839b1d160e3c744807b22923a1a03dc40707460e8401e8e8f086610fc74a8e8d0b6a0e8401e8be700f607f470d403d8746057401e83650d4900f61d1838f007a0574075833b174a36846cf8fd3087610bc2038da51b3a16d403d81fd1af903ae07583651b4244fc63b4365868210f42878eb082bb0cec01e838f0746057407584db09f2367c21d842f1b4a01946ce415d87460e3c01e815d0676136c1f983651b39136e27c875f0d4a10f421b8eb300ca3aaa1f9c03d0746367c0a1c4790c3503a61d2846f06e901ee227804100560e6c1c788c90daa1b74348875900f61a841a7834b07ca2da4030851b01d2050c05c874c86cb1acc1434065889e145c1908609081a16d40328007069e1cdc34887330f2a1e0426f85630bb90cee01e839b071e0e8c0ae833b01123a8c43c8d9a8677365c43c8e9682bb3a7443c8d98811330b41d68f61001a003c5f9835a80cb16d428b8501089e18241f2875b0eb21a543d08bac807b09fc0328089087600f41c780871d41022601e800f074609fc759805f8a223d8201ec065074600f4217843504fe3aca01ec15d067600f403283a307e63aaa01ec15d007a138c2748065080e0e3c1d1827f1ec20034005878b06b60eb474e843b1d41002e09f80e7064a00a4020844f06ca136c1a7873b0d761a8c00581110112017a3c5ce9708763a621b2c13f01ce00a4020844f07ca0d943b045c7875a0d6a19dc06507360e8c751843b232d057603283a3007a138c0ae842f0876447c65a83df1ec1057688f8cb6807b01941d1803d02ba447c19d8cb7085e32d219dc15d00ca0cec21783f388763abc280813f0b8e388219dc3a3071e05740328eab086a09fc534415d807a0194203839b071e0e8c073815d1d3a3a8c1bd8379223e11bc1d283ad196e3a5c071c041089e038a0aec0650876040c1cd919500ca101c21d803d1ec20f7c0ae838f04fe3a843c58e9882bb039c1c7827f00823a841bd8379089e11bc1d280e391520f8a01ec065080e0c9c1cd838f07461444287833b01c6007401e827f1d423aa475b8a6906f60de46168eaf08de0e9474c80e7089e459a071c0650a1e14442708407071e0e8c1f980e304fe3a82071c01701c6040c1bd837908de05741d2813106ba09fc7578eb71d32145c227915c87e710bc1f9837b1d3929a675091af1d6501960328a6780220cfa032ca6b14d201921b2c6bb0d460444046805e80cb299c02c81031fa60cf4195833f06ca3ab409f806494d329b45358a6914ce0e3c522813f1fa6019474f4a6d874609fc5364a6b94d20e3c1d18425081e29ac5368a4506563a82536c32b1d6529ae1958eae94d3139419e406589f200a47c982050dba019435c86a1011a018c003811094cf0e3c1d180ea94ab1704522c479080503ae19e90af067e138c65b8cb3001e03ac8d78cb4947f14342878e94946b074c11d4a31840a3e7a515cfd50bc926f623c911a935f13ac272854a927712dc3eb426f8b9609ba49cc14f05b5061609b85fd1f060a8c069c1d305ad0336066818501a524de33e815109362fea16fc65505bd24ce1fd90d6906b19ec88841ef83de07c464c4721906a37ca2c3c58722890e4e3908d751aa20e4c6b246f18de2176c93248ff857a0aec49948a587320e5c6a747218e420e541d08f368e433c341cd8efc8c8b24445de8a4a89770e4c39040039456469c25c81bd09a2199432288a50cd21bec25d904f000623fc944927108ba117c3f8804b212e117c8c682f123a6179c49c8f8325e624da49cd155246e0b444798d4319e609e469248ffa34e06f426886650c8a22943348179251249c422e81ab01ea441a001d1a7097212ec0de85e71456134433288a5215e02dc0b3802b11fe05f449c928908ba1fc40019194927312f43f8845d1eee04c41788266897b12f474a82751b85000e1ca800291ff142c2f38fc28d4f1a9c0484003a0ba000a46cc92d162e119c58e454789d2138c2a348bb89c20d72457c4e909c61512322d2fb037a28ac8d384b909a2199445288af0022471427584030c8922be944845e914b469c25c87d69063435c46288c690070c2c34485810ced1ffe15e85d505011fae2878fd68fd340242d447d9875a474a3d8c505178e232204ac0950db91eae28c85388f170eb41bc4721865e1f341ca83911ad91c0e01a811c8c4f030447f45afa16a1ec2143c44f2251063e01d83da82bb0574080418189fe08147c9908722e5057e12d861902be1c4416e415f8baa186433c825b055a))) (q (q (ReplayFast.packedGroup 6 0x42b26c9c4cb099206648854d6f886a0caa3f1c2b10592298a1bfceed0fc6396c1bf8e46825f04bc0804d6d9a8e07f40ff8cea9abb0b8c7ac4801895a20048654d5b8d0e41a2198c50b06610d7e1d6835e9aaf13ec7af4d55806a16c26a8c0830355353e0d882bb23fd351e73c8205195534e61bc83770aba122a5fdc23725c525360d58bfb0b61178e4a685e2903f0a9410091b5103d2ce60a7861905652a3e0d88a8f202112560d88b39092934de60b835a964b182427d844f00ca2c92698cf971f1134b628e86d29a4f13ac2f44d2583e229b2686c1f1038d018e01290fb1f7a018a67fc3a10ce933de21d911c99d3102c5364063804a00fc0f88062823f03cc0be811e996f0034864411f887a047a5d8c44f19662ec48934abb83fa2aea15cccb7057e0ae44874cb791b60aec4e24cb5806a045a659c44f1f45324e00c840481cf01040734c898406080466c4c7797c216b25dac27f25b5039e227813f01ce11b43b186910eb22ed22fac5f50262116a638c50d16f531561d18e4698a3350c624c2771a49311e13f8d92988b387c13b8e669887343c13b8d22987b38e413b8e18985b159c2cf4c09893630224e1c9c3192d309e6c882771af91d26046893680371d2400d4c1780a6466a2c3c0ab07aa036c7e685870771303e0468fb28da319ec2ea82bd0c6a41d43684be397c605fa605cbfb02fd2d0630c8b40981305447dd876d241902560608025012a24025aec439226117d622c90d70bea09aa4a9c67b0ace254a4d9c4331fe51ce625684cd0332432a07ac03901ea10dc08e453f8e72064229ec53f09a614f2011c02316b9149e29389b28027004c86846238026188a3f4c0130fd10586009816092c7004c4b14945802625125fdc013212d242e009890a97f3004c8314b4580262d120adc01302b5055e00981568b07004c2c14bf1802646925f4c013221d2f9e009910683af004c0eb4585802616125f1c01321612f86009900897bb004c7dc4bd980263eba5e3c0131eb52f160098f5c8bdb004c2f6401d8026007227ac01309e90b7e38d87170e0e1c3416f4bbd8c6213525dbc2f1022d2c5e20e8b168037125c00d43a78a060e9a25dc3c1097507be0f681ee945b0e24516414b8c42052a38ac0330e292d2e2fa8b4a946b160451a4bad8d163e6a372c1b70dc9133e1e984ce974b01ac5db4b9380d62f625c4c06b182d2dbe0358b6e96ff01ac6224b7780d62fc25b6c06b17252d5e0358c4696ab01ac6214b5380d631225a5c4eb24e9218e2128862892b06c424a428b85620a2a5a4ce93007a349a5a3c71f061d2d0e3448faa9683053c2ed4b3f880a111a59ec1b5058a1dea31ec09f0c792cee331902696731b0c38c830e85bf0b7c144463d8d02279a31dc63d0c9e18ea59ac51909fe07cc29d4b2b9cce2c9e13f8d8680df00dc0374823904632f42dd8ce6909b009c4264b178842103477f483b883a106c2048f028e9b1d3441d4b159a2e38f41d08e5a95ff462c187477b8d061dea390c1ef0e412b568e38d5d1dea0e3c6a84acb854a3ea255ec6330b5128fe0dc884a8c6f096492e432d8392028a194c2c92419004e194832d0c6e116c0cc801324e2200633284cc8ff7496c38846378c6e1fea3fec6751c551fe651f842108163b7a1f2c80107c91f9e17782288c6f1ff423387e689e725b485090ea88a30bf4228871f20f9006e1b18f868027004c00d87f889cf07c40f68c96864f185c33e8636803713cc273832700364002193c17d157904663058ebc8037192c2f24013880e006c1938013065a2b2c08c87d29597101c27984e70bd50e9e1d389610e7a44621f4c4c1097e0fa2560c50b21152af600d8013022d2aee0128505178e071a54cc4490c96111245acf8d066d064628e81908d671acc45a4a97852a079a23ec47d1add176e08785db24c12a560598f628237316c7ac80fb02352a4618d82d694031a2480b41c5838a012c5008a7b015201ca53dcfad233a08ea500c3fb25f601ca0e2c1c500e521464288a01047e21f24ddc5c9080521fe4e2824313710f664dd884087af14ac2fe9144838b012c1eb832910fe4bec1ad84e109d620341ec8689038921fe46283051106012c3468fa925f60bbc2d9919d05aa463c26d43d78a9a474c43f83d714e71a242d649c78abe0bac114436d874a0db23dec04b21e51e2e3de878b071207b40ff8d0a90ff15fc43f49bb938e090c4dd4a6d8a162e22469c9ab021e234a12fc4e304bd245e3c784d491f723ec15589168b3329b42cc8efa94db3be42cb8f0a94d7199422e4a698382037a12ec8c3243a097248bc2a7122d295615589ee949b3eb47b84a3f9d82103476448fb91f60aec5264a09884610846f74961872a00b419a470381ea1c0a454c43f239d221603e80928f7b07fc0f68e088f1707fc0f68e0a8e9b1ef43c5874c90a3092411e88508f1708fc11e88848e9b21641248a088d7702ac05283788d6707fc4b046338b020522313ce67084238fa2cec0a90475158e686833e8a373e348dc44df8c661e642ce44db8bfa49320fbce2904ea36420fac51903ed002e207800a80f710c452a403d807a0e8470d84db1c0201ec3b7807b03ea165428c84f922bd136e03d84f9071e0e8401e8e8907363a2c70d85951c361dbc0ff83511d0e11fe28b915e87e700843134351875a0fea03dc03d0742) (ReplayFast.packedGroup 6 0x309e00190010a9a01cc6138bf3962a2fcc8314c27963a309a47ec45706f50aa615488fc9bf70c1418c82ef1bf538164988b2308ce2cba62ace051a2631547214e059c0a0e741cf8d209c0b39cc1d08d1c97c746a417d4b15a0be2c524edc41b0846362a359d0010a9906ee1828cb503761aca2acc91f0212262a001c559000616cc0394559a002000c2ac81c521c220322acc0731c0a4a248db8003231a06e42ac82b9110632d43de8f81074d1ef66bf82751c310e9e1d3885080073dc400145598df60b5a22bc55908ad1ace0bb8be28b6702ac06f456593b6309a1d3c27b04fa364214fcb3504c713fc249400380e6000c37d900114d202a4406400380e61bec16b92fb0706000c89f91d32071000e03986fb05ae40a4343866514d202a405291b71c0a07047c5800325120e9c3de803705f6098c35982a1055e1592131d11704c60a7a1d3c38300e61bec16b90290d0e199434792fb2512400482e87f50bce10c41d3845d0b6541be10f82fa9c3b387413b8e5ca0bb0b5c82e40ff81e603fa81cc7f5074d309e6c6827f1cf107de0fb8c2682cb12b40b249f3a07227ca836c45b08be10bc332902a870741b483783831a4141be1cd83811a2d41b668c8e57071e3992835cd11073638da1c1c3831cb541660199058a0d3195c83c5063a1ae4bec3eb8377095a112a5f9c3ad17e64712830c1a719153b761848edca0bf417c8498d20a0bf0e1c1c78d128acb38dc6888e311c6a1594716505d91121fd45978e371c62164c71a4963a3c6220c4b1880ca0b300ac0178cf4a077272c54e824b15bd22f645e8421083a390a444c8891c6a182471c50378b060ef281ac585047540ce11f824d14492c764e58ae10a662b7a4edcb1d13b614cc58d502d902a2284233889a9ff300447fc5025889611242568404a033363413a8e2492a7125c4a94a1989462862809c479085e138c1bd801909ca100a072c1c901c9114624d845089bf19ec26f43cb835a0f2a2d7c0270b5d019627d806490a335fc13f8e3887b321441ec48878596221a1d3cd111c6238ac7168e37074e38ba808cdfd1ca632cc73650099b0209d470d5001a21201ca7fbce4904fe360211ec23d047e09244ff4ff584922a727f8cae315c2261c48d8add1deb06b477a4fef829e25b27f2c2e905f53f8e487810912f13f6617182289faf3f5c690902d1a313f5e7eb8e3f074239927ebc39b072a391a7eacfb31c613f3e0fe8cc4927b0b1c162893c9f9b07fc76c4d979e9e086a366c6790d9926ce24789b31b2d3f1e247842f1b2d2a661798f5915312b0e1618ac292830af415d89409f7b0aec4934fbb85e608a21b3c367212a3e227dcccbf0742332a7d9ce2b072a34427d7cae114ee2b8c0af8a5092cf259c4c94df99b0a0e3c6774cdb82b637e2637c6790baa184a5e2cbc508b925be03485ed178a03e4230496792de26540af896698d7336c635838718dd336e1d0838919b537e604182289923324465281f11bf1257e22280f912bd3e8e07c89ba9da7242c33b49339266231a698c0d701aa06aa645ced30ced07de08181f689db13b41334721870e34c20f7c72103de07f40fd8c8a9f3f02141bb4c9183fa07b464842e785ce463a7cec5bf225d0c4634083109eb7350c1d18ee481cb03947fb426383c2098c00e40fb86122f1c00e81ab01f60a8a080d2890201207e40f90f893e727cc0a984f4826304c47ad48758b0221d27cbce4904ee386a7c8c7d1193511d67b6847491670de441c47df91661f7a7c3c93309b53dee07e91fa9ecf13f427c8e469d47244455b846715612c165408a1b160a498c57648338a0a20ca40dc81b194917ce7ce8bef0be624425f7cea317dd3ace0a0814518e93aae7598eaa9ec706942b8823a9ebf3e440904f5d8bf60a8a52ac1bb23750ab615682c314a90ab615688ee9e7f3cfc10b4f5b87de116a7aac50d0c82260a7a5c50d0b7e17925b2d193097a2d942384f3f8a4a13c2781c237042d3c0629181528c530c1c33b86258c5218920d3c673034e117a156c2ad11c13bfe34285a89df712243164ef582124a324d5caab0baa2aa20cec19d03520362469c9ab11a624fa779c1b902fd3bb67fb84f09d5b190c7564edd8bf619da749c0151d253b5e60b83588beb3e9c2fa46258c4a13d2749c00d1d253b4e84885f909e93b06494890302be23d2642c14502823212759cfe502823182757c0f91fe13ab632486769d573f946334ea38fc63a8a6e9d2431ba5340e67a8d03070e33e2751c2b71495149e293835a8bf717ec2fb84f48abb058424644578aba19da09cd0cf02f605dc09c405380a6115a74fc07f016927be4f782b111dd3a767b88838952f14b454b4e97839203940d58bc709e13a4e00b8962827304e40d54e8f81e6366206fc1bf01bd3a2614691549d0f3f8c5544e5981e60072159c1510c2e0aca29ac5110a69382e5ec864c9c1305842454e05833a06a406f44878c46121a700c6650ce216b25b0c55716c137ee0b281aa83ef09fc0fb4df385ca05926f0c5050a1237ba448c89104862a8a6dec02b240e22126d0cbc508b5221601588848eaf1d5c2354d9f8ed211aa6cec5570f6105d62ab81749b373b7476b86311db508f6427887b047a20fa6ccc5cb04d5365e311848c9b2b152c08291ad060e08a2080c0df236e04045f347a38f461a5429e445788ae)) (q (ReplayFast.packedGroup 6 0x42ae017802b19f510667348d8b083239d2849c24f12f53da67b48d1e97d3424c73841d583aa2fa284bc3fb1ed60ee284ac2771c49424e65281811c9d42465f481e8a11f0854001508ba58a2a827c5c17b02ee3e2a844ccb721bd41e60089216a0eb222c54e824f15bd41b65368e449d232b047214307860e099a1d9c04b076536fe6df82751d213b5e107800299ab463476b4b598d0e40aa48ac24512290176012805c92d70844803435988862d6420240af92d602bc05983588d3b335413b8cae89a7134c8ed869ca0c737fc0f88caa922725e424c8aa491a3031c0628c689107244c468481988d2220a231c46310312dae084857c96b32d6422544ed949a459211ccb6b019608e4276505f95562c2c1228a1ca0bb04fc46650459b421f5a820c1c1109540ee7208e490826390a816cfad0b3a0f6a413c827205a2254125887a952b186c54a5039a4420b5a7f6c1151fd940be1278a58904f20fc4e2824f13a90ee628a8f7722a90ede14a82d281630ee41db80b1104d40b61268249154d40a65368d1290d7074c10d4391872240bc730439190d6344c1c88d18a0373d74169500184360b5a7ded22f1cc608146504f85844a0bea79dce71040a3292791cf531f4e11122e6c5cd08853c2681583da9dc73a841c48d32962f003c89a4abf978e0a8a4d6c89907922c2a4d4c01722d520ee41d89a8927b199449e49a9962e3c242058f3a927b19ac3388c8a819b02340664913935226b2339c66b0ce219cc64548e587120e8479142c394160b0c47242cb927a2afc165891287b30f642b5448f8c46123a761ce371c5633fc6884e87a3ba13526a8c07f1aa12026079918e858f0b1c4044d4192163e6269ec88b153a090c507455f895a12dc7f842ed85da157a401ce87057a3ef2250cfb918cd0f667c28334856f128415b839f07423b8a15bcd41073a34f2154c2a9056d0b0610b9001058218ac4a391091f52200c11e888107b121fe2ef85e109e912867638ec3074634d211ec23d10fd0b06160850f0d1204144d7854b20162f84290833d1ec212840078d95938e3652160c2c120033ea415c4eb38f7e3aca160d00107a60b0480d89991ee23ea43eb8d9f21ae40ec0f742c1880e40041e98fa9221240a44cc8f71207240ec86b89d11d7a40b475189fd058140ee0e48ebd1236294454e828b15c140e60f78ebd139540a61ec9029047a2202814c87f14da38aa780c7d70a461484780923508b241840cc847b0999128634484a10476087c0cd84cd0f7e12b431649d193ae236c23389d087b30f644fe8c98a0031a24264904b1f36400480dcd9f0fae04d40f7500193d212b44568ff0910f17241fe43738b7e0dca163c2c7058a221a163c811058e2072489c93d122539f673e82771d9102d61d880b490ff21fc41f4fed82262fa27f2c50f145115a62b481c69fbf1d7c4444fdd9da2182476a4fd1857232627abccc5027e36b2795c27d15a93ace2568fd087bf318c1ef8ca29d5f144415f831c9c330efc1ed4dd39d663f722afc55f0c59367e4e788db08d2275a6a5c9d92082274a22ac4551d5d26a623389a8937f44242a6483d87f620f21dec3bd016241323eacfdf0faa38c2422c50f200d0a862fd82a0907b231c1ab91a30a560a8215bc2b711b520264048845059220f215bc9bf056e275a5f1c0111ec10a762fd829c826704cc7f64831924a14cc493456d8e5618246cf42c18492326215fc43b0679054e0a9851483c32f8c15f82c1124d054e7bb8f5708b2116c296856c826b20c40f088c503c604d40a94be39ba6275a5a8c0f704d90aa615f82c105512cfe0b18be2959b2aa42998aa694eb113c29f48a59a021f3613a8d2e89771f3425d88a492c722ac40b8467116122964528f070736352a0a6c14d1ae9220e2328b508f172afc5058acd24c629d237ec4251e5512d677e830984ee3a2a172c10f021a233a14dd0cd20a906ee14782e5035505e618480f705350116270901a8007011400191e3110606ea023cf6d0239011600180351106047465a817920023eac33389628007000c7d484b48007000c3c5807301ae43cc25a8045008e478c01b9045223e138c27282d50dfa16743f344b580061e2c03980d721e6220c0bc81c5215e447c2728511008e41b43df8e19097212d459f4e199fca0bec1838f8a941b1a1c2f3478b9c323ea43c58179038a283416a4e1980e6000c1ea817920020b5c70c44b582b212d4779478b8f16000c800807302f20f547d48e198572488c81d4dd38586236a6dccadf13960904507478b82f20b5c00190010a9a01cc06b80d523c6220c1ea868d20561efc25c84ad06ee0b5416b8dfb05263fc4681878b23dd340e6818dd3071e0e846dc456589fe42220bcd1e30aca220c0bc81bb996a05f40dd41799c3215944418cb5000601cc06b803500e240042a682b9179e344471a8f8b02f238cc58e83a31c6d38662b28883196a000c03980d7006a01c416b83051f1605e418e4a45a35e13bc5224df39b06309e13f8e548acb309c8578073184e15942f38bf38d0e49ac8154565a002000c2a68821184e01cc2b283a717e60b52613cc271af2400400180730a9a309c44180d707aa1efc12f8379162a2c747c09018984f309c16a83a6984f000c61390f3110601cc06b83091f1607dc1d382d7063a12e42568df2984f309c2248fa703ed) (ReplayFast.packedGroup 6 0x2ac88484ad096e31a223ed03123bd0bae17582f5060a00d48e481bf23b2463406c8fa5001e442417b87e718d60b5418d82ef22ca4b8c27484e309de151c23e8677101e17f44d98c6885d70c1401a8fa5001e09e417b825f0fcd0586284850b1d9104c65608e2a823344240c188af1faa0f548e9913f0006085410990e505d6143406a83d50382000c033806902c20464185822108ea007208cc0031f520f5406a8161023207043df8f7103d6164423a85ed044a288407e84b905f5046627083d51ee20f0488488c7026217b411082250b1a178c3328f091e42124431685f311f604643c5824513dd18b68848ebd2581178e0d381c10f7e43c4316883a82c33dc4001806700d21f5c463816120561994331855d136905867d4800302c223cc75e416180d244242f985e302c20c2c96045e39b421fe41108a1e82c30704033806901f2100c2f6816111c612c47c242eb9faa0f548848183115e07042a2927b0bc6198c1758f091d663c022f1d1090a8a14840c18fd501aa000c109903524f60f547b890e5115e474c89f82151f52019c03481eb0bc620ec33490609077442433b84c501fa4b022f1d1090306164433b8687098a157407e90fb07fa23642f1883a8b2316443eb840714d9178e28685e29fab44242a6821503823f2497d913f1f523a7496091090a9a08547d4913f03d63f52872d0f92212153410a913f221215340f58fa921c943ee8108358a1f30f5489f90f39ee22c527ead0e510063f52872d1fb0ff93e7e884883e8b8f148c2e34f438b4a153203dc0f900f53c8625683eb0e7213343359240991719dc14880ca9017009440544058b92322c20243c795be222c1e38ad69de3012c86f4eb586a6117a294cd3d0a52381450e8243113122464488a149d472654702898696cb239c93c8812930b38941028c9686030c0417e8a4892ff233425189288a5325fc4c2448998c6081468f416d835e02340b6447d852a3bc20b7cfad0b1605ba13cc47d2392476413c81bf035602947d29109115e1f9a13cc47d0912470405281b9109644241788278891311f40ce8a9b05a645448ec82112212036c8208b651ee222bc7ec82a30cca122456a8eb51629122603a902b095a3fc223ec0dd033a11f403a82f505a647248ec81b9231a470410d829503b6439223ec19d239247640e081ab014a029c858904101b6442410d8c6b0a523dc423e8e1d0d0e13142444e1d8cee0a54956448981fa12347f8447d8382472488480f5007221e42448e590f7e0c747f8847d188627dc1c68e1c88fb417c75a8e0508fa3d141c78f209c0b128c24b898e944338145108a2708ce23a2510ce05144106760ce8f9f16cb0bcc88481c120821a1c06c80a518d608a42718982833b3e7c884819d037e3e9406c88af1e8506767cf9109033a470451f82f1014a09e64578228833b3e7c88491d9042207ac17d82e305a644042a284f70a1e0b8c26d821f2212476405b81c101b606747b881f716ca09e49604e05a21238141228ea2943f2abc58d8245143d3e7e7cf80dc917722ec7b050e5809e117c3eb4f9f9f3e0b340df821b23923e9406c8f4d18d60c6c956503f9326263423388cc9f87165412a4f9f9b2e086c1ea83fb016e11c48c88a3123250bb62e582ed0ced1a4e19080410d25248628084f91cf104b69668921025a23d20e8c51903a13e46632803d197528ce22b86ba885b1754519427995aa340c2168278991f07b464740df81be3d0e05287e69e0f141481f88c898d702944e34bc598d62f12782ce431e0a16547834f3d8e621dde03e87769e733ce46b383a31e793cfe79f821c976b2ed475c82751bdd3d062858fc29e1714445144085810a0de2693c4e11a4d2a560578a949de314a433b4eb59356417c2ea92bc9d630e745604d4b8c82011208cc11915a92a267958ebc94c329840af8a8899ab12047cf48e591ca0e3c778419d833a472466a4ceb99d635346b8839d1ad533ae6758f0b073e3d02675c3a307423c1227dc4fb22c5015e146805699af32ec13b8cec99a73d1c13b8eb4997332e46754cb1996209dc66b4ccf9e8609dc7584bcd85c62f347ec4c8d93aa159c4ec4c69939a27544a78d4b1395202642088430ace211a314c629101109e613c8b488fa33e443e881ed19192f166698ccf071e31a21f7c01907de2f122fad0d70be943560e98faca1a731d413f8caaa1a3182484a4d999aca09fc67d4c9399260dea183c3071b31433669c84888823109c2088e6ea19305dc08b50c79936030c68948cba316232a7e7ce3f0846361a7e6c1fb1f9d080e10181fb1f99080e73182031c6115f6251857ca18b33946b280c11ccd43060cd87bea17f2444498824f102903260db91050191414e73484171ce93a7e11a8e9e81cf103c07342e78cc60b9a7e3c491097526ce31189b29eab06bc8294a0b8c463f1a336c6471ea90ace24d82b288a306c422842e78cda0b9a4f7c9ef141542c608a811300390ab615691f7048e47e20a0c141028a32026ffd0b11bfd42f60e988c68ce7199433950bba50a182c3088f34a16b199497f4acfa542230a484c65712112ace383869e930b2acc4bd497f959e25fc4c2406f809201ba7b5cf310c123cb2058cf6b118a02c2567c49909462b3a858c27f1aed42b62da85b71c41364e856842f1b2542b622c845b0cca48524bfc49712fd))))) (q (q (q (ReplayFast.packedGroup 6 0xd9e0da86bf1a9d06460c886830cfa2cc20c8cab50cf62ae2036c06d1b8637bc28183671b2206446f68d0507420cd439786df0edd06460c88c871b2237bc0368dc303fa33fc682436780da00cc6e1419d89fa16ba036cdef06ce341403681eb11921b54348850f1ec2003c006833d0322321c5e187891baa1f9448d81451b6e06746c880c111151f961b38191190e0e6c1d18ddf1bd2171c21784ad1b9a37941bb8041089e0e941a5406d86ce01b42a647899bde0d9c6828191190e02546c8436786ce341238acafd15b6159c58043f3806e42121b3c3671bbe37b40368def07361f921b3c02b1bda13fc6f7836711921b5436e86d90dae1cc4354878f0d2a2edc6e68def1bda13fc5b185951b210d9e1b38285190d05d61c7807d119205d42ab838f1366126c78343679b2234146f68def07e637341b3839b071e1c546ef436787e637342ca84f90182008402c806d06ce375404480dd113d01b60368c871b2234146f787891b8607f467f45afa3a200142d747899b2234140368c871bc203043c48dcd072b01041ca47899b2237bc682806d190e02546ea858f03fa030448086d90dea09541158257061a44240448ddf073634f223fc6890b5101b60c88ded00da01246bd858f03e613fc3d587890dbe46f4682406d97fe373423f8037221201b25ffcd91038a064455e447f9b8606446f6858f1b2200cc27f81ff08fe41da38ac0891ba9024605b8090879f081480242ad89fe164c1cd8f6f0f610a160f580028323000c6f78213227e370c6c88d7b0e2a1b74396803303223f146ef4191832244fc6e14191850a046435981eb042608546c88d7b1b6e1c5436a86e1079e37340e7819104560a0c15643cf8d6636441098d7b0e2a1b5439887d923a637541d28d05223237ba142c119050a084c03942858b4a168c6c88def227e370c5ff8dcd1af60a146c881ed18221b5434889d7242629b2142c58f178607ac10a85410a8636dc60883cf0daa37543708191050a01e42e58ffc97ff37bc6c8858f038a1f641098dd5079e35ea5dbc089034637525d3c27100f12d860618fa0957b1a2455e422f845e2b5a590c1a1033605fa57bd161045128e68ec82a2946301244da447b838211ec8154a1f871e3e2403e913692c3319c0fe8d10927b03c486448c5999a09dc6564885805644f4464475583e60a7a390c0f3176e436237bc7d308922bda375c66505220c1a363c3eb095a058a330ca390885183e49e84588c0b05c429281ee872b07f47d042638ede182489640c78a9a402c160407980f200ac699407980f2380c0638eb70a3207cc3028ea91c52098c5d340c780f2380c3308cbd007e07c43028ea90c1e3a54285839523a2031c7144661943e01e4701839523721cbc36f87151c510e5630283951d51183e8998e290c0a3aa403c8e0303da183c74a8ac1072b0e54699460fa27e01e47018cbd007e181475480c703da3ae42828fa08c0b38a403c8e0303da3ae430286d5119234ca302c60f1d42181403c8e0303da1b840e791491d31183e6998eb90a0a01e470181ed0056232436a86dd0db21cc4354878f0345181675c850500f2380c0f68d33007a232436e86d90d521e3c3028ea116c22212302ceb900f2380c0f68d3311921b5434891491ee23a641d2834c879f1414390871480f30f3c75b8e2900f2165475c40799d7218141e78eb70c1e3a645618cbd006e01e405b917e8c1f01e4714860f197a0304699460f8c0a015403c80b723e1181671483cf1d6e07fc74a8cff1a6501e671483cf1d6e07fc27f86c7197a3ae42ca80791d2a304436b869516c63a6437b81c480f30f3c75b8e291d721b1c65e80490392300c5ff803700e2083c7428d330b2a07fc27f802b0ede00f44a087b10dba1b6430786050aa6155435486f50cc2024c7e186eb00f208ca37bc6c7197a083c1e78eb71c523ae42ca804903fe14bc1ae8f8322aa08ac12a86f30dae1dbc69946c79802016436383cf043a09e475b8e2914623a641fd8eb90b2a272444a46c7879e3adc7148a311d323e4c36c86f503fe23141158fc31d710f3e2698cbd1a6638a40fe83cf0dee258474a850f01823d941a0800d1b4a09ec742821112d641342c7822b04a90f3e7148d3309a632f406081fd0d420f3c3638e98879f1d547148d3309a632f406083fb074a2c847548eb9007a165c1e74b2192c23a547148d3309a632f40448ea1012a3ae24b0ce291a66134c65e80c103fa142c60886dd0d421aa43968b2112c23aa43638e9917a701542e346c780821b1a590cd331d423b8c44244d38426000a030c44f00823e842698060958713fc102847f1f252a4e27f847f2405288627f8205101701044054a1fa27e3a524a0c8c90f621b5c26c8bd291fb23f400c89ba84333a5c10c42c385860af415d88ee923f247c4a08ac28b0b161497145698a0a15a24f7c4c1097e2c82438c8710671104681d841120a526d610c8002936700ac8a591bc831700ac0128c6282e307ac001881e817b062c05e817088ab11540d549a9860a0bac2d848fb800645fc10c444b898e112a46cc4e509c226a484e48c79f4e058c54948af9f5a2662273c4e71be120ee93f84da8ff30f4c7ba478b991e3c6223dc47b1f4518b61098fac8bc710fc18e422d839208b22c8c575078630b22c6c2f1045102ae18e82eb037e0c148e7817d0b62) (q (ReplayFast.packedGroup 6 0x23ac465430586160c14045912522562f3a099c525026518e679b8ce51e6a3c3c2ca8ac2822318cc2d34097812e0442309c2f705ad17e62d285a31e9517d67cf884283f307e46ab45eb871e3e22294c1b117ed147678d8f37071e3592244c8051051100623c847311f90c861908d2c87af0f5c15142318aee08c21e6ce9300e107ce0f983cd223e31d21e6c3cd03e7143c0f943cd879a07ce0f98d8c879b07ac8058fb6864b0c942e883cc864b363c0f983251b1610041d18cee83e707ac10281f318ea241c6bb44018a22456403643259b1e1394192833f0ac600446c48cef2026100c4648d8508de1b541c78f3c864b14440368d8f0a6218241928d870b56164c58443258a2201b42178d891b1e07dc1928d830bea2c92192c51109ee01b42178d890b6a18241d381f7064a363c27280891b0a155c1fc8d770a321b4c3c08b3487f30b8c8b643ef8b8617aa1ecc05707460f641f783691e210fbe1d4805707360f641d1808906d23cb21ecc05707520e8c1cd83ef04fe0f641fc88791e210fe604488791e590fbe79a80891e250f666ed80891b9104e6809842f068a003c0088a4480af008c6b083971ad60f6402b827f1a01015e0118d61072e21e46b5402397320ea404480231a0200e43af8d7304ee09f46978d3f01e617d40d383ef087a10dc1fc84ef09ca447c09c8f2f118e38240cf81a100ad04e6079836506f6005408b817b02720a3c4a643f981e6069c52792111f2a122c1b2811702f606ea1f7c75f1ae609dc69783c381e600e408e4023875202246a983c3215e31b402083ef0e761a8c244802287df0ea40448d53078642bc63683ef0112354c28e8d0b04f634fc13f8d7304ea144469783450b86004484e43ef80820d3c226844f1ace10043e643c3875202246a98eef0876144421a8f39223e039c63643a987520e1c1c78d4d07860fbc43c8d0087df09fc1ecc3691ae50f0e1d4838b071e35aa1d4cd5907463c7447288791ab223941d18f1d1ba20da413f8f2486ff10f403a436197aa3a3a0bac50502e90be627e8b62835306a451942e780220fba0b6c30d02d90916343824484871a243fc423d8ce21baa11cc5f91d6901360268e9e834f19bc1734189865e0dfa0b9c2f51bf5051e28183d88277069c4f9410796ea08e2047c6751a69022e0b6813b2212022c17c8aab05e229bc30c8aa70cf6203411e89ff0aee4b042b3808f25f62a7c26183c3020e125c24e8aa515422aa44d5815f0c6a29243dd90b7222a17bc55141078c3218e493187c5154a1d2c846836116761232047c13b221205b4553808b05f22aac2b382f114de186433d89ff092218e43e2874b22122a9c97d84b1153e1f74552408b82da243c4bc808b15560bcc537814f011e25b4360876b0a52192c25b84af154201d455283a924d9023e0b6808b0cfa2aaa045c16d12f24b840b68a9d027644240b68aa70c5e25e42b38fe3011626ac31d408b82da04ec48781ad22122a9c4ff880d03d602dc3e087c50d7a1b243a5808b12da041c0b98189011e4bec54f83c311ae1a4c401814682db04ec884879d20be4af496483f902da4b1424e92c082db04ec88492c9257a1e7482f83f9038205b444890eb0e361af416481b5101a40ac33492c109464b1c11e8ef302aa040c08a8be7048647021fcd10902da43ac38c87a50e361ebc2ea82c907f2357c193846908ce195430c92c50c26165438a8b030d8e29fa448d0eb0e321e9438d87af0baa0b2424883f91abe0c9c2348655258a184c256859516051e7609d9109257a05b42948469096e4b1233ec4910a532d6409d43a987ba158c3e942458c422b4a121c0590356048c0a3423d82ae47220b6c8e7048a249209dc16d027608f441490310a52226211ec13b02da090c4ad90310a52287209dc981047a18cc34485ad07a634f40b6867d0752090c09d808d1422285c50e849906c60bcc4fa8c7f20ae41421d4c16d0362260411e86330d1216b41e9867d11320bcc436814f111a213c69e8fe10d020af49278b650e3e0424364874b251505b64ff887b13021e74344867d1a7a2aac81887f912f22a7c4a584c316ca200c7f1816d1226127c1798aa114de3c8405d812b112105b6818897902da0ea43608aa50e8e356c846819706c2238a4a5c14f0f730bcc537479d930208f431983c10ea62aac33ec9810a521e7455286891fc22d9477a89791f564a6a294cd3d0a521ee433e82430276284c50b849d0c2e0fe45b2467d8a52223c7f0846916c914a64c08d3d0d1219f47d587b90a52090c0db813b12b6285c04682b28f7317547f045298a52225a3cec9811fc21a245b28467112211a47908aa08277090c50d81b704860bf411e89811a7a1a2434082bd0c661e7450e875320620bcc3fc83c112b627d4508808d249e053c261809f12961c5c34d90a302762d923cec981047a06dc1218d3d0d1217541f8895b09461e72366c6810d9a48323cec681057a1ee4366c6cd0e3619543d7879d157914a62ea82bd0a5222442338b648a5318bc4c086891f563c8441488930a5206c430b86cc8f3b14c430943a9813e05441b1816d0d821d1c3b583a90cae1e723f4c9470d0a19342ef87e8956b00e421b901e90233fe4183448998da07f424447e5835a06bc0d888108f1304644da46bf815240d2341c2cd1f5d14ae22e845b0a560d6a2d7ca9b1cb1) (ReplayFast.packedGroup 6 0x46c128828102560a2c83d85d685170644120823f133e25ec4d189691342266c0da90d505924bbc26085ef132e3c7c38b428982560a0411f821f1516119c543412b850209443b5823f054e04ac10f8289048208fc4b88a711516291c90681d309b61c6c12c86ff02121ffa095c2a70ed60a041448251015a442408d8191048208fc095897b036a0c4c4b4871703a6136c386863682570a9c3b5828105120a2c09542a78236175a095c28104a21dac0958a4a8517483438b870d20f50a26120823f054a42f45f7428184a202b4884876b02360644120823f119e24c448888f7126a0bf486a892b124e130c2ba821f120a186483d870d0e1e1c5c3bf920d0bde0a9485e892e84a302b43b5823f04a2233c3d7821f120909463b58a9d056206d405691090ed6046c0c8823f06261c5c38682511f5a167410f8573050217c4571828912e24a5c4cb4289a0f629da140c9a1166641ec5454251847e1dac0e4828b13420aac10f8a8a8237046c3b580ad05e60a041419109119e267c4bd8971036a1f8c09492f704b61c6c38b87070e1a0a2432a82dc82371dac11f8241015a0bcc884825103a6167452691fb0ce20a04467899f12f625c40da92f70e2e1c3482a899d11c60914257811b246109461798a4704a225a2056c76b015a0a0434140ad848208fc2c086f3054e13cc86a81d3068a28d411181a1034a02b41708305092217ec7ae8f59219a1a2417644f3860a0a9c248823f0b02090434482e1075615a4485864d1f3a16fc86081d687571bcc7d742e18a862af2153c76b0de60c2c120823f09e60a9c1a285490c8a2a744c392ef0e2e1c3411f824103a628d40d084ed08d20b8454685d50d990b860a7905505c241ec596861507562c7a2a4c8cf120a152449a42a78de617cc46788f7054e24122f9c76b153a1dac2f984f30e0a0f4c379830b05fa4bbc38f888b14a229dc4c38ad70252053c261809f032913ce379876b15162684493814f09e60aac53144f38ed62adc120823f068a13cc59946458ed6090411f82a517de41cc92282230c891c1611f858114e51bce10f823e8baf268c140c23f043e29dc3ce82a704a31f04528876b23f60b64120823f03a60d14095883b15c204243408467151e2c8c248824f16b2226a095c241047e074c08481ad0ed647ec0f5822b156e04ac43e82510b3a1bcc11086710dae1c140a782db0e221c4c37f86c9050205ac2eb91bc8257090411f90d5155a130c0e9810905b202ec091812b156217f494047c18ed624443b587c123f6053c120823f11ee249c0e992ef0e2e1c341a290bf0b3a088433882db0e0b096451c8069157d0d1611185810ad20d14322c5430bf50a9e3b5828305561f0438282a70c891f060d889108f5f44243e04705829e096c3d7876b05561c1497789268e0b1dac48842ab84b6053c09482ab05be1c148d58289156e1944927470584b6053c382870f05b51f0612d814f122224c40d882a725ee1ebe38b870d05b51e763b582d905f51dae17782f7048208fc85c8fae8de308842f6884a82f302a40e98179044216742f68f028dd70c1411f86eb015209048e0904f05e201a40ab8d310de21d2e1108bc68de340c47d746eb9f5241d235ec1d304422fe2341c99f212620aa124c34505f5004e0ea801284830924120854d000646d44e5424185ae000c11f8fa504821a0c12486eb102a0bdc35e82f50ed51bae124868305aa093437582f716611bae1248931048218bc2338b23026e0bd40e1899f1dea1b4c4008b288d7b228c1268b308d070b5c46e824105ee0bd44f186f112a1092e287900a849308fc884803b0d7a272a120c9e1048226fc11f88a1049a0924597803b156d090611f89e1048222841268249165e094c55b424193c208fc8848b2f0006092c7d28ab6847f08fc04582f70116090417a86eb0d06442445189a3166643a41778a65100e2a32375c68301160bdc49a423f8482442444589cb047e283a341c6830482022c17a862f22121bac3a588150ed720ac3698ef523ea22723a5c6830dd6022c17a862f0ed61d2c11f895d0da63bd48fa8a228ed718bc4a888dd0de31b4c77a86f08d07022c31786831f511d2e120910911d208fc40a46eb8482442445089e1047e289a120c08b0dd6090444f903313be091c5988fa9165e0b341778a60848f0bdc0454241941e1bac04582470482210417782f710de228c7d482cd1142057c43046eb8dd636e2378d1f513b91bae04582f713e21a0e17786828da7059c03a862b0bce1bc4036462b82ce0424172892c8ad318ac1a2c3050d0a3b4c2d4406f860a150c7b0800d0d123f4c757843b099a21dc0cd85a307a616fc6e581d701160c142a18f6100223e046b78fd3080e0d042fc91fb0f7a08440378e531c4e37f45d88e6c80df1d7c89f854103d6163c317868505e63d24037887f0aa215a2037c3050a1e0d147ce800f0b024b8a011ce770da6391435181eb00de1bac6c6887900463cea375c6d31c8a1a8c0f5806f0dd639c41b4827f1a8d1bae3698e451cee008e1d180228da739dc1d08d1e864b3634192806c8d8f1084211806c8d7b3fd444546a383d6000c40743bd8afe43841de42ad855a421c4644693a1ba1b52239c4af08e5018601280608cfb44a45b4846722e519be01c90fe8cd33f4c75e463b8a0a13fc73b429f804a07c414f430b8fca))) (q (q (ReplayFast.packedGroup 6 0x9fc5d244a588da2dfc13f91cf174911b61d184a486af00b43b3433983e20d5c236802d074222fc19c875687d712fc56e433987d611b40f883570a020e843a5853b06721a4c5d9843315b11a4e25f847915b90ce6016850107420ce439587750f5e09dc6ae8bf488db11b434981f101ea14ec13b8d5d175114ee13f81f088db1a4c23683eb06ae07c429d8c39134e1d743b987af187621e413f8bb28a771a4c1f5835703e2022438d861b0a76022439b87148a7713047e990af0ac6313429d8b708e6f43c43328f208e2b09141ab8f7109820f4c38a471b8e6e1a5c3ba89a70f5e312c13f887917711a4e0f8835707d611b460a877f0d2630641d1814318351a4e4d3827f0ec21d6c5d586df0eca09dc13e88c917d6301c0f580f3034e08f43498609183e3d0c2a685a305611a4e260846a88db0fac0f88357098644643a187690a02130461185d508d50fae0f8840707d611b42108ac70d4a306a236c40706ae07c423684210d2621e438d8c15140e13bc58b91ae8e37130c28089768d27101c210842509862eac7e98139215e2b445d98a050d263e4a236c46d08421c6a3b3c3a1117d11b62038879084a11b23abc0ad17b51d4626184c10fed1d3e1c783a1182914ee8948c2888db158c5dc43eb883a07c21abc357184207c43a783eb186611b45bc875118b2143c29d4751898218243ab89a488db0d5c610874f07d630cc0f884c3098201041a587370ed211ac2368609027e31648a88bc08e9f07c4212841d178221e462943eb86ae30840448c3f03e20fac5bc853b0a1e31643a886d50e621d641b589a7071a313c857842f18a514ee1ab911f18410fae1ab8c2100fa07c426184bf09820fac27b850f18b21824102846b0ec61da4398878506e2136429d43eb89820fac627860b178204fc23687670ee61d3c51e8c528c1710dc51443eb906e0d045e0435783e2141c01684210f061d2c62c8c3f07d630cc1ab878d189d0fae0f8878318b2108426091b10e4a1cac34887690e1e11ac5bc860b211e30321abc4c3097e148c1d6835715d20fac57247af8746230228dc7110a351e7626184bf09822c4458983eb161d1e0e210856c8eff02b45e8476b815a2e4a2b6c4c10ad91d3e25f838d12e91d2e1c4836b0e7a31f238dc40d18311c4e0fd91bc8e233e344d2456d8ada46c20f8c1f118bd1c1607584c50a4d1bfe016851b8a0630d20f8c7050dfe30945cf83a103e230dc28d870e83e32e7c37f8c250e0a14145a98cff145a07c41028c4117962f4c62e470f898613044534387870e1e4a383c1fd038d1bfe5cf8705098613043838c3700821bfc382890117c91c1e3828b530112310404a8be48e0b2df45cf8707184a0e843824707973e2d4c89f8c5d0e0e31040448c3717ca1d3c3b74707973e0e3c382c0ad17c91bfe8bd834a87ff332c662839b18cd023e761808f1d7a0adc1ff8d3514da33a421084231a76350c4de8cf287ff3ee406086ff0a1633fc9768ecc811f023c1ff80c10cea1bfe7638ebb0a0a0e521ffc675197d0ff61ff83fc8de71b9494a90e68de306dc4ac465d8a1e08722f7c25d03ed0ace0d782b28b3b18cc2d640fb942603ec00190408b1303f405640fb8bde284c37881c1015244240bc81d30b3a0884338858901f621ac32e827881f7019c03480fa8de30c3456c82d3123e07043788011067e4bec91145ef8bde284a322c67b0f8d17be55080a9037e03645508fa9154202a40df800300ce3b5c2ce822114f619c42f787d6882744242094419969e2d32209c11904f215320edc533167907660ed81d917b21912200c41908023624209806c8dd7218c429806c8d9b28c486f4415882a1a0e036842b84ea01e220ac277188d100620c8415085639ba182c305080117e618285f888f70c1423d4047860a011a33bc3051f15115618284548cdb0c146a8460f860a183a13cc30504f1101618284048cd70c1464541bb860a06ea03dc30500f505be182816e8c8b0c1470e4637860a3cfa314c3050c51189618288868c2b0c147ce4373860a0dca2fdc30516a111d6182847481ef0c1407b4457860a115a2f9c3051f4517c6182895e8bdf0c144b745d7860a34c22e5c3051d591726182866c8a4f0c1429345bf860a3bb22dbc3051e9916c61828d548aeb0c1469b4573860a305a065c305019515a618289ba84df0c141374549860a463a279c305130513c618285c889270c142df43ab860a13c21a2c30523590ca618285ca85db0c1486740f9860a03e2170c30517b90b7618285b085930c147b642b1860a19da0d5c30503550a9e86583eb10e50a2e02d890e851309f403642819b06363463a863b079d09461828d51045109062da85b71a563a6c1c48e8c847f124c29b4191959a2712095c66b0c4902b605690310256090455e8305047e04ac12083ab03a628d40d282230b0215042a18f5d09ea1a242e5412b847e09043b580ad0dd641d408dc30501524704827806902ae0b4c3a58d30815b0a0412880ad22121dac08d812b05120bfc14581ad029e06445258a6514c643bc52f86190652130438f8717032a1c34838419185021dac0569109023609440958289051606b40c88241047e43540e9859d0ae60a9c386870f0e2e0ac455b8313054a1e0c0bc42b185fe0aac55c8aad1562186426185ef0efd0aae16492ee854f02b4144876b2212) (ReplayFast.packedGroup 6 0xdac3988725066200c20acc26b054e058c0188009097e30ec5d9815902d20d5c253426b84d612bc256849102c600c4004833b07120dac05687310e4a156c1a9842317450d4e0048031071202b40ae802d03e2174432f8659098611b45878b1f09be0f4c58d433b84d612bc256815d006200242618159187e0e8458783d3116d09ae0188009067609ac0ae8009097e2c6425c83388677002401884bf02b20e2456e415982c600c42118bb280d70024035865f02d230ac0ac85a0830f058c0048bc102d2314a0b1c16303e212fc0c3843f054e2b74260810b15b50a9e018800907120e7c61d418782c600c4004818704d70e241d08c3e830f12fc56e833b097e2b740b180751676411a0b1c18702c607c4506902700e9061e0b1837102ba07c421c8187098612fc13583ad1626042e7908665021509ae22c90b508b5061e2608ada82c705740f8843f137a3dc41d783ad02c6002401883a102ba13140f88ad908160fac61484af02b20dcc626416383e205747b883af098a124c4de843f02c644bc0c341938ae6149a0c3c009006200b46278bfd18b2064c2058fc10a75058e0ae81f11ea63f6c1a9816303e226f426184c1030e3ddc573418783e226f425f84c1075a30c419d8afa82c705740f88f531fb612fc260826b02c60a9c0c38afa84d707c47a98fdb06a609aa1b8c03100120e841cf8c5286a707c425f84c1087e10e41a942a7898612fc2608f77166d09ae135800f215109ae2e18f531fe617f409b826b075a117a135c379141a115a0c3c3ad18610576004803116ae0e843b54159801200c4016851a8217198c153404b875a012c38240e3896205640de817e806300c40718bab001209ac0858c1b02d2061c4c3410b84d600c40718bab02ba002426184c50672042c1b88ad905ca2eaa085d22715ca2624085891c86e312fc1c2808d131e0dc44c54385897e224c1b8888e8673130c25f84ad131e2ba456e83d5011a224a135c03101c62eac19c826a86e3103c60c84790e9e308219cc4bf096212e4491810d15e509ae0718c1b0062002425f81bd02fe056456e818787463082071c15d0062061c24880e3234206f40bf815903e2144425f84c115f60cf46b78a6b1f55061e01881f106d2061a0c6cbed0c1d061e5dd81f10a22447c5b98d6f0319038e00481f10a22447c25f84c106d20cf47b08d6f080e00440c3833916be2eec5dc80e31752170c62d826b06a7058c7bb8afa81c7130c25f80ed0f6a038c3ae8baf0e8202245d9838d06d50ce60b48b73031b20dc625418783e20da428884c3097e13044c4898d131e1cdc1a98089090d0576018800903e212fc5c48ba502ba0ce45bf816907ee263a0aecba503e205745bf818716de20dc5aa90310a69061e67b81f082bb12448d3403183e20574004810303e20dc421f803103e2174432c84c3097e06340c3865315d22b9425884af13124984577403183e210fc018875f075a3054610802b0cb2130c0c681870ca614143a7879318462b643a286ab0bb6450a1b8c1f10ebe2f440048c1b18420cde1d180ac806307c4018875f182505763af8b88806300c40ae83710e761b7c19b8c2086e31d443878bc909a62d9a19bc031066e2d9c8478c070a0a1c4c5e84337806224045e8415d8062307c4d2873b0dbe27ec60f40318ebe07c2004c1f100622e04004875f171900261c2815d171e0e7419b8b95070e0cbc0188b8116da07c426184bf0982301439287310eb21ed41f083e3170e13740048fdb1e460dc40b18f7717220eb459b438582ba2e3c1ce8b97070e0e121cec031170222a40f8433783e200c45c08439070e12fc8908075003e059c28583370e4a1cac3988775073a2e5c254862f0bcd0e1e0188b8103e2101c20d840b172e2e5419d911a82bb00c45c081f102ba1cd43a083e90836102c5cb838717290fa60ae86910e4a30120aec03117021d4438789a517062d6c0ae8b9a873b00c45c081f1070f17045038b91070e2e720c9c5bb01da0fa2018c481171a105c2038b6d00d6064c3298031172e10c4392875912e62e545ce839d015a1e7418e83d5153a416c445443189022e3420b8407180900c62408b8d0062105c20381f108622e544b986970e562e7428183368a7713f419b450189fa280c4b94481882e07c421a8511172a447c41b8b5a870b2db42618384882f105c5cb8b6d0986107c2408b8d0a022e6c2138b8f070b2b645728385075a2e42280c481171a00c420b8b97083e01ac32f84c3030e064c329853b0232140456c8ae5111e133c18e839d15ea2a8412786b68a77105c5cb841f22f22d6a280cb6d0fb22e442368b9c89030cac0f8441783e2105c1b48b8c882f108c19c8b8d0062105c5ce44278e22407220bc46d17222db426184bf15ca2bcc23c8481098e426c1dd88b686730da40f8c33903e214ec5c041f186722e7420b81f1084e2e542da8501080e10f44d38b970eb218c43d084fb22a22e6a280c6a5082d109e07a841786722e340f8841706722e5c213803303e2141c19c8b9d172e0e7443888c0894b0eb42e38cd5098e15ca20bc33903e22e3420b8a2e88db0e1c39e921a882f0ce420b8b950866473a20bc033067207c420b89a70d2e09f43958b8b11aa15b45ad908f17350d5e3ba872b06610ce619c81f116ae0d5c5aa82771aba2dda1abc357171211b45bf84a5087a)) (q (ReplayFast.packedGroup 6 0x6360378eff25661fa20b2c06f0b55053656e8c09130d04ee0798dc4826b14cc0018ca6826301bc10d412da04214343428c768247276c20f8d8080f704d4412406f80de092403d85410d12090c091800d006a0d6c10b812b8fda3eac48d8ae108ce2b6c79090d71fe24a641694123824601ec0f580ad0fda101c0968779025504b603781310d1201ec3f68fab04861504152812d196e0d6a096c6890fda3eac056891b15c2119c56d8da121ee10cc700831d078204b2098c68900f61fb47d58a9b00dd048e1a4806f80f602b403d87ed00de1bec091406f80de0a9403d86891f560f04096855f063904b6121868922120c2c445891b15c22b5c4c38a9d08ce1a04294809f05fa2b6c4f3871f1e4204f456e8151032901be03d840703d61de41d3806f025747ec098412380f6090c3448fab0a8644244f484c90b5a12b45f08b4b0195039e178817d22ca1622065c0ad017f2a74571888b15b6261c56e8ad7013e114204dc2e305f501ee03d824321e6090c04d807b0a8644fc7b283411fa610ec217800d001e12b46e5837707be02fc7298d8f01ce39b205fcdf9184e039c13f8e6e81371a2403d854303d621dc81383d318aa44fc7b28341001a372c04d80bf194a393c19d8d8a817f0e8c6778c630676345204dcd211ce632a46c7816920b901ee095821105d21a242ce824302560844120807b092218cc2a18541221202fc10f8f63031e088c4578121061613d409d809b034213c4194848f1eba0c04096903f0fb606340c987710d824434449888d20ce21b205fc6890b3a022c17b85f9017e3f4c4f28ad4817f04ac04582cd04820bdc17789670d1218cc065859d0bf205b41e08243042a05947a4807b092207ac884858f080e12b43ed8b0508e20c840d7808d221a02fc0a686c10a0a29b425e86f91eca0c0c0078011255e064c09181728643224c44c8ef510250ba67b884ed1f5a0bbc04542418256084431985430a820bd4045822309ea0b4c2fb8f5f0d120ca207fc0ff0fad05962a0854302560854319807b04220d04454817d06a616941b08f4103d644241218f71098e2f1456a8c1d038e1b5436e86d90e5a1bd446a81650482087c7b1818f04460bec09d893a848322a456a8f4102fa07ac2c7808b02da43a417b82ef04ae01d454d822912ce023421985511a123514120832082cb05f46e58575002a005c77b82e902c90d4e70089190ea61ea441c8e9d1f0a050c7d68352844f087c045412b80f6090c7b8812b1fa649ac7958668825701ec344859d098e090c7b887790c66150c2a084b9096e0bec095821f044e0ba476e88f30c6e44fc75e407b8c66150c2a0839d1eca3f4c0088689048621dc81384cd063a3dc40cb8a0b073e350403d822301150e7e2a185410bf20bec330812b044e10121cec0fd0713090c7b8438782c628aa1b0c361053218a21c2c22b01150dc601287ee86d733943188ce286a73ff42b08fd90b9d0a2613d8288867704fc282880a849309247f2854313f2084c0f5833b011e090c1fd433b8a8627e41248353067623ca1a9ca5500e90cee124854313f20ce43eb424986a6150c4fc821303d609241a0808e8493145419d824886af3af405643538a8627e43bc88028693150c1a0433b867229548dd82ef0332066c54d8cb707da075c57b42498a2a0fec02a857f067245547f68223043e19cc12443399eee35747c14333856e02b409843318a0e1e7a18fcf4f20010a661488299042d0a9e15382f322710a9e153831f0bc21f5a18fc05f0b8617a41798fdb15310a9e7bb82f31eb109be48d8ae104d7119c56d41e597c609b202fc5c305e609b4008805e81cb03940f241e7853214b40f3801704dd07c671382751b1d002600487968177002405d4195801206520c9c0090d35063600486ce830f00243e441638c8e1904158415d843a0edc10d40b5846a2bda040c0810b6e086a040d22b25aa06ac04080b482b307dc14683a681d7255c10e40e39dca09dc740407b8a1a124c27a406b83d629b2018c0251a19002603580eb030e0024018802d098612fc260840b00f60f8c1f0800709ae22d41a5407b806203ac0c3806b0816002401684c309821d6c34b87330e5615bc1a4406b81d6061c0f8815d02b201ac263807b02c600c45dc8423084e038c62640eb82ba056403584c7098a0eb466a80eb0325061e0f8815d02b201ac263807b02c60024018802d175e061c61484230a0230ba03dc47906ca01ea0c3c03102c62ebc21181f101c714340ae806b098a002425f80e315e63eac19c40e380d605640f884c1095a12bc23c818d15e101ae07180090062058c0358bbb073e0faa071c16300d609ac0188009030e2efc5e0831f0e4a1a440718baf0e1e1d445af84d31741038e0b1806b001200c45dd839f02b205741d680e2830f0024018816300d62eec1cf826b02b2057426184c1054e2b645d7810b075a2b9a035c0090062061c1d0815d01c60f4c1ea806a81c709ac0b18031065e130c587879d088901ae0048031030e0e84135815902ba0f6c1d6806b06622b62035c0090062061c1d0831d153a02b40b184c113de2c8c071806b13350cc625f810b15b9061e1358031097e0dc46298187094e1dd43958332854f00c427e8009005a1c4419a426b82c60a9c018415982c600c41358159054f108c20d8bba82b3002413582a702b2) (ReplayFast.packedGroup 6 0x3f3c0318ed70d4629b2031c0091c7e3f3c0318fbd14d9018e0048d87194204fc7e78e3f03c6399c03182751bee387c20285c30a1a0844096900683c70024593418983c62eb4168400987c631140048e6307c6399c3048e6507220dbc0c483c3086e10f472f8e610b6a455c3d386df119234621e1c3c307210f8e3af839180120dbc0c48a6d1c7d0dbe0f580031f7906261b78e3f0c4e106c2058e610312397a1b7c36f19420e4472f8409081a398467b8e6687230dbc65084070e050dbe0048e63040a0dbc733841d081a398472f81391cae002473184ff156a34641c1816713650dbe2038f0a801310a472f8009081610241b78e3e8013002473083911c6209f41388e671c3e143421f83ee8723002473083910a1a10fc69382a88723423c1c88e3f19423114692813b1bed0e46004836fa29a3982004c00922a238fc2148e5f180a1c943ac850d0822387c8c183e31c950026733836f211e399c2148e5f22a238fc65088d50e561e54394878f0b6a12442988bd7072239943189157109a2ef430086070aaa154c004442996ba399c13b8d5d1c3d0dbe13e8e30831326f472b8e650aae062488d846f23721c94398836f00fa346220bc103082e2caa202c4051b0d109e29d86091fcd105e13a8e1f08230a9c638440584f638c20a0c1411ead0a7620384291ff6104211bd1831f8230120fac1f5216614ea086c10d0ab1067e44b8b09049e2aa20b0c2771c4d055607e826e81c712e40aa404983823b1416e4037806e01241b0800310f21d7c0f58213223e138407a91f101ae035416485ed2056198c70490910c3619b414b80e301ef3bac13b8e8281c7038c61e8c510746232407b8fdd225a3b4207bc55702ea1ec42ca8ee081df01bc026904c80c31434029c5250551014605688811d7a22b48a4808f12c207f47dc402180a2084c2b881a50332067c010829701ee099c10f863680430a742b88051042630f420288c50a4a008461e841503d6014c767839509ee0584030860b1dbd014e07781eb136e0fec1dc8edf0b1633a400980391cf900862b88051042623146288021187a101420a850904ee1c1c36e872d072a39fc46a8e7d0a1e182c01c823700a61af41dc42378ae2014462882130332067c31b823704ee105407781eb002600e473e8cff1d05101646284b30182312214ec0510a4a143414e43f78a1a402a1f6d0310bcd0146028904d0ae20fa6026854c87bf097c1ba410b895a042a1a2c4e909c60aa20bcd26f02f10d0613f8c94834f0d14154418f834e1694037818f0a1e3d84007804d1b29069e1ef818f831e143c1f482a909d213ac28f89f9205a17942098f61001e3f643f3834105a6136c2f7418f8a1e0aa42d2834500de442429089f91ec2004400781a7138e3eb47af818f05a10fa628783e905520fae28f852102c50fa62878f61001e0fa415489f909d2148434382b105ee3eec16b894520590fa628791d506790f9628783e38a460aa21efc50f223e25f204ac27f051202521e6c003041e341c68a913f1a3e35e4691827f0c1233bc59a878101ea1a446598d1a876f0e6c02b40bf817e0edc54f83c510f50ede1db888d11262264414893706c60e6c23b43b7878a2624574874915dd06ee0dd85fa86ff0dfc751849b09322b8a1bfcadd1c0a2c1a1bcc27d174d0dce1f2846a8553152c14ec06f0a89092e0d78b3882433cdc6b2802b1e6a492483b85950db21bd4056851d07260e8c7988121218a037431c8fc30bea08ac10e821b22ca3a24178837f232904866b2802b1e6a41dc36b86950b563cdc2828f3513aa1eac29e8e15041e42ea04bc6a90d7205a41d1809681ff3e642c486210c350136344804c818f0ae43ea404d80de160407f804d006a0f32026c06f01fe0134286875f018d013607f9109024202cc026915105810486110806f0242092c037810522120a741218379151227f4150c0ad19310a7601d82b881ff01bc7cd80ff053a0a8410f82a923760ae420a42a980de0dcc4a182a908290dce22587d6860f01bc35942a180de1acc286829d00de031a14ec0ff00de1604287824b020a26bc2a5823b1f5a0a742908345043e06840cd8f7123760abc20a816306e60da421a8efa81ff01bc2c080ff05420c1c00880170dc63d9416042a180de1604884881081ff01bc359806f0b02041407f823b0582069428782a081ff01bc2c0900b0496143410f894301fe152211fc1ff09fe08fa1d7ccfb1b760e846ee439f885e42ba1cec50513650d861a48d7901290d2613f8320867718248b941a3806e23ea04aceeb012a38e47ad80ac812b0c8404a8eeb069233341bb8d431dd213fc01788c90daa1b7436c87310d521e3c1b081a306750dde0f589070d450d867748517005e000c0f58a930aca16544444349812a3ba41028059064204fc10e88da812b0c847e9842f1dbe3bac89f8ccd1a8638e4056809500160cee76a80891d9d0c866da85051afe0cec6d3834918f20c8467943499b6a0cec6d3913f069233ca19dcdb519e60e8419d41878dde061a1a9cfa901150d266d9911f0a2201b419d838f07420e6c1d18dab1b4e36b46d88139011236bc0328da8867702b46bf43298b562c22190c0c1012a0e546d58da9011202b41cd8dac860322cc05641338266005c13642e9907202b2124c1fd03da31ca086c10d021e2332120ce9d0159)))) (q (q (q (ReplayFast.packedGroup 6 0x234486342578b8a1152113c06d00f209cc20a422386f231420facd7100ae33aa0f4c1ad0946042420b41e1a0d22192042c2f505ee0bbc04289ca83bf274408589d282ef32dc00685ae81331a34024809882e7261c03a8176817f05cc05f8185815a00240c78184817f0f040ef9109015a05bc344887709a2412c0cd83c10df6143c7e989af13d2364c2569037017d077e0b987eb02dd05ce037816f82e602b488f851102dd06160b981850f1200dc0d5cfa923f506160c286cd02e506160568173223e14441d34173815a05cc7ef821d103e27820b9c0ad043a207c0b941778c560c820b9cdd311b905be4448ae082c7159c322415d8116002209dc25704aa08ac0b6412b88460c82077c4fd03e9031e5608c9a801b031c007800d068a03bc0f5813a81df0034063801102ba01bc095818300ea45bc17a80ef05a606143eb415d801a0d14063800f02770b5c113854c82570034095801100de060c8b78407004200e45368f96801b031c0108039025600d4008800f001a144c0ae816300ea101c0b7902920da18244c989d704f2086c44b813b011a2b047cb416f83d6203c16b82d5152e0bbc18d829317f60ac4841823502e5058e73d8e491a46351c67f415d818e00d417a903901df031c15280210072003c00690b102ee05f4077412b91520c740638039004222a462a815d006a011403181630bce10e408a906f20020ee409541638bce10e408a88a90cc60c6c59f8ff082bb22a40638035001e40c417b82f30c82191c03a82d70bbe17840c6858509e605740b140c7835600d40b782170022003c171826722de074c06341ab806a05bc10e82170a4a0084031808082df00d4006816f103e07bc1f4904c82df008401c81e11d8503be62a82f105ea40c42c689c722ca13bc5f6848d053a2abc542892d163206d414d830e81a7139c13b906281673574221408186f230f2010c0b30116020401081e90166034a010c021006a04c405982d7010100860598081006a00e401080ef20de05bc7d681ab0a9a172413c84088357020401a903882df02cc04080ef01a607a2077c0b30115031e2778fd8816702040f4800f001a0b34077854d06360bbc05989c701ca4b8c33586a309b62742059c081007203bc18c831b03d20bac0638011001e0f6c0b780b31f5a0a4c11181aa82e7077c311817281df02040f482cd001e0bbc0778105044f00ec3f3422382e61214241858881df1a2c2d4825325c5031e04081e90072003c135817d0df6089c151826b05f608a412086430c9205ba040cfa9044600440638081135e45ba040c0ef010216aa077c035010203741118826818f00d404080dd0446209c01a808101ba088c07791b5018e20fa077c1e91f0600e401a82c10a2a088c0078105077a0c02040c22303d200e415c82af010220f41d68356810300d401c800d058203bc04042af84460ae401a80390a9a46d4047822303d220f41d68339015e161c3a642a38ac20ba2111c1e9006a085c0e9835283d300d400682230546085c7d4821d0a4a01bc0f48413004241ba151c2d305ea01d42f1801105de099c11181eb0072101c18e84ad0c3602b456a8a6d04ee2d22111c22305aa3ea2111c2cf055e00e401a8050810346d40474021806a0bd404084290041020617a84330862003c00690b1006a00e40088435059a473c178817702f6039c2c4826b0102074c86a822306fa438c7bc82a31efa3d8a21ac0350072085c0e980e6886700d401c8a3f01cd10c601a8827085328fc0454021904e00e40be80e70b122934214803901ce05ec0bb8020885300d49144021846a06ac4798020883b1d3410e82170a4a07a2209d03100ea07ac01c840711e612dc199440987b609021f7ca091b82109478643ab80de01ca164c2ef05ee259a14ac04905ad09ae25d80ac837f48ac04540d9859217b406c41a980de2af2042c9d511b627644a789c123de06b404240db991a272a024d0490091021633d85670af9012606d82cd07de0214209840905ea0bdc177804912ce06b408481a90baa3bd403685e71f5e159c2518de7082e12b453e41a994b62a045758ffe81b70fbc20980850cf6102417a82f70d1a0bbc06d8ae11502264c2b384a3035a2daa06dc2d50006036c8f7894f1382272c0d684a3082d036e1528533101e06a414a89871fe21b4c39c826a810b0fbc20982f7037e0c6c1d582cd00062c344ec80db0a66203c5718293052a021487e43ab85ea0bdc4ca82f7083a2972024c31b037e0bac4d4893d009202a41d5441d85de0bdc541840905ee096c586869f0e120c7436484911fdd104e20982f722122c2a209c2f505de104c20444178c321b2c8074413882e104c8848ade882f44244c84413a212128c53f8109035a442430c900f0d921f147f58b088353159c33d85d508261ecc2cd86550351104e2ea865b0cae1eb463741a98f3218d2042c3a90352115c04281aa88130bdc88489251252246c33d856705ea0bbc466897f1206186441a87bb0f861c343cd840511ea0b3400188db01b620c47d8891c880b053c86d43efa212060c20985c920410eae34681bf059a09e410d83ab1a9616fa1f1c27518e90f0e0c190208723066c2ff42d1815a00220f1c5051281018e28682a88013078c73380630a2200246c382751c3e04b61538b7a80c7018c00484171b0d018e00484051c7e) (ReplayFast.packedGroup 6 0x24101913f1f99011e0f58003001207f47de8c8103ce09fc672403f807e01a42a6804700d2019c1218998809f003472c403f80d2020c75f821100ce011c2918fad009e08ec10f8e07015e334401f822b03d600240f38fbf05d61b5437081cb05063bf43e59141061102be31691d2810701a413e82711dfa104474540698b5600242cc80691df202bc00482e9010607ac6a4822b0ede1b6437a8255018233441078a4c815f01a40238ef91a9202bc041822b00123afc85e87e103b9020e0238009038a27541048cd080d3002413582e922ca0b8c7458275096a22a46dd406780121bec04540478df605748708241001101161e2909e803b13241c884ca8033026400c800300d23d84270808300ce035406b8119008a007417d80c920de056c10c401d803a038c8574045826e011a00cc0470006035406b801901b216c411080e68033011c0568083008a000c033806901aa035c0978ad51a06109408d8019003a03e423a80fb05c21f5a00cc0190cda08840a48449136e114c27590248293442420c842d1589046e02380450006019c03480d501ae046c09bc2210115046e00e80f908ea4112023c04702362c54097d2fb1ee1046e022800300d2035406b8f6109ca046c1d381b905e216c208dc00300d23d8427284e309ee13840f580d501ae02dc76b80c905a6059c178811b037608a426d8077228a0f348de802b0d4d011e001806903d6035406b83c1016e011c7b0818509c213dc2728ed701920b4c0b381bb09b6451490483cc808f0114001806901aa035c0978407008e2082097c045000607ac06a80d7016e2b6423a85ed00ee2b041c240c98106000c03483c305a5020e06a80d72062000c2d8804500ce01a4041822b0442007407c812f08920322097c0d7025d020e17980d501ae40c400185b1008a04dc07c8f590bda020c097923b04ae052434382b0829305240fb413785e6459406a80d7206216c417b804501f604be3df90ae81f7442422487d315b20c4c07d8d03122a2c5207ec0ad1041011609b812f1dae0f1c0eb85e7080e097c0228d79000601a40f580d501ae0ccc47991fb02f203f466d80871d2d04de0978ed71f5104be08c89b500920b4c1e381d70bce35e4001806700d2035c09781571816175c8588137010e0552097c0d501ae16c408c89b500920b4c0eb825f0006019c0348f8520de026c00e8cdb01f204ba1e3c3c71dae075c02285e7000601a406a80d71f5212e417d8f8520de056c74b43c783ae179c0018069023226d402482d309720f0e17d8f8502b62f1c2eb43859c8e221468941d780060bdc06a80d7206216c4033806917e6177c2f081d71dae0a9c16986bf09b6190432582f322ca15747b085f083af2fcc2f085df080e000c17b80d500d207ac7b081d70c960bcc19991651ef50dae4c88829049e25e21b3c321081e109476f43578d8e3bf42128dba86a3118c40e41419d5605041cd8c8485bb119423488b8855304fc190429d9b1e362c7588d80848f303c5a341e78a1a0d5c1544133801a0b7207fc0050125023e63d8275195d014629282a900a20844309405185e6139407f808f03a609a404080ff0426143c0b58050811f091c047816b10a1023e29284e30a1e05ac07f81eb04260bcc2728f9506a23e0c28a808e81ff15340b582f705e6143c27281330b4603fc2e581e70102013404540ff8b1e18bc7cc82b701fe18846888e371c560a740158e8682674264700813320990d468a98fba82d70bdc40140c98fa603ea05cc0b902d502f60d7830f0e3e1ad4364808d019a02f40644313a47e24fa16fc14f057606c4094825b05be0c4c32786510ff61012158c47b05610996870808a844f0dac66f407f80fe021c1df41b9874e3e54040412393b6048c72141a1823244fc26981a11f5a04648478f7f02760d147ec8fbb0786089a0d0c3db04820f6c132800882ff34a401e8ea6814b06e40d080a5014e42c40bf434f86ce41f2132ce9d078d073e01090a880e313bc1328228806b00d40388677196d04ee83c90df0cee32d2090c121001103160ef80ac808739ec021913f018a010c08c8f0d14da19d41f787f308362b547bf8f45235e13bc50340c5808607ac35940439aea3d1c0ff876f0db21bd402180b7018a3cdc965813a818b010c00180671aea3d1c3b786d70d2a07fc1de80c521ea26d48b98f150a5e45c2062c043000635d47a3876f0daa1b840ff820f0092385c0628f15070a073a062c0430092000c10780d500ce29ec04540439aea010c79b85ab2596031444a40439aea3d1c3b786dd0e5a010c28c85171c2e3c541a88f270ab60fcc78640439aea3d1c3b786d70d2a07fc1de802b0aca14e487a858f03fe35d401585650ede1b7439686d50dc21a4476b8e1700863c5477883f307de301478640438086073c1a7822b08ce40321dec505105d015e02b8d70873b128c6074327892e0c9a113c41504fa089a0b1c1af011a058a0efc3712062077c24e89d883bf077c4e7437d836e0f2436886570b3d077e4ec849703bd0dc64a7849f139e253c24c81de86cf1db4821435787d601121a9c1ff10cd02ae13c80ab05ad0ce630889d686030e3c1ce4237881608da0f3c66503cd038e0de80e285d7009438342af80660dc2155c1b50555037e81180de85470de473e429b85760d9a05ec1af01790a4e0fe8fb684e7)) (q (ReplayFast.packedGroup 6 0x4467d48803060e0f4c1e08fa90d12163c2d483b3009a38b47158e371c6a04440f582f90f0e1cb437f8d1082230134884805910ea1a8c4eb89cd138a18f441f40fb8d8e29b207cc51102590116046804481bf037c58180f905ea264207ccb090132225433c85d50566023456f40e580de405a071c1af036e25e206ecfb523f5035e04e809f142103260268008815f14241de40a9979a08945ef408b824a049c34c404d809a02bc0458019015229a2057c099009b01347d480c9015e013434581a901ba16a44a3857b01ae1a8c07280150fcd0376064804d015e06a4177831901ba0694082825081bb02bc0d4804d06320bdc0f3807305ea04cc06e82d5135e06ec06c40dd815e06a402682f513b247bc03685d513ad03660fe847081af02bc0d4804d05ee0bbc17a883f13b227044eb91ef129e06bc20b837101590326057803b009b013405781a905ad013604580af0d12013480b40bb809a05c2057c0d701920364524819f0116037406480d9015e23cc0459031043e02ec1b540dd9556057c10f8a6e81b3032406b808b104e074c10f80af033e119c41d8aa28193032404280c91f520b5406c824d01b9036606b8aa701b2037e17b8b0a81b3225406b8aa705de29fc17a8991143202b206bc16d043e0c3406b816d104e03640e9824f033e02bc233883b15f9036606b824f036e0c340cf82bd14b2037c06c825b02be4bbc585871720621c3449c836a81af05b410f830d033e037415e80b72062035a06fc21f02d9037606f808b10f6037410f886c81bf0bbc4368895112e19fc40980df05ee0bd444c88290baa186477a83cb112647d444740df829e0bd441440dd861a05b441381d3033e02bc15587170e1a037416d814f105240c492e889881bb096426d92d681af0dac05780bb81ae036405d8129205e292206cca6f049e29fa06bc85f10f60b7c43640d594f2057c52940cb829e0652064c0c900de0442064c2ef0e3a032417a82c901962a0443682f70e1611a477a8a7923ea29f2065c2f5059206b47d482a505ee02dc05d812914b6296452e867f16823bd452991f514ad032680690b905de032205dc1090175032649382f71d8102de42f889710da057c44c40af921e249412788128157103c206806c814f0c1c0d0403f814e00640558001007e01ec857911f0a2202bc21780b71bb20e8c6cc40b78032000401f911f0a22010c13f8ddc815f006401f911f09c6037c28884f709c242bc203913f000242ac02381c70db61e540578ddd1bb601b46eb860900ca16d413b8dc70bba05fc8e2862f1fd2026a057c01904fe0482055c07b014e0cbc00c8009000602ac024820f1d3a3eb404540ab8032002419780ab1d3a16cc13240ab823226d497d83fa814f006416840a5803220e4137801910724bec54e80a5014e06948fd80190d1e429c2958ae307ba1fb487684ad0299029600c8a6880f7006406e406990422b6202ac9090da100d673d827f1b1d00761a990fc803300d404c83c12212007400c8b1d00a900661e0809900d200d4045801d141e0f5456b857912362a740da910915be006405b81eb030a23fc3bd8e2b1a22067464c401d80f6006404c8035011600741a2920b0d762c5203dc01d00d200d404c83d50032087415c8ac909420814052401d80d200640c7821d031e01a401a81c101320f5400c83c122120ae4052807b0fae1efc00e8925106224a42b38ee6803b022c0558aa916122bb400e8b0c8157022c2338ae7142a2a8c57e857903b5029615c808b038244244ea89c5139a236c6cf81b50b221efc4ec407791ae14fc051406987aa026401a8295003209e4034826f011601dc1b481c1162a024604890a50bce356c1ba40918f7e12b41ef407784f22d6481586630bce097c90591c90d760294246808b06fe27dc7f8406980320a5413c81e701320f54169831f1f0d015604591091236272c5078a9d15be15dc59e405388022b6201ac1c10032212a00ec1b50b21000601f804700020074029875f006a42ea029ced7006a16ac029808505ad014e00486fb037d00d62878052803b007401a80550882275c0558211001216ac37d90391185015602a8074803b00d400e89d70cba28a202ac17d234d00764eb801d0a5e015421b843d088200d401c909707720d741ad8927076a01a4586900305ce004a034c227028a366a00ec437087a1bec26484cb234e364c00e868f10ee1cfc5548663032e264c44b8b09161a122c18a80ca80cf08744eb403580ce00d4109875f0241019e76b85d1227e019c89f800900d2165419440699dae09f476d4001808e00fc8a880011c221d7c70a860901ea383420680f51c1a16d470991511c2221e4707800922ae16543d1400180d202bc30484ff22a200e414f8009019200042ca80d5039e43fc0b386772162358c03b802b0ede1b7435480910275035613b8ea68003146429b823f0f02000401586e103a20a0c13b87211a5103262d5821b19c22752057c75f22a20482041c039023d01a68a8875f1e6a01a413b8ea480d33cd479980091ac2232436d879501ea3ca420685b500d21b643c786d50dc203cc0e782e3087a099c7b5828302ea1f3c78b84d9039a4592034c27722ae3a94796843d039d019e79a827d1db1011e01f804706de44fc3c5806701ea0dbc0f3850f03d614944228189051a2fc454885ac80cf) (ReplayFast.packedGroup 6 0x22c205ec07b115502ee03d8854816f01ec42d40a580f6211a051c07b10b1026e03d83da813301ec44e409180660cc2046c2e515b1020e17f80ca80e7258c16e8351102d01260248d790119012602480830136024418e8073013201240888ace813704440d0831d012201240d18c5523f5026692288f28123012403981eb012201347198e2b08363ac471b40918ebe0d82046c049027601240398215063a024423f809901461334332808d034a2c84169809b25e902360248073041e07ac11d85e7070e0b4c20384e503764bd426d91a10119028e0248073042a024423f820f063a07ac0cd81bd0476179c169809b080e136c046c08d18aa0a74748902902d240fa04cc04900e60854048847f063a1a1c266819903360124039820f04763dfc15382d307ae38642b08fba81230c743388667099a409c0cc82d325ea0a9c04d408d80920972041c111034101de02483f280c7006c00c405f804a030c07f8b60808b418c869827f052500fe02681f68077032434483d300be070c01d8aed123a119c2348ae715ca3eac3df90b713122bbc77a8ae88077017c01d803f00360134022891b13fa2b844458a0f03663dcc356874708ce235c9198ada808b017c01f801b008a204c493806305ee0bd41778929091225fc48185d50cf2023412540638076239c01f801b00e603240268091007e204c00d88db009a0bdc17a89290d4623341ce81c90dda028a022c05f003600fc06480730d120134022807701220bdc17a82ef1132018c414886d0dda128c3648fee80ef225c00d82f705ea0bbc44c848903d221b2022c05f007603241e9801b009a0a0c0d9808313ae26e403b801b05ea011203bc6ad0dd21d1c2338076810706cc06483d300be00ec06b801b007e01cc026805b01a21ab437480910d4607241fd80a31436119c86b8a1480bf006c01f80c900be01cc02689c510f6243c54e805b010602460c78ca919360e846314083807e017c064801b07a62a7c4e2887b121e016c04f804d014a034435886e70d5a1ba404186a3054a006c4e2804d0392028c10689ff0a622802041c03f00be21ec026801b138a243c02d80731fa10116026803f008a12247b98988808b013402280cc80df02344c5405f80be0c3400d82d680c7006c41f804d202e1a8c196884e80bf0c3400d803f01321a0415c806f022240c402f8083107e01340b8860500c638e42e98090810700fc34080c907a6006c18682b9009a020c4f386f113fa38dc1c78f711c5d020e00d804d07a6027c48e8083139901160268045123a016c4e6406f81920f4c04c801b061a0ae4026803f06162fdc38f86b500e632644fe84891266274403780bb011a033a04cc03f112e006c026803f00e6275c4938083858a4052037d2d71025017e44c8b0d00be24a45a1846915f1017e57181b7009a006c18682b9062e1c7c35a8995008a2bbc02f8491099e27241e987eb1f8d017e0268ae3132a006c18682b913b20fd405e401b80361a24072401b8132017c884801b061a200c05b804d010603540378a1a81ab442400d830d100602dc02f8083009a035403788e681ab037c884801b061a200c05b805f0d121c643d280e308d20352071d10900360c3440180b700be020c026806f141d037e884801b061a200c05b805f2062020c026806f143903562ea832707e23eac5794083a212225c4098469012101be38b86e90e3e1ad404e872300b208b4098405fa212006c1868803016e1c5c374806f009a27247b880e3162a017c248808301be0bea041c06f128e06341958f9880bf059403789c91ee20134884801b061a200c05b87170dd2038c58a847f0af603544fb809b00be02a47ec8083098e0e9c147866c81c701341178a0e81bf124481e837e81ab013458a89f706d221e40fb40cf809a035c06740b7809a0c4418781b7112d006e88480df016e21ec00d80a58366243a00dc16501be006c2f380b7154201bc4e48a9f13562aac884887b009a2a7424e80d5154a038c4bc808d014a0112071c4b11ce9035606f80b7153a0f0434480e513fe01bc4e48a9f009a0d8c486401b81be02dc34480e513fe01bc4e48a9f15522aac0b283c1153a0354552801b168625e206ac10b25d2243a05bc2ef05ea0c74248806f0b5643a42d3857f0782094c884804d016e3ebc4b3808d01ae3d540a787db15062a0448184ad08d2035206fc2f700de4424026887b20623bfc4bc80e30afe2a7c5a28a9d1542011424f86af0d864a1c3dc40a58d5e043c91c409980de0f042d54091a2122d0c4474087809a38da00cc925247e024458584b701222c2c3438adf099202645538087160602944c884991612013440185290e3e1b240a88019221a2252048c099154e02944c880871606013424d809115bd029656f8099154e24940438b0320622c2c30b877d1611026604380de812306c449b834f071e153a043c92502162bf42338b0880f701ec024c0910092000c08c81010a26083c04c8019251202942b08087149a3f6480d4101a23e138c85780030032419494481c10d1e3f243368879085e3f640804091807e013408c8091023641ac0b74091809a00fc00181eb0122046e04c8802812338ac7d98674809301244f888030032000c0f5804d1af2012445687fc809335e4024801925f6070434780910149044688483ab0b5604440c791090345))) (q (q (ReplayFast.packedGroup 6 0x460c01c843d21523892013c017229a063c004839b19de079c0184017802e063c004839b072e347200bc01703ea34741c583971a2e00240448d15004e1d7c2888cef223e318c09f8a20804f005c68e839700120e2c68b80891a2a07d401783cd18c63da40c0401787360e8c00489f71ce202247278033002e09fc6c580270c1210dc8578be880671d7c288911f194a206c510403184fe0012017c07b1112207c0334027800e0e8c1cd89f71cd239c4004808900ca393a00bcd23074639d2002c005002e392441080271ada29b2013c003000a009c7244017800a392400b802783d6001c67f8d22802f029c655801b000a20841d381f71c920164536808b00890016013913f008e063c0048d23106607dc655806d01860e6c00281eb008a05641718016800b232444292090dba001408486a100b9009e73c81f7074e001c69180270012001c73c8d23006220cc0178cab00c6232436b869522e600ca017c0071cf2348c018806d005e08147c98181053e1b542b28df31bfe1cc426c808907f639741d2838f170900c60188888806701dc6f940318036348c036802f03ee39e40038921004e002400c809b0a660e940e386d50d221cc488c8e5d011239548ba834d19563b5c6ff4027855a07ac351802585c60a3400b401d80361532003c01d19520094723800700ee394a003c01d19520094723913f1cee009c73d8609006a145c0188407086e39b42da844f06e611ac00391db0ec500c60128e47003a42bc6544027804a02547234025804a39ec00e8ca9006a000c89181eb19d239b2012c033003a32a421080271bfa009471b8003211e07ac73b8519084d009600d80271bfa1084019801d004a32a2013c01d19523b5c13e8e36804b03bc02b401d9a42009c018863b004a016400e8e7700d2025c73d86091f2606043aa85650daa1b747298dfd09b21cc4354805f0012022472d83fb00fa0db204bc069012b1d7c01a4069804e00c402c801d02ad009e01a80270ebe39ec0188e771a4201a4739838d0732396c00480891ca618240c04069806a21e40134031806201a40134031806238dc034820102ad00c600d80691c8e46e439786df03ce3d0473d8c11006207ac0b08dfd011723644b54069a2a200d601a80471ced01062dc9080806b01a401a8ca91b1e01047c940699b1e09fc0f880f91cf5011e6c781e702a900d66c7806903e23b5c6fe800303d6011c03b8e53006a049c1a18f511cda0a0c53a40479b1e391c211804680d309ec71b4063a27e0dda02bc1a11ced011e035800280831b743968e471ece23e2013ce470a1601046c788f90e5e1b7c285802700b2071c13f886903ce39ea020c0411cf622a462a40418036391c46a84210e4a1cac39386910eb21da434a827d1c6e3f5c58a8c55028639b42da80471cee129472990110082113c108834b07c2151c07440478c12025c1438dfd1ca60d7c226846a8077339c0618d688037018c00d402d815a01a200dc01b0b560f0401d80468037006c1c4802d031e027a016c01b0712047a00dc91b005a2a740568389003604842c78ca9193e318c191855700fa062c282856b143e0a6c0458790805b02b41c4801b0b1e04846548c9f18c6155c02b8c9b005a051a02bc0ad003604846548389193e318c17a89871236163c6ce810903e619bc3af89c2808f018c0238fa9003602c2023c38900ae01340234057803602fc02b820b0671015e05f80950712006c2c7811f031e0ea402b8e77040e0304097411f809a2c5205fc38900c602545e2818f19120e240318095178a063c66c801b067102561c4801b1f52018c04a883901631fd4090801e812b0e2400d811f01621a2426480631f52032405f8879012a1f7a08fc0630712059404fc04d07050256064801b023e05041e282cb11bd021e095800080c7006c00140479c6e34441c78e2e800300040268e2a8003007c04380370002007c001801f010e018c89f85930b2e38d2000c047000244fc04a8d7921750256190913f1db213e4901913f1db21b5c34a917300ee3b2a01bc01f006e44fc4da401f999605bc662816d197e063c40f8095003e332204ac16f198a05b40c78cbe803f319c00f850502de33140b68cbf11921b5436c87310f1e05c4661855702ea0e3c6de89b3223205a489d8cc7013e0544861917d012905c60b7816d197e05c48be8cc7074606120b8c16d197e05bc66280891982232436b86950a0a0cec6664169871e1dda00fc1690a0a007c0e386d90f1e05b465f8c6700720c840b78cc50bd6330c0448a93198105be15083c107fd05b619784a1054105a62ca8c9882bb000c2a68dd302ba38d20b2c0bf0581057641888da812f18240fc4043808633b2014c029012d040e0e981d8812b040c04a411d801a047200bc26704d2005c62b415b9252276402d80d4824702b40918ad88077163c01d806305a9055e33a8e4682ab09fc73d407b80f6068a0a6c07b211104ee03d813a829301ec20e413780f6209a011c07b004504c603d830a825f01ec2fa412980f62022093c07b20f1049603d89ac824301ec4fe407380f601ca08fc07b058d046e03d8afe823301ec461411180f63dfa087c07b102d040603d884081ff01ec42b40e580f62122071c07b10b9037e03d888e81af01ec43d40d580f62262068c07b1025033e03d888a819b01ec42740cb80f6) (ReplayFast.packedGroup 6 0x1a1c3e983051a0606aa015c01b0022005c004800f000a063c25784c7002a1a1c33886150fa617cc1b28d030145006e00880050012003c0c784af002a1a1c0f387d3003619c431285fd05ee0b4a00dc009000a003c0c7801103ce005c00d80fc80230bdc0028009001e005c00a8ad90022063c248903105a6006c2fe803a8037172c2398d028023005c00a832105ee247a007c015206204340048005005612bc26380150d0e40c400d800f1a06192c23983b100da17cc15a804d0dee01bc7b4400f801212bc00a833d0ac60cfc27184e5001e00441bd84031b9e33f41c78de2803700543f64017802a40c408640098d0e13340cc9031002a01d418e800900360cac19e833f20060914272801108061bac22e80168037005400d8122802f091400a8a9500ba027c0294015896e005c016801502d60ada00ac015002e0bdc25b8005009247ec00f81210bc2022a016c01705ee005425b80050d0e40c42208d6f099a065c1dd802d123647ec1548036805b04c41e08803009a00dc1908fe3027e233406889230932091a00dc04d013d005e00a81e70bbe1784002802b0b0612dc343804905ee0b5c16981030435005681884b700121a1c266819b0332193430e861f05e641fc801814b002a014400b802d1c1611742898f5901ea00fa00ac4b700121a1c26681990c9a187430f82f705e6400c0a58fad002a117c41d8355096e1a1c266819b2062023416988f302222a6c10b807d0035005683f83591f76003c00a88bb00fd00b628a83bf06f6324c54d8446802f138411c852f0cc2324c1df4009805600164f48017065627a481880750e7e16f437d8005005a261c0568a9d15b2020c48d8009015a026415d8494801300242488c750186051492890a1023500b64f4802d012e03241e480de8077247c04b8131014e4b0c44183c9049e091a016c9e9002e1a1c2688199206201d439f85bd000a0114338806508ba02ac039802d0dfa375a016c3c9005a00ea032c3fd0fe204e422f83e500ea2ed48ca919107020e6c2c9807b19f101164f480170d0e16f40228a670ad101164f4903100ea1bec0228f7711e60b4c1b3404593d240c403a873f0df60a241b382d300e6172c14891950d060f24016c5d900ca011200bd03113d202c40168075002e0e4c1f78357084210941cd8cf4805b02c44f4903100ea00b2058c64b0e7d029e065810f08ce02f2037c06f01bd005e04b8075021a005c06f40a3a0621a1c06e8172800b40c40a689e90e7e42bc325802d009a0012046c64d20fe08ec4e34083896e0232002c0051fad017e494805f01462b2c02fc0a701062c341698467160211a457c810b160e02c406a8019014e2aac37287170dd21c7c35a82fd0366013486b83470de62bbc86a8a1d013a08c40e4883b00be04f40c9815105e2265202fc0d500be1c8a053c083063a124405380b182b6276400c804d161a007409a40a7859a0bd452e8b0d132a0bbc5418fef04b62acc36240839f52035400c8aab036602c400f813f027a020c10f8fcb1439020e06a801915561b9438f8a830106029a058c0b10212029a058c13b0641017e02f8ae2814f029c4ca40838d92053c05c8082814f40c458680a7009a40c4571846915f212e404f40a7a06224a2051c2bb1555027e0028c54813714340d3401b8036057200cc01b0031025e00d8312812b006c4ea408b803603aa044c01b01b5021600d808480fb006c0a4407b8036234a03bc01b026d01ae00d818280d3006c0c84067803604a2032c01b1031018e00d905e80bf006c092405d8036422a02bc01b0e01012e00d8118808f006c476404580362522020c01b146d00d600d8a408067006c051402b8036026a013c01b1449008e00d8a428043006c51d401787920eba009cb1518aa186c256926a8017002c03a8013087210fc2208407002e3b5c010826b1fae0024067815300d609ca010c441002e3b5c60e80131f1e079c4168439087e101c0058021000e315401181eb02a5008e748902914da071c36a87591c82386c0ba91271c7a11341af40218b120eb42c480211536045c0788d38802f079c220840700161a8c0a68c1d14da005c41686a3038e1b543708a6d043641b464d80411be9005e00d821b0d4610fc4ea8441018a3c12009c00b029a079c220882d087e101c60e804d000e315400987b70e5e1b7c00b8c9d1f26394200bc44103ce20b421c840700460f3c83680171cd5008e2208439080e079c65180c7002f08dc3518f8f1309004e7228c9b079e38ea005c3ed022a044c21f844102ce409c18e866705ae07ac178801301ce45940038c550cea344c1808e3c800b001c0118017004e00140058d23005600cc631402b9a46456c43c8cee800b008c00b800b09f20e6c1c78009005600141028f930daa1b7436d86d70d221a843ca86950cfa00d409c80891c9a395430485b5081a14f42b384fa806b39748ad88791b0900161c78023002e009c0028035073e04e464f4005873600241c78023004e005c002804504fe011c64f80891939011e88f8879064901166558e5500963972002c023002e002c0328879000900d67378ca30067447c43c827f0649008e28882bf002d002e0118027002e0f6468f83a9027239ac3af8cf71b1a002c6534023804e347c1db80090046232436a8759002e0f641d481391cd639e413f840d1b1a)) (q (ReplayFast.packedGroup 6 0x400f81ef07ee0202003c01d000b000c0048007015a003400081fd03fe00140058cb919ae0f4400d83a10d39001e0078003001a0004002800b1386001c1028019020a15c400882f506320bbc12882350265004600182d6801f000c0044007801a00040694005800a079c00381fd03fe003a003c00503ce00340008023130a08141f14005801a000406c81f6800707ac0018001043a085c00d80610029000e01080070042000c011800d000a079c00b8bb500da09dc0098cf0800b000c0f5800d1b7e004467f8004804700340fb81e720310086001801b0042002c011800d19a5008e010800b10f2000c00d800d199e006c00c802304ee0cdc6b94023803200340098d2e8033003400c40218006006c0088505001a003c80c800501820e541ec80ac802300346f54005801a2292001c003000a001e00581eb004100160f58003009a000415790770dba1cb427f800d2012001c67f800518c5000e00180010a624bac10d8011063200e449e85b705ea0bbc0998a9b016900460f5802706d20c74001c01103d6000c0058021809a00340038c4319fe3e5a008c1eb0002000c15790770dba1cb40088025004614ec67f842318c100460f5800100060abc83b86dd0e5a13fc0268005801a402400388f90021000e00180f50072002c0008531043613fc0f5800d004209dc0148cab07a2208c0218ce70ede165407686d50db21b5c00280e10f1e1a542f58cdd22ca0b64130828322aa2d8c6584029800613fc0108277079e03d401c800b000214c410d8005009a0ee472a40218006002c0148039000214c410d8005004100a600680790002270c1e88cbb1f22098a002c23503aa0bb4002906e8043000c00580f50042003403c8609009500867c986db0f2a003403c8531000e42b471090d1081a455c43c8e2280070004298922103d6009c001827503d600040138d6f0a62086c026853100020ee4140400380060c0c0f580011e9241dc36c878f0dba1aa4298821b039200340148023192e31947c8913b004244b42a9855504661834301818680530da40f580011e9241dc36b86950dba0034014802b027e015a015c00d1b4633c42ca83e7007a136455d4029800e343c6be8e23027e107c014402780023d2483b86d90f1e003400b8bb503ee01b42ca827719e200f40f185d509a900560068223002a33fc1514025801a00040474023801a0004902400f801a0004641400d8046003400d8001004a003c011c023001a006c000821d25d6086c18d831905de041a012c81f0011008e013800d00360094011802b059d0096006801b004a01340174025804e003e006801b004a003a013c00d003600046cb821c804302740508092803b000440f821d00110036010801d001a087c86c40218152003600e800d00160a340138001009a001c010816702fa002404f88bd19221f4483180910c621cac3ba84aa801b009c00e8177003a0034854817d004602ca013c01d004205f4013800b01e626c42e6811c804f0074010817b00020a6410b9199052e19b4027402182ee007600e802103ce009c09688d9001d00ae146800e804f007401081e70b8600041fc821a804700040114021800200740108023801207bc1fb881e8043007415385c30002408410e401f8002007a00ec01d004203ec0f5802703fa0094011402783d6000401890d3004a0a4a011c00121a607b41a08248804301347fb401f83fa07ec00f401d809a0e9a00cd0951cf1000609d8000802700f40564001800235e4000801b015e004c8c881f7176a165400b806d04ee33c413b8285237a00f40f186d90baa245a00bc27f0855004e000911f09ca0b8c093826c80030064000801702760134847882d050a41640e386dd0e5a416400983352011006609d8001009a1ef4138827b1af9005e000813b007d00060938f810276049c14280090002005c16682ef04cd005e09d8001024e08f476b811105a60a3c1718d5d04da13ac0388fad238a118422487d6802333fc677400185120c84008827f002e016400083a11a85005e14280590002021c560400f8d4600260428009000a029446d801713ae040403381df1abd002604a88db002e00144ec824f036a02244e581df07920782001c00905de000a004c9ff003a02b400e830d003200140318009257643ac23387190f4a093c2348953001e284a00ec0cd000a283c02f8019057600241e4856700aa286a00cc009061a0b0c068805711de0014478891b0ace0df2007c0bb021603fa004c009000a008a004c047001e00d487585d50e321e94233804102160022007c047142611a401a4009804e0c9c010400393ea00240028003137223c44778fa9059a057c47040098012001402f400993ea003c01a86790011003e4fa800f016e0bd44b28163144d003e33d89f50013000c4dc82f51f520b340af80e512aa06cc77a8b4108ce27b4509810b13d5000e50d8a0f009a000c01580070ace001400e40038032283c0078005004614cc0f5804d00060022015c03300b6011a00ec0e300b623c200dc1e700d64544287801b03ca00fa00dd15105c600fa00bc017138a0a2c06b4017803a000c0348077194d00561bc80f680230a241a48eea801f159c0268006801300746534005800a0024263847d00121a1c00780110c7e026a008c02b002e006c19080110012003c002818f002a) (ReplayFast.packedGroup 0 0x30012001c0028003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27986 : (runProg 6 (evenMask 217) (s27986,get4 s27986 0) p27986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R (R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88) u118 118)
  have u94 := (R (R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88) u118 118)
  have u30 := (R u94 Z1500 94)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u21 := (R u85 Z1023 85)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4668 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z984 18),(R Z5455 u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2133,Z6446,Z2133,Z2133⟩,⟨(R u44 Z3074 44),Z7322,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u65 Z233 65),Z4853,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R (R Z5670 u36 36) u100 100) u124 124),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2330,Z6741,Z2330,Z2330⟩,⟨(R u63 Z3271 63),Z7574,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z455,(R Z4991 u76 76),Z455,Z455⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5778 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6898 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3570,(R Z7757 u118 118),Z3570,Z3570⟩⟩,⟨⟨(R u15 Z726 15),Z5145,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1927,(R Z6031 u70 70),Z1927,Z1927⟩,⟨(R u127 Z2841 127),(R Z7085 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 (R u85 Z1052 85) 86),(R Z5475 u102 102),(R u86 (R u85 Z1052 85) 86),(R u86 (R u85 Z1052 85) 86)⟩,⟨(R u44 Z2150 44),(R Z6563 u118 118),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3153 127),(R Z7495 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4874 u102 102) u124 124),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1392,(R (R Z5710 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2367,(R Z6799 u88 88),Z2367,Z2367⟩,⟨Z3357,Z7611,Z3357,Z3357⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3619,Z7814,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5163 u102 102) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1943,Z6107,Z1943,Z1943⟩,⟨Z2884,Z7104,Z2884,Z2884⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4775 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1189,(R Z5506 u124 124),Z1189,Z1189⟩,⟨Z2182,Z6627,Z2182,Z2182⟩,⟨(R u94 Z3210 94),(R Z7525 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z365,Z4897,Z365,Z365⟩,⟨(R u26 Z1409 26),Z5735,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6820,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3451,Z7646,Z3451,Z3451⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5040 u76 76) u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5830 u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2680,(R (R Z6980 u70 70) u118 118),Z2680,Z2680⟩,⟨Z3665,(R Z7849 u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5248 u36 36) u100 100),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2030,(R Z6163 u118 118),Z2030,Z2030⟩,⟨(R u113 Z2946 113),(R Z7135 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3876⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4829 u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1261 u17 17),(R Z5622 u102 102),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2241 u111 111),(R Z6713 u70 70),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3247 63),(R Z7548 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4953 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1471 u21 21) u30 30),(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R u113 Z2525 113),Z6866,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,Z7682,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),Z5097,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u113 (R u85 Z2745 85) 113),(R Z7019 u70 70),(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,Z3706⟩,⟨⟨(R Z964 u81 81),(R (R Z5283 u102 102) u124 124),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2104,(R Z6391 u88 88),Z2104,Z2104⟩,⟨Z3008,Z7159,Z3008,Z3008⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4734 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,Z5461,Z989,Z989⟩,⟨(R u44 Z2137 44),Z6458,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3085 44),Z7359,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z249,Z4858,Z249,Z249⟩,⟨Z1364,(R Z5677 u102 102),Z1364,Z1364⟩,⟨(R Z2343 u111 111),(R Z6765 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7589,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4999 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6922 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3578,Z7765,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5149 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,(R Z6054 u70 70),Z1931,Z1931⟩,⟨(R u127 Z2850 127),(R Z7089 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4758 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1075 u81 81) 85),(R Z5480 u102 102),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z2154,Z6579,Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R Z7500 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4882,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1396 26),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2371 u48 48),(R (R Z6804 u88 88) u118 118),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3378,Z7617,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5808 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6964 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3635,Z7820,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z754 79),Z5172,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2001,Z6119,Z2001,Z2001⟩,⟨(R (R Z2907 u88 88) u118 118),Z7109,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,(R (R Z5598 u36 36) u100 100),Z1199,Z1199⟩,⟨(R Z2186 u108 108),Z6651,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u94 Z3219 94),(R Z7530 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z374,(R Z4906 u76 76),Z374,Z374⟩,⟨Z1413,(R Z5741 u124 124),Z1413,Z1413⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z6826,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3456,Z7651,Z3456,Z3456⟩⟩,⟨⟨Z618,(R (R Z5054 u76 76) u124 124),Z618,Z618⟩,⟨(R Z1786 u36 36),Z5840,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2696 u100 100),(R Z6994 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3682⟩,⟨⟨Z917,Z5265,Z917,Z917⟩,⟨Z2046,Z6255,Z2046,Z2046⟩,⟨(R u113 Z2955 113),Z7142,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩⟩,⟨⟨⟨Z179,Z4837,Z179,Z179⟩,⟨(R (R Z1283 u81 81) u90 90),Z5644,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2258 44),(R Z6721 u70 70),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3252 127),(R Z7553 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4957 u76 76) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R Z5763 u36 36) u100 100),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u113 Z2530 113),(R Z6881 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,Z7686,Z3536,Z3536⟩⟩,⟨⟨Z689,(R Z5118 u102 102),Z689,Z689⟩,⟨Z1892,Z5994,Z1892,Z1892⟩,⟨(R Z2775 u22 22),(R Z7026 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3729⟩,⟨⟨(R Z969 u81 81),Z5436,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2109,Z6410,Z2109,Z2109⟩,⟨(R (R Z3015 u90 90) u124 124),Z7169,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4740 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R (R Z5465 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2141,Z6534,Z2141,Z2141⟩,⟨(R u44 Z3091 44),Z7380,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4862 u36 36) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1371,Z5690,Z1371,Z1371⟩,⟨Z2348,Z6775,Z2348,Z2348⟩,⟨Z3318,Z7594,Z3318,Z3318⟩⟩,⟨⟨Z481,(R (R Z5003 u76 76) u102 102),Z481,Z481⟩,⟨(R Z1628 u30 30),(R Z5790 u102 102),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2575 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3593,Z7791,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5154 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1935,(R Z6071 u70 70),Z1935,Z1935⟩,⟨Z2860,(R Z7094 u88 88),Z2860,Z2860⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,Z5491,Z1154,Z1154⟩,⟨Z2168,(R Z6594 u118 118),Z2168,Z2168⟩,⟨Z3194,(R Z7505 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z344 79),(R Z4887 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1400,(R Z5719 u102 102),Z1400,Z1400⟩,⟨(R u112 Z2378 112),Z6809,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,Z7627,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5026 u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1733 u36 36),(R Z5815 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2647,(R (R Z6969 u70 70) u118 118),Z2647,Z2647⟩,⟨Z3642,Z7829,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z761 15),Z5186,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2007,Z6138,Z2007,Z2007⟩,⟨(R (R Z2911 u88 88) u118 118),Z7114,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4804 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1203 u22 22),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2193 44),Z6691,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3233 63),(R Z7536 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z378,(R Z4914 u76 76),Z378,Z378⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5750 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z6841,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3465,Z7664,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z622 15),(R Z5064 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1791,(R Z5860 u124 124),Z1791,Z1791⟩,⟨Z2700,(R Z7000 u70 70),Z2700,Z2700⟩,Z3690⟩,⟨⟨(R Z941 u17 17),(R (R Z5271 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6363 u88 88),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z2965,Z7149,Z2965,Z2965⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4842,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5654 u102 102),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2300,(R Z6730 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3257 127),(R Z7561 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4965 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5768 u36 36) u100 100),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2535 113),(R Z6888 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3545,Z7745,Z3545,Z3545⟩⟩,⟨⟨(R Z695 u30 30),(R Z5129 u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1897,Z6007,Z1897,Z1897⟩,⟨(R Z2779 u22 22),(R (R Z7034 u70 70) u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3741⟩,⟨⟨(R u18 Z973 18),Z5442,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2115,Z6423,Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R Z7307 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4745 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5470 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2146,Z6547,Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z7489 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4867 u36 36) u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1382,(R Z5705 u124 124),Z1382,Z1382⟩,⟨Z2357,(R Z6794 u88 88),Z2357,Z2357⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5010 u76 76) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u94 Z1644 94),(R Z5797 u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2598 49),(R (R Z6952 u70 70) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3615,(R Z7801 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z743 79),(R Z5158 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1939,(R Z6090 u70 70),Z1939,Z1939⟩,⟨Z2878,Z7099,Z2878,Z2878⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,Z5498,Z1174,Z1174⟩,⟨Z2172,Z6607,Z2172,Z2172⟩,⟨(R Z3201 u30 30),(R Z7511 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z354,(R Z4892 u124 124),Z354,Z354⟩,⟨(R u26 Z1405 26),(R Z5724 u102 102),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u112 Z2387 112),Z6815,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3418,(R Z7632 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z562 u76 76),(R Z5030 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1737,Z5825,Z1737,Z1737⟩,⟨(R Z2670 u36 36),(R Z6975 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3649,Z7837,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5212 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2025 u111 111),Z6147,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u49 Z2926 49),Z7129,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4810,Z141,Z141⟩,⟨Z1235,(R (R Z5614 u36 36) u100 100),Z1235,Z1235⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6703 u118 118),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3239 63),(R Z7542 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4926 u76 76),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1447,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6860,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,Z7670,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z648 79),Z5091,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),(R Z5872 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R Z7013 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨Z951,(R (R Z5276 u36 36) u100 100),Z951,Z951⟩,⟨(R u112 Z2076 112),(R Z6375 u88 88),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u26 Z2981 26),Z7154,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1298 26),(R (R Z5665 u36 36) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2326,Z6736,Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R Z7565 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4984 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5773 u36 36) u100 100),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2542 49),(R Z6893 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3551,Z7751,Z3551,Z3551⟩⟩,⟨⟨Z704,(R (R Z5138 u36 36) u100 100),Z704,Z704⟩,⟨(R Z1920 u102 102),(R Z6023 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),(R Z7066 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩,⟨⟨Z980,Z5449,Z980,Z980⟩,⟨Z2125,Z6439,Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z7316 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4564 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z985 18),Z5457,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2134,Z6447,Z2134,Z2134⟩,⟨(R u44 Z3079 44),Z7331,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z4854,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1341,(R (R Z5671 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2331,Z6745,Z2331,Z2331⟩,⟨(R u63 Z3273 63),(R Z7576 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z459,(R (R (R Z4992 u36 36) u76 76) u100 100),Z459,Z459⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6899 u70 70) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,Z7758,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z727 15),(R Z5146 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1928,(R Z6039 u70 70),Z1928,Z1928⟩,⟨(R u127 Z2846 127),(R Z7086 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4755,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 (R u85 Z1053 85) 86),(R Z5476 u102 102),(R u86 (R u85 Z1053 85) 86),(R u86 (R u85 Z1053 85) 86)⟩,⟨(R u44 Z2151 44),Z6566,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3162 127),(R Z7497 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4875 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,(R (R Z5711 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2368,(R Z6800 u88 88),Z2368,Z2368⟩,⟨Z3359,Z7614,Z3359,Z3359⟩⟩,⟨⟨Z512,(R (R (R Z5016 u36 36) u76 76) u100 100),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5804 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z6958 u70 70) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3620,(R Z7815 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),(R Z5164 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1944,(R Z6115 u88 88),Z1944,Z1944⟩,⟨Z2891,(R Z7105 u118 118),Z2891,Z2891⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4781,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,Z5507,Z1190,Z1190⟩,⟨(R Z2183 u108 108),Z6631,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u94 Z3213 94),(R Z7527 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z366,(R Z4901 u124 124),Z366,Z366⟩,⟨(R u26 Z1410 26),(R Z5736 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6821,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,Z7648,Z3452,Z3452⟩⟩,⟨⟨(R u44 Z583 44),(R Z5041 u76 76),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1762 u100 100),Z5831,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2686,(R Z6981 u70 70),Z2686,Z2686⟩,⟨Z3666,Z7850,Z3666,Z3666⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5256 u124 124),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2033,Z6166,Z2033,Z2033⟩,⟨(R u113 Z2947 113),Z7136,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3877⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4831,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1273,(R (R Z5623 u102 102) u124 124),Z1273,Z1273⟩,⟨(R u44 Z2245 44),(R (R Z6717 u70 70) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3248 127),(R Z7549 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z406,(R Z4954 u76 76),Z406,Z406⟩,⟨(R u94 (R u85 Z1478 85) 94),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u94 (R u85 Z1478 85) 94),(R u94 (R u85 Z1478 85) 94)⟩,⟨(R u113 Z2526 113),(R Z6867 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3500,(R Z7683 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z660 79),Z5099,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1873,Z5982,Z1873,Z1873⟩,⟨Z2755,(R (R Z7020 u70 70) u118 118),Z2755,Z2755⟩,Z3725⟩,⟨⟨(R Z965 u81 81),(R Z5284 u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2105,(R (R Z6395 u88 88) u118 118),Z2105,Z2105⟩,⟨(R Z3012 u124 124),(R Z7161 u118 118),(R Z3012 u124 124),(R Z3012 u124 124)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4736 u76 76),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z990,(R Z5462 u124 124),Z990,Z990⟩,⟨(R u44 Z2138 44),(R Z6486 u118 118),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3087 44),Z7374,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z256,(R (R (R Z4859 u36 36) u100 100) u102 102),Z256,Z256⟩,⟨Z1366,(R (R Z5678 u102 102) u124 124),Z1366,Z1366⟩,⟨(R Z2344 u111 111),Z6767,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3299 127),Z7590,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z472,(R (R Z5000 u76 76) u124 124),Z472,Z472⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5787 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6929 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3579,(R Z7766 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5150 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1932,(R Z6055 u70 70),Z1932,Z1932⟩,⟨(R u127 Z2852 127),(R Z7091 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4759 u102 102),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1129,Z5483,Z1129,Z1129⟩,⟨Z2155,Z6587,Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R Z7502 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4883,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1397 26),(R (R Z5716 u36 36) u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2374 u48 48),(R Z6805 u88 88),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3380,Z7619,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5021 u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5809 u102 102) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6965 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3637,Z7822,Z3637,Z3637⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5175,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2002,Z6131,Z2002,Z2002⟩,⟨(R (R Z2908 u88 88) u118 118),Z7110,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4801,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R Z5599 u102 102),Z1200,Z1200⟩,⟨(R Z2188 u108 108),Z6659,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u94 Z3222 94),(R Z7532 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z375,(R Z4910 u76 76),Z375,Z375⟩,⟨Z1414,Z5744,Z1414,Z1414⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),(R Z6827 u118 118),(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3458,Z7653,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z619 15),(R Z5055 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1787 u36 36),(R Z5841 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6997 u70 70),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3686⟩,⟨⟨(R Z938 u17 17),(R (R (R Z5268 u36 36) u100 100) u102 102),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6291,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u113 Z2956 113),(R Z7143 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4838,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5650 u124 124),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6723 u70 70),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3253 127),(R Z7554 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4959 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z5765 u36 36) u100 100),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u113 Z2531 113),Z6882,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3540,(R Z7687 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R Z692 u30 30),Z5124,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1893,Z5998,Z1893,Z1893⟩,⟨(R Z2776 u22 22),(R Z7031 u70 70),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3733⟩,⟨⟨Z970,Z5437,Z970,Z970⟩,⟨Z2110,Z6411,Z2110,Z2110⟩,⟨(R Z3016 u90 90),(R Z7170 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,(R (R Z5466 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2142,Z6535,Z2142,Z2142⟩,⟨Z3093,(R Z7381 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4863 u36 36) u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1375,(R Z5691 u124 124),Z1375,Z1375⟩,⟨Z2354,Z6776,Z2354,Z2354⟩,⟨Z3319,(R Z7595 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z492,(R Z5004 u76 76),Z492,Z492⟩,⟨(R Z1629 u30 30),(R Z5791 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6949 u70 70) u88 88),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3595,Z7795,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1936,(R Z6075 u70 70),Z1936,Z1936⟩,⟨Z2871,Z7095,Z2871,Z2871⟩,Z3817⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4763,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1155 u21 21),(R Z5492 u124 124),(R Z1155 u21 21),(R Z1155 u21 21)⟩,⟨Z2169,(R Z6595 u118 118),Z2169,Z2169⟩,⟨Z3198,(R Z7508 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z346 79),Z4888,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,(R Z5720 u102 102),Z1401,Z1401⟩,⟨Z2380,Z6810,Z2380,Z2380⟩,⟨Z3395,Z7629,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1734 u36 36),(R (R Z5816 u102 102) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2665,(R Z6970 u70 70),Z2665,Z2665⟩,⟨Z3644,(R Z7830 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z763 15),(R Z5190 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2009,Z6139,Z2009,Z2009⟩,⟨Z2912,Z7115,Z2912,Z2912⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4806,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1204 u22 22),(R (R Z5610 u36 36) u100 100),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2230,(R Z6695 u118 118),Z2230,Z2230⟩,⟨(R u63 Z3235 63),(R (R Z7537 u88 88) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z379,(R Z4918 u76 76),Z379,Z379⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5751,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2509 49),(R Z6846 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3467,(R Z7665 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),(R Z5071 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,Z5861,Z1808,Z1808⟩,⟨(R u49 Z2701 49),(R Z7006 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3691⟩,⟨⟨Z948,(R (R Z5272 u36 36) u100 100),Z948,Z948⟩,⟨(R u112 Z2064 112),(R Z6366 u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2977,(R Z7150 u118 118),Z2977,Z2977⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4844,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u26 Z1291 26),Z5660,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2312,Z6732,Z2312,Z2312⟩,⟨(R u127 Z3259 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4980 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5769 u36 36) u100 100),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2537 113),(R Z6889 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3546,(R Z7746 u118 118),Z3546,Z3546⟩⟩,⟨⟨(R Z696 u30 30),Z5135,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1911,Z6015,Z1911,Z1911⟩,⟨Z2806,(R Z7035 u70 70),Z2806,Z2806⟩,Z3745⟩,⟨⟨(R u18 Z974 18),Z5443,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2116,Z6426,Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R Z7308 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4432 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4748 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5471 u36 36) u100 100) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u44 Z2147 44),Z6555,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3140 63),(R Z7491 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,(R Z4870 u102 102),Z300,Z300⟩,⟨Z1388,Z5706,Z1388,Z1388⟩,⟨Z2358,(R Z6796 u88 88),Z2358,Z2358⟩,⟨Z3327,Z7606,Z3327,Z3327⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u94 Z1645 94),(R Z5799 u102 102),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2606 49),(R (R Z6953 u70 70) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3616,Z7802,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z744 79),(R Z5159 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1940,(R Z6091 u70 70),Z1940,Z1940⟩,⟨Z2880,Z7100,Z2880,Z2880⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4769,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1180 u88 88),Z5500,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2179,Z6615,Z2179,Z2179⟩,⟨(R Z3202 u30 30),(R Z7522 u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z356,Z4893,Z356,Z356⟩,⟨(R u26 Z1406 26),Z5726,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u112 Z2390 112),(R Z6816 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,Z7643,Z3420,Z3420⟩⟩,⟨⟨Z567,(R Z5031 u76 76),Z567,Z567⟩,⟨Z1758,(R Z5826 u124 124),Z1758,Z1758⟩,⟨(R Z2671 u36 36),(R Z6976 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3651,Z7839,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z787 79),(R Z5213 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2027 u111 111),Z6155,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u49 Z2932 49),Z7130,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3873⟩⟩,⟨⟨⟨Z158,(R Z4811 u124 124),Z158,Z158⟩,⟨(R u26 Z1236 26),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6706,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3241 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z401 u70 70),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R Z1468 u21 21) u30 30),(R (R (R Z5755 u36 36) u100 100) u102 102),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R u49 Z2515 49),(R Z6861 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3493,(R Z7671 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5092 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),(R Z5955 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 (R u85 Z2739 85) 113),(R (R Z7014 u70 70) u118 118),(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,Z3699⟩,⟨⟨Z952,(R Z5278 u102 102),Z952,Z952⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6379 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u26 Z2984 26),Z7155,(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4849 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z5666 u36 36) u100 100),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2327,Z6738,Z2327,Z2327⟩,⟨(R u63 Z3266 63),(R (R Z7566 u88 88) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4988 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5774 u36 36) u100 100),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2543 49),(R Z6894 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,(R Z7752 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u94 Z709 94),(R Z5139 u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1922 u102 102),Z6025,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z7067,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩,⟨⟨(R u18 Z981 18),(R Z5452 u124 124),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z2128,(R Z6442 u118 118),Z2128,Z2128⟩,⟨(R u127 Z3062 127),(R Z7317 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4568 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4732 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z986 18),Z5458,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2135,Z6454,Z2135,Z2135⟩,⟨Z3080,Z7340,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z238 65),Z4856,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R Z5673 u102 102),Z1343,Z1343⟩,⟨Z2341,(R Z6746 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3292 127),Z7577,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4993 u76 76) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6900 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3574,Z7763,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z728 15),Z5147,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1929,(R Z6050 u70 70),Z1929,Z1929⟩,⟨(R u127 Z2847 127),(R Z7087 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3797⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4756,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u86 (R u85 Z1057 85) 86),(R Z5478 u102 102),(R u86 (R u85 Z1057 85) 86),(R u86 (R u85 Z1057 85) 86)⟩,⟨(R u44 Z2152 44),Z6567,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3163 127),(R Z7498 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4878,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,(R (R Z5712 u36 36) u100 100),Z1394,Z1394⟩,⟨(R Z2369 u48 48),(R Z6802 u88 88),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3372,Z7615,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5805 u102 102) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6959 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3632,Z7816,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z751 79),(R Z5170 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z6117,Z1977,Z1977⟩,⟨Z2902,Z7106,Z2902,Z2902⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4782 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,(R Z5508 u124 124),Z1191,Z1191⟩,⟨(R Z2184 u108 108),Z6639,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3215,(R Z7528 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z369,Z4902,Z369,Z369⟩,⟨Z1411,Z5737,Z1411,Z1411⟩,⟨(R u112 Z2494 112),Z6822,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3454,Z7649,Z3454,Z3454⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5045 u76 76) u124 124),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1763 u102 102),(R Z5835 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6992 u70 70),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3670,(R Z7851 u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u26 (R u18 Z878 18) 26),(R (R Z5258 u36 36) u100 100),(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨Z2034,Z6167,Z2034,Z2034⟩,⟨(R u113 Z2952 113),Z7137,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3878⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4833,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1274,(R Z5624 u102 102),Z1274,Z1274⟩,⟨(R u44 Z2246 44),(R Z6718 u70 70),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3249 127),(R (R Z7550 u88 88) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4955 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1479 94),(R (R Z5761 u36 36) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2527 113),Z6868,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,Z7684,Z3505,Z3505⟩⟩,⟨⟨Z669,(R Z5100 u124 124),Z669,Z669⟩,⟨Z1874,Z5990,Z1874,Z1874⟩,⟨Z2756,(R Z7021 u70 70),Z2756,Z2756⟩,Z3726⟩,⟨⟨(R Z966 u81 81),(R Z5310 u124 124),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2107,(R Z6399 u88 88),Z2107,Z2107⟩,⟨(R (R Z3013 u90 90) u124 124),Z7162,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4738 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,Z5463,Z995,Z995⟩,⟨(R u44 Z2139 44),(R Z6487 u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3088 44),Z7377,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z262,(R (R Z4860 u36 36) u100 100),Z262,Z262⟩,⟨Z1369,(R Z5679 u102 102),Z1369,Z1369⟩,⟨(R Z2345 u111 111),Z6769,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7591,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z5001 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1606,(R (R (R Z5788 u36 36) u100 100) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2569 113),(R Z6931 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3589,(R Z7768 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5151 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1933,(R Z6063 u70 70),Z1933,Z1933⟩,⟨Z2855,(R Z7092 u88 88),Z2855,Z2855⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1150 u21 21),(R Z5486 u124 124),(R Z1150 u21 21),(R Z1150 u21 21)⟩,⟨Z2156,Z6590,Z2156,Z2156⟩,⟨Z3175,(R Z7503 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z340 79),Z4884,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1398 26),(R Z5717 u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u112 Z2375 112),Z6806,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,Z7620,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5022 u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5810 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6967 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3639,Z7827,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z759 15),(R Z5176 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2004,Z6134,Z2004,Z2004⟩,⟨(R (R Z2909 u88 88) u118 118),Z7111,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4802,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z5605,Z1201,Z1201⟩,⟨Z2189,Z6663,Z2189,Z2189⟩,⟨(R Z3224 u118 118),(R Z7533 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z376,(R (R (R Z4911 u36 36) u76 76) u100 100),Z376,Z376⟩,⟨Z1425,(R Z5745 u124 124),Z1425,Z1425⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6828,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3460,(R Z7658 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5056 u76 76) u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1788 u36 36),(R Z5850 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6998 u70 70),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3688⟩,⟨⟨(R Z939 u17 17),(R (R Z5269 u36 36) u100 100),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6350 u88 88),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u113 Z2958 113),Z7144,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4839 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5651,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z6728 u70 70),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3254 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4963 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u85 Z1491 85),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u113 Z2532 113),(R Z6883 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,Z7741,Z3542,Z3542⟩⟩,⟨⟨Z693,(R Z5125 u124 124),Z693,Z693⟩,⟨Z1894,Z5999,Z1894,Z1894⟩,⟨(R Z2777 u22 22),(R (R Z7032 u70 70) u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3735⟩,⟨⟨(R u18 Z971 18),Z5438,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2112,Z6414,Z2112,Z2112⟩,⟨(R (R Z3017 u90 90) u124 124),Z7171,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4742 u76 76) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,(R (R Z5467 u36 36) u100 100),Z1016,Z1016⟩,⟨Z2143,Z6539,Z2143,Z2143⟩,⟨Z3124,Z7382,Z3124,Z3124⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4865 u36 36) u100 100),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1376,Z5699,Z1376,Z1376⟩,⟨Z2355,Z6778,Z2355,Z2355⟩,⟨Z3320,Z7596,Z3320,Z3320⟩⟩,⟨⟨Z503,(R Z5005 u76 76),Z503,Z503⟩,⟨(R Z1630 u30 30),(R Z5795 u102 102),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2594,(R (R Z6950 u70 70) u88 88),Z2594,Z2594⟩,⟨Z3613,(R Z7796 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5156 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1937,(R Z6079 u70 70),Z1937,Z1937⟩,⟨Z2872,Z7097,Z2872,Z2872⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1167 85),Z5493,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z2170,Z6598,Z2170,Z2170⟩,⟨(R Z3199 u30 30),(R Z7509 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z349,Z4889,Z349,Z349⟩,⟨Z1402,(R Z5722 u102 102),Z1402,Z1402⟩,⟨Z2381,Z6812,Z2381,Z2381⟩,⟨Z3397,(R Z7630 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5028 u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1735 u36 36),Z5817,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6972 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3645,Z7831,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z764 15),Z5191,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,Z6142,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z7116 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4807,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1205 u22 22),(R (R Z5611 u36 36) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2231,Z6699,Z2231,Z2231⟩,⟨(R u63 Z3237 63),(R Z7538 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z386,(R (R Z4919 u76 76) u124 124),Z386,Z386⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5752 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2510 49),Z6847,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,Z7666,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z645 79),Z5089,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R Z5862 u124 124),Z1809,Z1809⟩,⟨(R u49 Z2705 49),(R Z7009 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3694⟩,⟨⟨Z949,(R (R Z5274 u36 36) u100 100),Z949,Z949⟩,⟨(R u112 Z2065 112),(R Z6370 u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u26 Z2978 26),Z7151,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4008⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4846,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5661 u124 124),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2318,(R Z6734 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3261 127),(R Z7563 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5771 u36 36) u100 100),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6891 u70 70),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3547,Z7747,Z3547,Z3547⟩⟩,⟨⟨(R Z697 u30 30),(R Z5136 u124 124),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1918 u102 102),Z6018,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R (R Z7036 u70 70) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3746⟩,⟨⟨Z977,(R (R Z5444 u36 36) u100 100),Z977,Z977⟩,⟨Z2119,Z6435,Z2119,Z2119⟩,⟨(R u127 Z3056 127),(R Z7310 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4516 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4749 u76 76) u124 124),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5472 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u44 Z2148 44),Z6558,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3151 127),(R Z7493 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4871 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1389,Z1389⟩,⟨Z2365,(R Z6797 u88 88),Z2365,Z2365⟩,⟨Z3351,Z7608,Z3351,Z3351⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1657 u88 88),(R (R Z5800 u102 102) u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z6955 u70 70) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3617,Z7812,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z745 79),(R Z5160 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1941,(R (R Z6095 u70 70) u118 118),Z1941,Z1941⟩,⟨Z2881,Z7101,Z2881,Z2881⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z4773,Z88,Z88⟩,⟨Z1187,(R Z5501 u124 124),Z1187,Z1187⟩,⟨Z2180,Z6619,Z2180,Z2180⟩,⟨(R Z3203 u30 30),(R Z7523 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z357,Z4895,Z357,Z357⟩,⟨(R u26 Z1407 26),Z5727,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2399 u102 102),Z6817,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3434,Z7644,Z3434,Z3434⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z5034 u76 76) u124 124),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5827,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2672 u36 36),(R Z6978 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3661,(R Z7840 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5219,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z2028 u111 111),Z6158,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2940 113),Z7131,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3874⟩⟩,⟨⟨⟨Z162,Z4812,Z162,Z162⟩,⟨(R u26 Z1239 26),(R (R Z5616 u36 36) u100 100),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6707,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3242 63),(R Z7545 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4928 u76 76) u102 102),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R (R Z5756 u36 36) u100 100) u102 102),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u49 Z2518 49),Z6862,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,Z7672,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z657 79),(R Z5093 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),Z5958,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),(R Z7015 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3701⟩,⟨⟨Z960,(R Z5280 u102 102),Z960,Z960⟩,⟨Z2083,(R Z6387 u88 88),Z2083,Z2083⟩,⟨Z2986,(R Z7156 u118 118),Z2986,Z2986⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4850 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5667 u36 36) u100 100),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2328,Z6739,Z2328,Z2328⟩,⟨(R u63 Z3268 63),Z7568,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4989 u76 76) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5776 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6895 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3563,Z7753,Z3563,Z3563⟩⟩,⟨⟨(R u94 Z716 94),Z5141,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1923,Z6027,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z7082 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3767⟩,⟨⟨(R u18 Z982 18),Z5453,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2130,(R Z6443 u118 118),Z2130,Z2130⟩,⟨(R u127 Z3063 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4584 u36 36) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4733 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z987,Z5459,Z987,Z987⟩,⟨Z2136,Z6455,Z2136,Z2136⟩,⟨(R u44 Z3083 44),Z7355,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R Z4857 u124 124),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1363,(R Z5674 u102 102),Z1363,Z1363⟩,⟨(R Z2342 u111 111),Z6747,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7588,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4995 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6918 u70 70) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R Z7764 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1930,(R Z6051 u70 70),Z1930,Z1930⟩,⟨(R u127 Z2849 127),(R Z7088 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 (R u85 Z1058 85) 86),(R (R Z5479 u102 102) u124 124),(R u86 (R u85 Z1058 85) 86),(R u86 (R u85 Z1058 85) 86)⟩,⟨Z2153,Z6571,Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4881 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1395 26),(R (R Z5714 u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2370 u48 48),(R Z6803 u88 88),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3375,(R Z7616 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5806 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6961 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3633,(R Z7817 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z752 79),Z5171,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1978,Z6118,Z1978,Z1978⟩,⟨(R Z2906 u118 118),Z7108,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4783,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,(R Z5589 u102 102),Z1192,Z1192⟩,⟨(R Z2185 u108 108),(R Z6647 u118 118),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u94 Z3216 94),(R (R Z7529 u88 88) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z372,(R Z4903 u124 124),Z372,Z372⟩,⟨Z1412,Z5740,Z1412,Z1412⟩,⟨(R u112 Z2495 112),Z6825,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3455,(R Z7650 u118 118),Z3455,Z3455⟩⟩,⟨⟨Z586,(R Z5046 u76 76),Z586,Z586⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨(R Z2695 u124 124),(R Z6993 u70 70),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3680,(R Z7852 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5259 u102 102),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2040,Z6246,Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z7138,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3879⟩⟩,⟨⟨⟨Z173,(R Z4836 u124 124),Z173,Z173⟩,⟨(R (R Z1282 u81 81) u90 90),Z5635,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2252 44),(R Z6719 u70 70),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3250 127),(R Z7551 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1480 94),(R (R Z5762 u36 36) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2528 113),Z6873,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3510,(R Z7685 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z671,(R (R Z5117 u36 36) u100 100),Z671,Z671⟩,⟨Z1879,Z5991,Z1879,Z1879⟩,⟨Z2767,(R Z7024 u70 70),Z2767,Z2767⟩,Z3727⟩,⟨⟨(R Z967 u81 81),Z5431,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2108,Z6409,Z2108,Z2108⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7168 u118 118),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4739 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1004,Z1004⟩,⟨(R u44 Z2140 44),Z6491,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3089,Z7379,Z3089,Z3089⟩⟩,⟨⟨Z265,(R (R Z4861 u36 36) u100 100),Z265,Z265⟩,⟨Z1370,Z5682,Z1370,Z1370⟩,⟨(R Z2347 u111 111),Z6772,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3317,Z7593,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1627 u30 30),(R Z5789 u102 102),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2570 113),(R (R Z6946 u70 70) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3591,Z7781,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5152 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1934,(R Z6067 u70 70),Z1934,Z1934⟩,⟨Z2859,(R (R Z7093 u88 88) u118 118),Z2859,Z2859⟩,Z3813⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4761,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1153 u21 21),Z5487,(R Z1153 u21 21),(R Z1153 u21 21)⟩,⟨Z2167,Z6591,Z2167,Z2167⟩,⟨Z3177,(R Z7504 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),Z4886,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1399,(R Z5718 u102 102),Z1399,Z1399⟩,⟨(R u112 Z2377 112),Z6808,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3393,Z7622,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5023 u76 76) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,(R (R Z5814 u102 102) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R Z6968 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3641,(R Z7828 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z760 15),(R Z5185 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2006,Z6135,Z2006,Z2006⟩,⟨(R Z2910 u88 88),Z7112,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4803 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,(R Z5606 u124 124),Z1202,Z1202⟩,⟨(R u44 Z2191 44),(R Z6667 u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3232 63),(R Z7535 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z377,(R (R Z4912 u76 76) u102 102),Z377,Z377⟩,⟨(R (R Z1441 u76 76) u90 90),Z5746,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6840,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3463,Z7659,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5063 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),Z5851,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6999 u70 70) u118 118),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3689⟩,⟨⟨(R Z940 u17 17),(R (R Z5270 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2053 u36 36),(R Z6354 u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2961,Z7146,Z2961,Z2961⟩,Z3883⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4840 u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1287 u81 81),(R (R Z5653 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,(R (R Z6729 u70 70) u118 118),Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R Z7556 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4964 u76 76) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5767 u36 36) u100 100),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2534 113),(R (R Z6887 u70 70) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,Z7744,Z3543,Z3543⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5128 u36 36) u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1896,Z6003,Z1896,Z1896⟩,⟨(R Z2778 u22 22),(R Z7033 u70 70),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3739⟩,⟨⟨(R u18 Z972 18),(R Z5441 u124 124),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2113,Z6418,Z2113,Z2113⟩,⟨(R u63 Z3024 63),(R Z7172 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4332 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4744 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5468 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2144,Z6543,Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R Z7397 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4866 u36 36) u100 100) u124 124),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1381,(R Z5700 u124 124),Z1381,Z1381⟩,⟨Z2356,(R Z6793 u88 88),Z2356,Z2356⟩,⟨Z3324,Z7601,Z3324,Z3324⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5009 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1631,(R Z5796 u102 102),Z1631,Z1631⟩,⟨(R u49 Z2597 49),(R (R Z6951 u70 70) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3614,Z7800,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z742 79),(R Z5157 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1938,(R Z6087 u70 70),Z1938,Z1938⟩,⟨Z2875,Z7098,Z2875,Z2875⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4766 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1168 85),Z5496,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z2171,Z6599,Z2171,Z2171⟩,⟨(R Z3200 u30 30),(R (R Z7510 u88 88) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z353,Z4891,Z353,Z353⟩,⟨Z1404,(R (R Z5723 u102 102) u124 124),Z1404,Z1404⟩,⟨(R u112 Z2386 112),Z6814,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,Z7631,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z557 79),(R Z5029 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u36 36),Z5823,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2669,(R Z6974 u70 70),Z2669,Z2669⟩,⟨Z3647,(R Z7832 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z766 15),Z5211,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2024 u111 111),Z6143,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u49 Z2921 49),Z7117,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩⟩,⟨⟨⟨Z139,Z4808,Z139,Z139⟩,⟨(R Z1208 u22 22),(R (R Z5612 u36 36) u100 100),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2235,(R Z6702 u118 118),Z2235,Z2235⟩,⟨(R u63 Z3238 63),(R Z7539 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z397,(R Z4920 u76 76),Z397,Z397⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z5753 u36 36) u100 100) u102 102),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2511 49),Z6855,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3489,Z7669,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z646 79),Z5090,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1812 u100 100),(R Z5868 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2706 49),(R Z7012 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3696⟩,⟨⟨Z950,(R (R (R Z5275 u36 36) u100 100) u124 124),Z950,Z950⟩,⟨Z2066,(R Z6373 u88 88),Z2066,Z2066⟩,⟨(R u26 Z2980 26),Z7152,(R u26 Z2980 26),(R u26 Z2980 26)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z4847 u124 124),Z194,Z194⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2319,Z6735,Z2319,Z2319⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7564 u88 88) u118 118),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4982 u76 76) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2541,(R Z6892 u70 70),Z2541,Z2541⟩,⟨Z3550,Z7750,Z3550,Z3550⟩⟩,⟨⟨(R u94 Z703 94),Z5137,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1919 u102 102),(R Z6022 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),(R Z7054 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩,⟨⟨Z979,Z5447,Z979,Z979⟩,⟨Z2121,Z6438,Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R Z7313 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4548 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4750 u76 76),Z35,Z35⟩,⟨(R u86 (R u85 Z1051 85) 86),(R Z5474 u102 102),(R u86 (R u85 Z1051 85) 86),(R u86 (R u85 Z1051 85) 86)⟩,⟨(R u44 Z2149 44),Z6559,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3152 127),(R Z7494 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4873 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R (R Z5709 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2366,(R Z6798 u88 88),Z2366,Z2366⟩,⟨Z3352,Z7609,Z3352,Z3352⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5801 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6956 u70 70) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3618,(R Z7813 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),(R Z5162 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1942,(R Z6099 u70 70),Z1942,Z1942⟩,⟨Z2883,Z7103,Z2883,Z2883⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4774 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1188,Z5502,Z1188,Z1188⟩,⟨Z2181,(R Z6623 u118 118),Z2181,Z2181⟩,⟨Z3209,(R Z7524 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z359,(R Z4896 u124 124),Z359,Z359⟩,⟨(R u26 Z1408 26),(R Z5730 u124 124),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6819,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3437,Z7645,Z3437,Z3437⟩⟩,⟨⟨(R u44 Z580 44),(R Z5039 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5829,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2673 u36 36),(R Z6979 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3663,(R Z7842 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5237 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2029 u111 111),Z6159,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2943 113),Z7134,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4828 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u26 Z1242 26),(R Z5619 u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6711 u118 118),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3244 63),(R Z7546 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4929 u76 76),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R Z1470 u30 30),(R (R (R Z5758 u36 36) u100 100) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6865,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3496,Z7677,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z658 79),Z5095,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z5959,Z1817,Z1817⟩,⟨(R u113 (R u85 Z2744 85) 113),(R Z7018 u70 70),(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,Z3703⟩,⟨⟨Z961,(R Z5282 u102 102),Z961,Z961⟩,⟨Z2096,(R Z6390 u88 88),Z2096,Z2096⟩,⟨Z2997,Z7157,Z2997,Z2997⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4852,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5669 u36 36) u100 100),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2329,Z6740,Z2329,Z2329⟩,⟨(R u63 Z3269 63),Z7569,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4990 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6897 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3566,Z7755,Z3566,Z3566⟩⟩,⟨⟨(R Z719 u70 70),Z5143,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1925,(R Z6030 u70 70),Z1925,Z1925⟩,⟨(R u127 Z2840 127),(R Z7083 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3773⟩,⟨⟨(R u18 Z983 18),(R (R Z5454 u36 36) u100 100),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2131,Z6445,Z2131,Z2131⟩,⟨(R Z3068 u124 124),(R Z7319 u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩,(R Z4596 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27986 ok27986)
