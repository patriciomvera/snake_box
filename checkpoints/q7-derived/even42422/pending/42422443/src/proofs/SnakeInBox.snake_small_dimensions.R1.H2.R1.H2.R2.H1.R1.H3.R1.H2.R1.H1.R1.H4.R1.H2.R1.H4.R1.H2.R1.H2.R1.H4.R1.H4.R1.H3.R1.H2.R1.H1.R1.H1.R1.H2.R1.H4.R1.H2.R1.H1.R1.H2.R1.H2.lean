import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s32668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 891820483057057840) (lf 57349)) (node (lf 417827) (lf 105559559241752) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 129755190755336) (lf 13893165191) (lf 13893165191)) (node (lf 7986913395) (lf 91262015537160) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597722763) (lf 3252619) (lf 8707773033276978577468) (lf 9597722763)) (node (lf 15772115115) (lf 117659019165736) (lf 15772115115) (lf 15772115115)) (node (lf 1744981) (lf 909808494965243924) (lf 1744981) (lf 1744981)) (node (lf 8121131113) (lf 666609713080860684) (lf 8121131113) (lf 8121131113))) (node (node (lf 82814444134824463330082835) (lf 16644595832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 113261912113206) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553096568988) (lf 909832139498405930) (lf 138553096568988) (lf 138553096568988)) (node (lf 2105591) (lf 846758097833033748) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 138548129792016) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 954876377143345230) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642281) (lf 122608700686404) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 945853783786012708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3162451) (lf 1098993765584617520) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 119853210615832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 122604942131212) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 1098969576328445960) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 734172510832263184) (lf 945866979402203210) (lf 9887580933094851559428)) (node (lf 26941189349391) (lf 864783493874843688) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470319253) (lf 105014769303588) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 1062926485121433612) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 1135012670153392192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 119859653066816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 122609103093808) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 7453313349478921994260) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361549) (lf 9150666003643397701648) (lf 10537361549) (lf 10537361549)) (node (lf 12953559197) (lf 981902372954128470) (lf 12953559197) (lf 12953559197)) (node (lf 16040943787) (lf 122608834904134) (lf 16040943787) (lf 16040943787)) (node (lf 3227943) (lf 1098986069003108388) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 909824988243640370) (lf 10000375941)) (node (lf 22542605918217) (lf 783712103512260636) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 1004418175020449804) (lf 16040714443) (lf 16040714443)) (node (lf 136905641320661) (lf 891810587452260360) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731956871) (lf 1080953531236483100) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 1080956277062631464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510272597) (lf 111057050353700) (lf 6510272597) (lf 6510272597)) (node (lf 14020102025499227619436) (lf 828739304229896204) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3691192343) (lf 864770297587499024) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 138552827412566) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 1004411580500721714) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 954855485616750616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 105012755791880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980517101) (lf 115461539561554) (lf 16980517101) (lf 16980517101)) (node (lf 3244337) (lf 828753597881057318) (lf 3244337) (lf 3244337)))) (node (node (node (lf 891803995751956615) (lf 3260777) (lf 8707746009480191049784) (lf 891803995751956615)) (node (lf 57728185999369) (lf 9298113862040845713436) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 122605479002132) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 909830483788398600) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035244958226898321416) (lf 864786790463569966) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11289920813158002606098) (lf 864786792409727022) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696389844702937114) (lf 122606686961702) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249050813) (lf 747678904554389524) (lf 17249050813) (lf 17249050813))) (node (node (lf 3825410069) (lf 9297915697060171284496) (lf 3825410069) (lf 3825410069)) (node (lf 67623924949035) (lf 927847082797678656) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676933) (lf 882810542942093372) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 1098969576328445988) (lf 3375377) (lf 3375377))) (node (node (lf 2214830097) (lf 12885426200) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 103360468844552) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 747674506507681800) (lf 16040911023) (lf 16040911023)) (node (lf 3277117) (lf 846774590507466800) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 1098986069003108400) (lf 90119)) (node (lf 1315073083908046852) (lf 113256140750872) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8486466157489704943750) (lf 134148203995144) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986896979) (lf 101158828146696) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476787339) (lf 3219847) (lf 891820485338775620) (lf 11476787339)) (node (lf 12684976269) (lf 138549740404776) (lf 12684976269) (lf 12684976269)) (node (lf 64327135158341) (lf 1004418175557320724) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950943288) (lf 7231790286609372577804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161191059) (lf 864791194952532022) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 136351656640566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 1098983323848310826) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 945837291111579668) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 8855301925681393827856) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 1080977167783559246) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282196222757368004648) (lf 1098986074036666436) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440927) (lf 882806686598234148) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 7231970451485188653106) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 136347495694360) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315480645) (lf 828739303625916428) (lf 7315480645) (lf 7315480645)) (node (lf 68727597867123) (lf 97859890708488) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86321394720901) (lf 89619862126608) (lf 1062964968028962898) (lf 86321394720901)) (node (lf 61026049810471) (lf 7822347321140702724136) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470204565) (lf 105015306240036) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599003) (lf 882782497342357516) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046450943836164) (lf 117658683703382) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 138551351017536) (lf 35737953558553) (lf 35737953558553)) (node (lf 942115) (lf 6980100144) (lf 942115) (lf 942115)) (node (lf 8658034785) (lf 9002839851673342902292) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813397) (lf 10469212184) (lf 10805813397) (lf 10805813397)) (node (lf 1135012671898730652) (lf 1135024762163822678) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9224444023324234301610) (lf 1098987168514957382) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424553) (lf 115455700910116) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3490145) (lf 9002956961756329164850) (lf 1105927)) (node (lf 31338833174537) (lf 116558702215196) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092016033906830) (lf 1062954524816015372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205973) (lf 1062947375842476040) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13892706443) (lf 11274838056) (lf 13892706443) (lf 13892706443)) (node (lf 35737416622097) (lf 9298239969427482083368) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510272537) (lf 122609640030244) (lf 6510272537) (lf 6510272537)) (node (lf 14020102025498824900668) (lf 7453331359479384997900) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 5838921751) (lf 1116971880478343184) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780456) (lf 16643981408) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876069) (lf 105015306682418) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 8707773011286746021908) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 1080956277062172696) (lf 1564833) (lf 1564833)) (node (lf 141300197728441) (lf 81370235961352) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584211051) (lf 1098993770618060882) (lf 7584211051) (lf 7584211051)) (node (lf 3277107) (lf 909818391173873702) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 8707773031077955321912) (lf 79790579942186610048679940)) (node (lf 1384614) (lf 95668786282536) (lf 1384614) (lf 1384614)) (node (lf 118211795902611) (lf 1004400583371014164) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130775) (lf 909834881834975240) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 12483584058) (lf 9731956877) (lf 9731956877)) (node (lf 133603213598867) (lf 927837187193028654) (lf 133603213598867) (lf 133603213598867)) (node (lf 16846119115) (lf 1004411579695415334) (lf 16846119115) (lf 16846119115)) (node (lf 16980484285) (lf 846758097832935444) (lf 16980484285) (lf 16980484285))) (node (node (lf 1269787) (lf 783705506442493968) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 8855392024062220468288) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274567) (lf 909830485197799484) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 103358119936036) (lf 3522833) (lf 3522833))) (node (node (lf 4362346521) (lf 14630469656) (lf 4362346521) (lf 4362346521)) (node (lf 15369674949) (lf 108864469516296) (lf 15369674949) (lf 15369674949)) (node (lf 62129856946225) (lf 846753699786227720) (lf 62129856946225) (lf 62129856946225)) (node (lf 3440961) (lf 1062947375842476080) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 1062958370958917680) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 116554675683352) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6107553867) (lf 1004384090159480844) (lf 6107553867) (lf 6107553867)) (node (lf 7718199347) (lf 111055640756232) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 3506557) (lf 9002956971651933814852) (lf 13624500363)) (node (lf 12617859212) (lf 9150404808059149271080) (lf 12617859212) (lf 12617859212)) (node (lf 5704818709) (lf 1062954525352886292) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315284664) (lf 9002677717688710758412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 102265520914490) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 117660227125306) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 101161445556272) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 7231925398996240449556) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 954842292282884112) (lf 33537050976269) (lf 33537050976269)) (node (lf 1423205656064114716) (lf 8855401042256591503444) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315742795) (lf 909835982755938374) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 1098979471933243428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 882803390479368242) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 1135043453861691416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 182526178574404) (lf 1004410478438940684) (lf 182526178574404) (lf 182526178574404)) (node (lf 68727329300565) (lf 108856349163528) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 702640716170477700) (lf 548888) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 954855486422417448) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038389123694614) (lf 122608163455012) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846250203) (lf 76972793659404) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 131952334995552) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 117661971955796) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 134148203995184) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 7748479269057321205780) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537312397) (lf 963856087935844376) (lf 10537312397) (lf 10537312397)) (node (lf 516151) (lf 1117012562409160794) (lf 516151) (lf 516151)) (node (lf 7584194661) (lf 111057654505546) (lf 7584194661) (lf 7584194661)) (node (lf 3260715) (lf 801731996492890150) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 7453331383668640809016) (lf 4764803079)) (node (lf 26940786647049) (lf 136349911810076) (lf 26940786647049) (lf 26940786647049)) (node (lf 1974417) (lf 105013292859412) (lf 1974417) (lf 1974417)) (node (lf 1135043461982863572) (lf 891813885987192840) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7600842263877932630150) (lf 92369916264488) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62126769446953) (lf 116559910174766) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120868889) (lf 129755190755364) (lf 8120868889) (lf 8120868889)) (node (lf 16980599021) (lf 9002893890470824935436) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429642887) (lf 92368640737296) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261800) (lf 138555109113976) (lf 136352328261800) (lf 136352328261800)) (node (lf 7047258149) (lf 1098983324385181746) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 1062930883168501780) (lf 3178761) (lf 3178761))) (node (node (lf 1564827) (lf 864786790262095896) (lf 1564827) (lf 1564827)) (node (lf 1153027620231151776) (lf 14965571592) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449731119) (lf 129757338239080) (lf 7449731119) (lf 7449731119)) (node (lf 3424567) (lf 93465468076074) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098951421958) (lf 3457393) (lf 1062950674377801784) (lf 9740061028098951421958)) (node (lf 32438747488267) (lf 783718700582027304) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 1004406080929234964) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 1098987168514752520) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 14631067738) (lf 1543675923) (lf 1543675923)) (node (lf 1089973376418857106) (lf 9150548926545760272430) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407790235) (lf 1099000915765919782) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 747678905225494548) (lf 1056863) (lf 1056863))) (node (node (lf 3959644171) (lf 100065222246416) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393259) (lf 9298122889031309770816) (lf 138001394393259) (lf 138001394393259)) (node (lf 6912794663) (lf 909834883244310596) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 115454224236580) (lf 3277077) (lf 3277077))) (node (node (lf 6510092321) (lf 16912449560) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 111057050353672) (lf 1630279) (lf 1630279)) (node (lf 13577312605488510992432) (lf 1062926485121237000) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3547567) (lf 101162049536048) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1062960569982206000) (lf 1335429)) (node (lf 56628540203047) (lf 117654187327512) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1004393985764278284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 91262686642184) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957195) (lf 3408255) (lf 909835983359918150) (lf 1140957195)) (node (lf 129754989936780) (lf 8855274917277769089064) (lf 129754989936780) (lf 129754989936780)) (node (lf 16443416787) (lf 1099000914557960212) (lf 16443416787) (lf 16443416787)) (node (lf 140754200461496) (lf 846753699786424332) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 15944596496403) (lf 981890282822516800) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418983) (lf 138550948364346) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 122608700391472) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 801722104512135188) (lf 1958079) (lf 1958079))) (node (node (lf 10478020867438799962124) (lf 981863890047156240) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 139101174472891) (lf 1080980466318442580) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846266603) (lf 1004418178912763974) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 1098981670956531748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 7748524321546269409330) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 7895963154052764991516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 909832137485139980) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724918087124272316500) (lf 129749620228104) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154255887) (lf 837759151358033948) (lf 3154255887) (lf 3154255887)) (node (lf 855780147877691534) (lf 8855401018067335692328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999917328870719638) (lf 108864469516324) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 8707664920497642422284) (lf 2072701) (lf 2072701))) (node (node (lf 116558702747780) (lf 702640708586242064) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279021593) (lf 138552693194836) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892547) (lf 882810542271004722) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 7453367392674450538516) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 11274616856) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 1135043453861691488) (lf 1564855) (lf 1564855)) (node (lf 16175177963) (lf 1062972121162809418) (lf 16175177963) (lf 16175177963)) (node (lf 3440943) (lf 91266444820518) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 7305793459875714990136) (lf 13355835527)) (node (lf 57727112224777) (lf 7822257242551085383708) (lf 57727112224777) (lf 57727112224777)) (node (lf 63227623530515) (lf 1004393986301149204) (lf 63227623530515) (lf 63227623530515)) (node (lf 2023543) (lf 1062950674377408520) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854089) (lf 11677319203) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 136351119769646) (lf 1466419) (lf 1466419)) (node (lf 1549304248285167640) (lf 134148203995172) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 17249050869) (lf 945832894541742092) (lf 17249050869) (lf 17249050869))) (node (node (lf 31337759301641) (lf 7895963147455695224848) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624059232307) (lf 864793389479493690) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564549) (lf 945860937456959544) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 828753594659684388) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 1116988373152940056) (lf 1564815) (lf 1564815)) (node (lf 614467) (lf 6375735304) (lf 614467) (lf 614467)) (node (lf 16175194287) (lf 1099008064269221996) (lf 16175194287) (lf 16175194287)) (node (lf 3277113) (lf 7231970447087142141994) (lf 3277113) (lf 3277113)))) (node (node (node (lf 5033271307) (lf 3178869) (lf 8707746011679214305340) (lf 5033271307)) (node (lf 12550791339) (lf 100066832859176) (lf 12550791339) (lf 12550791339)) (node (lf 8043744303020015894674) (lf 891817739512496148) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 115455700910088) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 16107462768) (lf 5570224147) (lf 5570224147)) (node (lf 65424767508531) (lf 9150666020136072118318) (lf 65424767508531) (lf 65424767508531)) (node (lf 16980336797) (lf 882810541734133802) (lf 16980336797) (lf 16980336797)) (node (lf 974959) (lf 765693303735009300) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 117657408552976) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109979) (lf 1135012667535917120) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781927) (lf 1004418178778546244) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 846774590507466788) (lf 3424537) (lf 3424537))) (node (node (lf 105563922071696) (lf 963872580610506776) (lf 105563922071696) (lf 105563922071696)) (node (lf 12027736550504384708614) (lf 6979837960) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194349) (lf 828743699054886920) (lf 16175194349) (lf 16175194349)) (node (lf 3293509) (lf 891816085010481200) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 909834881834975280) (lf 90117)) (node (lf 1368227) (lf 1080969471201902616) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 129749620613128) (lf 15503909063) (lf 15503909063)) (node (lf 8255348851) (lf 93461307228168) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403029131) (lf 3408249) (lf 945859282820808764) (lf 10403029131)) (node (lf 15771984011) (lf 11275075624) (lf 15771984011) (lf 15771984011)) (node (lf 5704933445) (lf 1004413777510744084) (lf 5704933445) (lf 5704933445)) (node (lf 66528306077753) (lf 666609713886167052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 116560447045686) (lf 65424633258023) (lf 65424633258023)) (node (lf 16913219740) (lf 909820589593149482) (lf 16913219740) (lf 16913219740)) (node (lf 2105583) (lf 882786895388868628) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 9150404794865009737744) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 963883576398102606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 1062957277017636932) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 97863514603556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3195219) (lf 129749620686896) (lf 1597579)) (node (lf 100617059377319) (lf 1117012562409111576) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053955576127045770) (lf 860285394758287372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 93461709930504) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 756694357259911184) (lf 1062960569982451786) (lf 86321394720907)) (node (lf 26941189316623) (lf 8855301938875533361192) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416773) (lf 4228251684) (lf 16443416773) (lf 16443416773)) (node (lf 8255135803) (lf 747674510937079820) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980732527781374738436) (lf 113260637192270) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 12885688384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 115461539381296) (lf 843843) (lf 843843)) (node (lf 8658067553) (lf 7748461254658811691028) (lf 8658067553) (lf 8658067553))) (node (node (lf 12684861595) (lf 9298239956233342550032) (lf 12684861595) (lf 12684861595)) (node (lf 16980123837) (lf 9150566962934502342742) (lf 16980123837) (lf 16980123837)) (node (lf 16846250187) (lf 1062958370959122502) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 108858631045156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 8707773027779420438578) (lf 13221601413)) (node (lf 57727112241189) (lf 100066027552796) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197967) (lf 105012756545548) (lf 13893197967) (lf 13893197967)) (node (lf 139104664576213) (lf 909824986230177800) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745239183) (lf 1134996726765027356) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622121) (lf 1116985074618466344) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 122609103093796) (lf 8120885333) (lf 8120885333)) (node (lf 14020102025499227619388) (lf 8707691942095406694412) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5838675991) (lf 963849490866044944) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 14630518874) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 909832140035276850) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 891794097059708948) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 963862685005709336) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288176160) (lf 76972189384712) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16980484325) (lf 115455701016658) (lf 16980484325) (lf 16980484325)) (node (lf 3162419) (lf 7231970444888118886438) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 9002893914660080746552) (lf 13745036271623)) (node (lf 89462576903014139050622984) (lf 963856088607408156) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 102158438020456222074355730) (lf 801722101760671764) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 103361072824328) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035244966473436872716) (lf 1116988376039227438) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 11289920815357025861650) (lf 8855301942174068244526) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14698569931) (lf 1004400584578973734) (lf 14698569931) (lf 14698569931)) (node (lf 16980549869) (lf 81367081975828) (lf 16980549869) (lf 16980549869))) (node (node (lf 2214797321) (lf 95667175669776) (lf 2214797321) (lf 2214797321)) (node (lf 94905178124558541550665754) (lf 9298086860234290741312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547845) (lf 882808887433527356) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 93461709930532) (lf 3408145) (lf 3408145))) (node (node (lf 4362346525) (lf 13825064984) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 107764957872136) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 76969035268104) (lf 16040714415) (lf 16040714415)) (node (lf 3350935) (lf 882803388063301680) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 909835981346619440) (lf 155655)) (node (lf 1315106069458231330) (lf 1117005965339246616) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1630405) (lf 134155384815624) (lf 1630405) (lf 1630405)) (node (lf 7986896947) (lf 103358119837704) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 3391869) (lf 909834883848290372) (lf 13624270987)) (node (lf 15906349227) (lf 7084369471799921393704) (lf 15906349227) (lf 15906349227)) (node (lf 46734814781461) (lf 105013293416468) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554745) (lf 7453151215494289850380) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 100066497658934) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 138550679928886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1098971775352168490) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 81370840170516) (lf 2056431) (lf 2056431))) (node (node (lf 33537051025429) (lf 9150449830861283524624) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 1117005965339394126) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044840) (lf 1098986069003329604) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473695) (lf 909828284765110308) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3539287) (lf 7305793456577180106802) (lf 1089541)) (node (lf 127005875314855) (lf 138546787385368) (lf 127005875314855) (lf 127005875314855)) (node (lf 5033730061) (lf 860290892316508172) (lf 5033730061) (lf 5033730061)) (node (lf 68727329415253) (lf 101158828245000) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731940485) (lf 1134996725959720976) (lf 1098993765584797778) (lf 9731940485)) (node (lf 91276186993368266130636814) (lf 927833888658145320) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1098995421161226388) (lf 105015708942372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980598971) (lf 891789696731316236) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046451145187332) (lf 117654187327555) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524816023607) (lf 119860592590926) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 129755190755376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 7231970434992514236436) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813389) (lf 864776894657298456) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 9150666042126304673878) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 1099000917913403462) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 129749620686884) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1062947375842918450) (lf 1006706695)) (node (lf 57728185999399) (lf 117658213859356) (lf 57728185999399) (lf 57728185999399)) (node (lf 1974479) (lf 1062926485121916940) (lf 1974479) (lf 1974479)) (node (lf 139104664461525) (lf 1098976173398310920) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222791) (lf 819747502097350696) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446959) (lf 100067235512366) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120885273) (lf 12818645028) (lf 8120885273) (lf 8120885273)) (node (lf 139105067245805) (lf 846753702739410956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 85771570872336) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 16912449632) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315726437) (lf 122607492726834) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 9002920916466635718676) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 1116985074618007576) (lf 1826977) (lf 1826977)) (node (lf 869299194305118368) (lf 122605478772744) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584211047) (lf 1098993765584724050) (lf 7584211047) (lf 7584211047)) (node (lf 3309875) (lf 945847188192903206) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9002920936257845018680) (lf 9739988966106397196292)) (node (lf 12349415590) (lf 6862972514117985091624) (lf 12349415590) (lf 12349415590)) (node (lf 133605361361107) (lf 860288693830090772) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130743) (lf 107759119400968) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 12886237248) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 954858784957300782) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698504347) (lf 1004413778718703654) (lf 14698504347) (lf 14698504347)) (node (lf 9445872513900345131196) (lf 882786895388770324) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959660571) (lf 8855220860888101011472) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 963875879816708160) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 891820484734795844) (lf 7047274535) (lf 7047274535)) (node (lf 3391763) (lf 107756703318052) (lf 3391763) (lf 3391763))) (node (node (lf 6509830169) (lf 786456) (lf 6509830169) (lf 6509830169)) (node (lf 14295801989) (lf 108858027065352) (lf 14295801989) (lf 14295801989)) (node (lf 70926084186217) (lf 882782497342062600) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473729) (lf 846777889042399280) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1098987168514752560) (lf 1106053)) (node (lf 1368103) (lf 1080980466318344216) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 105012755988492) (lf 7181295691) (lf 7181295691)) (node (lf 16577896691) (lf 6979616776) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 1062957271447568452) (lf 7453250302387237781643)) (node (lf 15839232170) (lf 7084387486198430908456) (lf 15839232170) (lf 15839232170)) (node (lf 7852433429) (lf 1062930883168428052) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315284664) (lf 747674506507878412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161436819) (lf 1080966176089964602) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 12483035194) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 105015977410608) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 7305712375291212873748) (lf 2023647) (lf 2023647))) (node (node (lf 85835946946058649289785356) (lf 8855391997673941401616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1423205656265465884) (lf 9150548947436481200212) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7315742763) (lf 1004413780866187334) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 882808885621522468) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 8707746006181656166450) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 92369446043676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 182526178574348) (lf 891817738975625228) (lf 182526178574348) (lf 182526178574348)) (node (lf 112434676557187077582389332) (lf 111055640854536) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 105564055535640) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 8855392010868080934952) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116164807) (lf 107764957872164) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 1062926485121531916) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558702747794) (lf 136350381572192) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953443865) (lf 14227865684) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876131) (lf 134155384815664) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 846758100785922068) (lf 17249050873) (lf 17249050873))) (node (node (lf 12684861589) (lf 981870486713761816) (lf 12684861589) (lf 12684861589)) (node (lf 516143) (lf 1135026961187078234) (lf 516143) (lf 516143)) (node (lf 8389533805) (lf 122609103339594) (lf 8389533805) (lf 8389533805)) (node (lf 3309867) (lf 828753594659766310) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 846777891995222072) (lf 2617368583)) (node (lf 57727649128485) (lf 138548935098396) (lf 57727649128485) (lf 57727649128485)) (node (lf 16107815056) (lf 81370236092436) (lf 16107815056) (lf 16107815056)) (node (lf 1117027414004498644) (lf 909828284765110280) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1187857) (lf 1080956280485314600) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 117659421818926) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120967193) (lf 129749620613156) (lf 8120967193) (lf 8120967193)) (node (lf 139105067180221) (lf 891789699013197836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429905047) (lf 6862945479326081286160) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 9150449851752004452406) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 882810542673657912) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 1098959680724336660) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 963865983540641816) (lf 1826971) (lf 1826971)) (node (lf 1153027620231119008) (lf 122606686879752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194347) (lf 134153237332072) (lf 16175194347) (lf 16175194347)) (node (lf 3506487) (lf 1062942977795948586) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061028098951421956) (lf 3482023) (lf 9003074058645175894072) (lf 9740061028098951421956)) (node (lf 10994736881380318601250) (lf 8855220874082240544808) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953375891) (lf 882810540257738772) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 111057654333448) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 786467) (lf 1812111379) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 1080959575597514798) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 93464864096298) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 6789149498030877360148) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 102264245534736) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393243) (lf 9298140903429819285568) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911047) (lf 1004413780731969604) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 6979715108) (lf 3293461) (lf 3293461))) (node (node (lf 10805813393) (lf 864791188308672536) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504854511682) (lf 115461539381256) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13577380161132323242032) (lf 81366276538376) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3178821) (lf 1062950674377408560) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1098989367538040880) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1080981565829988376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 860280996711710732) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 828753594659684360) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 3473791) (lf 945864780378947654) (lf 15944059559941)) (node (lf 15839232140) (lf 7600923341861002149928) (lf 15839232140) (lf 15839232140)) (node (lf 14295916693) (lf 105014500835364) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 882782497342259212) (lf 2056315) (lf 2056315))) (node (node (lf 46730922074131) (lf 105564055797824) (lf 46730922074131) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 113262583201856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 108858027065392) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 6936804515414115024916) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 1080943082923098128) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 1117009263874277460) (lf 12685107357) (lf 12685107357)) (node (lf 15906726091) (lf 108858631045183) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 909834881834975268) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 891810589734125618) (lf 2483200005)) (node (lf 1384489) (lf 756690505747988508) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339945998) (lf 909804096918732812) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798484) (lf 134148203610120) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301739535) (lf 864780749122306076) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260774) (lf 9150548923247225389096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 108858027065380) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084845) (lf 7231952416195958210572) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 756683904919994384) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617518104) (lf 14362083414) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1892515) (lf 882803389875388466) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 7748515297854340235284) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 819747494782369816) (lf 221199) (lf 221199)) (node (lf 1564847) (lf 12818571300) (lf 1564847) (lf 1564847)) (node (lf 16980484331) (lf 1098989372571549770) (lf 16980484331) (lf 16980484331)) (node (lf 3457327) (lf 6936777503711955402790) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 7453367412465659838520) (lf 11208417415)) (node (lf 31339370061833) (lf 864776896805077020) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438020456222141603906) (lf 860280997248581652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 1098979471933243400) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143082815497) (lf 11678277678) (lf 18143082815497) (lf 18143082815497)) (node (lf 32439284424723) (lf 138550143057966) (lf 32439284424723) (lf 32439284424723)) (node (lf 1549304248956272664) (lf 134155384815652) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141304224719037) (lf 1062926485121990668) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1677910025) (lf 756683908678221840) (lf 1677910025) (lf 1677910025)) (node (lf 33539064422427) (lf 9298023806540972556346) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564517) (lf 105015709335608) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 846767993437601828) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 1135002771930857496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 105015306240008) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 1099008059235991647) (lf 16040943823) (lf 16040943823)) (node (lf 3359035) (lf 9002857878166480322602) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885804043) (lf 3277173) (lf 9002893916859104002108) (lf 2885804043)) (node (lf 11745452171) (lf 102265856147496) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 891794096455729172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147509) (lf 129749620686856) (lf 8121147509) (lf 8121147509))) (node (node (lf 3422773267) (lf 16643981347) (lf 3422773267) (lf 3422773267)) (node (lf 31339772698647) (lf 9298239972726016966702) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980287645) (lf 882798991828877354) (lf 16980287645) (lf 16980287645)) (node (lf 909407) (lf 6567806583544469602324) (lf 909407) (lf 909407))) (node (node (lf 14698127515) (lf 9664462864) (lf 14698127515) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 9150666030031676768320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15503777959) (lf 107759119401023) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 882803388063301668) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 927847081589604376) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 12818645000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248952557) (lf 846758097832804360) (lf 17248952557) (lf 17248952557)) (node (lf 3342661) (lf 909830483788398640) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 107759119401008) (lf 155653)) (node (lf 1400995) (lf 1116998268757737496) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 129757338238984) (lf 14430036103) (lf 14430036103)) (node (lf 7852679251) (lf 3221520392) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 3449251) (lf 1062952873401057340) (lf 11476770955)) (node (lf 129204361715851) (lf 131952670539816) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852433491) (lf 945860935041040404) (lf 7852433491) (lf 7852433491)) (node (lf 8121131065) (lf 6789068428839538032652) (lf 8121131065) (lf 8121131065))) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258007) (lf 12214599734) (lf 65424633258007) (lf 65424633258007)) (node (lf 138553096568988) (lf 945860936517435434) (lf 138553096568988) (lf 138553096568988)) (node (lf 2105567) (lf 891794094777827348) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 7822284257551779889168) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 9150548944137946316878) (lf 1548349) (lf 1548349)) (node (lf 108807751488355205487820840) (lf 1062957271447494724) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 1098976173398310948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3277139) (lf 134148204068912) (lf 1335443)) (node (lf 96218610196615) (lf 1135026961187029016) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173196812426) (lf 801717705861644300) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224480056519836713138) (lf 828755793682972680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940491) (lf 10939924496) (lf 1098989367538286666) (lf 9731940491)) (node (lf 61026184060967) (lf 9150449844055423057960) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295802005) (lf 12818186276) (lf 14295802005) (lf 14295802005)) (node (lf 16980599027) (lf 801717702841729036) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046451145187346) (lf 1135020366734786638) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515577) (lf 131954281152576) (lf 1515577) (lf 1515577)) (node (lf 843811) (lf 122609640030256) (lf 843811) (lf 843811)) (node (lf 8658067521) (lf 828743702276407316) (lf 8658067521) (lf 8658067521))) (node (node (lf 88521223348365) (lf 756690501989793816) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472861) (lf 1080981565830070358) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846250155) (lf 1062972120894373958) (lf 16846250155) (lf 16846250155)) (node (lf 3326247) (lf 111057654333476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 9002920932959310135346) (lf 13221666949)) (node (lf 26940786663433) (lf 102265050841116) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 76972794044428) (lf 16040714439) (lf 16040714439)) (node (lf 139104933028069) (lf 945853783786012680) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892722831) (lf 783718705078321192) (lf 13892722831) (lf 13892722831)) (node (lf 26941189333009) (lf 1134999473396383784) (lf 26941189333009) (lf 26941189333009)) (node (lf 5839167513) (lf 115461539381284) (lf 5839167513) (lf 5839167513)) (node (lf 14020102025499227553852) (lf 9002839847275296391180) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 3691175955) (lf 79171279847440) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184553) (lf 136354072559706) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990819) (lf 909824987639660594) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 9002902902068126203924) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 981877083783626776) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268019740704) (lf 122604941836296) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135039063399416036) (lf 122609640210514) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195187) (lf 846767996390572070) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 8707755016679445807160) (lf 13745036271621)) (node (lf 12349415590) (lf 981870487116922908) (lf 12349415590) (lf 12349415590)) (node (lf 120410953392339) (lf 860285395295158292) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 1062952873400696840) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035244966473436872712) (lf 12214255651) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 102816619585683) (lf 9150449847353957941294) (lf 102816619585683) (lf 102816619585683)) (node (lf 16846119123) (lf 860288695038050342) (lf 16846119123) (lf 16846119123)) (node (lf 139104664527037) (lf 801722100888141844) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825410057) (lf 7084333429808762830864) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550600218) (lf 7896161332227578953792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134156258156740) (lf 891816086688284732) (lf 134156258156740) (lf 134156258156740)) (node (lf 3457297) (lf 97859890708516) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 14227767320) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 107758515421192) (lf 1613893) (lf 1613893)) (node (lf 8855513644349823500462) (lf 801717702841434120) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375425) (lf 945853783786012720) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 945864778902454320) (lf 155659)) (node (lf 10773348921001831055364) (lf 1135020364117164056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1622212) (lf 860268902083624972) (lf 1622212) (lf 1622212)) (node (lf 8255332435) (lf 107756703219720) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476885643) (lf 3416479) (lf 9002920942854914785348) (lf 11476885643)) (node (lf 15906201741) (lf 7896026211044618059816) (lf 15906201741) (lf 15906201741)) (node (lf 64327135158293) (lf 81370840555540) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283577) (lf 666609717644263436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 1080963977066709046) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 105565599039546) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 105015306240048) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 1062930883168043028) (lf 2056415) (lf 2056415))) (node (node (lf 33537051025421) (lf 927820694518611984) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311901) (lf 1135020364117311566) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860028456) (lf 1099000917779185732) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490079) (lf 101162049536036) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3178841) (lf 7453367409167124955186) (lf 872488965)) (node (lf 100617059360903) (lf 1117024657037197336) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480589) (lf 882810539720867852) (lf 7315480589) (lf 7315480589)) (node (lf 68727597867109) (lf 103358119936008) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537279629) (lf 92369915805720) (lf 1099008059235991656) (lf 10537279629)) (node (lf 91277957943850287122169894) (lf 7896161319033439420456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 101161445556260) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 909804095509233676) (lf 16846315739) (lf 16846315739))) (node (node (lf 117108525670547) (lf 1080981569252753494) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772715033) (lf 13825212494) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 129757338239024) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 7305757411287486660628) (lf 8657969249) (lf 8657969249))) (node (node (lf 12684894365) (lf 927827290380009496) (lf 12684894365) (lf 12684894365)) (node (lf 532543) (lf 9298276023513268551766) (lf 532543) (lf 532543)) (node (lf 68727060930667) (lf 1004418179181199434) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195179) (lf 134148204068900) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1098976173398753330) (lf 1543577607)) (node (lf 57727112241161) (lf 10469769244) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695889) (lf 1098983321835044876) (lf 1695889) (lf 1695889)) (node (lf 9298276040563618513108) (lf 846777889042399240) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892706439) (lf 864783498371137576) (lf 13892706439) (lf 13892706439)) (node (lf 62125695688721) (lf 102266258800686) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120967253) (lf 6980100132) (lf 8120967253) (lf 8120967253)) (node (lf 16980599029) (lf 8707709956493916209164) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642899) (lf 702640713149677584) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475176) (lf 136355548954736) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 1062954527366152242) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 945837292588253204) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 1134999473395925016) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151800) (lf 12818087944) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584211023) (lf 129755190755432) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 846770192460939306) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 945857083797553208) (lf 9740061023700435124228)) (node (lf 1507497) (lf 7084333443002902364200) (lf 1507497) (lf 1507497)) (node (lf 120410819158163) (lf 828743701672427540) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 1062957271447273480) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170764) (lf 14227767331) (lf 87970662170764) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 8855392014166615818286) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16846119067) (lf 1004418176765280294) (lf 16846119067) (lf 16846119067)) (node (lf 1056891) (lf 81370840072212) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 9150368766067990708240) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 8855401031261475225664) (lf 138001394393267) (lf 138001394393267)) (node (lf 7449927751) (lf 1004411581708681284) (lf 7449927751) (lf 7449927751)) (node (lf 3178773) (lf 108856349163556) (lf 3178773) (lf 3178773))) (node (node (lf 4362346513) (lf 16107044888) (lf 4362346513) (lf 4362346513)) (node (lf 15369543813) (lf 122608834625544) (lf 15369543813) (lf 15369543813)) (node (lf 62129722695729) (lf 909804095508938760) (lf 62129722695729) (lf 62129722695729)) (node (lf 3506497) (lf 882806686598234160) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 945866977925742640) (lf 1138821)) (node (lf 30239724216359) (lf 1117009263874179096) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302214667) (lf 76972189581324) (lf 5302214667) (lf 5302214667)) (node (lf 16846332147) (lf 129749620129800) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 3359103) (lf 1098986069003403332) (lf 1155085)) (node (lf 15839084684) (lf 7896044225443127574568) (lf 15839084684) (lf 15839084684)) (node (lf 64327135043605) (lf 1062972117538930708) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437688) (lf 76969035464716) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7748434236364146507923) (lf 927847087293972544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 131953878499386) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 107764957872176) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 7453286327881157722132) (lf 2023615) (lf 2023615))) (node (node (lf 10477894764999764770828) (lf 963849491537641488) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559227) (lf 9298122900026426048596) (lf 12953559227) (lf 12953559227)) (node (lf 7181262891) (lf 945864786217418822) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 909830483788398628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 9002893911361545863218) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 7084306414808068325404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 182526178525196) (lf 891789698409218060) (lf 182526178525196) (lf 182526178525196)) (node (lf 13724936103172250681444) (lf 115454224236552) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973579) (lf 756694358065217564) (lf 1140973579) (lf 1140973579)) (node (lf 96218744414351) (lf 9150539916047970631720) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 107758515421220) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 1098955282677366796) (lf 16846119099) (lf 16846119099))) (node (node (lf 116558232961156) (lf 138549404860512) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023593) (lf 131955623329876) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 860288695843356722) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 8707709960891962720276) (lf 17249050865) (lf 17249050865))) (node (node (lf 12684861581) (lf 85768349646872) (lf 12684861581) (lf 12684861581)) (node (lf 1581247) (lf 1117024657037197408) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314408036) (lf 1062960575552520266) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326251) (lf 846767993437683750) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 8707709980683172020280) (lf 4765048839)) (node (lf 31338833158153) (lf 7084369465202851627036) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 122605478903828) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980628) (lf 945857082320945160) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9346855575561) (lf 1116985077504344104) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446929) (lf 11677728814) (lf 62126769446929) (lf 62126769446929)) (node (lf 1549304248956272724) (lf 129757338239012) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980598973) (lf 909804097522712588) (lf 16980598973) (lf 16980598973))) (node (node (lf 963870385950048390) (lf 7084306408210998558736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 954863183003811894) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 882806688410271800) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 9003074038853966594068) (lf 3227913) (lf 3227913))) (node (node (lf 1237135) (lf 95663954444312) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 105014769303560) (lf 565315) (lf 565315)) (node (lf 16175194343) (lf 134148204068959) (lf 16175194343) (lf 16175194343)) (node (lf 3522871) (lf 6936777505910978658346) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3506545) (lf 7453367414664683094076) (lf 1138699)) (node (lf 10994736874783047434250) (lf 9150368779262130241576) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 882786897200971796) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 1062960569982205960) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 1335392) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 1116988373153349678) (lf 1499191) (lf 1499191)) (node (lf 16980336853) (lf 860285396771553322) (lf 16980336853) (lf 16980336853)) (node (lf 1007727) (lf 6936723450620822208532) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 105562780467216) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 1080969471202164800) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 945863686705791044) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 129749620228132) (lf 3326229) (lf 3326229))) (node (node (lf 12953329821) (lf 1116992771199516696) (lf 12953329821) (lf 12953329821)) (node (lf 12027664488512300269574) (lf 115455096930312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323209264) (lf 81367081844744) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3195205) (lf 1098979471933243440) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 115455700910128) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 1117010363385823256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129207314768011) (lf 105012756086796) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880243) (lf 846767993437601800) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957189) (lf 3506559) (lf 1062958370959196230) (lf 1140957189)) (node (lf 1433647) (lf 7822284270745919422504) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 91265840758820) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615731) (lf 909804095509135372) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496389) (lf 1080969474624847936) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 116561118134336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 122608834625584) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 7231952420594004721684) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 1116971880478933008) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091067) (lf 1135023662652194900) (lf 16980091067) (lf 16980091067)) (node (lf 15906726059) (lf 108864469794886) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 107759119400996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 9002902918560800620594) (lf 4630683653)) (node (lf 26940786663461) (lf 9150341751067296202780) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322920488879339913230) (lf 945860934504169484) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250566740) (lf 846774590507466760) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301985295) (lf 927831143905607708) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 9298122875837170237480) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553853078) (lf 122608834625572) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558125) (lf 7453313345080875483148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910035) (lf 783705503086870544) (lf 1677910035) (lf 1677910035)) (node (lf 11511308765289750265880) (lf 131955757547606) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990891) (lf 1004410480989077554) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 882786897804951572) (lf 17248952513) (lf 17248952513))) (node (node (lf 188431) (lf 864783491727163416) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 107764958093380) (lf 1581121) (lf 1581121)) (node (lf 139104396091621) (lf 1098989367538212938) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 7231925408891845099558) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 7748515317645549535288) (lf 13355901063)) (node (lf 57728186064937) (lf 7822347314543632957468) (lf 57728186064937) (lf 57728186064937)) (node (lf 102157552558725185994768402) (lf 1004396185324437524) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 882808885621522440) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175837705) (lf 11677491246) (lf 26939175837705) (lf 26939175837705)) (node (lf 63225878470707) (lf 837765194645454894) (lf 63225878470707) (lf 63225878470707)) (node (lf 1794139) (lf 1004396186532397094) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 1098955282677825548) (lf 17249050861) (lf 17249050861))) (node (node (lf 31337759285257) (lf 8855193839290336739344) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232299) (lf 927843784262795322) (lf 67624059232299) (lf 67624059232299)) (node (lf 6778560549) (lf 101162049855544) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 91266444738596) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 12214255640) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 122607492284424) (lf 1614019) (lf 1614019)) (node (lf 16040943791) (lf 666609712007053320) (lf 16040943791) (lf 16040943791)) (node (lf 3506491) (lf 882798992432857130) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885902347) (lf 3309941) (lf 891816087292264508) (lf 2885902347)) (node (lf 15772016811) (lf 105564391079976) (lf 15772016811) (lf 15772016811)) (node (lf 8929206032956583854226) (lf 1004411578487455764) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440295481) (lf 134148204068872) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570256915) (lf 16644333688) (lf 5570256915) (lf 5570256915)) (node (lf 65424767508519) (lf 102266795671606) (lf 65424767508519) (lf 65424767508519)) (node (lf 16913219796) (lf 891817740988891178) (lf 16913219796) (lf 16913219796)) (node (lf 115457138689183988937637950) (lf 765693307493105684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 131951059927056) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 9298239982621621616704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108016365720617126) (lf 107764958167108) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391773) (lf 891810587452260388) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 963875879145439256) (lf 319523) (lf 319523)) (node (lf 14430101703) (lf 6980100104) (lf 14430101703) (lf 14430101703)) (node (lf 140753663541484) (lf 81370839941128) (lf 140753663541484) (lf 140753663541484)) (node (lf 3162439) (lf 103361072824368) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 1062957271447273520) (lf 286725)) (node (lf 1466531) (lf 1135012667535654936) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 134153237331976) (lf 15503777927) (lf 15503777927)) (node (lf 7852679219) (lf 97859890610184) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 3187075) (lf 1098981670956892220) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 136350717116456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933397) (lf 945837291984273428) (lf 5704933397) (lf 5704933397)) (node (lf 8121032761) (lf 6936642381429482881036) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 131953610063926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16913170588) (lf 105014769811498) (lf 16913170588) (lf 16913170588)) (node (lf 2105535) (lf 909808493555744788) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 864770299735310352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 981897974907617358) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282160193960349040680) (lf 1062972120760156228) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408159) (lf 846777889042399268) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3293523) (lf 1099008059235991600) (lf 1597587)) (node (lf 127005338443943) (lf 131948912312344) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 1004400582834143244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 93465468026888) (lf 2007157) (lf 2007157))) (node (node (lf 10537246859) (lf 864780748316999696) (lf 9003074068540780544074) (lf 10537246859)) (node (lf 25841409253391) (lf 9298023796645367906344) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443416725) (lf 6375735332) (lf 16443416725) (lf 16443416725)) (node (lf 16980599019) (lf 828739301008605196) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981044251920580612) (lf 1080980469741125716) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 136352327729216) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 12818645040) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 8707691946493453205524) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638229) (lf 783712100156669976) (lf 103914654638229) (lf 103914654638229)) (node (lf 16980091037) (lf 1117010363385905238) (lf 16980091037) (lf 16980091037)) (node (lf 15772246187) (lf 1098987173548294214) (lf 15772246187) (lf 15772246187)) (node (lf 3375401) (lf 1062960569982205988) (lf 3375401) (lf 3375401)))) (node (node (node (lf 107762072780933) (lf 3473761) (lf 945853785262669874) (lf 107762072780933)) (node (lf 57727649128487) (lf 105563585773596) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165199) (lf 122604942589964) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028053) (lf 97863514603528) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745222795) (lf 11274616867) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688745) (lf 9150666016837537234984) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967255) (lf 115455096930340) (lf 8120967255) (lf 8120967255)) (node (lf 14020088513050675347516) (lf 7231970430594467725324) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838659603) (lf 1080943082922508304) (lf 5838659603) (lf 5838659603)) (node (lf 105565532897448) (lf 16107044960) (lf 105565532897448) (lf 105565532897448)) (node (lf 8929278100447367282850) (lf 945860937054306354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 909808495569223700) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 92365419511832) (lf 1319055) (lf 1319055)) (node (lf 106115557171361) (lf 105013292728328) (lf 106115557171361) (lf 106115557171361)) (node (lf 1957999) (lf 1062964968028889170) (lf 1957999) (lf 1957999)) (node (lf 3227955) (lf 882796793409601574) (lf 3227955) (lf 3227955)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 909828286778523704) (lf 22541666230281)) (node (lf 12349415590) (lf 1080949679992864796) (lf 12349415590) (lf 12349415590)) (node (lf 133605092925651) (lf 801722103908155412) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 1098981670956531720) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035244966473436856328) (lf 12214362166) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 133603213631667) (lf 9298023799943902789678) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698569883) (lf 1004410480183771174) (lf 14698569883) (lf 14698569883)) (node (lf 16980549821) (lf 828743699055018004) (lf 16980549821) (lf 16980549821))) (node (node (lf 84626873552489231146975240) (lf 7822203192758487072784) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124557991190806554) (lf 954868680561950784) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892455) (lf 1004411581171810364) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 101158828245028) (lf 3490065) (lf 3490065))) (node (node (lf 2214797329) (lf 14362001432) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 122608700391432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974385) (lf 828739301008310280) (lf 1974385) (lf 1974385)) (node (lf 3408193) (lf 97863514603568) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 108858631045168) (lf 286739)) (node (lf 10773348921001831055364) (lf 963886874261880856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 666609717040283660) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 108856349065224) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624369291) (lf 3473789) (lf 945863680867319876) (lf 13624369291)) (node (lf 15906349197) (lf 819747497601056808) (lf 15906349197) (lf 15906349197)) (node (lf 7852433477) (lf 122605479460884) (lf 7852433477) (lf 7852433477)) (node (lf 140754200477940) (lf 8707529812508821061644) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013756563) (lf 864793393975787578) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 116560715481146) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 105015708942384) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 1098959680723877908) (lf 2056383) (lf 2056383))) (node (node (lf 33537319477269) (lf 7896161305839299887120) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423205656265465914) (lf 963886874932985940) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1925227) (lf 909835989198389318) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 1062950674377408548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 7748515314347014651954) (lf 1409359877)) (node (lf 127005875364007) (lf 1135039055815114776) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315431437) (lf 882782499154460684) (lf 7315431437) (lf 7315431437)) (node (lf 68727597867093) (lf 107756703318024) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246853) (lf 286744) (lf 10537246853) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 8043735271623384268840) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151175) (lf 105015977410596) (lf 5839151175) (lf 5839151175)) (node (lf 16846315707) (lf 945832893065068556) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108525670533) (lf 1080983768276009050) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136297) (lf 136353267253326) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 134153237332016) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 7453331363877431509012) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 954848888546885656) (lf 103914386137229) (lf 103914386137229)) (node (lf 516155) (lf 1080983764853325914) (lf 516155) (lf 516155)) (node (lf 68727060930661) (lf 111063493050442) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 765703199339659302) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 7231970454783723536440) (lf 2617319431)) (node (lf 31339370061861) (lf 131951865233436) (lf 31339370061861) (lf 31339370061861)) (node (lf 16174932113) (lf 1098955282677751820) (lf 16174932113) (lf 16174932113)) (node (lf 1135043461982863588) (lf 882806686598234120) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892968591) (lf 963862690173468712) (lf 13892968591) (lf 13892968591)) (node (lf 35737416572945) (lf 105564793733166) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510256153) (lf 14966128676) (lf 6510256153) (lf 6510256153)) (node (lf 139105067245757) (lf 882782499758440460) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 6420223621556246741008) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780456) (lf 138554572243056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047258181) (lf 1062947375842844722) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 9002956945263654748180) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 11677319192) (lf 1269903) (lf 1269903)) (node (lf 9445602264933595545760) (lf 6375637000) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584210991) (lf 129749620686943) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 891806189405732906) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098481635332) (lf 3408241) (lf 9002956965054864048184) (lf 9740061028098481635332)) (node (lf 1400875) (lf 7822203205952626606120) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 860290892853379092) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880247) (lf 108858631045128) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 14227767363) (lf 1204243) (lf 1204243)) (node (lf 1089971177395601554) (lf 963865984212058158) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 1062972118746890278) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 1098959680723779604) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 9297942718657935556624) (lf 3959644179) (lf 3959644179)) (node (lf 103916399583387) (lf 9150548936441364922432) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986798663) (lf 909834889686761540) (lf 7986798663) (lf 7986798663)) (node (lf 3195157) (lf 111055640854564) (lf 3195157) (lf 3195157))) (node (node (lf 6509830161) (lf 16643981336) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276495052932) (lf 111063492804616) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13577380161132323242088) (lf 76972793364488) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522881) (lf 909828284765110320) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 111057654333488) (lf 1204357)) (node (lf 30239724199943) (lf 1135023662652096536) (lf 30239724199943) (lf 30239724199943)) (node (lf 7181393995) (lf 122604942032908) (lf 7181393995) (lf 7181393995)) (node (lf 16443662547) (lf 134148203511816) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559947) (lf 3383707) (lf 9003074065242245660740) (lf 15944059559947)) (node (lf 129754989936780) (lf 837761896110571560) (lf 129754989936780) (lf 129754989936780)) (node (lf 14295916741) (lf 1098983322371915796) (lf 14295916741) (lf 14295916741)) (node (lf 140754200477880) (lf 828739301008506892) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1220629) (lf 963875884313002048) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 136351925076026) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922144) (lf 107758515421232) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958111) (lf 7748434233061047418900) (lf 1958111) (lf 1958111))) (node (node (lf 10478020867438799962132) (lf 9150548910053085855760) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115557187741) (lf 981901273442500692) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040960235) (lf 945864779774967878) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 103361072824356) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 7453376416366379712562) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 7822176177757792567324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 1004411577950584844) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681428) (lf 6979715080) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1140973575) (lf 10940022812) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971431) (lf 963862685677174824) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951430) (lf 122608700391460) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298289549712696230074) (lf 801717706465624076) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954848892909928580) (lf 1117024659922944112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023577) (lf 136353669906516) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 882803388063408178) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 9002857866071852417044) (lf 17249050817) (lf 17249050817))) (node (node (lf 6936696433977169445004) (lf 783718697226534936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564859) (lf 1135039055815114848) (lf 1564859) (lf 1564859)) (node (lf 139104396091627) (lf 1062960569982378058) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 882796790993518630) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 9002857885863061717048) (lf 11208351879)) (node (lf 57728185999397) (lf 7822239228152575868956) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 747678908379611156) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982748884) (lf 101162049536008) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 26939175854093) (lf 1134999476013858856) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124835161333678120) (lf 131953073193006) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1549291054145634328) (lf 134153237332004) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304224719085) (lf 9002920912068589207564) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1677910037) (lf 7822176171160722800656) (lf 1677910037) (lf 1677910037)) (node (lf 33539064487963) (lf 981884780768084022) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315693605) (lf 891817741928415288) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 91262686642212) (lf 3260681) (lf 3260681))) (node (node (lf 1564823) (lf 1080959575597105176) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 12818186248) (lf 581699) (lf 581699)) (node (lf 16175194319) (lf 134155384815720) (lf 16175194319) (lf 16175194319)) (node (lf 3178809) (lf 7231925411090868355114) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2885787659) (lf 3539313) (lf 882808888037507132) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 9297942731852075089960) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 1004410478975811604) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 1098989367538040840) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 786499) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 1135002771931267118) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698586269) (lf 860288695306485802) (lf 14698586269) (lf 14698586269)) (node (lf 1007711) (lf 747678908983590932) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 116557896908816) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 1116998268757999680) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781959) (lf 945863680263340100) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 134148203610148) (lf 3408153) (lf 3408153))) (node (node (lf 12953329809) (lf 864793387331960856) (lf 12953329809) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 122609640030216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132188991536) (lf 801722100888010760) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3260741) (lf 882808885621522480) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1062964968028782640) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1135024762163740696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 76972189679628) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 91266444738568) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946296333) (lf 3539327) (lf 1098987168515031110) (lf 1946296333)) (node (lf 26941189349415) (lf 7896071247040891846696) (lf 26941189349415) (lf 26941189349415)) (node (lf 117112149942421) (lf 122606686879780) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 76972793561100) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 1116998271643877440) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 117660629778496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 111057050353712) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 7305739396888977145876) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361557) (lf 1134986279256850448) (lf 10537361557) (lf 10537361557)) (node (lf 139100906021021) (lf 9150666041026793046100) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943819) (lf 108858631249990) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 1062957271447273508) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 7748542335944778924082) (lf 4630814725)) (node (lf 31338833174565) (lf 95667980976156) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893198023) (lf 945832893937762316) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 882803388063301640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 89620667432988) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 981877084186689576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 111063492804644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 7748461250260765179916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910023) (lf 9663873040) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719529) (lf 136353804124246) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925315) (lf 891817741525762098) (lf 1925315) (lf 1925315)) (node (lf 1157563659344281792) (lf 8707745989688981749780) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 778255) (lf 927833887449874456) (lf 778255) (lf 778255)) (node (lf 35738222010417) (lf 12818645087) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175177957) (lf 1099000918181838922) (lf 16175177957) (lf 16175177957)) (node (lf 3522863) (lf 7231952430489609371686) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 882806689014251576) (lf 13356032135)) (node (lf 57727649128457) (lf 927827291588378652) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438002440724053245970) (lf 105013292957716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896951) (lf 891816085010481160) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035172900632860393480) (lf 864786796906020910) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289668611578869858322) (lf 7822284274044454305838) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12765696389844703002650) (lf 105014500917286) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304224653501) (lf 9003074034455920082956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677893641) (lf 9150341744470226436112) (lf 1677893641) (lf 1677893641)) (node (lf 32439015923739) (lf 9298113878533520130106) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443613413) (lf 1098983324787834936) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 1062940778772611108) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 12482723864) (lf 2214830105) (lf 2214830105)) (node (lf 1630403) (lf 105015708942344) (lf 1630403) (lf 1630403)) (node (lf 16040911055) (lf 76968229961736) (lf 16040911055) (lf 16040911055)) (node (lf 3522875) (lf 891806191687614506) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033517067) (lf 3342709) (lf 909830485801779260) (lf 5033517067)) (node (lf 12550758539) (lf 116559507521576) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 909832138022010900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658034805) (lf 1099008059235991560) (lf 8658034805) (lf 8658034805))) (node (node (lf 5570453523) (lf 16643981379) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508503) (lf 105565330604086) (lf 65424767508503) (lf 65424767508503)) (node (lf 14631469212) (lf 1004411579963850794) (lf 14631469212) (lf 14631469212)) (node (lf 2105595) (lf 828743699055116308) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 136349106503696) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 9298276011418640646208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642341) (lf 107759119622212) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440925) (lf 909824986230177828) (lf 3440925) (lf 3440925))) (node (node (lf 352291) (lf 981890277923356696) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 14966128648) (lf 15503843527) (lf 15503843527)) (node (lf 1990771) (lf 1098959680723648520) (lf 1990771) (lf 1990771)) (node (lf 3211591) (lf 1062952873400696880) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p32668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c687882e0a3b3123c8ec51df8bb217f28eec27906f5476e0bc81b6a3b300cc8ebc63907ce460443e51d581ea46ca7b0c2d3058a2d3409c8ad899373d647b0834d1936327c7ac89ef06a2474c099849b221343fc7afcb3f09922d223d3d14f0f4d326e5a88f5b0d7e3d7c64d8ee106a2474c528819107163a4c58b83d1051a070c8848502a3a707d486351d18ee621f28e7c5790d2147362b083ee8b6f16dc2de8546a397017c20651c980be15ec20451c78196031c01443e787aa0f9a79dc4850926123c79d447b87c611ea8e2c1e3070e470e0b58196a3831254246908ea37f079442681970f071fc43c1445782e61a8c22b84de95171aac1be44c389a213342618a1893e717542e98546937727cc54589bd065626ea545c33706622a2a4f9c339065e0cd44f94ed7885210bc76b51bd87aa00f408c83e705c245843f950919e82121c84851b387aa00f409387b707cd11ee311847a95232a448d951bb82ee029c0db51b98e6a170437551b78a2619c420184bca0434024787848b204111ee089847aa36b103421f840886ff0edc1bf4b538b2601dc295827510b21ed63f187b495232d4c199832915212d4e552832d16a546ce4fa89cb064e28128d8c10908f946be288851308ed46b62bc85750e350b8610082e095cb0b3457251ab87c6042423d51a98d560dfa897c735225d469e39b83cea34b0f8c23d51a38ad201442c4806f2343218c3acc83f0eb1467e05c82b087030edc1c0519d876e1aac1c042bf87760afa8cdc3b503ea0f2a8ccc54f0b11465e15d91958bc217742a344d9895e13628c9c1ff00ee09da8c8c40d088a10228c7c54f07cd463677f815f1c55462e8c5918d15fe0cdc584518d86520cc4593518b93de277419589e0a3131c843615187876e185430c8382a30b0edc30a861906f9460e0ff807f04ed460641f87f8a2ff03dc01d848d2202430e87d81268ee720fc3b948538abe1b9432747b78ff61dd63f187748f5f14d429b86b68f4314bc29886b68ecb15ec861414583de1cb428485cf076602e41a98841108e225c43987850f6e22543b2887122fa0ac407180e50be617d4137856b009e01dc01685930a9609dc3d987af107e22043a588530f4200442958221028a197c0e086fd02d21a6c1c0517d8b9e0ecc16680b9055d21be445888d10dd45ee1d291798e6e431a8bbc725078145d6284872d0a2d45ce0fb90c6a16f02b405390b700ae00a28b8c5530062442a8b7c7ab0f2145b6303849301ea049c17091610ed945ae8a287330e3545a61ef85150a2610228b3c15f0926049a8b2c07f04e9458e13d827d0849458644387c2a2bf057c7814965858e0b444b24fa19f42156c2ab90969f433e7c2a98fa0a2bb044c23f430987620c228adc7530fe944ce1d69132a2b30f7c02c80cf0811455e18690c2a2ab13042648a16a2a7021c21051518a26432c014817503b5453e44b87b6a29b057c77182411de1452e2848517032a45264219147911a1df2404c809102d451635386a50a8d08d61018234a287021c21150c38406430a8a0c3b50e760d041e9513f876a0f4a89ec1bb01c544ee2e782c70be944e60438424a26f14240f891330a2e1fb4424c84b109144d61d186eaa26707c41e25131876e1acc897c5d30e3544b628883b70d6a1c6a895c62302260bba894c0c3224f07dc07651258c26151c3338652a247125407a8128841f154410751218ae201541fc511f84824476106911b80da44663c9875391121d4a88bc041026144560c4850589ba1ae42825113808206bc098469983f61e4410746958d321c0434a511184b20832887c7430fe54436129820c842307ec01b8210a21707ec10848679102219a884c6b50701441e35f863aa20b19d40a9831e8a87150c29883eea207123407b8128a203156c10850ff8cea054c25d50fd825243ee3cb877190d61dc287cc1c7038a0afc38883208273176415f41338272005c09950f587c243d287bd0f3026143d62d3809108451e96359837c800f001c00287a4a1e7041408181daa1e31f0c4438878a1df0eec15e50ed8a2a178c22450b78336069405381db0206080c05880290336069485b50eb80ba00a2834c20720d143a642d85888f4b181c170474f8e9e1e92402c83f100921b637e85f5112a202644b886c8ffb221c40447438e861ff2873c6810b1143763fe888710b5204e4398812904b0f7486e47ab910e1eaa3a4c749104943962b483f690bb16243a2c74510b9438e2c485210c651f263a487c88fff1d143ff4fcf88163f3a870c40b1d551f163408eb48f3f1e7c44487c4a1bf22243cf50dd8ac612a41f742b987760ae286dc79f11121eb23cec8870f391f5e3ce88870fad43663e390d791021eba86ac56b0b11434e0f5850900ce145c868c0e7219f211c866c8730ec9432e0a68151005143260a7814b0051431e1da83d0a18b02e416480e4a187017c11b43c3875a0f0a860c10705dd195e383870304f60af2328c6570a62194285fc4cf099a130450e5069820e1864177505ba17e41a4217905aa17f10b42159060a0eb10bc83a50bd861a0d2a106c1fb04190b9e101853705ce08e285dc7070dfe05e41bf50b980ae42de02d81daa16b0b2c16a896ca167010c1f74e81808204da6eed0b11bba00b40188e809bbb42c46f980371bb942c601780350076377a857c1f10781) (ReplayFast.packedGroup 6 0x448c448912f9092145a891c6c30aa61b120a2c3b7028942de02090b6a23f0f848da4b5383fe2d4a871c54d21c544361dd9196a20f08048b6510183ca452a87cc031223d424679d9090a1cb00bc8b350c58ab6441a857c3ad226d2a461db91dc88af142c22b49bb8066463a4b2c6a7225d227e1d9919e913b26ec548489b85a6259244cc3ad22ed225e0fd917e912b16548b2488d87c2458a445c1c921f122261eb90e4910f00ec88048818ab6442a107c1fb041d21ce01e91229097199c347483f8aa2443216fc20105bd08260fd8208878b0eb41e242af87660aba139c1ff04e509de0ff827684eb07fc13a441987b2106241ec1ed2189145e284851687e70f5c1f943f987ae0fe2185c3b1061508860fe8220843b07f410e421f83fa087a10dc1fd04350ac61d982b085570ecc155430787620c1a159c3b305650ab61d982ac841707ec10542e384020b8a3f8c3ad215d0f061d683c088bf0f6c22f43f587ae0fd21fbc3d707ed0fee1eb83fa88b70f6c22d446387b6118a22ec3db08b9138628584e08877143c21d47858fe21e123f7c7f10fdd1f7e3f887de8fab1fc43ea47bf8fe21efa3b4c7f10ed1070642581c08f03212c3c0481d909620723f1c84b10791d9e425876680231f8c008479b8fc61e6a3adc7e30eb51f363f187cc8e9720fc3a54833907e20ca3afc83f0ebd209e41f882690e321cc438481b90e6206a3ddc8730f750406446810090f722344454839911a20e2408c88d1021214644b88508e9b225c3a64837912e20da40bc897102d1f6e44b87da8f9f225c3e7486b90d621ea418c86b10611f8643587e08fb321ac3ec480b9102202a3e0c8810f811d76440875c905f2224417478f910e1e3a3a0c8870e81208644388208dfb226c37e4859913e1bf242bc8990df9215644e86fc90a3225437e452b90aa14aa427c8510a551e3e427852a8f1b2164295478b90ae14aa0e0c78d03811e263c581c08f0b1e3c0e0476b8f1207023a6c785038104063b5810080231d34008474b8e9600423a3c74700211d063a08010a307011425283ee86cf0ebc1b34363875e0d8a1b2c3af06c912c628684b0887b143c21e446187b611828bdc3dd23992a2e1db8a8aa2bb0ed48d350b387ba42ca8abc3b72351454e1f191b0a28715ec8ab513983de45d2899c731226544ae2ca9182a2430f848a951058c46457287fc3e1227143062ab82109f330f848a14f7987ae44822a1c0430a8504e61dd81388f4b0edc3d242bb87760aea160c3bb0581112628a844887df0f741f7442787c2109a210c3e10841107e1f0841e9ebf081c860431d87720c72190c3b906410c8e1dc832288ef0f8c23b4383876e0e0a1bec3b706f90dee1db837a846f080c11b4233840608ca11cc20304710bae10382ea85df081c177447f87c611fa23cc3e308f108c61018230897f144c25f44bd8a2612f225dc51309750c6e1dc831a863f0ee418f4657818e195a179c20705e50bb610382ec85e3081c1784287840a0a1a204c3df0811108e1f08422884b0f84212447d87c611f225bc513096d12e628984b8879b0ed41e643cf876a0f3a1e5c3b5079513ce28884f29dd70f7c8e44ee187c646ba64dc1f522f5209628990fe8f4f081c895469d87724412315c0451049137e1d089ef09be29445a88651166e04cc08f862b1ddd137e658834d14a2077c5a8869d07a72d2439183d10a1243fc2328455168a05b426f8837112e3b82003c00719360f4c1da8a87227e071c0fb8f6712fe0b1416982bd15b22d3414591de87a7326c00383d307421e9a66dcee302be38123d3c9ef19b61e9c59b4cdb93de0d3466d8a509dc3210428b4cdb99b60c344424cdb9dc2057c7004885890232c417a88851be6381c8de9109092e3832442ccb102be442424c84971dde476477543d3876a336c44281f707a522164f791e5150d1de6442877899b71ddc1a64cb18a263d7a3beccb102651dde4f78385072a0e8458b8a51026605ac66d8bd103be045c24d819721fe1df459f888d02861ddc0b34cdb894a126c253910919b6476465b4cb1996238127b0c765081932c625384a51eee47647b54c9b964e2a1c1a887f98ff23d9a15ec2c505a62b645a685d905791fe616882cf169a11444bf47878f0e07023d3c4cf16910f462648b3e800f326c1da83cd000e3e6464d89ef0ca22a1c5a8834d0ff2479c1da87a7061a45cc4bf83d11eae071c7b047f985ea12047ad8ee9061a3de407a82e10f9620fc3fc8cb11f26478601e83e6996312746584f99894e1942658ccb12211326e54391e116a11f0e29b864e800f2d4464d800723c60ed41e691e313de2a1c1a682f5061a1f0c8f387a7876a0e2c58b917312fe0f4403381c323ba0dec56c826f07660b1405c82ab0f4e098a3e1cf991dd23de407a82e10f86221c43c8639023e479a8f1ca8723c32c9c1a88f87071a0e245288b1723c647823d4c8850f51478e056897f059e3d9a003c9ef150e478c1da8007079e07dc8f2c97f00ce3822003d1e3069a0c3400391e523cf474c52851e5876a27bc543838b162e45cc4bf83d100ce070c70291dd058a2b62003c34d061a0bd48f18f991ef2474c09984810c7221e443e8887107e1f0c3fc82e1000e0f9c0778f93008a04c28f1ca87164e0d447c3838d0712294458b81b123c33d9c14882c304f22b623e8c8850fa1)) (q (ReplayFast.packedGroup 6 0x48bc42088170e9a112c0b6816b165e2d1458b85d108761ad4207921ea3c702ec880c44b165d16c65288b4912fe027c0f08b4d08a644e442390cd0b622c9c16a920301c60e1c05980b9162e2b642f191a68b63478c5a89139108a1f4428a872d0476027c003890111fa0ed439b90c7079a27bc0e38325067e2c240a085b1059a2b642f182bf234e084c1138b17061605ac32c91010e36047c8a28b370b86192c918c3e90ac916c60a09139108e21c486688450fa21cb404f81e111fe23ec86880e300ca018c0dd80b50172440456c81190bc61d0415f885b04260c2c37c86610be617d42d88588a3c744e44238871219a210c8a388410fb6453c396809f0b6648c41668ad9019e178c8d38b170716478a918c1e1227a038c2f9838b016602e42e38b17234e2b62917c7230a2d48b613c86ff0e060e040e791a6a277211c43890cd1082453c16980b90b9e44ec44f824d01c905161668144a45709e4914d1a70e160e028f1c16b0d42478c8cb80950b56001c14b826f22fa2b6413c8b1702d6489e3508364a43f13cc3d3837e800f487c2288006a4471c94910c3c323fb1b1443d87e6800f47f44bf8b492446488459383a716a20e6c58b86a1243e0b2456c873103de001c1c285171086213443d87ef244b1b143f885ab064a17642fe87012316088c19081d50271488e9108b2703de0e1489b521fa3fa0e9c5a88b49169a487c910c3a123f9487e59381f10e5a001c1c291370a2e0b2c4268ad90fde484444c51978e5a465c89c521d837647da90dc79b0ff54866071917d242f453c3b051fd969229448fe839d07462c9c3988b1703c60e1428b8843109a451c3f791c50fe205844f752158d461044270521384fa16a2908c3252316483e1118264a41b4324190520b817a10f28ffc6b509e547f68ff8b4d08a247f2904c5bf0a8d481e05580a5005147f68ff8b4d14a22d445a4872303ca001c1c2897f240e2c9c1d4809f0a2e47ec4268ad90fde176413c889923fa0aea903c72303ca0e141ca8b170a2e48160b581e51086451c04f8198a3ff29445a891ff1691480e16a9136a40345843c782e10cc2172c42851ff8e46079400383850b66145c4218847109a21ec43887ef0d8a1bd435085f3162e0e54593878311320b5456c897f04f2030c15c91fd8446462a8e4c5cd239147ee16480b923ed47e602080b0a3ef0f0c8d880e28f07173c1658782a36b030c8d3c27921dd224e3d383828f0747c48e685f28bef1b14227c7831125001e22791f7236a113c39a800716922a1c1c281e50bee2c9c39891370a2e093c42687ef0fe117de1d1844f969217dc59381f116a21c8c8da8a87070a145c89b8843109a0b0c167887b0fde2b644bf8899234e1764061825d049e0ea458b90ef015a1a8413d827d089e1b142118fa5085a3a7a8fac287052917de1d08b490bee2d4222bc457167d47ae8cb8516a27b44f40cc45f78e4629440f285f6a37b05b434f84e0a36b47ac5a68a87169247d48de91b523ef0e9c52851f5969a2d2438e8b510e7e16cc8fa851703ca0e8452851f5870a210c43d86c50d420e5458b51e383ca478a3fcc711097917de3fc85168be317dc37785f0a3e7079428b51f183c647a28f5cb4d000e2a1c1c28b4923d62d448de91b514a20e9459391ef83e244da8dac38503ca44dc8da51eb8e5a0e142d991eb0a2e47b60f589eea3d7210c423887b10e21b1437a85f304a617ba8f4c72f078546c63b387ec800f001c1d391b0a3cf030c87751e58e620f0a8f1d1392292066289bc731226e0f0a8e4c0bb087546c6543800714a22d244f791b112fe472403381e5070a027c86980e70e621d8c5939147073206640b58b16a3bb21c42fa51d98332452428b51b1800e29445a489ef150e07941c28451169a1cb428b884d0fde46c48da51cd8fde21da8e4c2cf236946f616891b587462c9a8d8c3330fe146be28b91a9909221d28d3c2d1059e0b0c5a6897f15b2030c13c919f8bb243ba8bbc5e321dd40862e882b08ff3210c43d914710821f6c1c28395162e05ac350836503321b1413780950b560a523efcf3b20410af63a487f6800f27bc0039177164d001e1d080070ff227bc5438b51000e294415e87dea32f1b148c7c87b108545fe89c90cf01c9137e1268f72800f0d4426f80068ff31fe4593517796922d441c2872503d22a1c199916d878244de89787ec800f44dc59380070ff1459e3da878c8ff327bc54383330ff145967f98fed085e3a9a8b1c851108144de003913703ea44fa8a6c74b0f1543468689138a297070442a476981c617cc3b48876a26f2a1c5a8800714a20af44f787df96923d9c1968b09099e13240b08b37167e1f7c77151098ab2475a3efc49b10490af61da8385227e07740e381f7169225fc39182bd04de0e5458b816b0d421f7a003c00706a132c61fe84bc912302ec07240078742001a318c675104a119c191811305e1001e0038a5116a20e141ca8631162d221643885f28eef176415d4007869a001c1928777150d1f7e28b83650efb1f7c426477793de294410987771c0a1df48a6477793de09143bb83951be6047c59b8cb1221222141e9c1130c460bc2003c325000e0e841e94631912207945a443d394a22d444f783d30ca204cc59b8631023e3bba1e9cb5114a227bc1a68cb103be0e5458b86a107a522463508b490e46) (ReplayFast.packedGroup 6 0x5dc5a6813f164e0b2c56c82d1150e2d240f8872d013a001c28b8843109a451c3f785b7242206343f881c3070e0e3458b8b510e8f09e48ce45b78186001c48088fd012a16dc58b91b504f21c2c15c8381044a05f4903418d818603b209fcb4923da2d345a4809d02ee063452880ad0ed244a456c413d827e04f417087c90e8d1da639685171082205c0fb89ef01da02cc0628b2f106e2d1426784f7166d06363968007013a19845a8851710821f6c0fb90c70e06063456c80c3236a43bc58b86f984de0f460b58788831b1cb4003809d0cc22d4428b88410b6607dc86386ff07960c9428483b3058e2a1c19f89ef161205040c688190e990636584884310f6204442287d1000e05a40b6816b168a2c5c1bf82d90f4e0c2427986f3081e1b140c6843282ef2d248f68b4d16920f44593872d215e1da456c92110df22a1a0bac17502ee00a23b4c09d1032173c3968517215e2104423914f10e21da42fa4819817a206247dc21304d51da619282b10426092c3b443d1813a0f44528872d19362d442d98517108e21c42f985cd1033113459743d18e5a145c421884710f621c40fb80070cc2431c5a887030b6617cc37a85cd0b9e1b145978ad9071603141e847898716489a37cc33313dd19860fb9178862f0c5c1774357a19a1e22183c8391031037e89d9138813b02744bf80df000e0c1c1b38b2705922b642ec92351692001c06f830706ce2c9c398897f246602741678a8705922b6428b884d0fde210c43d8661169217640038367164e240447e81a106ae2c5c13c922d05760e0411386af0d66151c2df91de86af1cc41ab46619692001c1b38b2705562c5c398836706af1a841c49224860f2d24284809d12fe48cc06f8007120223f447f88fb169a0b5439682d3059a2c9c5438ad9076a07d48cd8c9b218e0c9419f8b510e0648b432b8b0913de2c5c1d881410d42114c2d980cf2272465c15f88451082210c4238213044a1f4443d887106160c1c36086f90cc619841ab82db0bde2cfc3a6854d0b12454405b80b510b600ac3a0488d8e4a0e248fb42ab84f20a4204ec2ab1692001c06f809d06ce2c9c398897f2466145c42390cd23c6038a155c0df013a25fc91982ab15b2176404a8b49000e0d9c5938731215e44dc446923596a248ae39a85c10bf92a462159006911b17640038367164e240447e8389162e05e413c8a91052e0aec1c086210b7216fc2a3822f23150aae4bf80b91692001c06f809d06ce2c9c39892330a2e210440b82ab16a213e444651018cda1c6a155c97f246602e45a4800701be02741b38b270e62145c42390cd01ca210440b914f215e0c9489b8389162e05e488086b505560e02880c97f017222365a29101106f10442e8843a855709bc155821304921da61358a868c3b187438d436783ea0abe39e90c684c71744157409d92fe48cc3b48b49169a037c003809d16a2114c2f180cf245643bc1b38b16813b02745a48b4d12fe48cc3b480df000e114c2d980cf227243449158843162e20441318033086902764bf92330ed22d345a480df013a114c2f180cf21de469c58b826306ce2d423d4c5510b9308242c484578e8a1e4a1b3c0cf0bc613ec27c9139166e2d144468841089220dc1fe845684c7033c2f182bf042643bc137872d2466001c47f88fb0b661a8489c9197108a2104421884707121ea43e887db10f643344388b270d8217cc2f8919b0df217242e5854d064a48d454389ef00ce039413181bb22160d9c3c886070f1d48d6192821304462c244f78141061548ae0bc922aa46707bc5a447698ed22b6290fc5a5050d481635983808ed32d344bf80b901be001c5a4872d0ed2038c32c87610b56453c8be887784de0a4a3b4c0950ed22c9c39685cf0172001c90f917d04de0a5c2d585f310ea21dc3b387ef2409487e3de914f0ece1f94902c0e5226605944f747698e5a326c5a88769012a434e2d986588ed31cb400391390b9e2104423914f10e245f42f9826f0b560a5a32cc0b90b9e1da22dec6130ca516de0b58387033116c61c687250785037e5288b4912fe027c0f080df150e16c42de8b27059e1cc42db85170bb2211c56c90cd032916f62d880df150e29445a4897f013e0784003873d218e0f340e181c5038e27bc1a685bd15b217648d38b170dde19645a846ef83c248bc318c38b240916f60338007058a02e486980e70dde1c8c3b08b51229e0abc44f826f0426133c264919d166e18c459f45b181be2a1c5288b4912fe027c5a682d30e5a434c4f740df94a22d244bf809f03c216c406f8b270e62145c42390cd032a2b642de8b510e6a19662e091de8b7b210c8a381e1000e0e349028199162e05a40b68279168a1ad41c045b783c21cc428b8847219a065456c913701c60e1c05983d1a34e2c5a0cac0b90592038a06fca5112fe001c48088fd076a1cf486383cd13de071c0e58325067e2c2406f8ad90bb204e4109822723be16ac0ca8b510b7a16dc8a2871b0cda0f420cac141013e0784391922f108a210c3e8881110f6112c1858433165e196437984110e361b145a286b507162c5a06fc73d13de001c1e6833f161205041d890c70386027c05c921f16a2170406f816d02d62d1458b86a922ae46743d384f321ea11042fe40df8a1207843c4874d219a1dec06f815f0329487e05c8b0902820ec428481e1000e))) (q (q (ReplayFast.packedGroup 6 0x57c0178d9d0e2a075c25e84810e0e0ee41da868f1b4e15343408a1d13ea2814331814925da115496184b11a7e20ac3ea87cb24c14bb663c815f1b4e365444b8cb8a5d700c410752e98ab60832973c05100de1d443a1856923460fe42578dc8a5cb0e1c8f752e39aae12bc6ac499d8996134c4ca4997932e2524264899ca347153434091a2a5c3143c05e81c0a5530d1c6ad4d8f82be01ba619c0f525512fbe30392c8931f4b740eb83b707721c541dd83ef0026005400b802b008a010c1188239047614d429b8567050e2fbc2118425086e113426e84bd234a263c6068c3d18662f040af84af090e283a4c7c71503ae12f48d283b707720bcc6c783d7131e322c5e38c5118b63194642855100a207ec03b80ff1a034b7c106498f87ae46944c780771a024b845e6498f87ae46945ea8d051a0212bc2438099131d4b861eb8077041234043c88bf30e8612bc1f94d8f9b3a31e465c8d3f1b2a154407a8611090e08342308cfd904e1e625f7c3b707720bcc0eb871525c22fbc1ec807925c6363c6808d9d19fa32e469f855103fe165410684bd0f2246943c786111b29363e1ec83b707720bcc0eb8715179a2f545fd8bdb03f616542a884bd041a46943c88d8f17e54b8e1ec83b707720bcc0eb87151916314462d8c650aa207ec2ca84bd041a46943c88c851b1f18443c74d0180a20edc1dc82f31a02328465481ff01ea1d040af875100dd340602883b707720bcc0fd8d010e861d041fc80f701ea350e25691a51a8d34063c8927e97df31fc6c78d0117de32fc6a183d703fe01dc02880f525be49fa970cc43181a30cc6118c391782304c60d83d7040203d4028807f041e4b7e3a58798a5bb0ee41dd92db8af6017c11c52d9a5b21a1c3428dd2a5b3356c3408d5ea5af166c87f52d58d0218e2969c01b01614b4621f90f4a59f1e2488552cd8ad20fca965c4e321fd4b2634084930c714b162b192c48c6b1e5c4358634a58f185c32652c5894642ca961c3b707724b06089862305e543662cd85c48007000c002827721b20b8a95fc7bf10b11f2e30380f5257e0b843e591610ee621e409383370c714afe1958329024e474431c52bd964a0b2456b52bb8c320bb258cc38716314ae625381b102654ade00f8134a327164c8c95287876e0ed49438132a56b0ee41da834aa56706c474052b18c2e1b8c32a4cdf84d2337a957ca47148a0e2452952ad8d1e4aae3408006a553049c87d820ea54f15a402883f8a54b00ec951c12721f608328ccc56923314a86308929f81fe117a94ec4a12537042409a5299a2164a5e31c8ce590d61e5a66fc3b919ca0ed457f8a790776337a94ad2890691337e66f8aca99cb0ee41da834719c94a4e3038638a523185c8a94ce5876a3394947d28f064e0cb44f0528f93720ca453e528d87724a2e1da8346a5131c1c38a868ea50f191c1d44cdf8586337a91ac5cf24694a161d786a110a11f3e3e787e4a3ef1cbc0f682d523ed4a0e10282030575188639c85fc8c3b188430e52818d421b125a6c029238e2d3293fc03b041149f604f81e1033149ee321864b232949e687782bf04fa089c2a352778e9214aa93ac7010e2217f2939c3f1081949c601882550ab649be037926da2320832875c1db021a43aa935c0bf018200a2934d1b10789499e0b586a106c549963398322a4c70e8486352618cc60524185525f83ee49761a29252a4b71e6c3c65259a04639ec1288faaa4af09547b952558aba0f9a8c7d18f0d91494e39d913e8bef0e2c2fb5251a4a2494c7c682511fe1494e12f82591ecd49467158e5704a638225d6c4d309922eb2927d0cb09791a2632e83310d1145360f2914ca0e70cc40a0865d061541c683990710d0a42b2839c6810d0e41ca926c4cb09a22e3a088c153097d0436088810d03b5492e23284b6a4431c9434f9220a49305e41c0431785ce0c5a8f1c14923c547960f891e4a48f05e48ab52458c32194a917c1ed22fa1cbc8a787e5078945360b586a306ca45340cc48858b661c840f2922f110a47aa921c1e10e42027c869513d83c21d9c3c0913ca483027c92040df83c21cb406f524183c248bc867d0cf01c51d1e0bc87468eff032c11682be86af0d5c071419388ca12ea06bc16b075e07843bf819301ae03743b5877902cd1dfe3bf877b0ef21d3406c8166a47f157c327523d809e08828f6c5e323d948ee0ea8322a473079491752378d3e1b1291ac2cd0be5065e8a68196a46716cc8f5522d9036211a914c10705d5489e0a984bca44b1f5442c51eb8e4647aa90dc2bf044a08b41a65211a38e0afa8f6c0cf057d478e3318308a32f0074098481f8f0a207a8bbc33f227e2d1638087031689113e2278198a29b1e043ee51378b9e084c44f45f782d61a842fb8198910b211c37a888496a3013c2b5914c969b09ec8774b498e8a213a59fc22305760ae43888b3e968b088c15f8b3f83aa0c8259bc465104902761ca809c965f09e4593c0cf22ed2c5e3a587b29613010c8bd4ad9a28e0662543c107026929460c2837e93df14bc29e865282ef09fc0bb497f8e4a16cc3c149019072210a47fc06701c923f61e1819910331e043f64789a4360f9a04ed22d04f2431c0e181c72451001e04e8451000d1da6116817785ca00a209fc73d22e5001e5a6809d02ee04fc59382cb15b2030c0038a510b6f07cc05680ec800f) (ReplayFast.packedGroup 6 0x4da029cc1325da014a978c3b7076a4bc2029c3b7076a014c66b92f18dce32e60da83a880a7181c2ac803d070a0f546098bbb029207f4147828919a232846528593053e014c3c68571085232e465f87b5887e021c0b8c4e30841014e07a814907561dd43da87cd00a501ee2c9803d01ea0f540a483ab10f221f443f87ab22c21dcc029c05304ea09cc1708129024e05c40a081df0e9a1dec0cc405383fa01ec0298010a5db120c6628481076e0ed40da83a90dce335c24a8c5102123a02961cc1319524b0c657814905ee0ee41da8aff077e3292961cca902920bdc1dc83bb05122b2c95d8ca0a45314bc29e864ca1ff0edc1dc83b515fa2bfc1c38a42911b07b44464bef8e9e1fea413c21d0a420b823c4c78917de209c6094dc18e821db2413d2c3198a32cc1db83b907760bac91482ed01de007c62885ff0a7a0a1c6508dc1051e33442c9882707aa05240fe878b0ad6332a413c48b104e118426e842921fe32fa6e0c3b70a7a0eec1438ca1198a32cc628848b029232bc6e092bb853e32926e0c3b707760ed45688acd159e0e241c38adb09f628fa6abc79d043d2fbe3c48bef0ab232ca5f7c789076e0ee495d8cd68f130b643c4855d0ab62fba682c017003e02c2603c48907cd1e26976803f1bb24b0c0a48c07047e1e2464289f5192e1224302820d0f2e21ac6824789980e4bb42488149007e08fc3c44d058c7219e46ab4c07a5da37646828c07191600fc96189f51b82374c978820ca5db376496181491aea31cc01d92ed25e20834979c23d1a294bc6302848d01ee1e443cc879710421dcc435845f024e132c31c52ef8c72132c22f52ed85b22fba6ecc3b7077248a26ddc23d047e343a6d3c3b707762f7a682c3b7077248a497692c31a0a3214241803f07ce1fec3cd883f18bd3416976803f0292090c10787992302369c1db83b91a0a4aec6264d05807e0524121820f0f3246046dd8d05076e0ee41dd8085050e14f41764d05a586341424583e69b7700fc0a48243041e4b0c1db83b91b764aec6e44dbb829215ac1db83b901ee122c17685ff0c320f540a481fd0f2220843c784610b26165426e8dd925ae36ea976d2c31aea0f6c61681490ad6090c16c81fd076e0ee41dd82eb24520bb45f780ef003e31cc2ff853d00761234143820f19f21e44410878f08c2164c2ca84dd1b064b5c6b752e7853e3452971c3b7077616745ef4bc1978200cc0168c2c97832f8c01c8bc0a553306c5ea8c38a53f15a42c35295859a0b544e8528f8c2e4692938c16524e1459e1db83bb1ab5456e30b85469b6b19e431c4da7892a0f9a6cec03307ce456c0364d958ab2357e01f87889ab70a6c148859d050d35662ca91672255355e1dc83b5231533d63ac8d0899bf337c2a8854f1965337e6be855d199505260a48cf519bd1dae3e8876a9aa314d42e24d4d85aa0b3456f4d478b363e626a1c55f0dc6193269fd28f14f134d624a91d497f700fc5fd820c9a1301440374cfd8d06001a67bc03b02ba09549374cf5a5ba103263cc53d0c9d31ae24083e69867004c00e8134980f08ec1dc83b52552094c12c8bd698030ee41da929497f71e4c3a291988f131e241064bf385da0bac29b801d04712fbe1db83b91b124aec69c4be9850e0a4a5efc085050d2f6e29a823885e715a4028803105e52f561db83bb131f169c0488286911317b42c342f3841a1e443cc87930e861d643a283f900de132c2c4414999be4b741db83b90776052429685490a5e14c42b18561046608e411d80490036007414382f317aa0fa44448da71ba6354466b8dd91a120f5c2b482010062164c10687910e861e3c1fc8611095a46946e44889876e0ee417983bb050e222469f8ca91a9233d46a683d70ad207ec0188593041a1e443a1878f07f218146a14889876e0ee417981d70e2a080430384bd234a2f6c444898f090a3652444c681076e0eec1438569143a1624650888910b52f6e3038d9d1996370401884af090a03fc1068cfd08bd22262b483d70e861e3c44485950b2610dc2118db497ab301c6008be917f62f345ea8bdb0b260f5c2b4868103f6181c5a48588978f164c3c74a1d8ad21624432879b25d5263e6ce8cb91a7e369c01886070d0218e4672820e8963057c619414999be4b740eb83b70e0e0ee438a83bb076a263c25e8149046208cc94680490036007429a85370ace1a5c14382f3113a33dc69a8d571ab62f7c50e8d5925c618442584a1d893e12746358d5f13f303d426c8861a3a24392258c3d709020fe440388030e9212c4635849f253e3562258c1ff076e0eec01780f502be00444fc827113a5052666f898f090208ec8c1814909622f1c5fd88610946301a4fac3b707724aea430c5690a9a1a042c4885b10c2208443584d917b64b0c5f984af01ee181422f44d98a9a2fba258c98f230608ec02884b1094613646458c970ad21534340858910b61d0c1fc84af092e321226cc051047612041dc83b5005e057c03787570ee220c44fa834b1ba6057c96c84d91b82439496180f51a9127d611d802f02be468c97392c31aa230cc66b482b87f2148422f44b180a208ec24083b70e0e0ee438a86790d1e190424e82ed0962322c6428c650ad212bc07f861107f2117c3e5c749100512c6017805102be01bc3ab883109b237046a38c331989052666f92dd17d2128c66f92dd18f2)) (q (ReplayFast.packedGroup 6 0x23f2710c6b5030a0e02707ce831e0e10ac7814e038406099a6dac7390d2d369e2a7868704961622444c25f1111267618682e705dd265e4ce89969aa715349644d0180aa087a66bc6810b0914ae1f5852a994332840944cd18bc6033c18682be99431184410876c8a5701142958dff090a3282654c6e909f9328630280451be6156c015910b0f2e21ac31c86811bf914ae01580f70a563344302848d19ae32847058d530eda20846544ca199ae005401583ed1a02384424680f70516380c0ff85950c0a0f6c2058ca11c1e384c22f854d0ad249da6c4c68109a93406246860501ee166c211842509ba118441487751aa6382c3748d009aa706448814d018896171266bc55b192307ec246860501ee225c648888699a3121c73e8e170a5603dc0158015081639c42b485511c76094c34c8e71095e1d0c41083f308ba10dc2088caf1ced33160c890fd221532be2cd842299231e443cb882110d64bba295c0f7005614ac302848d1922384c70a854d195e208c410874510f2102c70785690d0232fe3198cb98b66160a657c6051953117c650c40b095e383a648c55b091a181407b8c7f0f221e643cb88210ee621ac2309103222a18ea63fc1fb110d31be29a823498cb169c212452b9cfe14ac73e445788ae0832295ce1703f6152c07b802b002e00542058e710ad212bc2438c6507e63de421b8e210a56430444c879102c2208472d845f0c222384725452b87b617fc29e845f08461d2473b85910a553196403879b2181317e12f8f7698a309447854c4989fa05ec2834c3d89fa141c0bd84f298730da41784c2b8ad201441fb4c1b861a08da606c56b24792ef62b4858891c30c341774899a1864302088c67502211f2601b80311bd51e7e07f82e30f3e442a3e3c03b06aa03d413b87b10f561f243c882e30a3a442a16bc2d718451f062ae803f04190eae11e820c85af0b5c61582df876e0ed40d98c5085af157401f910b0f221eac2538bbb05ae4aa42418c3d0c2e1f3462442d786aa44ac61c8483187a185c151c4e322a509ce01f925484e3014c139827109022eea139c2710902014c3c48149076e0ee41da8d39185a31cc01d80f505be0bdc18083031aa609cc3e3828f1b06442c3cc8773025206241518d890752191c1a542a380761e2469c80f5185a0a2467c910b0f321dcc094812703be1e543e0879710d61e448b08593070a2ef40a481fd07560eec1da860705c618ec1af83610d7a22640cc8d15054623843bd823d24020b5a3e3c557051e360a139cd39029231cc16f82f71aa603d401d8d61181a442c28d851d0aae360c9718cf906aa49fc17182150f8e435c1394c0d9a7231cc07a803b09020ee41da87910f321e5c3c988210ee621ac3a28127251a30346c4834b0ab6181c6da4c0d847603d42408149093235d4308845f0996337c86a8d7c85bf052497980f50076209c6c4820901ea1e448b082e10c2212646ba427185be09c460648278ab6181c10682e10f3f45843c8421d904e1e44106851d0a320b843cf821c904f1e748b08826981b30b41dd8c0d15a20a2467c92e702913036639849325e23622138c2df00a6317c60684910f12308c1388c1b01ea157401f83d502920edc1dc83bb16062c3c56882dd042a08343c8879b043131262148c4884e303d42488149076e0ee41dd8b03161e09c45684c5f97761244978848f192d316e0f188fc91330b8417182f706be066440c889884e309c42ae803f07aa07f410a82171a01182e07f860a98a31b9c1d4460b8c22118216fc05305be358401f855d0c161e648c083e7092231ba5ead2e110a91f36371878d8abe1952305c149041a08f468942df80a61e240e481d105be30b46118c0d036e00fc2ae910b0f221e6c3054219829207f41db83bb0431182e07a83d521fe182c3c683550b1e306a3c6c3d5029207f41db83bb159a085c3a0807522cd163e0a481fd076e0eec1da82dd070e2b3c10cc219042e1e343a0858f00ea0a1a305c49114910b7e02987890f9a31cc3c48d3902920edc1dd82df19f20d549738acc85bf03d401d8bd525c6369c6b78d830b1e14bc29e83d90aae442c3c8879b22c2182c35c82de8c1705240fe83bb0caa362430386bf0f1a0b8410c8ada85bf00ec5de855722161e443cb87950f5645843f0886705be33e46d3858f1a2a16d42f68d7c85bf03d40a483ab06aa164c139827705c60e3c1c882df0b6a0aa4153807d0c16183c397818f0602452a3e6c7cd1777157401f92ce8f9b1f342488c648f9b1f342488bba977f157c9584bbb98b62f549718c7f085232423e6c55d007e05241db83bb06aa442c56687910f2e1e4c14f87e10e8a317c1aa83b707722bf40a483bb159a0c0417b82a7053e085c1ea81fd01ea1d0403e8d0f076e0ee457e814907762b3410a8219076a2c341d5834b13be19e40f4811f07221c941e287ed0b122efc0e0407b85923292029c3b700a632bc3c48ca91966304c03d8ca106aa05241dd92bb15990a9617187cd0f190a8e0a483ab05460a948a5407b97aa4b8c65f842919a1014e3c48cb319524b0c6558053198a184460992ed076e0ed49438c511972052460982891942329414f828f19a215541c28bbb0d724bc466b807b0c754a1e1dc83b5035e4be4943834aa5f31c1c1dc8715076a4bde347834a80a7304c0298c51008206bc97ac1090936) (q (ReplayFast.packedGroup 6 0x2f1e15281cb178d3046129824319c12e163ad88069657013c93748899112459c4f54889898e134c4f3483fa5c60a9223cc4a121ad104e31582a5839621cc6088c551112325420982a4882f0c3417644138aa24b1463b803f08261fec3cd883f18c1104e1f3848122290a960e58c11111232544398b8518ee315401f8c991872144496b8c8307b215440fd8c590a2631f41f384810912322465483e3220a11e46388c6901de104c152835518b9104e2888515082e104c5954c7d8a224b5c64183d90aa207ec62c8cbe970b072c6088889192a326428892d7190621cc382871316121a3c2058681170a31f265fc7f30f1e165462ec28d18b922260e58c110a2214546618c5503f6335465f8c99187221cc62c855107b2213c3a2888899ab16442c98c8324aa3172444cc59179622246304cbf8396304465f92c518ed330e8908c82997f144428a91210852320a61cc5130a2218143038c89186e31a2618c6810c65308643c8cbe980f07bc8684bc798424b3c618470d83fe152c5e345ad893243fa2c1c5ad0b05172628985150ad615a46d24501803e04c2108c04f21f1072e0e58e770396495404a8294839721cc6e88cc30aa200dc10885c91a96301c2808db919aa1c3438292870dd6072c61c4cd58a2246a2280c8730aa2352c3c9874504a617b42168ceb0a02335c6df4c078f32460424084a507ce35cc2168d868b93374466182111a4210b46964211806e21cc2a892cf0b92346460387fb0f3608422e4c5c9006e21cc2a88d4b0f32460466a8c079ce24b8c2158dad180e36fa2e4c8730902129c96780370aa217241f387fb0f36352c6998e711a4a1544340860523ad35e608381309a9700dc41f45c9806e154468c8d6d1b1a094c34085c899ab39c49678d7910e61c1438992e30d1e363434084851a962852661d1d119aa3744926842b198549369678cb6a3a310b466151a9836613fa280c501094e10bc0e58d72a1fb15ac027824d043d3b862a891109b4b36947758cee8a0306cc28884a70a0139c624d90d6997b15ac2b48c9f993e3bac65e4dd78c32129c3e64dd19906375c6e8809510e61c143898c8f193210b464a92c90d1e1a045c2c497170a12bc6444c8f8a22128c64781ca9baf31f46eb840b18ed375e2158c829ba310ac63b4d938dce195262cc5130a2a15ac2b48c591dd631f2675c5130a2a15ac2b48ceb1dd6364a40fc81f087536ae2a782590b1135b628985150ad615a4673cce71dd635b2678ceeb08192e8e289851519e23bac6d54b858a26144428a8ba308222e12108c5510421371630c8db3820e0bc261cc42b1b0d2ffe30c8c389447005400f8189026121ce5ff88731446129c9764d818e86208422f845d0a4210441f94d4b9a96144c5c984c91735352e2898ccf89a649320e5d2c50396074c288862b21f9323e37384fc988f01542b883f697ff21cc94386e3257521ce28985111bae4ac46c092770ab24aa46d98dd10856311c5ff8ccf09fe13f40c481b10d72323c01e8e711b8a0f8c8828ee11a9617fc4394e718c0a46a48814bff94462ffc8e892b11b022ffc019848124ee36cc2158c471bae15645118511093606c46e285030c0a1ae41f387f710d618cc26584d31ce14ac69588c4725de4b9c8bd52efa562311c9738b08a563288c9588db3085a374496792ed991e057c5ff52b1a5624b9e5ff8a23094a47460af8c8e9b4306246d04ccf892a12246678c8ea2f71c34382851109fa13fc0da86ea90e71444584917b09fa13fc6c086b90312156431d91d110e544562889114a5c71b8c28884a709f94b3e2b09182a593072c0e9851109fe32a40db517b8a2614442408495091a36046e2917b002e11e2961c49f21ad4a1e28884fca4ab144428a80910b4e109a280c6e70a0139fe30c82f09b431ae42814ccfa1ae3712511c511250e1ae4281818909fa12046d08e771b66288c25184a7093236046478dc5007a03dc09187710fee49546674da18a224a1c35c84fd1cfe36846e852879cfe4a1c6e892c31b434aa46c084971b8a12bc2058da0a5874a1c95dc51109fa13fc6e8870d0e0a4aa46c092b11b6610b462381b5258a1baa958c5110a2a108420f80150a5e0fba954d277085236ca943c5110a2a39dc6d99287144a104450652879cee36cc3718a239cfe1c1438985150d1e288c2088a09098e282a511c511144239fc38287130d1e288a91ec2d52479288e2638a22a353474431d4263817a098a738c5130a222e8428a8e71170520be8d485168f6f1edc09147f589ae20bc3fa52778a2214548908e77188e10bc6e8523d8e5e17340f691dda3ba0f1290ec72d227246a68d485f4a3bb47743f54e7f8a26279a738d121082236ca620c02d01ba309e93680729843311c2a78c271842310473f83e70ff61e6c1068c169883120424190d7188130866108c46984f30446238491184e19e401e854f07ce1fd43a28c211ce148061868346984f001c608803d0a9e12441f387fb0eea30446138513024e134c8b3c4cb1675309e289851101de03dc07a8c41184e188c23f51158dc613f286bc5130a22435a87fc6171dc143f60db84fea1af042423c4c3787c64412610cc1704a6308260ccc371dd6306273fc03f182d39de28885150b36107a654c511195139c62a785130a2a466461b8eeb21aa306247ec09f03c21c841c682d5243a) (ReplayFast.packedGroup 6 0x7cc28a52a187e233b2948cf9d04a239aa674c14119d145b6398916c910721ec441528784d2088c936c34b04d901a69368068a4f315a43d44b9189922e4286bd0d7253d416e8798154984f00c46134ec399da0ff42f24ebda0b63b0c75d84291d7949de111834aa4e739ec739842d1bdd499e2148de71f32394a931c18502fa11f244ac8950419495e018852300a2446a92ac1530641355e6ab8790912b22543c84d018ae2340291bd0a31db610ac849444f82da113c91b524d9dd6456415c522f976a28b45d5c4c91755489e02d8236a437486c72b82471c35486e12f82451f813e9e1e983229d433e7c750842b1f4d48562348028973f475c5168b9f099e2ed2901c185070547ee02f8234a3c338041238e12a2cf016c8b347cf8e5607a43e74b6d96ea280c2648b6ca3af475c51384cd1425475e26984d11731474649f91a992f6463e2698006a2f71c0c3888696a2df472c11b50db8c96159210fd0db043d45a63d188051ef1459e18982369c2310a47085115885a10ea888c7030e224bda3e7d0730f9e0f02882c74307f143fe3f783c0a1f306cc09950f18ad6161a44ac7ab1129439e0ea80eca1af468403650d183ee44fa867c5e308a542fe38187110d1d429e22090f49f37030c15c4ec9856e179274ecec908523b1a74dce9d1f3610b474d4e9d885e10a474e4ecd88563b326e0cdc10251425e0e181cf01d93b7e84b90a708563b7a85bc30f02160bba857c1f3036d3b862208f989cef07cc0764c5d81ea31726e8c2cd0b0d36fe10190b68f3f18443cf4899806e22626acc3d91ab12d369418b4c9b77465493c4db98196486a3b4c2070ed11966166865885af1e2416b4c4184a23102662c03719892fee2a78bfa862f016c18b47838e5e1e0a6d6c1ed23f5369e2478cfe9453130c5144c8383de320a6d2c0370419366601d820c9b1b153c8f04d878ad6369a6b9c3b325c135b616a922e906f02f441b4d6782e648520cac1ed032935060f79202977f12645df4d338e7a44fa661c14f198530361268c0c8f9300fc3e449bb8716499a3a3c39d0e8d16c60f185b087ab0f544dd489583fe22523f8c7310fe134b625092909a4b4944127825d1c25348603b8d1d8b2609d268cc49107cd33fe2ac83e699df138c2124ced8cea489a675c1f524c533a632e830899cf09e47104ce5810a02048774ce38a2e48b421e4ce18e5a16cc8c7923899bb007c00b80eb035602c266bc7110e1618944f94cd580b2076a661c229064132fe12d826124ad32f60f980c103b532a66dd814885af0b5c6164bd78292090411e8bd6993f187417845158a2a03140ed4c9984060f7c2bd9144992b291c58e811f13c12e9e1c38a4c94970e1c5254a29a17e28a485f84c5174d323e2d3809109f21092644c3a30cc1176e2ed854699070b3405c90cf227131f639890ae98ef02ec2e6843c98e3023c275842498d31ccc3474c6183ea0f3a62ec60705c111e6647847898b3208422f4c19895e4a825d1c2d301c9221e30c88e08c9f1864327483f80020f9a23cd27308f11dbe584917a8acf03d430390f109b114960fd888722de2252258c8050f3111e623c85130a2a327a23ccbd300621544888847917462f4c12c855100061e4c3a290e688f3159c23c8c5d07b62f4c01884b1054a306429284a918b226ec3fd879b1dc1159e28985151a3a3bac670452589622f4c12c82a5183220fc28985150a4a3bac315840c8a4b1c5c38285fd04d233bc2f68ab2896314945e982590ede00c42a8815f254511e65e9803104b2144c28883e3220a159c6308ba321fe11e424084b105493186289851107c644142b38bd304b24bac3cb886b09b22f4c12c85130a220f8c882856725d61e5c43586070aa2306496a4c598a2614546734c39820e04da60cc2a50902072c60c851118d52fb62b190b28edf03dc07a876f18ba188c2b345258902124c2438524978f00ec885476f8a26144407780f708fe31722b3c5130a2a3182292cba321fe3172209cce50419000e2b585690a4a31a42b4856b0a32159c28985110006317423c90ff093a185c62c8d6d08fe03bc00e91b322d2057c5f6400398d215a42b585130006104c3b782a509522cc659984c916611dbe0af8bd28827000c2098c388ea71d4c3b744138ad615a45e98c690a3200c412c820d0f321dcc3ac806f0016104c2e4c03b024d000e63485190a4235b400184a718b203dc01e91b307ce1fcc3fd88210eea117c09484cb0312144400386470a05000e6b68c690ad215ac63881cb000630645e385c898e3146429080f7007a46cc1f387f31042117c2648b3298d706c427f4c698ad215ac2408c6b174643fc6348c5d090635b2635c5690ad612142498c5d1ce20a92634c4810ad215ac87f8c5d090e072c9628c1898c335047758ce298bb144c28a8ced1dd636625e9c5130a2a2fb47758bd2978f144428a8429224233aa292cba30e0a1c4c956452384b24baa001cbc7107e0a940e588730a22159c29285230a3215ac2b48c391746306496b8ceb000633a46719169009230445e9803125d61e443cc9181051a337403f874101fe33b496190d718d635b2001c8730a261454775828d0ad2350428892d719d6148428f8cff00fe0a3c6b3835504ee000c3d58c558f22220260cc5130a2a30625e3c2a5020e2f1c02081b1026130e628985151979))))) (q (q (q (ReplayFast.packedGroup 6 0x4d8a21ec53923510d8e4e782c913c10b662df829a82db081414841438c6227ac3188a4d267a1cac31887290bae4d945a5800703ce1c0c2e3871102da0c9419883cd227e2cb456a8b05070a0e540e2850f0766050a0b6d33d0e5618c43948b4b0bae4d9400381e7165a143c38f87030b8e1c4456a83b302da0cfc1e6913f070a0e540e2814396260c7c0b586a105b20f4c1b187dd103a070421e814307e2044459d416d95aa0ecc287870b0e06171c5828141123e0e5486381c306fe0b643d38ce90fa620740e0843b02da103c2798b428e534d9c318c72b267a463c8288729000e1c8c0f785d70c6226b44d380bb0bae26b42e38711098e13344d889af0a2e338c42083f1102e492c41b89b28c6348e442287d10e4607bc381870b0b8e1c444f186310176338c4ef83f1072a0f348638325067e070c0e289dd06fe0b643d391e3097e279a394d05103de4cf451889db01721ca42eb8a0d0b8e1c4426384cd143e285c671851707e221049258817106e2892828c539127d1cae29c91d126c614e48e88007231e414439589e080ab0154110472ba68a0b2439589a70fda212491c46f98fb61be299ec53923a2001c9aa84d326ad41562d99280a0a3276c1648a06a09f413c82a842920a14a86381933d19d64a829b3c53912f54d8e9b18b22a6cb02ec05c8ae8a67b4a8429c933ca6bb0714863533da45e4cf419f826ca5434a8459192a126ba4d8e1648ad4a6c309b41898268a6bf4c2c99686529a9b35345b482c915d94d7629c92a112f54d4e4c289930596259a9a1c5970b894a8613692a1067e1c0c675935d0baa14e4917823904d14a861368007098e134c9a981ef26ba175c39485c706964d0c4e889fb13fa02e49508ce2a6bb4d4c8c79354a6a714e49a98006a6b7170c2a3535990f61b029abcad5059a2d1a9aac9cf059a27b29a9c4d3127d4d466829116a69f0ff46765345866e4d0e16489cea663044c23e5325800e25d419b893ea57b26041c6894a8e570b240f6872b134e0e344ed50b5a16a258a94ad2bd05aa0b3456750b592fa0b2c4ba4af98e161c0c89a4ae595ca25a4269893c92d325a457c82d5268525a64b4899a95f32dd41648af295cb4a545728b7b05922be2572d0b515c94a5699289a0927b4cc494a8941059624f29a1c2cd15c14cc650189470592275a4c3c47f095525a64b482cb130d4c9685a898a8bbf1c442ef85daa62f0a4c863808503864d12578caef15ea13245784aef89a6132c57752d380320084058522f80264b4a159c0bd05652f562af85c4923f293456a8b4b165a2c1448f8b12926f1cbc1e0408d811a296a48fc1df076605ac350865d0a1e2f52471c937123e0b2c4714a67904a0d2a395c72b078114e629c85f90a72165c2268a670bc92ed69178bb5262e289a29cc4510a722eaa5dac4d309962e925d5c889000d14e6226932d0a724c2c38c870b0e2e1c0c3888269040646b42a385a1052a02ac052924f21964d0a516d331145a4c9498b92fe945b4cc45da8bab14594cc6998932525fe131c4fe82cb13a54c9626984cb26494cc65da8a2d09924cc29a6c57308113cfe2158f3ea6971c2c38186eb09ea194a57bc2cb15ed4d263ce8c0c88db11b427953478c320bba29fc53f164911b62368506a68b1c2c144837f14b54d0e02f82030ae60f7c38c87170e2211342f28eeb0b4212ec14a80e901d60434903534180a24cfe018911c935707c40f281eb1355296e2d082869483290452d50e7838a439a99dc0c1029e0182516d33b14594cb6296932ca67b4c74134533b940a0b2c4ec53398e161c0c32186eaa5ff289c50082cb13a9493e97f924e974f2e9c5895337852a0a6c1cd8286a66b28040ef8a5aa2ef18648bb5333840a0a52998caf105962dba992d32515dd46468c8857308194cbe1bf8286a6270e749894a678aea09a2520ca4114cd4cb629785e494830b2c520453f949e0e1c58a45398a7214fa98ec7190e161c5c381931ca657167c2114bb5976a2ddc1658af4a6532d1c993c2cb15a94c965d282cb16d54c8e041808103b54c86009801501a14c7e087836b05d54c768d68238941f131c50752158b3e3e628bbd17709550f8e1f192149233081410389192406243a98dc70b0e060e6437582af0c32070c8ab5319823e29fa98bc4c714354c561928264a62713d40c353118dca1952987c81d0fd94c362388624a61714dc29e85e49073143c6b386a310714c2618f831d029e08d288dd11b06454c1e23384baa60b070c863453f8a7e179288dc1cd0705420610182070639215e0a988569d870f4c4124857a36e3b0a41cc83910ad41e64dd838b02d6065a766c0312236148a2efc3fd25e1176e2ef85da9107420476690788d13220c344530384460d0c92a530184460d0c13552ff87c60f7c25b52fd82a60c8c4129177840e0f8c311854691170cfc8bb822311154bee204840ca5ef08141018f9aa5e71b9c32852f188ce12da977c54725db119c4124d259a4a096c92852eb802608e2973c0d103b50c1e6b38307106d4b8e2af868ea5c3094c11e8e1ea5af07ac67152d584be09141288f5ca593054c19152c384a23bb295dc4d312754ac6527811f16694ab62658958a37f46fc28b4a8d8282050c54652a986821a42912c1eb03ce256a8b4c4d116652aee2648aba9a0345a468046638762198c9129260a547) (ReplayFast.packedGroup 6 0x195293fc15f18050f2e0fb83ca98c30d0463050c3a4fe00ec07a90c2a75f061435a837ea733371c2458d8487c30f842af9398a75b4dac30b861303ae12ea9d5c49319194ea602283eea49705fc01451fd891e12142718d768a030054280441d88ca476492584b90e1219c40e690cb0a8e107427943c1a3fa0f0240cc819078147fe0c291fea74f1ab43588546a74b1f2c1fa53a38b6636129d0c62f17194e7e021808701612e0e287850d0a122e0a9c5d2cd271636229c6d38d27214e762918cc6a737124c5e453998b36151a2cac50f0a1601fc2ca8418a72f143c285850d0a122e841fe8b869b1314342848d888fab1f5418551538936454a9cac49b05454e4e15e83e6a723142c286860508b54e3e286850902be121c26b9385271b2084416538b9062200a9c4c15f09ad4b36287850d25994e1e41884d6a70b142c28680f708b905be02883f480fb1eac03e827702de1d02170c61105c14e0e39b83cca703007411482ea875715741d5511d806202c4069911ca6ff1e44291537d900e4dee3cd8522a6f30e346a053778d7e154c2da516d83e245b29bac63f0c8a176a9b9c3b90cd61c6a904c5b9241131960488c64a17342e411c53718ce212f294cc61d05d90f462ad9298832f05ac0cb83d08197032c11b461b8c3e186c38d44bf8cda1c6c30f84bea6df32bc87a936d818e43ba9b5c6150c261c6a810c0bd20414da62e88215113d4d9e33386650a8d4d6e2dd935aa4d307b49344fa78cea3e9a9b2c6690d1d4d8e0f68067059e49a693480e4a6ab0b544d753538e7643429a5c64718d12a8e37490ae94e718fc63440738cd212f2038c073000201c24a7c94f14e625741648aa29a9b35349a952958aee1c6a85ad2952169253e9a582d50596253a9a5ca6d059a25529a2caa512be0b54563533d84060b0299ac1ed1f894cc60f683c2a57f143c1d985d1257e0ac2996d26901c543ee01d820d21f6048223bc61708ed2dde5bb9094a6374074802848b1e154c1e1d09172a607168c20f4ec39d861a727d3c15319da20948758fa6a5eb1bfc384868ea5e31c2c37f85fca5c320743de412b88f221ca092c12b000a049296fc1fb0482013c950d2df0411495612891aea1af01442f6854b04be435a5bec0f701ea40ba553cc49215e141a549c5610b8928d651a8aa707162a4a4d9c72d0e462df24d8c9b31361491e24a8bbaa4874014758842b202d482e53a82cb154934660178d18862f042c18b51fb859a490a764c5a11d9138662ae8e18944b06c451251e38cda4c1a8f0c66b260533a61988ce8a3b319b497851d18ba2482a6d3c0331b4d46be2ab8da48edf4b143b751918cea4952875c57b23f53b862cf8ee0873f0e7c923509187be43aa40fc50f103d04f60a0813c9f2b0f748c84f4f89c610f279dc6850d0e4092667c4b508fd1bce3798b9a8efb333c3be4a5194a2123c2488f0e9c3b167c20f4ab795862adc26589c69723424479d849109063d3a509ca1317312dde855848b1ea52bce7ca8e9895db0b0c1688aec8aeb15d41194a1395e6284c2608a1a95e7133c5c849b393660b0c1688af2935b26b45bb45f38e5a46bc2f94a0f9c3a283a4d8c9b1154147364e489bd059626da55dcabb1396131c4e14abb89a62aea7dccfb9135d2ae64e484c9157146ce2628ab69d9315d47644fb39c563fc41268fb2a3534964828ce3904b23dd2222c573088a17927e2cfb923d13f060f881e514693ee68e6891e9f2b3e4c2158f949ebb3a7c1208ea29bc337841218dee9d273a7c1268e929c3f08141494e1da5aa4b848f04e1b94de2a741658ab29c0315647d648df858e0b4446f48cf915a233c26488d097273c7479484891e45098607b848b2365095e018806b2232442a124c24904ae384c700824b1c11095e1308257047e387a130cb931cad092670d8261049209547ae4e1b9c363d641268f8c9c3709641208fc09c3315542a78faa99c715442ab855d2125316e81384951e192e4e1218e1a96eb090c3d44b4396861254245906e9687418c246905c95c3181c31d4a51a012124c7814a2580824bd2507c4df1c6e283c70244df944a137c7ab4a2584b209047dc4a179c6e095c7024a0f84b2090c70c4a0d8c0a18ea4edc9db1cc6382c1218e1c93b7276c7cb824d1eb5276e12082591f8926d616389d093672dd41638ae093632b041658a7093570e1c4d8482f8e5a20ba311c62326611cae39589aa936305ac62d49ab93564cd24d7c72f078926b65b584cb1401269e07a8826923f1cbc2f947d382be3c6a379cb93099228521b2c6f306c9130e66784c30efb283c50843dd87be0f74206472b935607a40f189b48e53044c255471f84f205e41cd83808e2f09e41ce82928c63025414845c7a4721df41e841938326140a236c17f08d914e6996934288d711ac283443d8b3e110420f43638e321c5c2d08287011a02240ed42d983de18c20a1c3a70535009e8c58ebc8047008c3818ceb06c5008e99e814306c64a842e083a3052e0b6499985d70baa174c87a802714b61c7c01184ff2672151a013c7030746431c0e183cd067e170498d85c722ae009c17743638a7210f41b1893e8c63027c8ec45c78b824ccc2ea85d30e160e7416c91b90c62151a21ec43d0b8e001a38fd2a10b821c2c16c91b9052e4d2c046861709e518c638593390c32294427f45c789a6)) (q (ReplayFast.packedGroup 6 0x110c2104123970a3422080c4e9260503562308123085a035478a90411c8618ac8228f7f0d02287206ac46102460a8c78c8df701aa3c5c9de937d1dc903562308051005a048c6338c6307ae11542718c651dca3bec0fd80770b26359c9bf937d0e82036c06a807d254e051c0808786854718ac2309183094a15242978531054614a48238f831c8e413401b8051095e12143028c550e8620841fa845b086e137420f452988c214a40078f851c964df49de400f895e15a41eb8681090a1814610800f00160fe440187430ffe21ac42d884f0b0618ca294cf811c8a2874340904888c3048c21685290a96102c7208f13206e460c31584a50a6240f47be868104b2148c3cb879310d61d142c685b321c6121415190388247048c2308529881640ea230c461024614a422a848108164f0c7204529892e102c81c412388c2120401a84970a523f949d281231c894e9607b8c218c0a15a42a984af0d02117c41188210e8a30827f2d0470022391a294c461092e128c24090490022392a091d0d71fc900460af80f707b600d402884af274a14a429083f9100e1dd43ad80110246025c03553a582be03dc01a8051095e117c9d98828a07f0f6c02884af002220a422f4cb998fe095c3cc809f0ee60492230c42d1972118400b80ef003e0fbc2978563207e057c9d293c7092622629e3ccef20894e966778f7ea07f118465c840b01de00d40af93a5090e40fa9d2d3c311323e0a230d3a508c232e420593c3208e3e0c0af80f711314f162b18654a78700d40af8e3d1efa3e0402884af254e03dc40393b38eea1d6c09191f1813e01aa230c461197210b48f853b18f2202643a053a588c232e401a842d02be121c81f91f1a34a12b492b8f7f0816410481b937d254d40fe7c0840b208e40e4291825919eb33d43cc4461997210b429e853107de00542308493090e102c81f842523e2138c823503fa07e185c82251f18a7a108c212843709c63e0481c87cba6fa30aa230c53107de005429e85ff197210b43e5840b208240ec6778423084a0144823843709ba03dc25793a508c11f2e65c815f0a620fbc00a853d0bfe10b471e8f7f084a102c26e8f7d0f9633bc7c047cb81ee11843e593bc9c7b152c01a852304b21e6461387730eb2027c037800b024532e621691f11c0e390c2058e471c8215a465c8563179a005400b933d1c8a03dc2578e3d0bfe14f422f8423104610dc3ff83f29c7b155c2168e43267a391407b8cc51b2638f265cce070aae392c86086810f2e1e4c4358745197218f28f8ce4323e22f3400b84871c8a4cf630b925789c611f28f8c4931c9546ee11182bea36346c4070476b82821dac674510183c2027c32c46f98bee416c2d5877b0df20a4a878c38723e142b619482cb1f71416e0b5838b0331415629793b09c030b544bb4d6784b2495a696c29f1a4120ee2718d2c90370e8c86344e182564daa21dc513220106e629885c482e7104435181731ace138441d81b9103610ea6cec5d91b071cd42fe4d7d83ea4eca6bac1530cea1a741918ca184460d425e6c4a31203158c1f740e781ee331428e8ca081c303840dc80e68c5b0ec40a08784848b05245e68245194916be31685af0d81138628b890109c135be39e83cc9ac30e8c9c14d398e42415268ac04f19f3153c6ce4cdf8e7633aa630c52d0a6e195241bc73b18c12026404883698270b4c10a80b90b9e227c90b80e497270d04335869696872d0c5c9420b8aa2082a16bc2d7182532ce82d81da98e7288c9994c2d8aba154482f4be38ab6154484a4bc18aaa153c2ac90ac94ab153c7004a238a8214cc2e2458f840a4cf2170c8250ec90b6e67690eb2321087639c83430d2d0866335831e842f27cc2fe42099a2a085c9e182091b061c6438383bb1afa17f42f68ad6842f08246c183b70776263c6b78217085a30b210bc2091b060eec1db898f1ade0f6468a8149012a1e2465982711a7208f42ab820b0f221e6c8b0821717c600c45128d750c22086210bcd15029232cc11e82891ac202543c48d390412360c2ab820b0f221e743cd827107760edc4c78d6f07b206c45f1804f0062086c5128d7501fe1e7c2c78a3e84132f0468a83b7077608749e1859d051a0a1c6168cb3006e007c0a4823d04121e443cc87930ebe1d149e38d39042e288c16d421981fe086417042db996600dc1dd83b72786263c6b78079029208f405082cd1afa337c878421787760edc9e1898f1ade01e41ec8385029207f40e483b9076a31cc8dd819101ea02843a082c9042e295210eccb317820edc1dd93c519f2263c2ce828d1ade0a1c61683d900f230b401b801f1a2a052411e93c71a720b6c104821d0f22002c3ce821aa78f0edc1dc82ea85b730b41db83bb159a052401b82db25be2f8a9e2c385076e0eec1378291012a1e2469c835515992f0668a81491ac20a2c67c93c317c6013c122828f185a2f0410f8cb2a787052414f8cf8a78307a40f68944a77f07fc03b8740a1af037486b53bd895e4a9a209c55b082628326abc0f7091a1814230451f8ac2436228dc0430161087e03b821e82ff05fc08a421f8a3e146c28c821f04e9147e1068d570f22147c9ddc7ab04e928762a882591439355e6ab820ca7731cf42fe435781720d5a9dbc669096d492e32486410a8d060e0c1924aa76b19a439d8696a7670e8415753b18a7a) (ReplayFast.packedGroup 6 0x251a9d2c3dd0c8219246dd538783de19629bfc3451ac14d6639c91de923f1ce434748098b9e202448f508d8e721a4276fc83d242e227a76bc66b06413b4676f8ed7211a10b47684839875e1c9c41c534d8b9e21b241cc5cd10714d160ea8448a67b07cc056818ca6430ce40035305818646ea8e1c38b23854bf69ac884290371cdc40d506f9fda3fbc2148ff295db2bb4247848320dd4bbe2c0886ca5cf0a6c14a8395050d4b2639782cb0be94aee8ff8502a5631cec8634c1380ce304a956c5cf059617ca940c09f1905074e0e9871aa4b719ac18e437b8d2a001a0bcc17906f5494e286850b08c548b60fd85570b22496c88550418e7645ca58cd0411631051689d8144843f00dc10f520b8e760f328edc6e709550876335821ca3af443c1f340558ae201528dfc691209b1c243754397872e41328aecdf719d61cec1a64ba383ce019c5d1515b862a08da7aec1f524b91dee3a6877b24f93a4e74982591eb943b60fa9252874b07d41d2915ca1d31a8454d50e38e7a477a1ccc73707324c148ab50df84de171a86bc38b250142ee04f8c06a0f3033c876504da176474a824c3410799411e2968537042d41162d985f29d431cf41a84e9b9d363a82820c38d255d2c6658c92aea07b1aa49a5847ca077005c00a81a3030d40e658a8b25169e0e248b650378e3613bc81a41938326141a81ac61b08f940be53882c9154140b61cd91daa057111c9904fbd83ca46fa6e6cdcd085e310a563d20b158d2a6e0f291ea94db29b47de8a9a9fcb16941b882869faf139435b4fbda45a47427cfca83099e26e27c8cf9114f9231646988c5059623327c8ca85059629a21efc3df0806456c3194ab995722b027c2c5970b321c6a451c8cd11460b244624f81a6464b9a7bfca7d12a20b245344f4f936e0b3449d4ae395c6431a6a8c52d1aa1390e201867525f926867a789a09283390c16982d112813df630b865493432c944d0897c9ef72cd453f82d312ed3d3e7a7897505a629f27a7c2d105aa254279bd2ad1275261616889849e3346542a3859d21dd3bee2668efa96e34ac44f64947928e2722503cb79140e13245b84f178cd63c5639986969e27165c2ce91e69e23271c56184d115613bee4e084d315693b962488bba9d9b12447a84c798a5e31e2142c2850bba479a725c1630227044c4124b7b84fa0a4a583cb0713da0ca45924a1b96f6286c2678ba49c8b12445c24947928e0b3c5014e43927626f416a89c89c8311a471fc14d0c65386634b87330ca925a630b847c927b24f4267896899c7338c70c8f9f0a963e7271ec63f0c8a151a6fbc3a123352e4e39d8b9296f72d1c26489ec93430b3c542498ba68a268416982d1131526864d082cf16f52da63b282be9327264c5b48ab29abf357c795848f1e6d357e248849320f52da61678b6895770b4c16a8a9c956f2aec55b4d3d8cd219d41a64aeda0ba121483145778aee19a42044adf95da2b7c1638b6892cf259c16282c31309259e56f82cf12cd34ee28385031a6f138c255446d88da140a4c4c4a721f1035629e80d492d70f7c20192ee9137226c4c4896a95c7071c15f4989858a0b0c4c4496b92d60b3c5714d2d818a02fc2114ccfa576256a637cf8d0d023e42631c5d90045315614d80850525062e0c580f30251055e2e0829281e3055c07885c8988f093c5c2c55d1abd2df637190d890d343ac3b28b270d3a3baa42fc6e317a9213e26989b8903f13241fe8b1e8baf175c9a6478b8cd21a5a3b5c7330dd61d7e3848c688e97030c15f46338cd212ea22ccb1f099227821edc9e1000e134c5914247a4964d920b1c675259103f6271862281f30a0406dc6b30705035613e910c8123036c43480d5085e3dec7f18091047646bc3cc875f0eb21e443d5855701aa10bc71f802d085a40b406e8c4100da057c0b1800900a2028481592d120623f5c2f68593232641e42da40db885e0354048823b0f3646bc7bd4091885e035471f8091085e03541048d3d085a40b406d902f09c6051c086840d087e108420f808f0a7a333c0ed40db885e03548188b8501aa10bc123903507b6115401690311a6e34ec216902d25a210fc7eb82e103fe01dc2c98fbd049a013c07e86330f5601f43a08d2116fa03e422c82a9054e3c442538f7b15523b3406d881e8c671e442918f7a81fb013c126856b0b2601dc0ff83db005a152c3868b53109e1e2c3a8885b054e437c3a5806d00de162460680fd01b61daa123c3db08aa10bc06a90310a9610b48168605048e40ac968843f1fae1a041708fbd0ad6093438690e885c30b847754247885e035431990308023121c008409181aa10bc216902d0b560254048844b02e343d414a409181aa10bc7f1903101223ef42f6854b03ba10b48168c47047605c49688e3f1fae0374123858d0d02475c81a8481094e3dec788815f1c79091e2c98077005a216c431885f0f561d643af8867232601c405085b502be41e20b8c23b206240ac94f88651ef61e6c6a5409181aa10bc2f6854b085a40b4123856b0b0e216c3d587431a5a3f5c04892d102e240aa623d0311fc638fc2068f6101ba097c968843f1dd643ac4ae88251e9e479a0b8cf79188e12bc21b8171205d308624c933c970b40ac319c5291fc5160e212846118dd14a601690d689d3168c274842488c33194593842085474e1c40141478116))) (q (q (ReplayFast.packedGroup 6 0x23ac1a98ead05921c942d888f10fda1f943f3869f24421f8c40e914f10a221ec3618553237a4744131856f0c020aa27edc09f1b593f662af93108de7130c51486f299ab017466a4fd58e5a47ca7e6c09f22793f1606680289f771b9c30b926322ad3c660f7917e9c7b12dc676866d05dd0006000800b024d387e1b983a89c3b1aa437542b38ba20aca6dfcf9923fd127e38887030d2104d60fd92a082130114084849f026936ee30b849d2349163601992a700a2201c3a1875b10b601bc26891988b17163428c858a9b1f00bc6c74d598ae64a521eec3dd1e31335e1ee8e3c99570f749ad4bd787ba411a5a6c3dd242103561ee80d4848f0f741234b1987ba492a545c3dd274d10761ee841c842f0f7410b418387ba060a0bac3dd02e929ce1ee936694ab0f7490649f387ba4dd24d9c3dd241105de1ee81768bbf0f742ef45db87ba176a4d5c3dd19ad253e1ee927a92630f745a6492f87ba49aa496c3dd1b75249e1ee91948ed30f743b4491d87ba481a48cc3dd13e5244e1ee910c92230f746df490d87ba45aa471c3dd22a1237e1ee912491b70f748a248cf87ba4322462c3dd219500a61ee80288a8f0f742a348c1a1ea118470e936c917f0e8409d48b9807622d630383d083a70524665824b195507460e881d289bf14c426f43cf8e420f3a459c5cf2591228e1de8b18827f04fc46244e182921382450c51327590eae01f83aa911b0b149b447cf8e764122122cbd704891eee2ec91ba8e63157452a46fd83e24f02331c1ed26a919663328a728c631cc44d9453387ba0a7418191c689bf14dc8bb43cf859a434a09ec20102790c162868662855307fc6ac42a7a5aa137a0bcc3290f9d05b6593924c82af0e9c09dc157279e04ea0abc533027605e464d816d0606081447a88a511f218c40ab416d840a0c0c453891d02da0a4c04a85ab12361cb49c3415783e205b414980950cb104fe18182c3058e247209dd3c911d622dc103820502f22a2c09d838711d104ee102817902760f3c09f93c902ae2424181823f121904fe1e78207040a05e4545813f054e4f2448742a7840e08140bc8a8b060614cc489823f859647ba09fc20704060a9c7dd823f06be0f3c10282a9052622340bc85c1129e05b409f8095117624740cc914922e90c063de87bb03820c1437e42a9854e4f1c18182cb0a6623e2153c23f079e22347ea8303054e0aa42848179076608141af830102ae18c2446c1f103de079445d813f114118c639688f8879f081418188bf129e0a4c09f85330b56246c3c189308277081418183cf0276246c45f853312620b2c3978631040e08140bc8a8b1356244209dc3cf027608fc446835f1fa92236103820502f22a2c446413b847e0c0c101813b05420a9c7da488d911a22e209dc3cf040e080c0b181790276387c2e088b31fc20f3c103820302c647bc181829d11c60b2c263892c8637173c1658fc482770f3c4518509079e081c1018303076614cc70f85ab116a0b0c0f891e50fda070409d831b064619ac1a848b5860622ec48e81e50b9e0b1c2f948a386060a744668533118a47ba299d3cb02f10f3e103820302c60f3c1b088ce847f05e411f8661129d08fe48c817906060a7410282930b56170411f88bb119a246c48e81e511be173c2f9423f82f2081414985c10b5605b404a891911b60c0c10189270a6607c41c388c1114622d42e78f631f5e08fc7dc49279232236c181829d040a22fc4d883871f99246646d81790606081448c891b117e0e1c1498fcd0b820b2c498491991b605e4102816d0526170447585ab012a0c0c10181f10a660e1c46085cf05964c547dc453382f20c0c299820500323f3416588c1229a24bc37184f51fb6249c1f7848f1fb1236e103820502f22a2c45c8911040e08140bc8a8b111b243c0f28207040a05e45458303052616ac2e092ad12251be634d869f0d422462227c03125bd05e646d890502da113c0568179012a0c0c47488a501720b24446444f8e4a05b404a925b116e078c22788f11d5a1be4474525b871a22da7f0c20704060d0c92d4fd58606081c10182051faa3f8414f8fba91b7236c47548a386060a7416188a302da02b445a52238586078c91148db827e081446d93068cb316ac32c43cf840e080c19f831d06361c040e283cea4d30d1490548db8e7a33ac4a7458f812a4f52181c8db040608147cd830286c3080c507430391b6163c934845286030d841808303229549a610182050eed3a4e0b582d8922f246c459c8b30992245a6f0c0bb24d1377e7498de11bbd4d8e19993628b1f033c2f1858e889f081414982910b56025422753d58b564cca9e9c5c125a64cca9e8c207040a0e745454179840e08141cd8178a79f02b40b653cd87464f2e1028156a793081409f92d305214f1e1018fb4827f0814644813f260f288c149416783ce019c0b3505d8e764c1a756c1851d593c8e7918483090e3c72791cf2309224172376c91f0d2a1b2633583468d8f1b2437686c68ebf191c3af53c38362021c8fc53b38bf217ec9b542438ad61544121858891af15742a78f728f6f00f43db48d391a616cc46b51dd8cce15f23dbc7b707cd400e1c58b289d5b081c10286b50705253e969816c9137226c4a74abb89e61aa428340e78322039a4c9cead200610bc80c498593262aec4c28956928f1cbc8ee49419282) (ReplayFast.packedGroup 6 0x3bec3438685210d3df638387190bf93c468bd86209df7415c34090529ce3425c8574e3d8a7a0bba6d6c49f0c4136862bc915a9ab312446fd4d3582c237ea3e9c7d31c99335696d840c95772aec27f4cc9842605240ed88cf10e532fe39986ea997b06ac0d081da91e3002c09447b78922057c68c87b70ff6002c4784cb7964e114a650cca1069532ce8ac840c995312545c242e985d2151a64fca730e2531ae39b8ae2982f11242294c11861a4b6a605c76f047130166da86950abe29ca5fbc10700512f9e2b1849d1ef92f764bb893f023e252a5e9c09300512f4614085a89797042c0aa4bc5858a0b3c5674b75852a0dbc14d4b2b8ab63662570c8c509712ad641884d4955b18741774a17830205f40144a01829604524e1c56107b9259648d825104a639f24a4c36907a5250e02d805703b511de24c8476926b153486a493386ea076a494c55d23a916f625e80730b79249625392b2924319ac954491b9eee409412c8e3a922f0adc52d491583b605d42d6400380063352488c0031ab1243e00193b2921b000c94c490b80063e02484c0031f0923ae00190369187000c81a48bf800632ca25fc003097d22ee0018c9e911b000c991461b8006186a43fc00326d521ce00190b89057000c9b94819800632f230ec0030c391df60019090821b000c0864775800625923b7c00323591c6e00189108e27000c4864705800644c22d6c00321ed156600190f28a27000c38d41db8006076a288c325197e349450b41e383c60e1c40c91c48987280426089fc88f311e42618ab109922ab2261c4cf236511e64e089c30982271a1e8ca730d25090e1c6916c8397133c59d400f8a9a003a095c7930e8a4a7a001c1cb07a2302c28888eb17a219e4439812b0ab2000c12187a91056219401f8bcb0f361c145f343d18a222f4428984791796124c01d84c307a2181c30288be87a30f445e8447997a2156c31385111ce22fdc302848508f218e443f879b0b5a1c165e8876f259e2f148608c048b5b2f445f3803f118511e67388bf7090a11e2288cbd1090216b42888bbb17cd14465e8855b0902129424b8bcb17ee00ec30280f70a22117c2578bd310e6000c340888d0f5114462408511105220843ba88792206368450645ad8902302c2518be717a2302c5c2855990e6223409541cb839623aa23cc5130ef909860af8558839719e4382871310e61a3c00184790b5a223445d8cc90396057c2438260917700c43d442618b5a21cc4f288bb094632dc66481cb0a9e0982482c487024d23e60188241165522ee439812b1176148a2acc5591a6923d64f584c113cd23c63ad8d8e91d7144c5d548e987420d42461cbe72212302a45fc5130a222f7461b8bf69177446445d48bd89062e1245dc031009e090403742a580720f9a0e5c511054a072c2538c6b182d22de4a28943098e2522455c013232d22a6186834c914f12bc7bc48a58ab62b82446c213182209345e8482b80762dd232dc65b0e4e4bba3f3c68117791d8e028876283a732a40e947e39e223bec55a84cf13951e8e8758cec8ec712bc0af80f709ae20b43a1882110551a7e71e814d0971055e4528157120a1d8c47c813b074623ac1d3869f116d1d8e09d83a727a5055e3b18303114a0b340ab88f88ec7229418180b902760e1447a91ef248223ac1d088b68df31c842d992348d3f1cbc09d83851fb60c0a2e8c13b0a820e9c54941578896055a2c7c1ef01c50aa639685f484c716cc7dc423f82c610220abc13b070a0c0c1318157047e0b342c791ef0551163e0f7872d102e210428b42a9847e098c154858f2392055c181872d0ade21d491a842d1905163e09d8925074624522b7c1ef0e5a44ba11fc2a9027622ac11f83a3114d0c0623284b8847f055c181826302760e1411f42a9914a098c0ab8303054f0b342e781ef2089055e18182630b9e04ec1c288a5059a02e40ab82a71235055e0ab826302760e842f392d318e5055e09d83a3055204ec0ab83a71179055e18188a50172098c16682a90b9e04ec1c2815711761cbc99a91f726621fb440e842d23910aa6454813b05520e8c13188eb060602e416685cf02760e1415342a984c624d48fd8302854f4cd42c791f684c70a9c15488a511ea04ec1808263072a23a2131c915121e4f44131430182760e1418182c923dd0aa64528301054e23e4010801911ea15bc9e682a902760e142d585d10ec6451c43d869f11861a8439186c48d3f04ec1c2816b24f917460f783030172038c04f88b68adf0d4c153813b07520a9c9e988f886030a9c45b88f5114a23e418093cd0dde2412180c303114a0b2415388f927a61bbc49042a782760e842b7813b070a0a9c45491ef114d0a9e09d82a7060217441d38934860304ec1d38920854f0c0415385d11212080c1038163122d174609d838523dd0a9e09d83850606080c48d89230e4a36b499887ed0fca1d9c40e914f107a4744810802d054e080c103890b02c624a446880551fc21e8c499875906bf132c684430182760e1418183011236248c39293310fca453c446869f11a10c0609d838523de04ec48a83010736243a180c3030ba21be439181ef0a1202e41d982070406081434f88cd042a22347d78fb106be0c0234fc20304d115be18188bf114a0b2447542a981624cca131c3030ba2143c45b81e1120a04ec1c283b30752)) (q (ReplayFast.packedGroup 6 0x3da45c28ff6a7a7354483153c7a78e0b441638ace8d231ccc34853d18d2a268c0034f4f9e9e27227c3c7371f0d4f3e3238bd4a79b4d3c37945a38caa4c2c43f459f8b3e168a239c4730c651f7e27187dea70f4e1c01e80391d054f2e63c8bd4a79307cc81653c7964a0b0c56b53c1a0aa2f529d9d29514f94eb68818346a74f0c9434a537384f20ea297bc6470d29196632c89271e751ca60838728a42348445428951059a29a2908d211058a0b4c56b521192fa0b1c4b141cb898a072a235c46b09551de697782f082cf1de40b345a58b4a16847f05119a5de39fa197c32f13b9418e34692f68ff31fe49084eb387724462754d05f0d02418a548c73307a10e667548a911d650e5e9d78399072e140a995c6591955498e2e18f3a9d5310a475446b1a656108c21086b11fc1440639391009d5310b4754519984fa4dca70dc5130e963f9256fcadf1c353fd663293af131d3fc625e84b7029a308209fd223027d3cee399926295f743748cc49a39e763fc43408ff492df268c16382d312dd268e4d182c515f54e9649382bea70f3aa401a8f02a6eb1dfc4985373845e151a9b6cbd526d7167414841b98a7a06e29b4c71106454d9e2ce8a92a6b743ac2bd816c9b0336043b65355a012406c2158eb4a5ef1a2c4848b18a50707140db49c3a446270a7f6d22327491a963528fec87bb488c1ee41ff83d207fa81ac5d520693eee24c8fba969b4a0c5a640d58a5e035226fc53d09bd24b6911892c9227244c911d2f702ad42b627184970a5e109400f853108f91dbe109876e87bf0f7c039503d871a488a404c2cb10113fb6384903c83ff173c856407d83fe01f276fc2c91dbd390e7218cec8b5f1c9c2d740e78076039a0cbc38b032d05de10381769ecf3bfc7f68f67248e3fd299ac5bf08a2055c4d989190af94c8e06881da85d30714157417d82fa0ba22d4c45102ae16a24b3c96726454cc625584f708fd4c8e54e8957059229ba988cb23261b27ac1998a82a1030c7c84088cea60f13cc24b8506a5fb0a5414392ef852a0da414d520da41a43da52ac5070a06139c25549ff89962ea24fdd08114a927de24b84f293a327fc4fb89d1060e27ea971cacf161a2c841838b1aa3b70e741e991daa5bf09fc1c14dad8b8236b296acb2313d60ca458242e982760ba41c043e3956e1f8c92784bb080a0f8a695c10f03b53076695842f183912fe25f89b2a5a716e460252c9897a2ada90dce4f085e39627d9d21b1f654afe93a8696974f2e9c59151c982fa2472392c34507510f0659189eb16962c4c0f483890e4a0f0270ece1d09fd0ba614082e906fd400e8018b0c9ceb4b6c1344df1918a12ea2d4c9190b512f5e2e0873517ae17f42e991c89bdb39d46f684291be139d6217842b1ce94ab6086891ca5530ed41a44a35914628d2950cfe505294a6639192fd0a2d380e3348f149b5b380c39a8f7d24ea2f5c6d6877519ad4a5619b8006887710ec289527d8e722f5a93dca73269549ae5398c68a4c729cc27686cb0a25023e04784208153250c11a40a3814602a401448bb84760d421b6c36d1175475627284fc866b0cd400350538d5647527c3c6a90a2539368298f8704b2393292dc21304661dbe0a4876ea45b0f6491647a38f46058a928c1cd0126233a556c38102fa2ab41be42d785ae09c2926c3b9119e00a40ed810f0645492e05e92be8d931b243474aa195de2a8255ecabd139a1324562523b8956068c27385028a2314449285211897e4dc42a3520da41a001a57ac14d15e92d9e3388b66a41b0ce419a89e0a4130edc0ed52078276335c3754069806201a2901c535081147de467834e8c9b14b429b864ca0eb1014014503f890a40fa74ece9d085a41d28f9cffd1c5a09347da51e59ed23ff412c8e2ca3ab1cd437551c999ae42fa8e3c92f1ced3fa601e8ee29d4b3a940488fe8a38b05840b28df4a37b079c4a64139a47604e282bc4b30a2516a62d4854695eb11a425c4aef937a132454f446b88d6140a4eac9d515de2bd2357c3830d5e415a8ddc087089146ce023892ea35b21fc30d84aa96cb0adc132411382261a72382c3b70a261c145b2503b8d5e0e0a276ca730d1d0dce1b984ed2075465e35a9202a32b29cc48f517f8abe243c32a517790fe48fa81ac5d32069055600d8154a2d7472c11c515b8392076407651578a5a21ca8a8cec31dd5248639d8920a29b250c118514599aa09a289ec70906da0c8a898c76f10e544be41284089d1f1b54747512581d603a40ed5119932e144a886d1ed08a544261a3917aa2071ccc4154a39899228e2540c9b91506132454046c790f61b1a87bc9b9231e2a0a879c2b5064543563b78236a1a70c54289469f8f4e1a7a868c70925c6432e2cc8b658d5e151a21dc43b0ce2151a4b8c975127e0ca44b844c389862d925b3c4030af92d965b28b6709922792261c4c3099e13145b550c9800e27c48398b0aa17310342258eeaa123479c38190d0a0af1acc2a3504987fa1032823c3bb122245627a4ca8b26193cfe08691a49d1f1b842894e8b9e7e3d22744ce891d1e10a474549978ce619bc2a348b7932e22da81bc29d060617842ee9035963242fa2d1c5a30a25408600389e509a62cca7f0c68b0d1a144a7edc59d0a8d3ec6086862482ab007c0aa4faf8aee1a3a7c2c6d30dbe144a69ac1651a693e0604480d09df7) (q (ReplayFast.packedGroup 6 0xea21b5ccb31d320a441ff83512892011c9468a23068e19ac1b5839b1f4e11fc87384f7064630dc9e984aa88ff0d1c7d3866b251a10347e184ab034606b427b84530372000c23f8447003e49321b5ce9905220ffc6598351068e19aca248a0f251a0e142d5832507520dac873913d081a11343e483f10e3a1a34a068ab90f0635e64d88aefa2da2bba3c1c72b14da2a84538878314750dae6598351251a07e4206836b088e114a1b5c2910cd60dac37f93cf25e932ce1ff8047251a0a4474c834706a235e41898cb327ae015c8ee4cb3a06e08bc65790ef1c8232ca6bcc351068e0c341488e9914463e4a1ffc2911d32288c1a883470cd6480450783ff21ce0c8c08391c70cd6439c455840d089a35440c9840887ff0d44a248347251a3a6451183ff025e24521ffc89b068e19ac0fc83ff03aa0c8c6bc902b08190ffe1a3866b07521cac192836b0dfe434420683ff15060fc43188a6ca89340dc15d5447825a471e09791c69f270ea47c99250a4034804096812f195e4946875840ca403480445583a91f2647766a882349f274a3481b90ef23ba073c7c94fc38d1a4f3a449c4ab25ea224a7c9d2f507053d6e0d985069d8f259470b825f1f5932be81b853321dd2f4e36e85bb285e3b1c2068cab0956111430d408b811632ba48ac3b908a6103421f84470802494448a8bd303f13a66374829097df42fc41547c9a69210321bcc18d196d0746187831106f207440ed4731a0c648fa152c2f51d321cc47cb8f5b1f26382c6068bef05491cc63e487311f85477683183470af647722bad0eb046215d402b844894db145c63e8a6c916b2bcc3e488b4a55f31f453e50039146400c957507b8eca40a64b58eea97a704bc096817517a522d65798bbb20f622d48144fc58192112242ac5cf10a917962f28512819303247e25349921211142894fc3841a2e143c890771f864d2472e4ec7a85e503a74cce99170a3b1aa00d3f309822c7c5888389168131c60f38c12888731c422152b7a85212ea0cfc1a9033e076a8d5d4011049454e00a92b68bcb1dbc2f24fd78da2187c7eb5057a2a6139482b91aa917f114c624840107fa111c45f544581262312a21cf4909fd51066a890d928452f4e2008447087e2f4a6e4c48f090637222f8c977163a2b4459a81ed0be14f369e68452a203001c524897715a2440459a543f899a001a1bcc1db06f20bc2a1ec8cf06452f8e2e78ace8e631cc45f1543b803a306a8d5c61b235550e63809430a86f2c7463e8b32a86b2094379543393be27c41c489e0a7e74fcc59145f18b9e3ee22c0c5810be150bea17840ca8631c24388843aa85f0ffc2295401a802188aa16d34f08a5500671083d286af0ecc1ab40e1813e0382985d401121b0bb4985890ca8030e0455681cf26165002152c731054950ae5428a8312a229a49408a32a79f1a2c9e754298e121c4438a843aa413482417754279222151aa12ca4f169e0e2c58a4b3b967613144f551c1885610bc851490b835606844854b7794f628cc1c38a7c89132ddc8e08f4d09123cf2a11ca8b09e550860038b1d06562c0aa0fce5d01ba3b1aa0ec8db0dd5506e44e8d0e8887110c0ed5419a75e13f28ddc0812375505e2148e52a3f306c48fc52bda57a25d2a0ad21b1bcd432e20190cb08752f2e8ce8e21011d24ce5e58932a827001c591833713d54b4e096819b000600a24a2c1e1128924e60f781e5127128c6518941308a2055c969541384d6504612490f6946309aca084a1f943e28ac2638a30a823144493a8db521ed503e321864b0a8d503625584b527f525564aa916d12b5502e0fc9409911a02c2a02d40512753b5e76b83269e6f3cdc4af540795062a2451985c714f550164de82c9136d29d655282c914e9465e8cb8502a80704b44984d3f8bb22d32193c3271a7d4716003906b899a13444f55067a0ce1a04835518da38a4632a00cd2b05dd4ffe3738506a7fb38145dd8e2ea7f712ac2598192830f006c0c38942a2ab455450f4bb9806600f46fc40a39286028a55acced27f527fe3fb8681156918f64ff8bb88c6f18f428e86368ea71d4c092432d889a1022193c32d13c20c9c4ee432d86660cb457f53fb8eca489c03953f98dce2f9a9fbc8250eca12dc25c8579244d4fd639c882aa6e30b6c11890eb046605449b842f19a560bc29f9cb1307122d2a88dc68d10fe446a9f8d3f12156121c7a953f1890a124c7a653ef97521314515511b8d6e3f821b5d11b061e0dac0ed53eda65615cc79d52638b76498a9f5cb9d22aa2e529f4c6d70d963aca9f3cbd5140b1cfc48449fd93fa131c5025283839a4a0a9ebc1ad0346076a8e6d3d70955280e335924c93af1a5433493b71e2a2f9a3e1c52d0f850cbe003832f000e29e419889b8936b47344da89d70586280a9f2c0291a57042c69553c783da0f3a79cd0370e952b1e4d891cd09a62b1a4dac2d113693a2e4f889a90b8e277a744d3c71f210ce62d28b18865f0ce41974a1b9d123a2c216842f1e71284e50d8a1292f325ec49f84c912f12cf65a389ed09922cf28eec22f23b94dce14a937305354f8e1d1829aa7c3094c5c253df99da2eaa9e7c909279d4f762cf841ea7b716cc5ce52578a7a107a358ccef0a7a495a220c4410d614f669a386192413043c085920905d94f5e273847e93273db47b88c191ec90e661cc8992a7ab) (ReplayFast.packedGroup 6 0x3d7c5f7828d015a479c49e4befa2522fba64cc4050de52fbe8b986ff0522449c84b859d01124cba5e9c33f1ce92cde87a8290947b3e9c55b47a18f42067c1a08453269e2eaa3d0c7a1081a1d940cf834d0e7633ac22991ed141e50aa3d0c45320921e824e9c33f22891e860cf83451755131e26384d313a51cc651e809f12bd1c768ac82be854b097c1298e0c834f2c9c6329078833f2cdc15281a7040a0a2c146819f17a61f243d0859d064a11342068bd507e243ac5078351068e4bd45f7871d0e622a0a152c1a7033e1e845e98c9904f20a2c146859d17aa113410287c90902439c6508a0f1e7228d4152834e994310348e58eeb1b42064a64cc5c30b3a081493d835097a72f4c3d0840d21d6283c1928a7d15063e4463e4bd3833e4cf42838b37833e069c146840d0f42456c2ce82050b864fb41a8493d915608e23e4d097288e42ba3d0cc9915721f2439f8c99033e069c146844d0b3a17145e9826922b6081420691cb127a4b6c4128b37096611a49a487a104fe00a424d80469933067c0d3828d089a1f2413490e7267a0894111834b081a24f42bb819297a72f4c3e481a7051a067c873844d04d210348e586251dd615dc99e819297a7069c145828d033e1f245e9844d04d23b240dc873f212e456c20691cb127a4b6c412850720ae42ba5e9d33d0a0d22fe1028227056e327a45ad02925b51f260d3819f04d20a342268ec922b6167410285c304d2103464c8eeb0dba10ea0cfc19f0e221c0c38587190f92433c0cf462584d20d0c96d419f834e067c26cd2d10819116659182d5168d06a67b5900504b238ba0cfc1a9033e10348758a0f11360c9422983fd08b111ce5428a7d12a235b45344459954231f4541419fa21a10340d4876505ea069c8e59143033e120413c86250b3a0a3414581b917aa114c1fe83510cf222d48018189117e4cc407789a108e5067e88681a7077610340d4876522860ad4189840d0c4a069c2ce828d03722f5422983fd06a24bd4624850709fa067c2798189234a268407784d8833f067c28341a984d210340d492db0686114c1fe8baa8353069c134840d0af6472c0d486250b3a0a341458205064a09e4111834b0cf22c6420681b908a60ff41768481116a400c9f98189117e40e499880ef09b225e416a8458917f04bca0141a9834e09a4312859d051a0a2c20688bf06864b6c13c81a894db24fc16a89e08353084c0a481b917aa105c97a840d08a60ff462481a90a0e13f42798189234a03bc53684d994a21362536ca6d176f2cd47008b1c94db50046af48bf84d2103493b93cd25b506a645f81a90a0d18962298625081a50bc1fe81a7040a4cac379477d8426052410282b5044a09ec9f24625834e170c229840d07fa08142ce927b1755111e2558a550ef9100605380af005106b61868bf2834f069c0d680ad015e029c147813b080209a42068453088e0d1c1dc88cf197910060d381ad0802354405680af014e0a3c09d840d2396114c223817500522c9c3124401834e06b4056828f027650bc995847f015e029c147813b081a02b42298401005205d4593942f088e189666e8cc8835b069c14781ad0c4a09a409d8bb7068e0ee432c844514da400c710850294db283c1348d5f1d124f52398cfc11d1229b2312c1a7035a189232cc1b91aa21cc49e04625851e04ec20691cb0c4a084c0a4844d01d603a448e8eeb021a38fc53346259aa232dc22990eb04720ff41a18baa888b445c081d3510206041489241ad834e16ec2e1828f027610340d6826906a20d1c1dc93ec835b10342dd85c3051e04ec8e5865925ba32642bd844525b6304465593e9132e18940d680eb01d24ab20d6c28f027616ac192935117a606b25dbcb271f36114a32cc3bb0b76170c147813b0cb232823e5cf691ffa38b43e58ff895ef2bdc5db4d4d862a0d2a659c94306264c8a0b6d35b122614dc0b648db9956236c3124893844609a22f8d4410a0513669c38e0f24864d54094854d0ee21dcc3fb887d07ce13647f14473a70e383c92193550252159c2a687711fc638a43fb8d1886d7073c0e381b6834f3a645118291034e0dac2f88cb3008e3534449915b212e439c40c8e7703e6145449784fd08e624f2449c5ab1eb631843458fd90d1a18544498269068645aa7adc3250359353674c8291034e0dac2f893c1217e43bc0e3837899673a6414881a71eb52ae6134834319a924f66a892fa922b084c0a44893868e0ee43e4478384d20d0c43945f1944616ac192873f06a219441a5826907724d8418a822904460c3448490f9008e05d40d68e7703e6145449785e523aa28020d6c1ad14a217c223fc26906a10dae0d38e990a0d06b649e8d4c834f0a4474c836b04d2069c23f878306860a44109814914463544831923b035a0de44394783873609a41a583150e7e084c0a4890904464f9c2558fd70f9111fe0d3836b04d2084c0a482911d32288c23f83430e4a3544831923b112511fe1b5826905223a641a5830d07fd069e1b58269042605241488e9908fe0d0c3c181a7025a04bc0ce8943195e24523c1c36b08fe0a4474c8a23075222ac1a182690f0624566a882388f070d0c1348213029240dc11390ef20c6073c97a838303723d7a23fc29106d609a410981491d32288c1a590bd26c211fc0d3812d025e06740ed892f122911fe14883ffa32e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14040ab85bf0b7235bc37e82e9069a265c15781c50e7a415c2fc844b1d661c6c83d93de8e370a44571832306ee356a174cf5b08de1cf40ab86fd1ade09a417482af038a0ed42dc85bf08161fe45d5446f88de1bf42bec35105d911be82b8f5b0dfa055c38d90af0afa11bc1f59062a173204c447506384d2084c0a4826d20c60d2a846d24f175511be134826d217a0d2c115822908de26ca2bed08d0e363d6c20585030bf217ec2dc85bf0dfa055c136834b132e3acc2be8a8aa11b415c857871b092e4a0c7ad85b90b7e1bf40ab85fb211942be82b84a50e35423695b8baa8e373d6c82b85b90b7e1bf438d4f7f8a0611945d5471b82ae103438d896b24d904b609682688e3742e4134412d825a1c6a5e2cbc51efd0b0e4a889750586258a831d361281511be05780a702ea00a42378a008c3f28c42fd85f90896103485c876521964542174c213029217e42fd85b90b7e103485c857b087626cc30f8825256e0ba41a544bf842605241158313097d415e37e8c5e9eb7069c37ec1571eb6412437e85bb0b8649ea37ec695217e02241ee851f0e761bf27add0570b863d6a82bc1572092415a6f9c25304be37ca82bc69501122c249b38290a09316fc2dc9194a07f0ad47c0503d8b7e16e4539908ca0731a8481e503794e61a5a2f8c55f177e17c2815ca7b15120e2453e50298946350a800c759026b002c03740998132018c09a4763890e1d8a5e5d0f517953f6e99093b29fb3488c9d2436d8dfe0db274cc6711d313f5e2cc8fd69f0f0ed47c34fc5815a4f2229dc53b24f9035691180d497ef081c5fb4fc3840a3f6a0a2c72d02893f06302903e8cb7143432d49f7951627da664c20319910db6385836c95671ccc9034aaf899e24ea54eccf104d529be0e681d5288915f6115857c825f04bc096802886632b0c5478331138d20265378aaf15662aa44048a9c927307ac49c4f8584464642337c5370cde4c223bfc92721dd09ee3bf822d0e2227ea0d3c1a704f63f0404485610b8a16741ee8291161202bc0ab84971f091c6e10981490e35206e40d80069f83069c003919b134609b44d0427b834e09ec64d83dc84f7069c1d2800709f609ec4d14faf8e0250a270fc1ef12e9069e0d38e1f1f5e0bb628890f6834f0bb40d38d609f5f09b40d38e1f811215842e2859d2686147c1488d050086387a177d2db04d50bb617683dd05dd29b634e8baa84f729b4003417784f605da177cfaf000d0bb61ee826c82fb0bbc0be82ec9f5f26844d14a6d94da13445db4a6d94da27b2721d1ab0d39206e5678337139d119e69582ea834f206c23385bb011215840d38bab1c8633b460887a2834f02242b085bb02ae206c4cb83dd076a102c22981a70bc63e1a40dc34d08cf0f7440d81c5067e1cdc2dd83b502ae02242b08bab28624adc8db87a70a8e119ca214f93a44a24e27c2c3a1175633ac1488701014e37c274cc403096d1bf686381c7182d059e39783c526c61fa40de816687bb022446d83dd070a0a2c74c86fc96234aec1d446fd8a3e15842d5832508a6102c9a18d51164e4bd494484491622073c0e381d5019a1e0c0398235141e2af423c8aa113ee1bf49108c7d157d3a6604485611eb6236a3e5c34304d20adc98e43dd8112236c70785611d323e1428f93430b8a35440dc85990b3a0f745848043092e4a24205832508a6305c70f8437164e073c0e381d502fa1f2c08a878327e6105c63e8a0f14f93e162b08f5b82ae16ec9354e998112236c0ab83dd051a42fc94492630a3e3544588c453182e2c9c0e781c70f06226a1eec08911b6055c2b090bf2512498c9b585c4819717146a881b901aa032c1ee45758eca41e42ba48db86a2236c134475382be1d4a46dc21302922c440ab80890ac20d2c18683150456281446d8cab08ce2eaa588c3511d3202242b083ef04d2084c0a4801516120d2c1868223062a28141d3839f1ab5292e5888a4b163d3a66134834b04463a62502ca050b893a662d591c5220139d62058cec9c3f055c2058fc508a51f163e28eb0926308944984c178816305a70bc9310471383e96780889c1b3e146a84c1b91c214dc60d4db384f242d21b5cf6d170a400215dc2bb057e0a341b54d5fa7be0d2a64cd005170a3dca0c1c1832845111e13d844698bf471481041a582ae4d4405381a495e30ea41db8af097df123c1044ac987921cfa53bc9ed127e0b344e7496f92de29dc56482cd12c12bc60ed8e1f0a251d4628c91050ea128f68af8e2e834b069496949d585a62cf2263c9d515e2131c4ec47a1841209145c28ca48ea71d4c037423f92ca3eb462f8e16833f22ac6d9823e8113067c04483a314461e841479127018a030484b9129078e0f241ca83a3076a354432c89d3046a283c51e8faf081928f651e834c93a70ed419f887304d122a65198a83151243a453d45339352134c52644478a660ae20bbc2250051022609d819f076a1e84644865922e61c0c38081f7208222a44e9834d01120a3405280ab015a479c09d840d21d603a492684471931022614880472252449c5f7859d011203040bb828693a7067c3d08c8922e61c0c6a8833f04d2357c14691e713a538064ef84d31625357e0fb83b52252425c43948a9833e1e841da88a9127b02b422248a9833e1e848208c891aa206e449e8bef1152328650790f6927b45cc381833f04d2) (ReplayFast.packedGroup 6 0x147c39a85fd06a208ec63184028273032c28f846b08964bc493a8f7d080a165c05380af0b720d442558139069516e60d581a109ee12ac0ab834b119e16e44858c37000633b22dcc157119e32cc19144058b2e032c7be927525e2147c23584ab08960d2c1a881391756054c676840505360a547c093d682731c7c11183d30271165e065851f1efe12aa235c0cb08d62be49dc446b8196055c2b2846a842b260c10a896c8a3f49d448f4215842a257a235cd7d277211ac48c42a5854a4a4225fce6d1cd210b46f5443b91ae3dac2a890048807001c64c86810805101e00f84691be1100e8048b851eed0f76676869e87a32cc44f24379844647b2157c909284d06760ce81308203411c15f40d1a0123c0c7f189a71ed5032e068807b055e09b4065407b8202032c136834504d2084c0a4807b06f10f065a084c916950de60ab865907b901ee065807b04d2084c0a4810102ae190203dc07b01960224136407b8202055c2dc8c0502020de40658345064a1ce42dc823b01a20e140ab85f9078226cc58c890f0c2e228410484c322da01ec87c840680f70eec5c2899100f62baa1e0c37704d10de6080837901121a521bcc10102ae4122080c0cb04da040406580d1051e0a2c0ab80890ac2102c54982690a6a14f42cb8c7904260f740a483a1072a0cfc1e383c9121219dc164837901f10b26109814907d6107457a81871c2d0aee16484c68203032c1368c5f02ae17ec2df85b90bf2034408083a106963acc34d839b08960c9406583850b56224c13488b5045612fc54588b7078245b40f791eb057504062fc85fb019616e42df80d102ae04041a583a9132e1c141158268820317e42fd844b019616fc068828b02ae0ed40808777233e4dbc11381cf1366186ca1185028203140c06585bf02ae2f4c20683eb083a2eaa07cc40322d5032e07c80d101960e9c1d081010a2210ec34a855f0c2a226c1c28989231a26f449d89c91a82271a07cc10105d9032e08080d10a2210ec147828b02ae032c1d186e50b76170c36f83d1241a147c65b889a8197032c0808511087603e434a855f2782129c30940f982ae1cec89f81c30be21a52065c43b279610ec08080d10a22187c90683a9051e0a2c0ab81b91aa2147c44d898b128219bc4e184d10ac22a4c0e780c7130a032c48980f907d61da2337c98b128231bc2688b851d51187e08080d10a220e142d584728c27185444d918d137a273449d89a511fa272221dc1010a2210ec2dc8157180a03441d08385241a29f48b68a828a3f268c3988ea6887703442dc85c10202055c2fd85f90876301442991770c260ed40e481d903ae2bc221dc44b0bf217ec08080d10a2216e42e085bf051e0a2c0ab903d0a3e0ea41db861f0fc62adc20583eb08761fe420e930314dd147e0ab8101207a17ec28885b90b7e0ed4699861f038a102c3fc8ab6880f12442418c84855f17042034101855e0344080840787461b941ee4101855e0404203840b01a215849a18d510a3e0a2c2298c17164e07540668073046a283c5404641a092128c8bf44e193d645b44f042af82ae040420385c12092128c15744078202418c1a641018202022420381570b820abc8244101811216e40688157080e40d4824928d081a112c58c857b141e0402239c395115104067f080890b7217042d58bbf020211cc1cd84f7223511ce1c2850323fe22a2203c0890b8203441a883a10a061cf40ab85bf0b720d3420386ad0bf23aca203c089069a055c4d985bf0b720ddc507871a88074bac1f742e98ede08e2068c2e90dc603420d2c82517550346068840304d9034606882e927822554174855f034a190406884e0834b100c06882e9034a19443c68c6124161864337889b04660c9c1248feb205611cc1379184834b100c06882e90902101c25486fd00824f2c905889b0f420694206440788060344174855f037235449e58fc324160a4404a840692ab03449e582e88dfb03449b682e88d6f2c2414844078a22101a30ac1b909c335447e18cb6880f226c8c689cd136e26f449d93c71391100e06882e90112128c9e040d1880603442dc82e902ae301432844038806128c174440382ae0ba40688a31042605241bb890f13650dde2bd840c81a30344174837708061ce43c685f909c2084c134440386ee1944174437781a209a42fc85fb05d2055c10984e1080626ca15dcb5b15ce2d8c1838b7281a30ba415782e9094e0ba406882ae82db387c59140d182ae0ba42dc816d06ce0d44320844b0d1640d458c928d1fc2100c99a82bb080e0d9c1a381570b72190434584f70d6e0ddc05381ab015e0344501437785224a0c1bb8322880715ec251840c82db05b417482af8f1a185432887390bf245fc415928a82db0ba42518ae30e72055c81a82e90d164a3428985b90abe112c37e8b1909020c94206857b0806283c15783410a061ad480193d512aa25ac146816d15de40ba4b5caf3170a507a157c69b0c4e16ac1a382af03ba25aa571c5b905d2055c91f86150abe17ec2fc890f1d664aa24b5ca8325322a22326c64d258e508a37ecf99166d0ba637e82e9034f17040d3446b88d6141a38dcab70fc625ac676446f84a2097c06e8e9e85d31c6c82b81570dfa3d6c2df85b908de0d9c39e8d6f05d20d3457190639cea2eaa571c4ab0bf2140c2728eb28e373d6c237836726a2)) (q (ReplayFast.packedGroup 6 0x15ec99e84e1068612fc55c45e580be111414d84e100be22ac099925f089a42fc2f2840d0aee4d2c1d491b50c491796252813286030c044f581e91645151e1d0829a89c3017c2288e0f09c20a6c270805f08a2151c099915318660e9c2db933d07362b2413482950ed2245c2bc454789c24ccc873909700be151c2bdc8190b6e02fc097454789c20a54134805f0a02151c644839d0696245c18a8e8e8a8f138414a8269212e017c2288ac9093615ec0fb833f224e44a42a3457b8a060d2c1d48b11062a429c89645798a260c5460544e1927a017a261cadd05962d6223ace77267a02fc441441788a22cf21b1c70b260d0cb62b0808884ff384c0af8eec82ef125c1f7405f82ee017c228808904fe322423a82c98b76158409d926a84ff09a422880890ac204ec1928d51152606e49a18f130b3a0a4435b80e901d602b4055840b030e1e9413f925d067e001c164888884ff04ec3d2900304fd0c060f581f113c105de02f8451051e02241458269212e439c2b081a501b60cfc1a18315089a05dc5518a0481b7080c22880890ac20a2c1478301003a030440c9127069642fc93185c503720ea447080da86034c7411c85791c19069644991292222479a0c3c30d241105de101845101121584145834b217a08ac18a86af07521b7c36985bb0bc905a685480111ea1017e134805f03ee05a45e98187218e1c0437f870323ce07dc0c680c3015606940bb418782d209a402f81f717a6063419f80c303ee02742338187034b102c2b2416980be0cfc0fb826902d2425c89480ed0536250c3b483c9181505a602f81f724ba09a405580a502d206920bbc2030efa05dc7d8892c834b07dc8638701040642320c3c289040608940cc91e7125a24743888fb082d3017c0fb80e9067e0e540568c8924ba09a40b481a5003a016c0c38bab0602317a0d2c203123a08e40868e99175505a614480ad04d2080c112819923ce2474770846c822b389c7098e731bfa149473e405f82d2045407580e904d20c9405680ab014a06941a1836300be15ec394810d1c7e0cb21b1c29304d20d8c97a8cbf052609a4101844d21ea105c2368176882f4bd465f827f20064ebc281427f84fe10321b1c6e508ce0f744a1893284ff11444c185030a0e138430d83e9083a13248b68b1e834b045407580e904d2080c1a58229123a04340d241998e160a248f34169889a045407580e904d2080c05580a502d2017c2bd84090e522314086863314cd05a608a8289014a02b4075809504d20c946af8343217e479c13f90bf23ce4bd4395838508a20e743998c6917e6302c8988669003a05a435684c3142624dc8b687ed0f020664526427f815a0ea4144850307fe061418b9124822b0a6c08a8269217a0a541b192ef07524e0420b87330f96187208ac11504fe0d8c4c586250f060a5433c844d081a43d424084971d4a243c74a8e8311723ad24c5c29504d209f413c83a9246222fa3c1c295212e09a410183250c4a0e143c1840c93072c948b68b468f07114422683e921ea4bd43c18c6912ff4c1c28147838cce29cc4fb828125c645b4994427f84fe11d6831834a84ff09a408a8363052a439c228847506960c54206844d19e23a3c9fd411586c6045413f838521ce0c94205878292db19a4634478380e6130c8b68b3b166509fe14a826908a211d4134834b062a0d8c14a845104fe0e741b8896c86c70a54873909704d211440f98e77074e4cf47e280bf0ed20d8c441853510e61e0c18a896d9592144a08ac565052a09a4101811506863354113827d04f20adc64f83a88a8f1da48984115852a09a4228811508eb1134764411584d20d2c18a822b04520a548739097022a09fe74783a8822b1594023820304fe0a040148547022a11d4484496b88a22db24aac0c1018a480c696494595ee2de249dc4510111243e487842d1c66405478380112015244e152815f1435243e80f90111e1a004471c4909889a4bea46bc675145922d66f280911c9122862cf8d2c91073f148fa4853873e5062375c7030e161baa3fcc56509d91e8670c86948eef058c93284088ed302fc950475f82761594a0e44bfa752455c13442a59bda12fa0d4c2a503511cc63558cbe8e53080c02f80288e37412c34f8eb68e0b3b2428946fd97823e82376ce2d1f6a013c7fb8e2d19f23ff2372c37508cd1ab698983fe89d7384470a408f89d6023a34fd1c1085a422a34dd0030cb119de04482948cdf1d7c65f46599d3a220a320c55b267d187e2a68c308c372c8c5a58ad512fe293230acb2518fa2d1a0f1c1e3152d184e1da9097225245322fcc91d21cd17c648e80ec8b2f401c5c28f748a3f2b042d98ac48193075408a80c8880b3e4c91289c683bf077c4a24139953229ac1668952825b1014065812d0e6a04e497886eb093606cc065851f069622ac4128f950bf91016096873501964bc489a412d825a032c09c85970e5210140d991130b734bbc1d444058272165c394812d0196147c0d9873d1bb20db48898501080a0d3418885130ba6176497e4597827204b42cb844b093606cc1ff90f51621165e06581392772055c24d85651355100e1408292825b165c201813908d604b49a845978272032c39e91d326a20a6a235c0cb0535101639e833f27720f1c8ef931f0baa274a161cbc50585100e376835082731204065846b0272) (ReplayFast.packedGroup 6 0x3d4a38dc43707e91a466ff866d9e1e3d4c3368f550bda102c7a2812b1ddd19b6348840b1e8a359c77745299bfe1e0c7aa8f0f0e363a447a985291e8a10bc336488380a2237a38dceef0e363d046ff85e71ea604ac2058f448e373c3c3c18f551bfe09442148f4b1dc20f945c284810f0617f439a871b09f90bce12c82f28dbb059412a86ae8cdb102c7a045fb8062093410787930e8a15442b58b851b56134447c44138b36138c677843d003e11f446185310dba17ec86c405b84260524917805700b632f219bc66d1e9109162ee8336842b341409b41c9812a220c10492b903ae1c640ec870703921c541da81b1042a014c01f88d5144a372457886b91a5e09142098d2291ab02544418053029208f410492b9144a37245c24215842a4ae40eb871507760ed446a8a2509764a2451648d5a57234bc46a888317dd235604a888300a64ae4697809511061e2468681b11106082401f83b7076a091468992e90f2e21ac45286b92005220e44192b9008229ac0a4821303ae0ee438a83b525120d3c44e8fb325b2029446a83e294d706c410a871903b24e7c60b488391064ad45354883a5724a2210ad2b9076a08544418a6b91f6052210ad2b91802074c383845102920ee438a83bb076a1a3c96c821514ea506a533cbdb050d282e59483a7148d2816a1e83230156439a501c2c308a23e4223dcb4708a225ea1eec3dd08f5276625193c484233a5c6f382511d4d06760ce8e091f1a3e2468a8f58833b30b45c28e4f04223efa082c1050339274e02f8350922b017c13644e184d2245427049c384da0bb2368c61d13861ba409d85bb0b861134368840d04da41ea368c9c30c3a1ba409d86d10dba1dbc65592f7081647641368511156d270e36e82690c3a170c374813b0b7640dca08461d8dba322436441d18c3a07424dbd3191465156638487010ede15624d9c9b3277126ae726825d04b6398a4d3d439096d018e005806321f5237e128933e8093034c48e8049267d0d7e5de835f254d1d462b583ab0f261d143c8879d0aba08f487e8dd104211c6e2718b90867705741df833a8d23034c06544cd895e014499f875100d904ae2a882590256148a23bc55102563662230c55104b2014435743a58f0602221c8c4e318c90d66519838d14f90ace350838b153505f63d887e10721031e0638e0309f6317a063c17d09f60acc06384f908ee25840d88f2307a10be616a91b10cc50ace063880912c20e9c4d3417d90120e9c27d89330d22317a063c3a510120e9c159918b0e66031c8df40c9887e1032063c3a7074a0acc8c5863f0c8a118429a86a702fa0e7c3998809064e031c96a8dad160e1cb427c850912c2032414b8c8f0cb20e641df84cd06022c345678aff0a2e0ebc1ac85cf05f2458a266c71b0bda410c75c842b2065032629a817d23160c9c09d80ad015e029c0d081ab036214d4229878b08ee0324664826688c30e94159918b0c8a0e9c27d813b0999031e31f8645125a031c1d3813b124e13ec27c8461066e133646f8f14866f1a9c90942b389f63c5c1d283a7241a504c19b86f3099a133c9a78e431f0a46446768a0b13b209bc10983f105664b848e8433793ca001c19b8b1c934f3af4647829690130e9c06580ad1ce21b8c4d380cb089a0e9c05691530276170c2dd85c112c20224548933d09f20e942d58d5b0a2209b41cf8809241a188c57649a7819602b41d3813b0f9125864b092cf12c2032c0568997874e39c24b0c961258a050a4c8c92714b5262e8ef828692c30e9c4afc4fb126631a462f49598dd6360a4abd0791b3a114a49ed24f1277101c83a49338e024132487cf8b08523e3a462c63f042d18d62ad86350419222663786870d0a3eb2364c88300be1b241a8488387724a241a5478388a2032a0e8c1d124111df6298852d287623823b4c69519f904b6228812c878b0b4419983c48333066430942638b9a098a141cfb90fda1d9c40e911501c504c60cf84270ed2067c14181b3026243e41a68e41115612944c483c910962422141c1f70506067c2138769904a0d0455b470583621112141d2b10699067e0fb819f0e76431c3c180410682184c3be83b52252011400a8013052a4b9c14185350cd224220cfc7830efa1c141da8041212e07dc873851501da44a400a845105360a549738769069a0f241ca85350a7a0c1c0cf87a5808a10323c1c77d076a0104894801524be13849f18c7925cd1df6022893a8e0b010402284510a811b961da925f0ca213822a0c0890a8d109e24d929a8043150401084268dbf164c13b42838b420a0c70d46d3874631aa123c4510da6091c4af46d388a2333a35bc5c712c1091e228895b0d6e25640ab87390a7617f42e98247155e255a35bc6b708a21ce42fe815712b640d426089568d6f11442568f368d5f00c493746ad8b820222051c0a31c6d186e7f38e2904b23d922f2cee31e1609646fa457b9fae12aa2acc3150465131e74a8de304b23ac225fc59718b6401a183c3150e090b268f685e321a5069654b8aab14e20c1c55f419b88a22adc26382c71769036e15282591d35028e0af8f0a80bf138402f84bf01b604ec051845101120cb4148859d05921712051c0e901d611140cd8559014609a206dc05f097e06bc27083430516425c8738269034a036a0d7c1af088912fe2f280ad212e017c0f9933321ce))) (q (q (ReplayFast.packedGroup 6 0x1d64128815f026a43ea000c215085201f40bb81371e7a39ac2498001031245c43cc87730a91000610a842902ee01f409b8f3d092639ac2ab8c7f0f321dcc00080d30352057c0344001842a10a403e81371e7a05dc2498f3d1cd60d5c63f87910f5602c403a80851fba1b7c1a985250102020c3ca88670f321dcc3fe86270412155c2c885ab0956057c07890e5024a000407980f520624b041c781db03ba0f7420c84dd0a06476c14943dd886e35cc22987dd0bce26ec2da438f9cd63cf41878cf720bd0d5e63f8791016201d43ca88670ffa155c180c5910a0e13fc35c84dd0b6a10642f388d4826f0854214807d02ee155c10481b102064acc24d908f0c0a12047358031035208343cb886b218a06bc83b40a380762cac95290010f3101f696281770aae01f46e98e7d0146102c84f805112ca1aba051d2c502be19b425281b102063a0203ec301092605dc01d8557026e08542168591081612b463f87990f2e1e543b9875910d6219c03e88a50b6a028c069835702be0004035407d8926155c2c886bf00fa0e3c45c8356871f1aec35e849318fe1e643b980f10f22458401d86850cf618a41c7922c80fb124c63f87990ee6057c00086af04a201f21c7ce6f17fa2fe41ab856d0ae221643ea8c5c8147085421681770602102c25680a3092631fc3cc87730f2e21ac3ac85b3114a0e3c0af8356871f00041ab82511b1d0d5e73c8e47092e0f7208acc550161028e63f879510ce1e5c43584930aae04dc02192c50b2201f435f90c526ee14843018601014631fc3cb886b092618dc33f86850fc21e643ac87730f221d0c01d8001024a06240588085071e0d5c5fe8bf9269a04521c7cd9f1b363f7c43685cf0a490d5e357806b07f20fdc21c923d0cb60ebc1c7407d892631fc3cc877301e21d643c8803b07b23ff4144900f1c6e028c6948fd100a20494035852500fa07841ab454982be0492256c177082b155c6484301881604dc6fe81770aae04dc7a18043042a014425683010902125c20a8f4c895b00c42ab8591003e3c2c12888df041a44743cb8795031206d43f088671e664ddc35f82d507250c062a181770aae04dc7a1805124e208542c88549031206d479991710d7e1e443cb87950e8621ac3f0886713220e4c9bb8f4d077a469425683f907ea15b491e88df0602251a2a4d0b30a5a150c0bb8557026e3d0c02192c5042a16442a484ad19da31440288031041a44743c88075003602143d587431dfa09d47bc829d04723bda2a4c05102ee155c10a91a51e9a4fc420ac605095e10543c8803118a2083209bc043026d10563a1882107ea104422d4177842a10a40bb8f9c860b185c24c865484ff07340e281d51a560c3c8ce82ea82ef384c10a842d1d3e010c0bb8137894a07240d88103026d05de10a8eed02ee08062058fa282ef10b474f92c502ee3eb42a483f10d3e3ea424b82010c0e0f747c1420184fe3eb42498771064a01441f8802f0b220f64430867f07ba3e0c10080f5220e43943b687730e861e3c3a0887d0ae215b420a863b07ea1aec182486187ba124c7c1863901ea21823b8c6951112285234fcfad09261a7a0bbc42d1d3e010c1f78177081612047d48fa30d3f03dc017815f095e36040934215842a3b542d5869f0ee21294022862b230643e485285491f4a39cc83f86bf22e21e5c4358991253642824c8c48514191dc610a8ed51f4a155c7a38fa51ce6057c3b8489782be124c65c47719882405a387c6d90a0d085610a908b0a8a3d1c7728fa480d3000403442158e1e3d1c25282148e1f3e947398557081642640af80510e1e1aba10ac04307de3e94205852d0a9214c42b18e73214a426402889910ee23d1c0d882148ee3426402889910926057c3b888969323034c46f9016912f057c47c8fc92132014402d8d05112e1abc850823b234a33b411b4771831204943b8879722e1228600082568e1f094480b47059aae20a43cd8c7e8b7f1b8c368454583921c12102c20513210f160f483c483b307644504407802e101a19bc545066d06060c092de83bf07940ef405780ae40fa1b6c70f06d90cb62df832c85b7114416d477f846e14dc101852d0efe08c20a2c1ef02891f2e3e5826c82cf0b440b343b9877232ca54ccbd304d922fe1dd88be8c4b18941364a71876e2ab2222c1c908890cde29b8336939708148cc498b88a20a6c16d829085b306ec16c46a7a3721cd482986a713151f261338a028b8b37bc26382511d3d170e1a5889306a1167602f834685b729c4069859d05160a342e185c515260cb428886950796456c48a840d05b622743b2819d09021f8a16dd15b122a0f2c34a8511040a272c99e87c905b61bca4e5c69515223bec55289cb15863f6c8b645c394e2170c38c844d1d9242fc650805f04cd170e538828d0b86456c48a45c38b860a342ce820522b63cec6448a9906a2144254cc5c3051a439c55b87e3236e478c7e14a9186b22a22540c32d0b8929d60618fd894e3167442f461d8dc61872537c1f7076a283c8949097015129ae061892c8c9314045fb45298c921a5223ec6911e8214a47aa847d085e3a4223ecf531e1e14a47aa86911e82325c77793e108523d2c2408b91028f4b2c271853d028e11f466e810c91ab10dc22945298a521a440448f2911aa3d04777855d0196034c6ff8165184d23567778f0f04a6) (ReplayFast.packedGroup 6 0x9e487782b9044a1c2c15591c90701087e2e0895884131ba49c141d7876621520e9c053008650220e4c5570aa2408a0a4c2cd0172163a09ac9b71371014e0a4821300a609a4946405383a6014c0a4821303ae1c1c38a826708161a5c96440fd88a20722029c14901fa087c09a8d0f0496014c104803901fa052410f81351a1e092c652820f0f261d146c34135847a11440448135044108f609a80cb0443087c60e8208843f04d48ad8149042609a438c870707760ed444d81c9819617f207ec209076e0eec07e8135188610ac6d7898f052104d604a822082531e0c86c40fd81fa0b7c6658d270292084c1dd83b5047a4be43e440fd829208246938ccb07561e643b9823d191603f404a8213076e0eec1da81c91ba627d46a480f51406099c09483a90d5a3732094c2090072062409a8128839305241048d2719960eac3cc8773047a322c07e8039012a084c1db83bb076a12545018dcd04ce0a2c3568d0707520a7c0c488f1043d03f61108c4280a705242b582090f1209040298271007e083c0e48791189a308c3ce82f701f9090616b8221839209c210dc02f0ea5085663193b8831f013c6c786812342063a100d3f726b507ee22889c883bb091c4ae418f849a24d20c5c43f1f3104de0fa81b6826b12441044125a3e61bb2090c3132299042e22882eb263e24340858514820f173c15840fd904e002c11040f39e163b8c6fa855108160bcc782409180d203f4048812101e603bc0838124824303f47a68045026903ce079809107da048409a8690824303cc07880d900d20fb40908135894a2a1a090c4850aae014436e8f25026e369411d82410efa3bda079c06901fa03c4028809101b2155c8c1813501de04843488f4d27e21b7479280f3026f12bc30287910e86208445383f508b63bdc21b84dd061a38f420f412180a203dc0904135a3060244092c0f100a2036401b81fb00d204943488f4d27e218147e084af00ee117c77e882321ea1ffc38d41258aae049207ec49701f9049602880110243225c855409181b2155c07880690ac618ac5e684a3002a005c2748c210122040c0928051026a04dc09081778022420a09bc61901ee33dc836815f11f223847e5412181e203642ab85630c562f3403480171842128c0488103024a014400a84e9024204d664586dd1e4a49142208fe0824300dc0c890c10f321dcc0af8120824b37f473c8e6301ee121c66241038c32364a048c069179a005c610862b01e2036404881031bfa39e407a861121821e44257848718b1040e078805101b202442518069179a005c610801509d218ac01b855703f60f5c0818f4d01ea057c86093b104ad040e048861101fe01442ab8069095e1b740088f251916040c23184dd087a10947f089ee820720a43cd80f3a4aa3c2a078c0d901e618ac078840b1cde057c7d185571882403a079c0d9081601a408180f301e201148c184a5215a3e8c84d8485218218143c88797104221ac862907d036630e4048860b0a0a2292079c0f3081639ba079c0f300d2124c0af840b2136138c24b8fa30c46226407a80908207102c84f40f3891a03dc0af8899040103c62058f4281b3015474f407fa15a125c1f78015002e1ac203ec55710521e6c8854069842a10a421680011d9e05dc02ac55700d23a34315918308163b742988def1da600c402886dd1d8201f43c8879d00aa3adc30384a5008a37bc018807d0f2e21ac87c84271d963b6424290c480ab041c7af88e105ea377c02a8ea280fb155c8854069881637bc769815f00a21714357402b8d1a1cfa000c001005605dc10a842900fa010479e807f212a03cc83b855722161e54433859126ee1afc3cb886b0f321dcc735849302be0494078818b218a18dc0c786030c0219fc7358d7f1af6155c80281a90bd201a406c914a81e7000401581770aae0854214807d00823cf488587990ee601fc84a8e6b1afe35ec1c28289200a06a47ee85250542124c872815f024a03c4079806903c21dea03fc00101560854214817700fa000400b802b00823cf473580150026155c0fd859107b2442c3c887990f5645843b98103206203d409a821b02be04840c481371fba01fc13a87c7089e1d0414e90771f8e014437392f321120ea45c992da826f39ac2ab910b0f321dcc81880f504360a240ee8136843712040af85c883bb41dc81880f51cd616ac0ee908f02be24120eec70f035239ac1048969251e13940af812113720e2c1c3826904da27c44f089170af23e1c2598956826f29143cf908f09322c3c08f89de826b40c41a982e3225618447ee908f093225a414493ae8207000401581770aae0854214807d002e010479e910b0f2e1f643c887ab1cd6186473f934706a60bd48958fdd06d241dc081905f04aa0cec802410380fa08542148001005605dc2ab801722161e4417a879d1cd623847e38241009e086c14e900504d2280c5418341231e26e2000c215085201f40009095041204d409b8f3d0206249209bc13502ee155c10a842900fa39ac018910b0f2a219c3cc87590f22000484a81dd0aae39ac018910b0f2a219c3cc87730f221ff40af85c901ee423c24c813701a606a403441dd8ffa0854214807d1cd605dc2ab848102be04dc06981a900e104de0588075060104d60bb8557042a10a403e8e6b0062442c0d88f3d200a39ac01887990312)) (q (ReplayFast.packedGroup 6 0x11c46558b8127422e2a079c3bf074a0824079824f195a4f846ae424f877e03cc104824f188e3332127c3bf072603cc21583a5041212c4287850904ba1a0c127855b198232ec21f828a8ab709746ca43bf89620e946aa87691afd0e4e16383a5185212c42878509188a1a0c065844d05171a545c5424f95f64b32104c3a501e612c4163848f185e12046aa824f1ac60efc14581890a0e08242848b22851712c4247828b19690dee2428d76851712c416380f3091e35542408c2f049e358c2ad87970fc20e4c317837a849f16ac37b86f1070a0a2c65a8cfb006e093c2ad87910ffa16546b884310826204c6bb888f1afe1814362857887270efc1c9455b8ab6093c6d240f381e6032a311d10f2599160e4ff8cfe81e70b1c25882db08a2307c6798ca701e6347c2cd85830112345c68885111a521a0c5fd8d1b087e107c8fe8b848b07034c2058bd91a36359c69440f38b2a10ac4078d170f364b3c63f80f2858f12c414682c719e6329c5ec803111021e443fe85951a3e18046a342c781961e0c28785090ada11345c48aab058e0b44574858316c112c66048dd50c5236f466c84b11bb609643118da90816362c5c288bd0902104c6e546239baa188c66c46299baa302466c86291a1616549bd880e8c5318a462784b1051a376a314ccd90856362c2058c091b523754311d37d259912c666c84b1189e18a431144b1896234c231bc50f0a1a05ba258c6291b1610a46de8c090aae09442588da9087e448427188bd1b9518d6128820c8c53302401885571baa096434c8dd50a1e1d0c615840b1b51188e2178d8a896300fc287850d04a2014410684b107e9180e8f3856d0465180622680ca8bef367493a819284330c9c10c920c8b93459475e85c91d763a5c5c288bd091e124475f8ec510763a122e4d21b0bd203742e4855d085e4d0483245e99f1210bc7c745c9a0c241642ab88828b8b2c74587838916711706331930f18ed16d60f6932c8b5b2b7c4c2829d02f11696044829a8b4742cc206459f864a37da2ced371141d0e360a6891c85af0ef463e916d05a214fa0bcc45116662cd40bc89e485730e348f7417982f20b5c168833318f905e653f8ad105ae05e41c28221267a29241c38b0e82f32b4499e826902f22b4416b83bd060615b418082b9212e262c1d48279230e1e3414a42b98ada089411380c30156247448080eb1212043471f417995a24cf416b8ad10572088c109845102f10ae616b8ad1077a0ae4449834a85732b44061874b16ca0ae20bcc3bd28421cac5cf89370fda21242ce917516aa05e45cd459da2ea28422c7c0ad131512361c086a909190b5e5688b1d05ae322466f85068b0b1c842fb44418882115a16bcb1d018607dc18180ed05ae424414483ca85af07dc06180ed19121b941a682d7123a0434a1a45839912114416d8f1315024242212c6690bc632c41fe9079029a10949db45798d0618d2123c523006233d20a3c9b1205e091a029c053028d09fe029827e8243014c090410b80a6042a209c053082515c602992a28adb014c48a454980a6274a298c053134d017e029805e835f014c0d741d180a60742164c05305910c1e02983068a4b014c2bc433980a60ce2233c05308cd0abe02982ae8153014c054451580a64c2a221c0530885144e029890a8a0b014c65e42f180a60bc2266c0531a5512de02985a4895b014c79f449580a6167a246c05327b911f60298e8e88c7014c8d6445f80a6449222bc05321a9113e0298fe0888f014c8a6444180a6250a001c053000510e60298910884b014c47543f780a6230a1f6c05311190f76029887e87b3014c43943bb80a62062086c05302190ede0298774876b014c38943ab80a6238a1c7c0530b590e06029851283b7014c0ed4369874202b41e581311ce10d960f292392292416a141c1ed05aa173405d82830cc50d5e49391e68677115c2c2407b85b601ea094c56102510b7e00a801f05bd0b8e00a82e286171fa43f287d10fb60d9418543018c8a18fc53542f780a61672110c0c324460882175c0cb0529011e1f5804685cb3fb434a42e3803e111a16fc93116990b5e0fb8db9045a1c0c7cd8289218d0aae065935885431ccc364429f8a7617f497885d315650a46228827581960852138c40d092e12da133c451019649d2048c01705ca420203ec0530b45016e9618dfc80ab0154034826680ab3dcc02d90050196408c71b807d0816403c03f901d082a004481292c500a901f67b9805b200a38dc01880cb2046102c8078f0b0c56246c03f93c3203a02442428fe700fa306202dc05b04cf032c811405b80a63dcc1f28a0f047610bc758805b010e3b849e184e90b063c2c26e84e3203a4c6c38290250a2238dc6d08fe10a261b640af89291fce1df43274257a5b6209477542419e66013c79a82571bf63ba41208f2b081604ac79642578bda3c0212ac68108f909066fd82411dd1038e90b80e284833c041288053009e3cd445e8b85085e10a479884811d0e051c797404f8196262c0658dfb05b611440698f0102763ba412882411e562c2412a856108fa1b44320855b2686013c0288049089a479c77a8f2d1dd64b6c33a840684ab032c0698dfb04823cac5848f011dd2094424e8f3104aa102c796425580621332120cf011dd209441f2855d074a309c0b28f1a847b27c41c689a88443) (q (ReplayFast.packedGroup 6 0x2e0201cc063001a03cc28785090072046c215842f1b6e375c3718d450a0e06cc4298d6902de2d7403d83551a0505ee1fe844882df00e4226811180c60034215842f019636da01cc11101e620ec0798063001a10bc2508038826f166c3c18bd48073003403180391b8e353c6e780ff09060af4258411180c60034079850d0a1241a46e2811b1076375c5438015026e10fc0888b8f085e120c6e34137811e108c87a852f0206481208dc4a701e5026604f899880c7018c0bd844d01963614006806302de046c09b817b08960ff4079850b0a1209747f88669013213dc27d8bb30b662eba04cc00d00c605bc08d813702f6112c285850901322e5c5cc84f927b50266006806302de31d408d817b089a055c1fe850b0a1202645d884d1144105ee0b780630a12143c63a8a0902be2f9209bcc7501e6143c2858509026e2e1c52f81911ac61b9c28384651aee4e3c5f241378a122934225844d01e614240c8809f1ac6266c37386012746267a08dc00d0a1a142408d8a631706113404f89948237018c285850d0a122e845c184f9089a112c5d480cb27462e9204cc0f3090e35dc30b84e304ba36142af8d430bb64d14039406382de018c07985630a1a14242518bcd0816377400b801906f60fbc0bd840f12c204a40df8b8317520264225811b192502660b780f30c4e1bdc378850d0a1202645d483850d8642e409b41bf8a624edc91441378a1a14245c184310896046e2d98ba48133312400681bf0de214342849283154e04dc25c8a19132a2dac5c78b8312562ea408d9363089602645d285b3180505ee079850b0a1a14240bd86e709f24a0c25c8ba082f713f4079817b18c2508a1f7c0f3179a005c251896909f22f9a1bdc0f30946158c286850918a632ec5e7815f0c6e1d8c4018cc7106225a403f84e709b613e433c864c80c703cc251806280d74e3c6cb406387de102c6ee837b08160034238845700d6367c0af82590aa21abc0318c2680d718dc403875b00a2057c6c7806b08de0964694445781e6240400b8013081614246668cbb0ec618dc028815f198e201c4b48dbb0eb61c3c2728e7500de08ec1268457193911c62058bfd179e2fac96688070f36352c5ec43ef801a102c07984a31bba0dec0c883ef27fe2f821f7c19101e64e3c1f78d9727f235921f7c15f0c6e0144403875b23e1091e12c815f048d0dee5e48c7b191a314c2a882f2841310741f7416f82de0034104840b17ca11c4163420988161e443fe82091ae210fc1bd44a18abe1e0c5be437b8a1e1424596416f82de1032104c0f30b2a10b467d8d850dc601ea0b7c62b01e5048e966863717f900360798123181e00343158c2e801b30540918c0f01e62624253816f187e0824287850b0a1a14242ae803f07ce1fcc3fb87fd104220c4305845b08ba13546128527001a19e46e284190ca204cc3559249191e30ea0b7c0f30246303c250816e8413048c60780f30902120c61f816f8c2e4e5461d8429041103fe30880ff24a5048e0918c2f007a05bc240837b01e512c62a783e686f712646228c3f0a9e4e4c9c2416f82de30bc091c40b178642c46228c15186a0964966815f024505be248816f1785093e3118d8c82df05bc61780f30a1a14249c7815f187e135c30b88310fee34642aa82098f9a312a0b7c40b17860a8c61a40f382de093c60a8bc302de093c622825902de093c1048c45096203cc625855308161a0461a8bbd21ba18da127c2090962093c1bd840b27364eac340849318a6287463d437b86f6160c2bc4629881631ea2c1c209081612c46c488350f36148c9c58cba8af312c41bd938b0af22faa1bdc24f041232342058d9f17fa0a8e286850902be0a8c31b424f86f612c42bc8455090a093a2bcc40b04110dee1bd8743144a08242868bf51b864a9c2058d9686f71e445128bf5273a370a104c209196a12c4104837b18ea124c286850918fe1e64419938917c9156e6b8859108310dee1bd8a250ab50dee2ad820906f6151463a437b896208241bd8d772722208443c86051aa635fa2b0cc9308523202104c55b0a8a08241c9c033007a2f22104c4b1091e082467f87f710620e4c5e484b1091e00f41048bfc8ab705bc617816f182a05bc258803f091e0824622428b8a1e14245c1846517010976216842f1ae105be079816f0516361401c80f3096209746e7428b81e612c42058da31b9e300c3408a1d19a505be258850d0a120a2c205816f049e156c34084d5105a1d0c966842d0ac1156e287850d1b3e2ff402883f5100e1e6c216855a849f143c28685791006160c1278d9e8b0714342848681259a13549c68d968af31434284874910624e4426a86811b8505be242816f1b2e2fd46e18681143a331a0b7c16f00fe10b45f8416f885a143c286855b0f221d0c0b7856180fe36422adc07f1b62148c660428b851610bc6bf428b89620a2c01c825c85172f94258828b08e3148c65a428b8a1a14243c887990e8620cc966842d1ad635c434084d50926121463a828b1aed0efe12f8d16872714342848c8d27564e22163c40b1afd0a2e21f91fd24ae4e5212ec48f0411093e1fa805117f9082628685090b0503ce16380f30412166c20585610a1e1424065844d21ce248c5c18faf0979082607984b1058e1584287850b0a12032c226840b21ce425c4918b87170646dca1189f700e6) (ReplayFast.packedGroup 6 0xd561348eeb0526315493a8257182212d40c986a724563eec48b431988a20b1c20581130196112c18c8a0f06ee3bac87591670bed0c6602c90f6858f01640898d7d1176114408980cb015e029c6be844b00b2055c163826924ea3bac394840718bd0b1e1a791f7156e19d41f141138896102c5188eeb06ee114408980cb04da45bc87581530bed044e225840b1462472c775845102ae1004089826d0ec903f639c80fc80b3016402ec7830e7211440ab90350bf9016602c878300ba4d64312405d88a234143c1853b003a35f439c844b23be17f420490eb1c96442202cc05908a2055c200844b00b215dc48f800b0a0d0166228805d00b2141491742bd83660a6a157c15f0d5d0a8e4878f88853f057c861428ba1ea0a4a13fc82512921a72103c6450c7e249c88141d184f20a4a062c6e70cc203143228187a17a11fa087c5a10701031606281c503861b9c14540c58dce114430c8207030e074436b86cb05b6031428a827f06220abc087828b88be262a087c30d040e043c84b933b12390746373861903a20bc49ec830f03b60dd414941d181d207420c3ca750186061a0e8c6e71315031610385db018a074212ec31106320992127c6530cd60d0c3d041d7849206720e0c76f0469069e2288157123105d64808017251d000e001857682df072c47a4143853a0c0c4934137935a27f426484d316dd001600281d6824700148a5411b800a18b2088c0052509035e00280d6821b00143c34101800a070207fc0050e9903ce002878481df001442c40cd800a214204cc6db0d9e0e02037c26d04d2113c6a6403f807e3fa47b5403f807e00ec781406388721032006c809074e00340d8829a801b031c40483a700c602640538293001a18fc0668747073e42dc03740cd80c618fc32282050d9a113a006c0c7019a20241d382930132029c0578063001a055c64d8351069642f49438229073e05d40148bdf140227bc2348baa819b031c64d847e80df20241d380c70e660a7c04c8063001a055c3668505089e01bc4f98512813320240a1407b9e063c1c2148f0c80df0334229406380c6031a035ceeb0201018e1d3806b0536018c00681a680d70e9c4af8063001a01ac00680cb036a2562035cc9b11b5018e4048c69074e24ca006c0ad001900e62268f98801b265c0d9898a80171e0c39c864508a2055c4624005800a00346664005801a2ff400580050922057c088400d80160014248800d02be2f3c9f08bd8801b002c0028491007a143428487f5096100160058005001a03cc01c8d6b008624045f5849d00d500e6205800b001a03cc287850b058e2f94017815f007214bc2af8d85196a096429187910f321ff43ac806f031600242ad40398816002c5f2938f1aee0b1c006803900c61ed46b8403981e6002c9c78d770c2e057c2868509101a20c426b84db090200e2031c00d0b2a33ec031828d1b09018e1df80f300164e3c6bb861702be143c285850d0a12164420c80090932363c3ab883109b600e633c86528017001401c800b0c5231d201cc039013200e4002800d01e631ec03180eb01d2043403d8481251e25a427384b508bd01ee226828b272d018e01c80f30196324c24c842900c500e60058c8d00162f241c98c87090600e403d816518d901ee079850b0a1a0f543f9879d1042117407f80ef18ce4d1c17a830d00f5044628685090fea09ca01cc50d0a12120c26b850b0a1a20b441888210fee116c28e83e68017003495c80f2800b1434002800b02461d0c3f9803917ea370c1ea858d04b2331a01cc11b022203cc30b87cd0072002a08dc00b09220a8c1278bfc82231264079409981e60264006400b8016001400680f31aee35fc966880710021e6c4058499144a014c63a8d710b2a33ec1468cb519c62f1a04cc0412539018e0068053190100e60068053144a1582005c0f30ac60014006862b2166120424e8c8705462fd2002c005001a03cc0058481090e4ae401c400b8016208c3ff812280170014287850b0a1a4e1407f845d08b6002c07785210bfe0fec40388030e9e20c4079850d0a121354031811b18ce32343438bc918da4d1c47082f500f7303462b4063801a4acc01cc00d01e62fb463a40058a1e142c286848300c6117422d80050071018e287850d10461d243ff87f707e60fd428c883e8073002c28e91d707e90036285850900f600e4532850f170e00342268098807300340b7809f00c610bc03d803907ca1434284825d026e04444ca425d801a05bc031842f0072143c284844d1412097415e927f19250af625080f284bb0034031842b0072320408f8bbb198105be03d850f0a12297c0b7844d129905be00680630a1201ec217850f14be1434531803907ca034c088c11101960ff42718c931b464e641278dce826f143c2848a5f013e263203dc07b0c0200e4031800d0a16142409b9397085e324c6d1816f09f612445cb416fa72e1424285850d174203cc31386f70de213f45d98481093220949db86c1049e2d5c5d88689144104de03d844d022213e427b807b08960034031843f09c610bc01c806307ca03cc31386fb0dee1bc42848c931b464e641278b99173a17bc43786c080f700e403183e5001a143c2858509170e01ec21784e309ee13e45c081372732324a09bc13701e501ee28585090a1e2e1c01c8063001a10ac64084f70922))))) (q (q (q (ReplayFast.packedGroup 6 0x65c0fc844b0771065e1348ea082730b5c09c402988a200a209cc1390082035c02280170a6e19cc3bc83770639052e9768ab6827304e402080d704da052c6928295053609fc55b414b8082005c14a829b17fe1a5209cc041052a09b406b80190d3a04e4335930904fa052c692826d08f104e669280ed84da43da06bc0d7032e06cc076813904ea0d2a0d9c041008a065c0768139022e16941a58677072a0e8c160826f070a0c9400385331c0206cc2698e8a836727ac4bd82db1609065e076813900820bac06b8045032e0676312840c832f035c13480ed008a010413c82b5032e04cc7f682ab011216942b2828f0e49065e07682ab008a01040d985a48273035c0228041002a004c228898b00be067c33b834b0d161f2c22780991fca0dc499e872481db09b406bc04101da035c6fb8d251ac204e414d8295072a09bca03413981da010409c9129019504e607680d71bee04cc2408013008a349409c832f0462032c069819c82734d4c06540d7808a0e94020829b01da151c1a6813303320a5413783c9072a4f8c0cf80450032045c7b0840d01ae04b43fc936501aa25bc09c8f4f080a065c17040d7826606641378385064a045c19c857316ce26e454682e101ae254c35b895a81af035c54a84c9152d0b8651c8a3a85b7050406b40ed868e0c9c02282d7008203b414a42d78f0600a2160c5411bed0a3e13e88be84af113412b840c84f70a041be425da06a4fd2108c6eb236907f63b2937521d507ee26989e48383189c34a41b98e064c5a0d2c73d07ba1f0c4d9410b8216030c23341a38742163a0c6c15f1e19028e0af84930145060e0998c95009105864eb840c82972c6434a412980ae1032076d1651d7a4b442e48211243609442f440c1923a0632000c0011ea102a67fd8ff708523ffa049c00d169d022e0e08a0e80c307f45a8404fa75a0d42023c14b0bf100a606580a90052011c2df8132808f032c03080290152141c24d92cf1aa21204253844d01a61a54206826d05c209240ce88ab225e0cba014c0610152032c22682db011600a409d80470abe1b8c86c93430a0635442838e210902128c24c9423039e103416d80d304da0b84124819d058228d40fd8161009d011e0308695138500a6054828f0dd231cc0dc8d5100520f840948d3a80531ba405485030a0e0304065828f008e31cc0d28385089a018404582db08da4c1c279892f0932024c01480ed07061e9c13d818304ba330a0c1ce891ece463498891ef13c103b606580a90dd21134030808b075103062cc86b517aa2a4c2bd408b99120f2c0fb913f0a06288c14781a50dfe449c045846d260e46ca030c0a901960cb4044840b01da16fc25183eb092e140c5118d5121b208240c191ff284603040e68061034a068c8208baa834b0a3c84b41a38e56017c19285ab05ee400c11688a91d1218540d18b1315aa2c8c52690391695068e16b8be30be503b630e8506815302a406581f3018e02b40dc8d51034a03b487380c1034627645df86331211069605480c72796068e06580a91bee4cf413693d10a22280a054c0cb089a0224056840b0ba202a41bd84e111d2262a054c8091502166499e853901124b3c0f980ad205a0cb4192844f00be417417b866b19da262c4048d5121b24cf405681f3070a068c87380a90646283c1e99423154245b40d241fb88a207ec4e689a5136a22144e340b1808602c40658c548677094c2a8833a877f27b42d989f0873f27342d989c885e717b4034428d8a064bc498340499dce37e41798f251dfe0a341cf8f2700923a142158f210b36217c1df93e11dcd0efe1cf8f2707ca12042098b42851b0e7c3c18f2680933b9c1cf8f271bf23c9412c855d051e04ec77f826d0ea23bcc14680cb01a603ac0748049268213344348f1e873f15546fc8bb9073e1fec3cd8ee70c6a3bfa179cf1d05e61544792439f8aaa0f9c240839f1e3a10bc2148e851e42014c791439f9dce155c6fc82f388163c7c1798f24846f1a54955419983320d046924199941e0e7c11d873b0aea08dc3b783f507460e543d784f10a220f1c2238199073e08ec5078575046e0fbc1fa83a30e761dbc1ca87af09de1d949db83be87eb0e7c507823b0eca15d439d8ceb22e6032c14d939f081908de11d8a0f073e08dc1198b2707ea1cec67583fb22e648bc14d43fb84760e7c5078233164e144413e92270aea0f1c22143f585b6032a1f7c44b073f1cec1cf81f7218e34941a0823b141e1d943098289081a4b1434790bf23ce15621cfc73b073e34941a08453047614ec8ef83e38466283a1dfc9d512f1016e6f9805a873f08ec3c180cb191241046a8828f14dd0e4e00a9336871b1b3436c838085571144155410d95b204321bdd0290dc606e2051c54d04b2028a0c7c24d031d0dd6340803b16561ea43cb852110d6354a1aace4f1cb2486c93343378efe283a18cc05f04c9044e87381510719016602c878302250b1e3c18f10822718842288157217e40d420685630b45015e22882c7245e044c065805900ae0c6419b93b9072a2a641a68fa70bad0cde02c840b0896044c163845100ae0a2406592f1245e0d546c185d5242a175c373812d0aca13fc2d48187066d0d5616380570512044c02c818707fd0c6622880cb21c6170a02bc4510226032c163844b00b20a4c18c826900ae0d543dd90e30695) (ReplayFast.packedGroup 6 0x10d4395835921fe205209cc1f70e7609ec863838506d211ca090c17502261a5485f92f50241044e003810502ea102c014867920e20d34676827b156d04160ba840b089a11440828113032239d41f787e3000e2a141f583e9073e0fd419888d115562a3c644841d0cba04e455f84111072419c54b839d17950fd600387e3089a114426988ad137e107464489c5027222744de841118fa419c46089b4873f114428f84d3073d0fbe0ba856c8323044c08281750ada2ada089c10502ea114434a90bf25ea017c54281130b66048455e411382ea1a5402f810508161144039896d038a07540a8814d11a617c2082ca0f081604140c880730406044a0c8c40b032104160828baa86c3287c5d6863c820b08ec0ba84510d2a42fc97a8105142616cc09081e9a7d64fbc2679154820b0fa411d817525ea42fc08289210e76283c1b0884b09da496c13e8602820b08ec0ba8695217e4bd40908105064a11440f48a2f144e0fbc4b541e9847605d434a90bf25ea048408283250b66281c51582d118f90486644804e820b0fac11d81750d2a4bd485f8121020a013c0ba81210d2a0fac0828325082e16cc50382d103d21cbc4d787ed0fd6212443891750b6604840ba840b089a2e342e685f5047e3db4702800f02be3dc40848ee2820b4bd411d81f712420664820873b141e336c082844087df31f48b686bf1d8d04862888121175608ec73a834c82430fbc090825304b205d411f840b1c62003c71a8a0f047638cc24b842d098e03a407590b30a8612b42968ab487df0484129825902ea08fc2058e31001e01fc71a4121847614440908a0e8323144411d93df06990486034844d0052114487a829501d203ac77090ef024206420bac4a302e90f867b782591c650f76228863122da145c503896b108616cc36343d188a235e20cbc5c3145905d61e8862b0ac6102c22680292166425c873829521ea16f40ba86f3096e065c55d43d18ac6102c1368511094642cc873847900e61f8a13dc27b24b1036e06d83cb80d248da131c1e904c50f164e5874a831b063471c43c18e5a4b5a1dac7910b264eea105c54d252e082a1d2c2d705290e3e1e089f0870731fc3cc877302be124c450437da43e0e020bec07702f90dee03b8b171a410dde00a8bf686e702e41668f1886372c8c23d831b15a90dc622892fe86db005494d42c39d121144161436581620a6a1abca4713520ca4521410782021ef4083411f93d6047c526434f8c7e050c1da4339802a0e3a197c2d705250cb62718c21003e1082175c5cf0e4e17d2029c49900a5077e2958e548323114c047845e82370f44599897713ca337c0ef873b166a0cbc08d9269146e0bac033819115a2109452e88910ec2205c63b83f126ba01ca0c8c73b0f160d141a08a371826295a08dc11b065e25dc66f813313ca4dfc53f8b3505d6019c1968e2d0322301a08dc32f19be25dc4f281df166a0ce4568809d1672046c1c58b0e867349a43968b39247244ec53f432f92ee279466f81df072a0e1459a832f14b20e8c53083378d4248ca197cb3513ca0e1408d832f07462d7a197cb350e5a0e14749411b8e5a19e491c8841108621343ed914710f60cbc587816b0d42470c2e383651376448c8c488ef1606047408c9293023621e405b93be865f0d04761432d85d6019c6fa431d82662dc40244307868a4ed2175c1990b590b9e11391ec85c30b9c81d42db98ba186a0efc1df127246f20bec5b302fa1b7a16cc85d0f590b261648506843f0e8c10f42c99afa2a12116c5dd093e178458c401b8cd224ea009c013003608b44fd42c188a23a2215fcd350fa5036606c8eda821b05ac08640cb83c2027c06542bd98c648aa147c72305b2490213fc23b066d09ee828825f04a6385213aced7241909766ba834a848b1a1c0034231964a0e2458a421b80a2086a0b3c33302cd08163598bd0839b488c1ab4121839a04820edc6b304f505d624e8174836700c431a4091803e02420d2c72f0789067e2dd8244804b009420340d1807e03420cbc0ad08e9059e0f48166829714a481b413980be0d3a087c8ab002a192206bc7330cde3872065c5b30b09005602082d7052a011426c804105ae0054022839881131ebc0314019931611aa00ac04502720e9402082bd0196010414a829b0272035c04483430cd60d040228019002a4dcc2dc81331fca09743d1889b089a33c450240cb81ae0224335800d269604ca044c0d70112224c09c8351008204e40cf80cb0112011400c93e30a8e04cc08785d9034a04b2087c10f0e22022409c80d7062a19cc33a871d0f49043e09c8041033e11ac1e380cb01120a5406b8017021e1c2c1b6819706e6052a0cbc1d521e5052e15f831303b5043e09c819f0196010423580d70792022414a82c907020c1c09c819f019601042a380d70266022414a8279008a005c00a8013021e44640b18f94821f032c14a8a0f0aca052c1024089827201140208015032e02242d286771fca06cc118819f11364b9c1e4810e846306cc09c8041008a065c2d280150cee3f9406b833f00460e04118854901321cfa118c139032e035c19f8ae4836704e406b831504d204e40cb9211033f067c1a841978272010400a8451019611ac14a8fe5032e099c14a83810b42318c9738350832f0054020813908a2032c23582bd01ae0f2439a83a916ea)) (q (ReplayFast.packedGroup 6 0x2b40758339004201ac04c89ab057e02b400e800308a226e44f589e113e20efc4d489ed05960acc4e7822113bd0266120801d005211447168fff1fd605741df406b804202b400e850300c702b4001801d2006061467393af08be0c5c13282491521008607480ad01d60ce4055813b014a000c17b88cf08be00740398a54803702b400e850701d202b40758339003a000c014802100c631e400d8293050212dc80189db057e26e200dc01d00c631e4313853d0a5e03a40108fd9090204ec00180ad0e5603ac19c80a5015601cc0698099064a0d0c90481db20060904092840d003602f41ee815f00d6398a05ec003015a1cac00e83dd06e10266010826a80c714f429780e900423f6403180ad003a000c01480730526169c1409003058202a2031c319004314d407480ad01d60ce405280ab003a00a40398021052609f452a8cc88043007463c853d0a6a029405580eb01d200a41498403096e09f4178826d210208ca00ec01d01320e3400e802100c6026400180c706a10266001802100c60d441a58711017a08a41158203003a01cc2288099281e168433b8f95004a247204cc0630132030400e40bd8042018c001847e81330084031800306a20d2c00e80c50179018e00e86e700420074345873300e604ec04c849519ae1b340314099803a003432381330042026419280030242023e0478c7d19290266010800300e60264061840d01ae18941a340ed811e45b464a40d78006008400e809900e6030c206868b018a11441a1813f21d6011c19140c3803a026431f86450042000c18081cd02860f141a34099803a0084062800306960d4404c80bda4464c14111804726d1026600e80bd13de000c0108351069600a401180c70132030c14d40c78e1201ba061c0a50156007401080c50052026409d8047140a117c1148a1717d102f6001802106a20074321864b14d6008c1c6800300420d4400e864b0c8629ac1a5845111ad01ae00184510e56034c5a385ed0635008605e826d0042030c38887090e02031c2268073081a01ac0cd40c784da000c01080bd01861c4403984510cea19c48b7874b141e2b1a05ec0c7004209b4001920d017a007401486e709ea035c632829281af00a4039906e817b000c05e8c7d0305030e136800300424834063801d0186488c1c6894f017a060c63e800308a204cc18e818300920b4409a40c3803a0e3413680c300060b02061c26d00060084906802900e641bc13680210006483401480731dc24592060c451089a4d7a010c01d0c8e09b40398f150cd619a4333847922de283a00ec01d064a000c010826d241900869d3801d889a00a406190f50526030c87a801d000601cc22880d70e66008417b866b091a3b8433b4021870a0e9c1ce916d21ea000c0c184f50042041406040d7803a15b40018549070a144408940c3801a00a400180c30a92035c1c2800d005203b400e800308a245b44c18b1b148e2c3439685cd02d605cc7de8b2109ea3252089c00322da29f2061c56d003a000c014807308a2031c83782c1033e0d54061813f070a1b848b682a3030609440a590f6818701cc014906f018e000c375904f236a2ddc12882a28183000c014807322421084a0a82970a020e14024916d02be274200ec01d00060a842a44047829e011a00ec01d04da127c176401d889a01cc00e80291d7a030c08b800d000603048278ba7236a08141aa906f0006057c1b840c181d2000c014807305123d9c877826d1a4a051a00ec0c3022e03040398d37000610f4089805f003a013a089c113089a4482089c451168e000c0148073089a107c210828522ca4c9c59140c38182003401480730186012428084451d7a13d42268420818703040068003005201cc17b85490e6613d406180ed174e044c36a882b087a04842a28398824300a4039807a822700a40398cbf0482151428084e90cb103b61ce8730818700a4001805f001a11444d880c3073a0842061c00308a2030a060c00d000600a422880bd011e017c2a487331c3a0e7406080c396462d1c39782d103c628ea060c029001a04cc0398b33001a023c27f87df00f502f60998049011f047c599401d889a4c0a001c08f003a000c076408f80e61034047833f19121b9402f844d03ee068c1348a9904063bac8e580c3018211a419c93d9029a05fc281408f80060d340018c89003a0da455b867502a6064a00ec003005201cc11d8a0f003a12042268511069a0c4c05e845f035209ec214808f022601a49f0825f09d5044e1f08068803b007405eca0f047601cc8949250803b02b464485068007497c0fb914100e610343b28a0f07e21134001801d141e3e7a001c0030c4e497c22881f7228201cc2068765141e2a1439d90c7070a191c5448a8320ba3384519401d88a22a140bc89c115522ac42e780bd0781000e9a9925f03ee4504039840d0eca283c098844d0e761a3c69e86650aee000c00e91cd08f1041611691e680e705d42b681130242041420580290272064403981c503aa05440a6826304f623342f84263805204140c88e75081601cc0e28263029a05440ea827b0be20c0c46581ff1159098e228827b150906460148175020a048434a8139064a0f9413d844d08a22a145508abd032231f44e382631555064655e8aa1005206444c5838507a24cf49b9419188a22a143978095015a) (q (ReplayFast.packedGroup 6 0x264192804d0746006a026c1cd0106048416b828d039a020c0408121030a0d8c281404b9c0a1114771802f05123d8c04c80951ee6012c0218bcd1eee057c0c789f923463d5c7b291431ed9012e7028f6b09223dac16b8f751ee6152c2c98ca3070a0f543fd875b0fe61eac0af87b71b1e01c4004804b009a078408682768133111414480e9020a0b5c04c8f751c0a3b8c0528f77258a10ec5078f6b1836346424887f3104210a47b78c210402264a052c44501323b8c702828901d2041450780a5039a3dac1308c1b1ec902967b98a0f010209fc17a830d0ace3d9204cc4450512041404c80a5039a08fc2f2808118fe1e448b08a0f04fe0bd418682da814b111404c8a51177606a204cd2c503522eec24885e48007000c04c408b814a022a0ebc0a5069d074e0018364822b000c08a41cd8006146a08dc003023506fe001942c8163000c05841b7800636ca0d9c0a5040d068e0528400833702941044197814a06fa02ac00300a9064600181dc82db000c0b6414b814a052a0c2c003182d060e0018a7682ff000c5db417980060ee20bbc00323f105d6001940482e70294a07415d80064af20abc0031ef505460528ae0829f000c908414d8006259a0a3c003116d05060018970827f000c5ee413b80064f0a09cc0a507bd04c60528cd6825f000c4a0412580062682091c0a516310486001939e822f02945394113800642d2085c00326490416001922e81df02942ef40ed814a493a075c0a50bb503a60018d0481af02941d540d3800625da063c00312e5031600189808187000c4ba40c1800625ea05fc003127d02f60018950815b000c4b140ab800625f2054c00312950296001815681332a1454489511466032c53d408f85ae4afa045c739042d021e043803d0a96023c72e808b1bd238b42f68e0b04a6352c3c9874508164a7c72f408f811637a42178086811700f40018e0b05ae39947168253011639743e084290f3239848c093c31ab209ca045c2d71cca00f471685ed1c16094c00180b1258a06c4733824109261a0401d833b0a42082a044c00308a5021e16b8e6480fb179c164807380c601be16b93e280d711440ab8bd680c7018c10f806a80c7018c16b8d830baa099c1db800d08a2341439a91df02ae1b9ca0784ff05ae3154149826904da0a1c44393ae80d701ac03182d71b063b8402c8c63001a114468282d7222e01ec9e88325025a023a035c00d08a2018c91782d725e21cd48ef92c5043e09a413682e9062607e40e940638e6a0b5c8ef800d08a248bc031805921ed018e16b92f10115017e0348e7a808f050432f80cd0c1e0c2201ec2d7210a00f40238e63007a025416b908500be18ac843855301e201447cb8ffd01ba237a02fc2d7210a01a41208e63007a102c83e807f02ed00f616b908500063b2c02f93c3048200f4031908700fe420c20a8f9680c73b2c962803d807a3b2a02fc2d700d24212023c42f20ed00f683b8003008e01a404391f90482017c01e908680bf491c7cb403d80063ff40238069010e47e4120803d0aaa014c841848b07ce1fec3cd8e6303663e5a023c2d7210900ae19286871b6a001a014c2d7052d009e2e58b52804302e407781230f7e0bec44f401d887632642c3886310ca46043cd83e7041e3daa00dd2af150500561d1832e8007005438887090006006c037856c8037005400e800300e6034c013801b00421204014866b0cce0c9c8b781d6804f005400180270053000c2be40278cd60bdc34a40218e221c24345806f06a1006e38887090ca21a2c334806f0a2211e200ac01d0052006c00a85b7267a02fc013806b060a006c8738027212e00a499980150b6e02fc99e806b004212ec2b884f7084200ac001807304ae011c75e4021803a13f46309055151600842794027805600740018451004e1a5439f4027805600542db801b21ce000c014807303b2017c013806304323af2031c02b04d5009e00d90e70056017c18f80150b6e076499e81f3212e000c014807307b2473c013405f802a16dc01580bf0036425c87383bb03e60ddc0db8fc502160f4c190933d00e6095a015c05f000600ac364405f800600ac02f82f7002a16dc05f801b212e439c1dd8571267a007403986ff081a43ac3bb83771f8a0f4c7d384ab12aa30f2015c0150b6e02fc00d909721ce0eec2b8933d00524ccc00e800308a201ac015806280d714bc99b4063a67a0074039845100fa04bc27b8499081a3f1425d8089081100e61d49003048100560318073002a006c0148a1b003a141c00180d300720a9424c8ed10dfa0e0c74d4063803600a42268170808f0c9454e8274802b006c00e80030052043c00a844d21ea0ffc14b4015802a109c00180290036007403980398a062c448ff869a80431134211401b80360a24001801d015a0ea407480eb067201cc281850707fe0614756845f008e137c904401b8042006c056801d0a0602b4001801d200603ac0748063030a4ebc22f830f27b1006e00d802900e601ac01c80a880d701cc00e80ad0036140c07480eb0672090401086270276000c39580a501560254228806b064a03b4226893d081a3bac24c83dd1b7e2d1c59189370fda1e0404c8f390986290482d89448133000c228819680d726ac07480ad01d60ce40108073003a04ec05280ab0a0e126415f8df11372113454e402181d2) (ReplayFast.packedGroup 6 0x37e322863f01a6069c0a186e7001600344d480bf115e22c40c189ed13d6273c89c80df028a26e4086937f13c1034e37386cd089e034c39983cc81a71b3439986e701a6191409840d38d9a1ccc1c086690016003452584c1174d002e0918647024218fc322800d0e66292458e800b070a0e1c58780d3026320ac1c08a710502045a069cb3311de23b40698143034e2b4459a81451fa9002e3238121163a2ccc005817f23dd048e3238b330c8e048458e800d14921aac587838701a635040748b34824301cc08d410d801a133c4d492e513bd041e22c80c081170b5c045410585ae151a079c2d715f103a616b92f081c70b5c29d40d19a8e0a2a025c04b23c9029e1698580814b03ac044408d852a02342fe40a38a0e129c252812c81270ecc17e82ff020d023e16b90e2810319a407640758482276c09a404f9eee3ad481391af006e10bc3c887990f2640243a187590e8a102c809835f1c7501360a782d7009e0134094829a809f0b0c16b804d0536053c6be80b0809b013400f90f6809b007c0a780070bce013416280bf09a611ea026c2c3003e001c4e784cb15a60e547d3834d0b39007e00f814f009e01d4206804d06821d948f680808107000c0584075809a01d41a0804e80eb01d40cc809d19be102c16b8081164e41e4137812127c6501a040c01f011101d61a3804c809f007c092404d803e0494026873b227e071c8bd8b9316d1013634a840d13ae14442518478803f1ce416b85fd217e007c16b853b0e7217f42e9813102464d6402785e7059205d200fc2d700b24d6439c85fd0ba6013497e801f2231013639c808f05ae14ec39c85fd0ba604c4091804f009a4d642f382c9068e05343d184c5153d016e16b853b26b20f8a027c19905560b0a026c2ab077a280a025c08704be00f201fd079081e16cc219403b8462024c29f402f876602e4079402380461aac031800305ae003408280e90e2e0a4c0178269009a0dfc7fa81cf007605ec044403b84d21c5c98e8fbb104900be16b80230006100c38b8063005e00ec42b83468077018c16b8023001a1c5c0178003080603a41cb8857268d00be00680e90046000c0178397071a0c449a3402f8d56013a011c00305ae003408280e91cfe008c017803b18aa0a4c90f8a5b050e113c29a8349046a058a01dc023001a0414031800305ae06fc01d402f804600340748e7f020a000c16b8737005e0cfc01dcc550526299c134402f85ae34f462a829303720df2011c023001a03a473f802f04ba0d1c34586450c7e075c496853503aa04e2017c023001a03a400182d70e6e45e40e2802f01620a4c5bd8269056e089c0b9800322f2070c074840d0076062c55d403b92d212cc7c3402f9a7a0d3431986a50c8a12f421c81d6804700340748e7f0cea058c0a9822f00461cdc00a827d056e05cc7c383f70975008e0a9825d0c661a940d9401d814e0072001c1b50005007613480590896170c0bc834a8037095478540038036000c11d844505ae008c031805900ae04342f3803f005e19442408c99003a15a41b5402f825a141a011c023020a03a414484450006006c09081cd00ea00bc134804d04760b5c025803b00b63dcc7028f6513f24b147bb405b8392366201dc23b00761e643ac8e051b1e014403d403b84760724205803b258a029201dc03b0f321d640af805b1a12403a02dc03b0f261d143cc87590f221d0c051835f258a404a025c2d71dc63c2c0258df503921e443cc879300621d0c3ac874508160d7c782404b9dc63c2c2918df4805f08ec16b829d009600bc7718df51df23c2c1da8522805f016c7b18f731c0a34742a5802f0f661eb440287590e8a0d7c03dc40b1ed9016e0e4803b041a1e443cc87930f561d0c3ac87451a3a388c7e8835f1f9d012e7e98f0d1eea40640e4803b1129008e0118289009501364ce81ac8047006c001823b088a0b5c01190071e1a12442cb40238046006c1c285b3149e02ac1478b468047008c00d8003012a09a41098b4f15b6294c06280b90b9e0ac40f080e28047000c1348cd50006006c2228269074608ec16b82f50686061c18a80231dc211f2011c07b0dce03440118429097d008e80d8ca91edd006e16b82890006006c0118345042a10340258a988047006c001828904d204a402683430045013694381128047012c66a401b80060a2408281cd0086006c02683c707920e8c1ca833f068a0fb40aa804b004609a496d82390a4a14b40cd87ae809b03a400181cd009a195c16f82890e22016c93b82e280b7010c6578bed0d1d0136089801b80060b5c02c821500c6073404182d700064bc41448081233e03a408282690752060417088e08007000c144801b088a016c026823f031e0614206418f941e0b5c13d810502420734034808104be094c13f82f5061a159c703418580060a2400d8105141e36849ad8201096a02640c9404d941e4b140d4840d02521244100849925e6046c2d640038036013402b8099030a0e54001407185ae112c038840c830b280c09282ab21ed013600d8099009a1032086c1cd0106020409080710a060d8c22440998512018c1d18e8900972c9c044401b8036103404c804b088a006c144810d26b61d9409481be821b0b5c0e4810d1c8a37d477885fb1e1504367178fb7147a23e2052ce3b06ea38da038c1cd0106048414680888037)))) (q (q (ReplayFast.packedGroup 6 0xd8200dc02b00ae00f40258df500362874782406b81de46ec0a8405b8002016a025c02b00ae00f40258e3b048e404a025c6bf00960dd201ed0250d7e00f2031c2d70055013e812823f009d010602081af008202641d180630006025a031c351231a14444dc404189ea01b402080631ac2000403a920d001201240af812f007e31f44f5406380da010c16b90db000201b40208043002e0b5c03a808900c601c439b834d037e01ac231898680d70e3418a8a0f00d501c603a835080db0b5c006811480d701d455b4063a67203aa02fc2d5018901760008b4b0b662d1a02dc007077e134c5a5405380024d5c060403380020222015ce39006600ac31590271eea408c340840b143a4042019c033005638e2019c18d1eea408c71c846108164042015d0071eea15740158f0d1a321fec3cd8f750aba00cc8d4820c8057014c81392b9200e3dd41cc802b1775014e8038da70fe61d0c2a2839900b6014c80f405b87220a52029d02300024ef4808843f011100ae2478483204e20ec80f402580aa10b41f040018056009416b826701d2016c14a829b00021ce4155805300ba1a3c0358901096e0e4c0314001804a0b5c015800100b60a6c074806d00be0d4439e8073072a023c046897e80c701b41d4836f12fd017e01282d705360004474405b80da009400082d70732013400f808f00c600aa029c0010682017402d807c805701b4015802505ae3af4000826700a6013400f808f0816017c1388d250fc500ae1638245005601b4012800105ae179c038806901b2408c12d80dd032101c601282d7079500ae133802500da0b5c015927280db112c87a80250749016605b80e480af3dd47b486bf1eed00960948059000200941a88057004a000c1b3406380020d4202bc083004b01640948c5f0002010c02b804d0bb2023c672826700be009407681fd1a7d017e09b8147059e2ada02bc007258a268a016c39b03a100764f880c500ce2a22000c26d0002000c01683670356068400e402d8002018c02b80708003000404782ab250d000600082d70bce00b402f806d1c72102c808812b1ee901b6036805f005a000403c856921c200042b4840b085a402a03cc23b0002152c2f3858710c61d6442d874300be102c01680791bc63aac9de80511d5e363c0848e8280f308ec000854b0bce161c432879b00da00b48d7842d1edd017e02f806d88960b5c0b8405f805a0b5c1cc40539fe63a9c2168fee805b09b402f829100a600b4036812d005a017c148805300da0d2c4128c632456000416b836d014a286c4898ed109261a0450a406d85220d2c4128c6324561264328405f833a00b6205802d0522017c676805280bf09b40168291069500b610e802c80a704dc15d8146800309b40008343005a0164061402d81c6017415580fd217e09a42b180f88003112c16b800102e2017c02982d70002036420582bd04da08ec03492732146427401680dd00a201e403687550eba02840c485070146125c0b4400180be102c000826c80bf09b411d82d700be424c0618003052602147d581771d9a2e12061c2d7089605c41e5405f88960b5c03490f500be0a52052c44b09c60cb409684fc80bf112c87a805305220af4136800322423e6409d803d1c4231e409685c509c61222029c44b05ae014c811817100d1014e16b9023089609b400180d100d10006001844b05ae0004068805e8003000c206804300b2112c11d82d704ce315405880d101da06240d88a2900d2000410d909c8013030c70485111cae155c0298e4f01be38940528de70086039c31589010092102c24e8d991ca2395423b879107ae15a425785eb0bda1eac3a1870d07f23de41f9860d0c1200249258d1c81cf395c11b8e5a814b029472b40df80a6393c07f8087021a379c06f8017008a01242168e5318ca1374073807f03bd039e6108e55090e039a06fc0df1bcd04360298e4f008609b4715801f000e1a045e68e5a81ff02941448de6814b029406fc0531c9e2f340298e4f081639448d787930e8a155c3f38e5a814b02940298e4f008a012420584771ca1014e02980c385ae3962029c0c300a604eca0b40c387ca030a029c3e5018601247048e4f00a6491c72d40539c9e10a472980531caa382472785111179030e2d59414814b17b4715409780161a5201fc03f086e037c044403f96360f6c06f8b2501862c8c0b6803f159e044c2e79281208a2ca45058074807f025c52380cf0bc605b459180df164a469c0068b0d16521a8401f809524660e1400c403f801a2ca44f080df02da2c8c59291751086204440f803e812f037c592809701be2c940618b290196029206fcb2313c20f6c02e84cf163902965978b0c812f2c8c39680c300ea0e141ce8e931619022e89c884310f6451c42087db109a1c8c1d790d7137605ac82d86a10b8e025c3618607027a00bc07f80b706f501d600582d70ed5002e31f8645011618fc32280a50dc61b9c3228647001642cc14d400b8016191c3668733105619141c086670cd2045c03a80f9044a447c0cf40758d9a113c135800b81121b3432287330702045c415800b0dce191c00684ff083615d4099807481a7007c47f8a84801718fc32280d3034e050c07586e70016191c006816f01be133c060811f168e2cb456a810d1506059c6388b230f9e2c12086c0c1060e093c59192d50505) (ReplayFast.packedGroup 6 0x2e4012809d19be014201ac003000200fc042800f0e46005c934801b03de01e486688470a2d00c600d8395074200c43778036803f49a400f4033800e134c00b4023873a008a015c069167d000600b804b077a000402d806b008900060148007077a000c16b801f007a4784022800122d900a6269800280030e14000802380d20a4a008c589118e23245a44009800627c41c784d30f16001a001c003064a008c0048d61169500260118009149a004406091fb01962b5404e8b128047015c16b802300ae00fc06081ed00221cbc01483c30fda00ac1d38fcd149900ae01580028053000c1c28029005701d4a09402980ae0b5c011c05d005500262cf80038006025401480c1013e0414526400380660b5c0148049004601741d1829304de03044f581e70022014c001800915aa02e490c400985ae00d401483a305261cdc0048345000e27ac13e82e70ebe05cc8b440538052008c02e83a300220b5c14d82f301620322011ca4d001200d401483450022030416b802b00a6027458980cb16961cdc1d18059165a0b9c14d80b10ebe008c5d54059886e00ca024c009006a00a44f58345002203040f381f5074233ac006870316960f3c56a86571b7200cc16b80cf053602bc06b8baa805300d400880c1007e015c3978663009200a456a80590b6a06ec0de80bb165a47b45938b2f06f2084c1378b13160a0c2c02e800d174d016602480c100ba027c0068a4c805301240608011007e198c3f687671ada065413780950052030402e809f074e2932024c05700c500d600880c115060b4c01a89eb00ce0b5c015800300ba4ff4037800d023e15146fa40358022030454182d7007e198c3f6881d006a0fc42058c77165a10fc06d809505f2019c4f5403581820044541803f0cc61fb43b387e5229e1fac438804915aa07b439782d3001223cc47b82d713d60d1c033816726c633b417c8de100b200d40e580b5012a2cb40708dc101ea334445a404985a6173c41e88b3049a227a004c04913d60024030801100ee03046fb809d1ac2293458980cb1695002603b8009018227ac0338a8300ca00fc7ae925d026601ee0e382e480ef002406089eb00ce2a0c03d803f011e0c1c03b8b9305dd023e0478011000e01ec01f80c115aa173c02989eb113e1ee43e89073160a37dc0878a6c811f030400489eb00ce23ec541407b93d60ef4032806080930124004815f13d501964f580c10022198c3f6881d00ca00240b7815f0d2a2ccc253804880ef1a54004840d13d605bc0af8b3309520122032c161002203041f883fd0131018601f8bab00ca0d2c0304065802203049a78ced00f62cb2030c00709962eac0608011007e198c3f2914f00ae023c049815b00c22c147c29191226e2b52030c0c100ca004402b803f0cc61fac43887ed103a1d9c3f487d10fca1cbc1d681e711ee41cc67480a10b9e02e417581ff1ada065402381010afe164c03b80fb00c10286109823b0022030456a8d0123da026663b8b2c812700fc047801100ae03040f3800928264b5404990cd0ece1fac43a91e9070a01d45a593010df22b52049c03f011e002496a80570182079c41e889115aa0de4596408f81822a0c9868067001102361c28074811300ec0624085874601d2041c073005502062d980628043173c05c82cd0766024c010407f868a09aa03ec00d064a01f403f8df716fd01fe94a807d80fa0c94876803e80fb01f40068329161605941928333001a01fc0358abc80ff19ac0068697168a003c1c78adb2322173c1098ede80fb0034062407b87e2170202fc05f001d00ee2d9802a8003000401d40798002034a039c001077d01c6000811a80db0004542406b800206fa034c001036d016e000861480af000408340558002060a028c0012849013e00081568097000459e404580022c1a021c001024900f60008112806f0004527403180022c52012c00115ad006e00080aa802f00044f6401180022d1a007c001169d000e03180110006003c00d8e9500061f146f182590062102c93c8eaa801f0044001801b0a9610b400b8037001e096429187910f321e5c3c987430eb221ac3a2835f004a01fc205900d20261a0430284850b1616cc30f40258816402a007c42d001e38d403f8e32801f003c2058e30801f0044001801b0a9616ac007804e802f10b40128f71002e01ea012c07f1edd005e00880030036003c7bb40118c56000c00d80111dc63a0c6fa842d0a463c1c3c8840b00fe1d0c78293bd1e1100465e680170006006c2a58011008600f42168045004a01fc71a805102be09643574025885a00947198051055d01167b88c211edd010e00190e1179a005c216840b201a308480540118002158c25180030036152c2d580f7090e2cd42d9840b00223db47558e31198a09647fc829f02063a92008c48701ee1154257803d0022381466280870dce065c5ca403d9bc6091c74a4003a58a000a00dc01b01e23ac4034807f203a18ac78580111c6d006e7588f7300aa46bc3c8882101e201a403f901d204a10542428f0b183201142528a871fcd000e01e93d105ae102c2a28003003602c4006804318aa012c04081e88097000c16b80b1001a016c015403da7a20b5c20585450006006c01980b1001a010c01e90bf237602041c7403d87d24f4416b840b0a8a000c00d803301620034021849700d6)) (q (ReplayFast.packedGroup 6 0x2b6c2d981c125310046008800b001200f401f800303de00048f487ed0ece004c153883d02ca27c2009c00b001200f400181ef00260002008c00b001200f400181ef00020044009d04515b500460058009007a000c0f780050001003e004803f0002000c03a83851a810026007800300260e8c4f88009071e134c18380068013003c4f880110002000c54484d318e2001c585873b06820022009c0110002000c16b829304de45f42b787bc8023003c005800315b6021400384d3139d003e00082d70016003c026803a801f002c00180010e5a003c0038cdf24d20e141ca801111b223744e78a3f159a05ac00a81191f7900460078007068a000400882cd0b9e1ef447d889e802300042b78002801f1ae400582d700520154041400b85ae000c000800f007e35041c29139109a1fbc008800b03a200fc000902b034a50ca007c00f172600440018007109e001c0058003000244e4423887109a601cc053400b8022002c0018013009e29fc00b808503f6001a00bc00b0002000c01f94371a82023419a40138022000c0009139109a1fbc0098d61007e3504331838500ea4832009c0110082000c0009139109a1fbc192866300de00fa008c00f0002000c445803f05aa31f4192920e801f002c16b800f16060044585800d002602141d187371ac245e41a681c7003203cc3698227002d006632586431259004e0078003000244e442687ef00222c2c0068a4305ae00fc16a8d4121e20e140e88afc8023003c4ee801113ba463c00140118006000489c800f002200645218f5d007e0b5400940198006000489c800f0022239c4728843228e07bc9bc803f013a49a457e83852386046400a4011909a1fbc42390cd000607bc0008a7905a627742698067174606940038891016600fc580809d19be178c57e90ef21be290a007c0030002003c01f82d51a8231f4194832b0022004e040800080230e14003807513e1003e0078011002602141a68d608027000454482d322ba294c001801d21750046007915d00020b5c008801314650046007809d0006000414e800b05ae004453d801385a600ea008d139108621ec8a388410fb607bc39686a120b6435c8e185c713760e2c8919189013603d469082dd0f661ec43b9886b024e134c31c400f8006000489c884310f6451c42287d1108207bc0058011001e004c003925d00e20d1403d4015a272210c8a381ef011604748e14013844a000c16b865d09a622c400981f5074237dc6758293064a006432b82b524c202bc06b89e6802700040058679204202747008227053a000c16b8533002643241d18737002a09f40b9801783a61d7a009c7db0e5a416c35089bb21ae04441c585c70b5e46243038026801f000c00091391082002c0078007002601c2007c3b1001e000a009c0d50e76004a008c00b04260354008873b00e2004e1a2814a8023084c1d88003000244e44208007001f197426991ed013a002c00180010e5a277c4f289e30b9a044406689f10d4613d44f4400ba38a002c0068013018a000c0008011007e07c48ba884310f6003c1c2839b1a72031a007c00f002602b4005800d018a000c0008011007e07c48ba884310f60b5c1498279018e0e2469c4013801600340018001002200fc0f89175109a1fbc0078d410cc6004c56d8389159a273c0d2832914d22b2c16b83850cd60c940488cc303460a6a009c0030002004401f81f122ea21343f78663064a35041c2800b001a19e416b8013241e0a4c13c943300fa0ca41c48afc8027000c0008011007e07c48ba884d0fde198c6a083850016003416b801320560ccca194013864a1c7c13c83270e12024400981a30531002e0018001002200fc0f89175109a1fbc007800b015228fc6a08663070a0c9400b8075047a0d5c0d2920f1465005e1928007066a0cac519920f14850046001800b0022133c4d4401199be4712007c0010b9e0a74005800305ae003c01f803d03e231f48f7882f22ea0e14420914f000a004443b82ac8023084c1259315017900168ba8841229e212442685cf0be620bc3968c8306e644ec8be889f02fa0d6c1ae802f000a00840ac867d067a1f5c606400f800650fc00085cf0016000c042800f018a02a41d080bf003e07ac822400f8002173c1d980030e5a07bc89c82cd22762114420921d0be61f448a7854b22fa227c2c982130ad6003c03f8a32801f19e41d090ed24d220dc19289b90022011c53c400ba0d6001c005800f010a002c00180012502005c00181e5000245d442191470312120406280c7027e470a00bc003002e0d4c001906b001600042e781e522ea211c43890cd1082453c39682cd22fa052444f913b246a0aa48c9856b0a960b62007c29d000607940009175031200fc01e91ef05720e1403a815d120e240c0a288a28017000c0f2800122ea21343f782d70016006c01f824322661fc4331800f00bd002e005801b83121204283906b010a001a00bc4cf017d002e192906b000e000c000803f0036005c03a873300160e143498d410cd6050200dc001000602b447e8d41011a2b6a00bc03f000607940009175109a1fbc0c48481002e3504267823c802f0624099803f064a031409f81410b6200e40158042801f008c1c380c68003000c000803f002e0e8c018800e802f000c0198001007e006c934808500da005c0338087006a) (q (ReplayFast.packedGroup 3 0x31400080030152079406386a1071648ca009ccdf001500360028003007e00f400680c5048602a4007800a801b00fc002800305ae003401180a9018e0e1c8b64011800a000c1de82b90486010c01e8069064a2cfc0a0400f800a004400780c680230b5c016400f800a000c66f803f03e20034062800107120cda005c007000a000c004c4d3017d0016008800d0002002c001800f000e134c002809f1906273a002c00b001200f401f8001000631f46a081ef000a28fa007c00f0023002c004803f00060004008937925022b6a008c0110016002401e803f18fa000a008c00b0012000c0f78001064a004437a85cf1036) (ReplayFast.packedGroup 2 0x7000600040058075010a0e148f7803e8003001400082d70112001e00280070012042c002800d018a002401e803f001e02a40088014801b00240038325000a025c0854009800e0c946b08008800f0014001800d001202140034009800a004c0018015013a0e540269269000f00240034015800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32668 : (runProg 6 (evenMask 217) (s32668,get4 s32668 0) p32668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h68 h76 h82 h86 h88 h90 h100 h102 h104 h108 h110 h112 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7522 u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5008 u76 76) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1798 100),(R Z6022 u68 68),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2914 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,Z7710,(R u65 Z221 65)⟩,⟨(R u86 Z1058 86),(R (R Z5229 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2136,Z6139,Z2136,Z2136⟩,⟨(R u44 Z3085 44),(R Z6884 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z429,(R (R Z4416 u26 26) u90 90),Z429,Z429⟩,⟨Z1355,(R (R Z5513 u26 26) u90 90),Z1355,Z1355⟩,⟨(R (R u110 Z2397 110) u112 112),Z6318,(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨(R u127 Z3249 127),(R Z7084 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4825 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1497,(R Z5819 u112 112),Z1497,Z1497⟩,⟨Z2665,(R Z6560 u116 116),Z2665,Z2665⟩,⟨Z3456,(R Z7221 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R Z7556 u88 88),(R u65 Z29 65)⟩,⟨Z941,(R (R Z5047 u76 76) u112 112),Z941,Z941⟩,⟨(R Z1919 u102 102),(R Z6048 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),(R Z6778 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3978,(R Z7805 u116 116),(R Z268 u22 22)⟩,⟨Z1132,(R Z5264 u112 112),Z1132,Z1132⟩,⟨Z2172,(R Z6174 u82 82),Z2172,Z2172⟩,⟨(R u63 Z3128 63),(R Z6915 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4550,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R (R Z5537 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u49 Z2515 49),(R Z6372 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z7110,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4901,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u86 Z1540 86),(R Z5853 u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2739 113),(R Z6592 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3501,(R Z7256 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7609 u116 116),(R u65 Z66 65)⟩,⟨Z973,(R Z5098 u112 112),Z973,Z973⟩,⟨(R u104 Z2006 104),Z6080,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2994,(R Z6809 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z331 79),Z4178,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1181,(R Z5307 u112 112),Z1181,Z1181⟩,⟨(R u44 Z2243 44),(R Z6203 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3198 u46 46),(R Z6979 u116 116),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4740 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,(R (R Z5576 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u113 Z2536 113),Z6416,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7136,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R Z4930 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R Z5954 u68 68),Z1629,Z1629⟩,⟨(R u86 Z2794 86),(R Z6662 u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3547,(R Z7340 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3797,Z7650,(R Z139 u68 68)⟩,⟨Z990,Z5177,Z990,Z990⟩,⟨Z2108,(R Z6116 u88 88),Z2108,Z2108⟩,⟨(R u63 Z3036 63),(R Z6831 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z376 u40 40),Z4327,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1259 u26 26),(R Z5460 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2319 u46 46),(R Z6240 u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3219 110),(R Z7037 u82 82),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u44 Z581 44),Z4783,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1465,(R Z5728 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2573 113),Z6494,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R Z7187 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5987 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2850 127),(R Z6715 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3602,(R Z7490 u88 88),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R Z7530 u88 88),(R u1 Z8 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5032 u76 76) u112 112),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1817,(R Z6027 u68 68),Z1817,Z1817⟩,⟨(R u49 Z2926 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7738 u116 116),(R u65 Z232 65)⟩,⟨(R u86 Z1110 86),(R (R Z5234 u26 26) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2144,Z6148,Z2144,Z2144⟩,⟨Z3093,Z6891,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z441 65),Z4426,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R (R Z5519 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6346,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7089 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4856,Z671,Z671⟩,⟨Z1504,(R Z5832 u112 112),Z1504,Z1504⟩,⟨(R Z2671 u36 36),Z6566,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3463,(R Z7228 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,Z7578,(R u65 Z34 65)⟩,⟨Z951,(R (R Z5052 u76 76) u112 112),Z951,Z951⟩,⟨(R u38 Z1930 38),Z6055,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2966,(R (R Z6793 u68 68) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z284,(R Z4034 u112 112),(R Z7840 u116 116),Z284⟩,⟨Z1142,Z5285,Z1142,Z1142⟩,⟨Z2182,(R Z6182 u82 82),Z2182,Z2182⟩,⟨(R u127 Z3153 127),(R Z6949 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4678 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1400,(R (R Z5541 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u49 Z2522 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3270 63),Z7117,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u110 Z710 110),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1549 u90 90),(R Z5859 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2750,Z6599,Z2750,Z2750⟩,⟨Z3510,(R (R Z7280 u82 82) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7622,Z88⟩,⟨Z978,(R (R Z5108 u26 26) u90 90),Z978,Z978⟩,⟨Z2029,Z6094,Z2029,Z2029⟩,⟨Z3005,(R Z6816 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4199 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1190,Z5311,Z1190,Z1190⟩,⟨(R u44 Z2249 44),(R Z6212 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3203 u46 46),Z6984,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4749 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1442 u90 90),(R (R (R Z5582 u26 26) u90 90) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2541,(R Z6438 u116 116),Z2541,Z2541⟩,⟨Z3324,Z7150,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R Z4934 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1645,(R Z5959 u68 68),Z1645,Z1645⟩,⟨(R u63 Z2808 63),Z6670,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3559,(R Z7374 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z162,Z3817,Z7665,Z162⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z5208 u26 26) u90 90),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2113,Z6120,Z2113,Z2113⟩,⟨(R u127 Z3050 127),(R Z6840 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4374 u26 26) u90 90),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1280,(R Z5484 u112 112),Z1280,Z1280⟩,⟨(R u110 Z2329 110),Z6260,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u110 Z3223 110),(R Z7042 u82 82),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z618,(R Z4809 u112 112),Z618,Z618⟩,⟨Z1478,Z5735,Z1478,Z1478⟩,⟨(R u49 Z2597 49),Z6503,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R Z7204 u82 82) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1752 100),(R Z5994 u68 68),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2863,(R Z6720 u68 68),Z2863,Z2863⟩,⟨Z3616,(R Z7499 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z7537 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5038 u76 76) u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1873 38),Z6032,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2932 49),(R (R Z6756 u68 68) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,Z7758,(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5245,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2151 44),Z6162,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3119 u116 116),Z6900,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4498 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,(R (R Z5526 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6355 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7097,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,(R Z4885 u112 112),Z688,Z688⟩,⟨(R (R Z1525 u22 22) u26 26),Z5840,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2706 49),Z6571,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,(R Z7237 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R Z7594 u116 116),(R u1 Z38 1)⟩,⟨Z964,(R Z5056 u76 76),Z964,Z964⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6064,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z2982,(R (R Z6797 u68 68) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4067 u26 26) u76 76) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1154,(R Z5294 u112 112),Z1154,Z1154⟩,⟨Z2215,(R Z6192 u82 82),Z2215,Z2215⟩,⟨(R u127 Z3164 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4710 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1404,(R (R Z5566 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R Z6399 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),Z7122,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4915 u76 76),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5864 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2765 38),(R Z6619 u116 116),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3522,(R Z7307 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,Z7635,(R u1 Z92 1)⟩,⟨Z982,(R (R Z5113 u26 26) u90 90),Z982,Z982⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6102 u82 82),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z3014 u90 90),(R Z6820 u68 68),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z349,(R Z4238 u112 112),Z349,Z349⟩,⟨Z1200,(R (R Z5424 u26 26) u90 90),Z1200,Z1200⟩,⟨(R u44 Z2258 44),(R Z6226 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u110 Z3211 110),Z7000,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4770 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5586 u26 26) u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2545 49),Z6446,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,(R Z7170 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),(R Z4955 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1656 u88 88),(R (R Z5964 u68 68) u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2826 63),(R Z6704 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3575,(R (R Z7408 u88 88) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3829,(R Z7685 u116 116),(R Z166 u36 36)⟩,⟨Z1037,(R Z5218 u112 112),Z1037,Z1037⟩,⟨Z2121,Z6128,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z6855 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4402 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1286 u90 90),Z5497,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2341,Z6292,Z2341,Z2341⟩,⟨(R u63 Z3235 63),(R Z7054 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4813 u26 26) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1482,Z5742,Z1482,Z1482⟩,⟨(R u49 Z2610 49),Z6539,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R (R Z7209 u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1765,(R Z5999 u68 68),Z1765,Z1765⟩,⟨(R Z2882 u40 40),(R Z6729 u68 68),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3620,(R (R Z7509 u88 88) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R Z7544 u88 88),(R u65 Z22 65)⟩,⟨Z935,(R (R Z5043 u76 76) u112 112),Z935,Z935⟩,⟨Z1897,Z6040,Z1897,Z1897⟩,⟨(R u113 Z2947 113),(R (R Z6765 u68 68) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3882,(R Z7773 u116 116),(R u38 Z251 38)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5255,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u110 Z2168 110),Z6168,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6906 u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z460,Z4534,Z460,Z460⟩,⟨Z1382,(R (R Z5531 u26 26) u90 90),Z1382,Z1382⟩,⟨(R u49 Z2509 49),(R Z6364 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7104 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4894 u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1530,(R Z5847 u112 112),Z1530,Z1530⟩,⟨(R u113 Z2731 113),Z6580,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3495,(R Z7247 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7599,(R u1 Z42 1)⟩,⟨Z969,Z5067,Z969,Z969⟩,⟨Z1989,Z6070,Z1989,Z1989⟩,⟨(R Z2989 u26 26),(R (R Z6804 u68 68) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4142,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z5300,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6198 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,Z6969,Z3177,Z3177⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4733 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1414,(R (R Z5571 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u113 Z2532 113),Z6410,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),Z7129,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5871 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2783 86),Z6624,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3539,(R (R Z7317 u88 88) u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7643,(R u65 Z127 65)⟩,⟨Z986,Z5131,Z986,Z986⟩,⟨Z2093,Z6108,Z2093,Z2093⟩,⟨Z3018,(R Z6827 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z359,(R (R Z4313 u26 26) u90 90),Z359,Z359⟩,⟨Z1235,(R (R Z5429 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6231 u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u110 Z3215 110),(R Z7024 u116 116),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z573,Z4778,Z573,Z573⟩,⟨Z1454,(R Z5659 u112 112),Z1454,Z1454⟩,⟨(R u49 Z2549 49),Z6470,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R Z7176 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),(R Z4964 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5975 u68 68) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2841 127),Z6710,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3585,Z7434,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3842,Z7695,(R u1 Z201 1)⟩,⟨(R u86 Z1051 86),(R (R Z5222 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2131,Z6134,Z2131,Z2131⟩,⟨Z3071,(R (R Z6871 u68 68) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4410 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1345,Z5506,Z1345,Z1345⟩,⟨(R u110 Z2384 110),Z6310,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3241 63),(R Z7068 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4820 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1492,(R Z5749 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2635 113),Z6548,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z7216 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4996 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1789 u36 36),(R (R Z6017 u68 68) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u104 Z2888 104),(R Z6736 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3639,(R Z7513 u88 88),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7523 u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5009 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1799 100),(R Z6023 u68 68),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2917 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R Z7720 u116 116),(R u65 Z225 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2138 44),Z6140,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3086,(R Z6887 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4417 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R Z5514 u26 26) u90 90),Z1356,Z1356⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),Z6319,(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7085 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4836,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,(R Z5824 u112 112),Z1499,Z1499⟩,⟨(R Z2668 u36 36),Z6562,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,(R (R Z7224 u82 82) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,(R (R Z7564 u88 88) u116 116),(R u65 Z30 65)⟩,⟨Z948,(R Z5049 u76 76),Z948,Z948⟩,⟨(R Z1920 u102 102),Z6050,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z6779 u68 68) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,Z3982,(R Z7815 u116 116),Z275⟩,⟨Z1135,Z5265,Z1135,Z1135⟩,⟨(R u110 Z2179 110),(R (R Z6177 u82 82) u88 88),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u63 Z3140 63),(R Z6929 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z481,(R Z4634 u112 112),Z481,Z481⟩,⟨Z1393,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2516 49),(R Z6378 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3267 63),Z7112,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u110 Z707 110),Z4902,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u86 Z1541 86),Z5855,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2743 113),Z6595,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3505,(R (R Z7262 u82 82) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7610,(R u65 Z68 65)⟩,⟨Z974,(R (R Z5102 u26 26) u90 90),Z974,Z974⟩,⟨(R u104 Z2007 104),(R Z6090 u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2997,(R Z6810 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z334 79),Z4186,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1187,(R Z5308 u112 112),Z1187,Z1187⟩,⟨(R u44 Z2245 44),(R Z6204 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3200 u46 46),Z6980,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4745 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1429,Z1429⟩,⟨(R u113 Z2537 113),Z6418,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z7142 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4931 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1630,(R Z5955 u68 68),Z1630,Z1630⟩,⟨(R u86 Z2797 86),(R Z6663 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3553,Z7343,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3799,Z7651,Z146⟩,⟨Z991,(R Z5179 u112 112),Z991,Z991⟩,⟨Z2109,Z6117,Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z377 u40 40),Z4362,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1260 u26 26),Z5461,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u110 Z2326 110),Z6244,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u110 Z3220 110),(R (R Z7039 u82 82) u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4799 u26 26) u90 90),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1470,Z5731,Z1470,Z1470⟩,⟨(R u113 Z2575 113),Z6495,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,(R (R Z7188 u82 82) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5990 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2852 127),(R (R Z6717 u68 68) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3613,(R Z7491 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R Z7531 u88 88),(R u1 Z9 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5034 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6028 u68 68),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2927 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7745 u116 116),(R u65 Z233 65)⟩,⟨(R u86 Z1111 86),Z5236,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2145,(R Z6158 u116 116),Z2145,Z2145⟩,⟨Z3101,Z6893,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),(R Z4454 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R (R Z5520 u26 26) u90 90),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6347,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z677,Z4857,Z677,Z677⟩,⟨Z1510,(R Z5833 u112 112),Z1510,Z1510⟩,⟨(R Z2672 u36 36),Z6567,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3464,(R Z7230 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3724,Z7588,Z35⟩,⟨Z952,(R (R Z5053 u76 76) u112 112),Z952,Z952⟩,⟨(R u38 Z1931 38),Z6058,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2971,(R (R Z6794 u68 68) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u86 Z285 86),Z4046,(R Z7841 u116 116),(R u86 Z285 86)⟩,⟨Z1150,(R Z5288 u112 112),Z1150,Z1150⟩,⟨(R Z2186 u108 108),(R Z6186 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6950 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4679 u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1401,(R (R Z5561 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R Z6394 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),Z7118,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4910 u76 76),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1553,Z5860,Z1553,Z1553⟩,⟨Z2753,Z6600,Z2753,Z2753⟩,⟨Z3517,(R (R Z7290 u82 82) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7630 u116 116),(R u1 Z89 1)⟩,⟨Z979,(R (R Z5109 u26 26) u90 90),Z979,Z979⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6095,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3008,(R Z6817 u68 68),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z343 79),Z4202,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1191,(R (R Z5418 u26 26) u90 90),Z1191,Z1191⟩,⟨(R u44 Z2252 44),(R (R Z6222 u82 82) u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3208,(R Z6989 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4754 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5583 u26 26) u90 90) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2542 49),(R Z6440 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7151,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R Z4935 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1653 u88 88),(R Z5960 u68 68),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 Z2811 63),Z6671,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3560,(R Z7385 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,Z7666,(R Z163 u36 36)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5210,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2115,Z6122,Z2115,Z2115⟩,⟨(R u127 Z3051 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4378 u26 26) u90 90),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1282 u90 90),(R Z5490 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u110 Z2330 110),Z6264,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3225,(R Z7043 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z621 15),Z4810,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,(R Z5739 u112 112),Z1479,Z1479⟩,⟨(R u49 Z2598 49),Z6535,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3403,(R (R Z7205 u82 82) u88 88),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1753 100),(R Z5995 u68 68),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2870,(R Z6721 u68 68),Z2870,Z2870⟩,⟨Z3617,(R Z7501 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7538 u88 88),(R u65 Z19 65)⟩,⟨Z917,(R Z5039 u76 76),Z917,Z917⟩,⟨(R u38 Z1874 38),(R Z6034 u82 82),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2940 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,Z3879,(R Z7766 u116 116),Z244⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5247,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 Z2152 44),Z6163,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3120 u108 108),(R Z6901 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4502,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6358 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z7098,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z692,Z4886,Z692,Z692⟩,⟨(R (R Z1526 u22 22) u26 26),Z5841,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2707 49),Z6572,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,(R Z7238 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,Z7595,(R u1 Z39 1)⟩,⟨Z965,(R (R Z5059 u26 26) u90 90),Z965,Z965⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6066,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z2986,(R (R Z6798 u68 68) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z300,(R Z4078 u76 76),Z300,Z300⟩,⟨Z1155,Z5295,Z1155,Z1155⟩,⟨Z2229,(R Z6194 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z6957 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4714 u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1411,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1411,Z1411⟩,⟨(R u113 Z2529 113),(R Z6400 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R Z7125 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4916 u76 76),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5865 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2767 38),(R Z6620 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3524,(R Z7308 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R Z7640 u116 116),(R u1 Z100 1)⟩,⟨Z983,(R (R Z5114 u26 26) u90 90),Z983,Z983⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6103 u82 82),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z3015 u90 90),(R Z6821 u68 68),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z353,Z4242,Z353,Z353⟩,⟨Z1201,(R (R Z5425 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u44 Z2261 44),(R Z6227 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3212,(R Z7006 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z557 79),Z4772,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5606,Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z6454,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7171 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),(R Z4960 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1657 u88 88),(R Z5968 u68 68),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2834 127),(R Z6706 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3578,(R Z7409 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3830,Z7687,(R Z167 u36 36)⟩,⟨(R Z1045 u22 22),Z5219,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2122,Z6130,Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4405 u26 26) u90 90) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1287,(R Z5503 u112 112),Z1287,Z1287⟩,⟨Z2347,(R Z6295 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z7056,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4814 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1483,Z5746,Z1483,Z1483⟩,⟨(R u113 Z2632 113),Z6540,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z786 79),(R Z4980 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1786 u36 36),(R Z6006 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2883 u40 40),(R (R Z6731 u68 68) u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3632,(R Z7510 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R Z7545 u88 88),(R u65 Z24 65)⟩,⟨Z938,(R Z5044 u76 76),Z938,Z938⟩,⟨Z1911,Z6042,Z1911,Z1911⟩,⟨(R u113 Z2952 113),(R Z6767 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,Z3884,(R Z7784 u116 116),Z258⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5260,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u110 Z2169 110),(R Z6170 u82 82),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3124,(R Z6907 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z463,(R Z4538 u112 112),Z463,Z463⟩,⟨Z1388,(R (R Z5534 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u49 Z2510 49),(R Z6367 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),Z7107,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,(R Z4898 u112 112),Z702,Z702⟩,⟨(R u86 Z1534 86),(R Z5848 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2732 113),(R Z6589 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3496,(R Z7249 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R Z7602 u116 116),(R u1 Z43 1)⟩,⟨Z970,(R Z5069 u112 112),Z970,Z970⟩,⟨(R Z2001 u40 40),Z6071,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u26 26),(R (R Z6805 u68 68) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4146,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z5301,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2238 u108 108),(R Z6199 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3182,Z6972,Z3182,Z3182⟩⟩,⟨⟨Z512,(R Z4734 u76 76),Z512,Z512⟩,⟨(R Z1415 u26 26),(R (R (R Z5573 u26 26) u90 90) u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2533 113),Z6411,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),Z7131,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4924 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5887 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2788 86),Z6626,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3540,Z7321,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7644,(R u65 Z128 65)⟩,⟨Z987,(R Z5144 u112 112),Z987,Z987⟩,⟨Z2104,Z6110,Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z6828 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z364,(R (R Z4314 u26 26) u90 90),Z364,Z364⟩,⟨Z1247,(R (R Z5430 u26 26) u90 90),Z1247,Z1247⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6232 u82 82),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3216,(R Z7034 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u44 Z574 44),(R Z4780 u112 112),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1455,Z5662,Z1455,Z1455⟩,⟨(R u49 Z2550 49),(R Z6482 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R Z7177 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R Z4965 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5978 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),Z6711,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3589,Z7443,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3847,Z7696,(R u1 Z206 1)⟩,⟨(R u86 Z1052 86),(R (R Z5223 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2133,Z6135,Z2133,Z2133⟩,⟨(R u44 Z3074 44),(R (R Z6881 u68 68) u116 116),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4413 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1349,Z5507,Z1349,Z1349⟩,⟨(R u110 Z2393 110),Z6311,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u63 Z3244 63),Z7069,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1494,Z5750,Z1494,Z1494⟩,⟨(R u113 Z2636 113),(R Z6557 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z7217 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5004 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,(R (R Z6018 u68 68) u116 116),Z1791,Z1791⟩,⟨(R u104 Z2899 104),(R Z6737 u68 68),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3641,(R Z7514 u88 88),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R (R Z7528 u88 88) u116 116),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5010 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1800 100),(R Z6024 u68 68),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2920 49),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R Z7730 u116 116),(R u65 Z226 65)⟩,⟨Z1065,(R (R Z5232 u26 26) u90 90),Z1065,Z1065⟩,⟨(R u44 Z2139 44),Z6146,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3087 44),Z6889,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4418 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1357,Z1357⟩,⟨(R u110 (R Z2399 u102 102) 110),Z6326,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u127 Z3251 127),(R Z7086 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4852,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,Z5826,Z1500,Z1500⟩,⟨Z2669,Z6563,Z2669,Z2669⟩,⟨Z3460,(R Z7226 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R (R Z7565 u88 88) u116 116),(R u65 Z31 65)⟩,⟨Z949,(R Z5050 u76 76),Z949,Z949⟩,⟨(R Z1922 u102 102),Z6051,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2961,(R Z6781 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z3994 u26 26) u90 90),(R Z7816 u116 116),(R u86 Z276 86)⟩,⟨Z1136,Z5266,Z1136,Z1136⟩,⟨(R u110 Z2180 110),(R (R Z6178 u82 82) u88 88),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3151 127),(R Z6946 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4646,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1394,(R (R Z5539 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u49 Z2517 49),(R Z6380 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3268 63),(R Z7115 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z708,(R Z4904 u76 76),Z708,Z708⟩,⟨Z1542,(R Z5857 u112 112),Z1542,Z1542⟩,⟨(R u113 Z2744 113),Z6596,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3506,(R (R Z7269 u82 82) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,Z7611,(R u65 Z70 65)⟩,⟨Z976,(R (R Z5103 u26 26) u90 90),Z976,Z976⟩,⟨(R u104 Z2009 104),(R Z6091 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3002,(R Z6812 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z335 79),Z4194,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1188,(R Z5309 u112 112),Z1188,Z1188⟩,⟨(R u44 Z2246 44),(R Z6210 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3201 u46 46),Z6981,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4747 u76 76) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1438,(R (R Z5579 u26 26) u90 90),Z1438,Z1438⟩,⟨(R u113 Z2538 113),Z6419,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7144,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4932 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1631,(R Z5956 u68 68),Z1631,Z1631⟩,⟨(R Z2800 u102 102),(R Z6664 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3555,(R Z7350 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z152,Z3800,Z7658,Z152⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5183 u112 112),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2110,Z6118,Z2110,Z2110⟩,⟨(R u127 Z3045 127),(R Z6837 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4369 u26 26) u90 90),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1273,Z5462,Z1273,Z1273⟩,⟨(R u110 Z2327 110),Z6246,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3221,(R Z7040 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u44 Z585 44),Z4802,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1471,Z5732,Z1471,Z1471⟩,⟨(R (R Z2593 u82 82) u116 116),Z6499,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3395,(R (R Z7202 u82 82) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,(R Z5991 u68 68),Z1712,Z1712⟩,⟨Z2855,(R Z6718 u68 68),Z2855,Z2855⟩,⟨Z3614,(R Z7495 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R Z7533 u88 88),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R Z5035 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),Z6030,(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116)⟩,⟨(R u49 Z2929 49),(R (R Z6754 u68 68) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,Z7747,(R u65 Z237 65)⟩,⟨(R u86 Z1112 86),Z5241,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2146,(R Z6159 u116 116),Z2146,Z2146⟩,⟨Z3110,(R Z6898 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),Z4458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z5521 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7093 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z679,(R Z4879 u112 112),Z679,Z679⟩,⟨Z1516,(R Z5834 u112 112),Z1516,Z1516⟩,⟨(R Z2673 u36 36),Z6568,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3465,(R (R Z7235 u82 82) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,Z7589,(R u1 Z36 1)⟩,⟨Z960,(R Z5054 u76 76),Z960,Z960⟩,⟨(R u38 Z1934 38),Z6062,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2976,(R (R Z6795 u68 68) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u86 Z287 86),(R Z4054 u76 76),(R Z7852 u116 116),(R u86 Z287 86)⟩,⟨Z1151,Z5292,Z1151,Z1151⟩,⟨Z2189,(R Z6187 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R Z6951 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z492,Z4682,Z492,Z492⟩,⟨Z1402,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1402,Z1402⟩,⟨(R u113 Z2525 113),(R Z6396 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z7119,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u110 Z713 110),(R Z4913 u76 76),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5862,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2755,Z6608,Z2755,Z2755⟩,⟨Z3519,(R (R Z7291 u82 82) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R Z7631 u116 116),(R u1 Z90 1)⟩,⟨Z980,(R (R (R Z5111 u26 26) u90 90) u112 112),Z980,Z980⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6098,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3012,(R Z6818 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z344 79),Z4210,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1192,(R (R Z5419 u26 26) u90 90),Z1192,Z1192⟩,⟨(R u44 Z2254 44),(R (R Z6223 u82 82) u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u110 Z3209 110),Z6990,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4764 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5584 u26 26) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2543 49),Z6442,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z7160 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),(R Z4936 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1654 u88 88),(R (R Z5962 u68 68) u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2814 63),(R Z6702 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,(R Z7400 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3826,(R Z7675 u116 116),(R Z164 u36 36)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z5211,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2116,Z6123,Z2116,Z2116⟩,⟨(R u127 Z3056 127),(R Z6846 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4393 u26 26) u90 90),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1283 u90 90),Z5491,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u110 Z2331 110),Z6272,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3232 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4811,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,Z5740,Z1480,Z1480⟩,⟨(R u49 Z2606 49),Z6536,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3412,(R (R Z7206 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1754 100),(R Z5996 u68 68),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2872,(R Z6723 u68 68),Z2872,Z2872⟩,⟨Z3618,(R Z7502 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,(R Z7540 u88 88),(R u65 Z20 65)⟩,⟨Z922,(R Z5040 u76 76),Z922,Z922⟩,⟨(R u38 Z1875 38),(R Z6035 u82 82),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2943 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,Z3880,(R Z7767 u116 116),Z247⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5252,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2156,Z6164,Z2156,Z2156⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6903 u82 82) u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z455,Z4522,Z455,Z455⟩,⟨Z1376,(R (R Z5529 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7099,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4890 u112 112),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u86 Z1528 86),Z5842,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2719 49),Z6578,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,(R Z7240 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,Z7596,(R u1 Z40 1)⟩,⟨Z966,Z5062,Z966,Z966⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6067,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R Z2987 u26 26),(R (R Z6800 u68 68) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z302 15),Z4122,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1167,Z5296,Z1167,Z1167⟩,⟨Z2230,(R Z6195 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R Z6958 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4718 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1412,(R (R Z5569 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u113 Z2530 113),Z6402,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),Z7126,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4917 u76 76) u112 112),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5869 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2775 u22 22),Z6622,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3525,(R Z7309 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,Z7641,(R u1 Z104 1)⟩,⟨Z984,Z5116,Z984,Z984⟩,⟨Z2083,(R Z6104 u82 82),Z2083,Z2083⟩,⟨(R Z3016 u90 90),(R Z6823 u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z354,Z4246,Z354,Z354⟩,⟨Z1202,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1202,Z1202⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6228 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u110 Z3213 110),(R Z7013 u116 116),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z562 u76 76),Z4773,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,(R Z5634 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z6455,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,Z7172,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4962 u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5970 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2837 127),(R Z6707 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3579,Z7412,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3831,Z7689,Z194⟩,⟨(R Z1046 u22 22),Z5220,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,Z6131,Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R Z6861 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z5504 u112 112),Z1341,Z1341⟩,⟨(R u110 Z2380 110),Z6298,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u63 Z3238 63),Z7057,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4815 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R Z5747 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2633 113),Z6546,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R (R Z7213 u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z787 79),(R Z4989 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1787 u36 36),(R Z6007 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2884 u40 40),(R (R Z6734 u68 68) u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3633,(R Z7511 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R (R Z7554 u88 88) u116 116),(R u65 Z25 65)⟩,⟨Z939,(R Z5045 u76 76),Z939,Z939⟩,⟨Z1917,(R Z6046 u88 88),Z1917,Z1917⟩,⟨(R u113 Z2953 113),(R Z6768 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3885,(R Z7794 u116 116),(R u38 Z260 38)⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨Z2170,(R Z6171 u82 82),Z2170,Z2170⟩,⟨(R u63 Z3125 63),(R Z6909 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z470,Z4542,Z470,Z470⟩,⟨Z1389,(R (R Z5535 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u49 Z2511 49),(R Z6368 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,Z7108,Z3264,Z3264⟩⟩,⟨⟨Z703,(R Z4899 u112 112),Z703,Z703⟩,⟨(R u86 Z1535 86),(R Z5849 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2733 113),(R Z6590 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3498,(R (R Z7254 u82 82) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7604,(R u1 Z44 1)⟩,⟨Z971,Z5071,Z971,Z971⟩,⟨(R Z2002 u40 40),Z6078,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2991 u26 26),(R Z6807 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4158,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),Z5302,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2240 u108 108),(R Z6200 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3188,Z6974,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z513 15),(R Z4736 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1418 u26 26),(R (R Z5574 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2534 113),Z6412,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),(R Z7134 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4926 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,Z5915,Z1606,Z1606⟩,⟨Z2790,Z6627,Z2790,Z2790⟩,⟨Z3542,Z7322,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,Z7646,(R u65 Z129 65)⟩,⟨Z988,Z5165,Z988,Z988⟩,⟨Z2105,Z6112,Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z6829 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z365,(R (R Z4315 u26 26) u90 90),Z365,Z365⟩,⟨Z1248,(R Z5450 u112 112),Z1248,Z1248⟩,⟨Z2295,Z6236,Z2295,Z2295⟩,⟨(R u110 Z3217 110),(R Z7035 u116 116),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z579,Z4781,Z579,Z579⟩,⟨Z1456,(R Z5683 u112 112),Z1456,Z1456⟩,⟨(R u49 Z2551 49),(R Z6483 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,(R (R Z7185 u82 82) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R (R Z4966 u26 26) u76 76) u90 90),Z758,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5980 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2847 127),(R Z6713 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3595,(R Z7450 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3848,(R Z7702 u116 116),(R u1 Z211 1)⟩,⟨(R u86 Z1053 86),(R (R Z5224 u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2134,Z6136,Z2134,Z2134⟩,⟨Z3080,(R (R Z6882 u68 68) u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4414 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1350,(R (R Z5509 u26 26) u90 90),Z1350,Z1350⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z6314,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨(R u63 Z3247 63),(R Z7079 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4823 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1495,Z5751,Z1495,Z1495⟩,⟨(R Z2645 u116 116),(R Z6558 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3452,(R Z7218 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5006 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1796 100),(R (R Z6019 u68 68) u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6745 u68 68) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3642,(R (R Z7519 u88 88) u116 116),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z7529 u88 88),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1801 100),(R Z6026 u68 68),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2921 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R Z7731 u116 116),(R u65 Z227 65)⟩,⟨Z1075,(R (R Z5233 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u44 Z2140 44),Z6147,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3091 44),Z6890,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4419 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5518 u26 26) u90 90),Z1362,Z1362⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),(R Z6338 u116 116),(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7087 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,(R Z4855 u112 112),Z669,Z669⟩,⟨Z1503,(R Z5828 u112 112),Z1503,Z1503⟩,⟨(R Z2670 u36 36),Z6564,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3462,(R Z7227 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,(R Z7566 u88 88),(R u65 Z32 65)⟩,⟨Z950,(R (R Z5051 u76 76) u112 112),Z950,Z950⟩,⟨Z1923,Z6052,Z1923,Z1923⟩,⟨Z2965,(R (R Z6790 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z281 86),Z4006,Z7817,(R u86 Z281 86)⟩,⟨Z1141,Z5267,Z1141,Z1141⟩,⟨(R u110 Z2181 110),(R (R Z6179 u82 82) u88 88),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3152 127),(R Z6947 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4662,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1399,(R (R Z5540 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u49 Z2518 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7116,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z709,(R Z4906 u76 76),Z709,Z709⟩,⟨(R u86 Z1546 86),(R Z5858 u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2745 113),Z6598,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3508,(R Z7270 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3761,(R Z7620 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨Z977,(R (R Z5104 u26 26) u90 90),Z977,Z977⟩,⟨(R u104 Z2010 104),(R Z6092 u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3003,(R (R Z6815 u68 68) u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4197 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1189,Z5310,Z1189,Z1189⟩,⟨(R u44 Z2248 44),(R Z6211 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3202 u46 46),Z6982,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4748 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5581 u26 26) u90 90) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2540 113),Z6426,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R Z7149 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4933 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1644,(R Z5958 u68 68),Z1644,Z1644⟩,⟨Z2806,Z6667,Z2806,Z2806⟩,⟨Z3557,(R Z7359 u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z158,Z3813,(R Z7664 u116 116),Z158⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5187 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2112,Z6119,Z2112,Z2112⟩,⟨(R u127 Z3049 127),(R Z6838 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4371 u26 26) u90 90),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1274,Z5463,Z1274,Z1274⟩,⟨(R u110 Z2328 110),Z6256,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u110 Z3222 110),(R Z7041 u82 82),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z586,Z4806,Z586,Z586⟩,⟨Z1473,(R Z5734 u112 112),Z1473,Z1473⟩,⟨Z2594,Z6500,Z2594,Z2594⟩,⟨Z3397,(R (R Z7203 u82 82) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1736 u36 36),(R Z5992 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2859,(R Z6719 u68 68),Z2859,Z2859⟩,⟨Z3615,(R (R Z7498 u88 88) u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R (R Z7536 u88 88) u116 116),(R u1 Z15 1)⟩,⟨(R Z888 u26 26),(R Z5036 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1871,Z6031,Z1871,Z1871⟩,⟨(R u49 Z2930 49),(R (R Z6755 u68 68) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3877,(R Z7756 u116 116),(R u65 Z238 65)⟩,⟨(R u86 Z1122 86),(R Z5243 u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 Z2150 44),(R Z6160 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6899,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4470,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R (R Z5525 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6354 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7094 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z683,Z4883,Z683,Z683⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5839 u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2700,Z6570,Z2700,Z2700⟩,⟨Z3467,(R Z7236 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,Z7591,(R u1 Z37 1)⟩,⟨Z961,(R Z5055 u76 76),Z961,Z961⟩,⟨(R u38 Z1943 38),Z6063,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2977,(R (R Z6796 u68 68) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4065 u26 26) u76 76) u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1153,Z5293,Z1153,Z1153⟩,⟨(R u44 Z2191 44),(R Z6190 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3163 127),(R Z6953 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z503,Z4698,Z503,Z503⟩,⟨Z1403,(R (R Z5564 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u113 Z2526 113),(R Z6398 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),Z7120,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R Z4914 u76 76),Z714,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5863 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2764,(R Z6618 u116 116),Z2764,Z2764⟩,⟨Z3521,(R Z7293 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z7633,(R u1 Z91 1)⟩,⟨Z981,(R (R Z5112 u26 26) u90 90),Z981,Z981⟩,⟨(R u104 Z2066 104),Z6099,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3013 u90 90),(R Z6819 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4230,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1199,(R (R Z5420 u26 26) u90 90),Z1199,Z1199⟩,⟨(R u44 Z2255 44),(R (R Z6224 u82 82) u116 116),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3210,(R Z6998 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),Z4769,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1445 u76 76),(R (R Z5585 u26 26) u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2544 49),Z6443,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,Z7162,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1655,(R (R Z5963 u68 68) u82 82),Z1655,Z1655⟩,⟨(R u63 Z2815 63),(R Z6703 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R Z7402 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3827,Z7677,(R Z165 u36 36)⟩,⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z2119,Z6126,Z2119,Z2119⟩,⟨(R u127 Z3057 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R (R Z4395 u26 26) u90 90),Z406,Z406⟩,⟨(R Z1285 u90 90),(R Z5495 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,Z6288,Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z7052 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4812,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1481,Z5741,Z1481,Z1481⟩,⟨(R u49 Z2608 49),Z6538,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3413,(R (R Z7207 u82 82) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1763 u102 102),(R Z5998 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2880 u40 40),(R (R Z6728 u68 68) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3619,(R Z7504 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7543 u88 88) u116 116),(R u65 Z21 65)⟩,⟨Z934,(R Z5041 u76 76),Z934,Z934⟩,⟨(R u38 Z1879 38),(R Z6036 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2946 113),(R (R Z6763 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z249,Z3881,Z7768,Z249⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5254 u112 112),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u110 Z2167 110),Z6166,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6905 u82 82),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z459,Z4530,Z459,Z459⟩,⟨Z1381,(R (R Z5530 u26 26) u90 90),Z1381,Z1381⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6363 u88 88),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3260 127),Z7101,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4892,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1529,(R Z5843 u112 112),Z1529,Z1529⟩,⟨(R u113 Z2727 113),Z6579,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3493,(R (R Z7245 u82 82) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z7597,(R u1 Z41 1)⟩,⟨Z967,Z5066,Z967,Z967⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R Z2988 u26 26),(R (R (R Z6803 u68 68) u88 88) u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4134 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1168,(R Z5299 u112 112),Z1168,Z1168⟩,⟨(R Z2236 u108 108),(R Z6196 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3175,(R Z6968 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z510 u90 90),Z4722,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1413,(R (R Z5570 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u113 Z2531 113),Z6409,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),Z7127,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z718,(R Z4922 u76 76),Z718,Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5870 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2781,Z6623,Z2781,Z2781⟩,⟨Z3536,(R Z7310 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7642,(R u65 Z126 65)⟩,⟨Z985,Z5120,Z985,Z985⟩,⟨Z2084,Z6107,Z2084,Z2084⟩,⟨(R Z3017 u90 90),(R (R Z6826 u68 68) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z356,Z4250,Z356,Z356⟩,⟨(R Z1204 u22 22),(R (R Z5428 u26 26) u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6230 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3214,Z7015,Z3214,Z3214⟩⟩,⟨⟨(R u44 Z569 44),Z4777,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1453,(R Z5643 u112 112),Z1453,Z1453⟩,⟨(R u49 Z2548 49),Z6458,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,(R (R Z7174 u82 82) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z752 79),(R Z4963 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5974 u68 68) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2840 127),(R Z6708 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3581,Z7413,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3832,(R Z7694 u116 116),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),Z5221,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2130,Z6132,Z2130,Z2130⟩,⟨Z3068,(R Z6862 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4407 u26 26) u90 90) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R Z5505 u112 112),Z1343,Z1343⟩,⟨(R u110 Z2381 110),Z6302,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3239 63),(R Z7065 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4819 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,(R Z5748 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2634 113),Z6547,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,(R (R Z7214 u82 82) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z792 79),(R Z4991 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1788 u36 36),(R Z6008 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2885 u40 40),(R Z6735 u68 68),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3637,(R Z7512 u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R Z7555 u88 88),(R u65 Z28 65)⟩,⟨Z940,(R Z5046 u76 76),Z940,Z940⟩,⟨(R Z1918 u102 102),(R Z6047 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z6776 u68 68) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3886,(R Z7795 u116 116),(R u38 Z262 38)⟩,⟨Z1130,Z5262,Z1130,Z1130⟩,⟨Z2171,(R Z6172 u82 82),Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,Z4546,Z472,Z472⟩,⟨Z1390,(R (R Z5536 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u49 Z2514 49),(R Z6371 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7109,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4900 u112 112),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1536,Z5850,Z1536,Z1536⟩,⟨(R u113 Z2738 113),(R Z6591 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3500,(R Z7255 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7606,(R u1 Z45 1)⟩,⟨Z972,(R (R Z5088 u26 26) u90 90),Z972,Z972⟩,⟨(R u104 Z2004 104),Z6079,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2992,(R Z6808 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),(R Z4174 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R Z5303 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,(R Z6202 u82 82),Z2241,Z2241⟩,⟨Z3195,Z6976,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1425,(R (R Z5575 u26 26) u90 90),Z1425,Z1425⟩,⟨(R u113 Z2535 113),Z6414,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3316 u112 112),Z7135,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4929 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1617,(R Z5943 u116 116),Z1617,Z1617⟩,⟨(R u86 Z2792 86),Z6628,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3543,Z7333,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R Z7649 u116 116),(R u65 Z130 65)⟩,⟨Z989,(R Z5168 u112 112),Z989,Z989⟩,⟨Z2107,(R Z6114 u88 88),Z2107,Z2107⟩,⟨(R u63 Z3031 63),(R Z6830 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4326,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1256 u26 26),Z5457,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2318 u46 46),(R Z6238 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3218,Z7036,Z3218,Z3218⟩⟩,⟨⟨(R u44 Z580 44),Z4782,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1464,Z5692,Z1464,Z1464⟩,⟨(R u113 Z2572 113),Z6490,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R Z7186 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5982 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2849 127),(R (R Z6714 u68 68) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3596,(R Z7458 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3849,(R Z7709 u116 116),(R u1 Z213 1)⟩,⟨(R u86 Z1057 86),(R (R Z5228 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,Z6138,Z2135,Z2135⟩,⟨(R u44 Z3083 44),(R Z6883 u68 68),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4415 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1351,(R (R Z5510 u26 26) u90 90),Z1351,Z1351⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),Z6316,(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,⟨(R u127 Z3248 127),(R Z7083 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4824 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1496,Z5752,Z1496,Z1496⟩,⟨Z2658,(R Z6559 u116 116),Z2658,Z2658⟩,⟨Z3454,(R Z7219 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5007 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1797 100),(R (R Z6020 u68 68) u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2912,(R Z6747 u68 68),Z2912,Z2912⟩,⟨Z3644,(R Z7520 u88 88),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32668 ok32668)
