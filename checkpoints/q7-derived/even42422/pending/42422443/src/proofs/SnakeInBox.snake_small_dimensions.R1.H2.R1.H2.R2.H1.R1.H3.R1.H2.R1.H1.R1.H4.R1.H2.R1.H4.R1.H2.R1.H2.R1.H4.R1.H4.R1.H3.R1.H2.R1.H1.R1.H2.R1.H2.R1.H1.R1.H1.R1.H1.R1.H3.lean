import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 12349390984) (lf 8264961095818015064110) (lf 12349390984) (lf 12349390984)) (node (lf 47834460741651) (lf 1564720) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905641320661) (lf 882796790993616934) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1171595) (lf 107214598111286) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407757334) (lf 1008911876090298432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 1044946177043005514) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084829) (lf 111062620389426) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 117108525670547) (lf 1008885487810838544) (lf 117108525670547) (lf 117108525670547)) (node (lf 96718788228421268288241712) (lf 1135024762163740748) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123709890896033) (lf 7674674271766769500168) (lf 123709890896033) (lf 123709890896033)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 622616) (lf 221207) (lf 221207)) (node (lf 99739700883462732043010058) (lf 105013292859412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621353597059760200) (lf 129752305074196) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3326269) (lf 9003074085033454960744) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 15771984011) (lf 138550143057966) (lf 15771984011) (lf 15771984011)) (node (lf 8929206034056095482002) (lf 12348547128) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 107763548586026) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771571773572) (lf 13086851144) (lf 85771571773572) (lf 85771571773572)) (node (lf 66524279136281) (lf 117660629778496) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 14094426194) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 8560172056890246201400) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429905047) (lf 981863889644355600) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 123159127523406) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 7674737322161552801800) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 8560280149878373056580) (lf 3375385) (lf 3375385))) (node (node (lf 1564823) (lf 100066027552796) (lf 1564823) (lf 1564823)) (node (lf 59928551710789) (lf 105014769303588) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 115454224236580) (lf 16040943819) (lf 16040943819)) (lf 3227975))) (node (node (node (lf 1613957) (lf 1008895936393117712) (lf 1613957) (lf 1613957)) (node (lf 1071961176664227982) (lf 12214435894) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 936856481008582724) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259417144) (lf 13153894448) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 26940249612297) (lf 123156241842252) (lf 26940249612297) (lf 26940249612297)) (node (lf 94902964506261946789871642) (lf 13825065032) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 105181121531399715726983196) (lf 15838576735) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105583) (lf 127555697705016) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 123154966773776) (lf 10537361555) (lf 10537361555)) (node (lf 56630687899719) (lf 123159932829786) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 129751499767816) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 9003002008747719229510) (lf 3178789) (lf 3178789))) (node (node (lf 15100813469) (lf 954848888547246108) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 120952655151140) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 114354578489380) (lf 7449960527) (lf 7449960527)) (lf 3211601))) (node (node (node (lf 13356032135) (lf 1597464) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 12482838586) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248573974) (lf 13289119814) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615723) (lf 1044949469739221040) (lf 8389615723) (lf 8389615723))) (node (node (lf 10403094675) (lf 1117009268907638868) (lf 10403094675) (lf 10403094675)) (node (lf 1423172670715281436) (lf 16643981384) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1826911) (lf 74770012209160) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 13556596796) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 12482723864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 860285394489851912) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7453367392674450538516) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 8707854109065387671632) (lf 3162419) (lf 3162419))) (node (node (lf 1315106069256880132) (lf 8043735265026314502172) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750395977) (lf 936842187357421610) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 945870276460675108) (lf 16443662547) (lf 16443662547)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 127555698213000) (lf 8265006131814288850990) (lf 127555698213000) (lf 127555698213000)) (node (lf 102158438020455122562727954) (lf 882810542271004722) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 8707745999584586399782) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476787339) (lf 1116999922186387510) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 927847081589702720) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1098989372571549770) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 882806686598266936) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295408773) (lf 95667175669776) (lf 14295408773) (lf 14295408773)) (node (lf 106115624272032) (lf 1135026961187029068) (lf 106115624272032) (lf 106115624272032)) (node (lf 1153045214564941984) (lf 936823494652952584) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 7748569367438147846212) (lf 3178761) (lf 3178761))) (node (node (lf 778255) (lf 1008919572671741976) (lf 778255) (lf 778255)) (node (lf 129207314800843) (lf 882810540257738772) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016103) (lf 91262686642212) (lf 16712016103) (lf 16712016103)) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1933482) (lf 864791189114060854) (lf 1933482) (lf 1933482)) (node (lf 51132995624981) (lf 990896933730746424) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 129753781469226) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 119859854393416) (lf 5301985295) (lf 5301985295)) (node (lf 12953526455) (lf 138551351017536) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 990907373118521426) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703836) (lf 108863999754296) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18143619751945) (lf 1116971880478769168) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505183301) (lf 8265123246295321624660) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 7674755336560062316552) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 9003074065242245660740) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 7822257242551085383708) (lf 2214830105) (lf 2214830105)) (node (lf 59929625501773) (lf 12818284580) (lf 59929625501773) (lf 59929625501773)) (node (lf 15772246187) (lf 129749620228132) (lf 15772246187) (lf 15772246187)) (lf 3490121))) (node (node (node (lf 1543577607) (lf 105564055535640) (lf 1543577607) (lf 1543577607)) (node (lf 167129056133136) (lf 116560447045686) (lf 167129056133136) (lf 167129056133136)) (node (lf 121510330671253) (lf 13153894463) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775456441) (lf 1098986069003108400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956873) (lf 1597516) (lf 9731956873) (lf 9731956873)) (node (lf 102816351084699) (lf 981901273039798344) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766869) (lf 1062970465587028060) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056431) (lf 8707908139066776682552) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 85766739034136) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 9298276029010826690656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 8707908112678497615880) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 115462277578826) (lf 3309861) (lf 3309861))) (node (node (lf 1008911880453062800) (lf 10469572636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8781650092566125297862) (lf 134153237332004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 909834881834975268) (lf 16040911055) (lf 16040911055)) (lf 3195219))) (node (node (node (lf 13745036271621) (lf 927831143905607708) (lf 13745036271621) (lf 13745036271621)) (node (lf 16443138197) (lf 1116994970222952506) (lf 16443138197) (lf 16443138197)) (node (lf 999917328870719638) (lf 1044943978019749958) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 14764703792) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 1008926176385433690) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 13825065036) (lf 532543) (lf 532543)) (node (lf 778319) (lf 936823494652755976) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 990906273405468732) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361557) (lf 1008911876090232856) (lf 10537361557) (lf 10537361557)) (node (lf 57729259986953) (lf 909832137216704520) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 8117450179329202356244) (lf 16577798375) (lf 16577798375)) (node (lf 3326259) (lf 9003074071839315427408) (lf 3326259) (lf 3326259))) (node (node (lf 12282355879) (lf 117658213859356) (lf 12282355879) (lf 12282355879)) (node (lf 12396644407632502292552) (lf 11409285162) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16846315731) (lf 1062963868517138468) (lf 16846315731) (lf 16846315731)) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 10994736881380318601250) (lf 11677564974) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 118211795902611) (lf 12819251250) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114405) (lf 9002947947960004640806) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624500363) (lf 105564055601216) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 1116998268757835840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 13960208464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 1044936275599523896) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910023) (lf 100065222246416) (lf 1677910023) (lf 1677910023)) (node (lf 1153027620231119008) (lf 16643981388) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 7453367386077380771848) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 8707800059272789360708) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 1117009263874179096) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 909808494965243924) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742795) (lf 93462515236900) (lf 7315742795) (lf 7315742795)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 954863182198407222) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045637) (lf 108864469516348) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 1044936275599491120) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 1335368) (lf 13892722831) (lf 13892722831)) (node (lf 136902151184567) (lf 119852807848008) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057741) (lf 1098993770618060882) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056879) (lf 8117477220718175928376) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598996) (lf 7896161305839299887120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926681115941660810297348) (lf 9298167936022699835476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 114358336749576) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 114362497499206) (lf 3440925) (lf 3440925))) (node (node (lf 2214797329) (lf 864776895194464284) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 111057050353700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639370194860933196) (lf 101159096746020) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3342667))) (node (node (node (lf 9597689991) (lf 113260637044760) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357227327522) (lf 136351656640566) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 990909030104334484) (lf 990899676537126980) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956185273) (lf 936859778536783920) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027071633) (lf 1008919579315667022) (lf 14027071633) (lf 14027071633)) (node (lf 1126004372998078634) (lf 981902372551442504) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890928797) (lf 666607514057605128) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023615) (lf 13153894460) (lf 2023615) (lf 2023615))) (node (node (lf 14698373275) (lf 1116978477548142616) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 1564767) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906709733) (lf 882786895388868628) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 8707908148962381332554) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 963856087936237596) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 11140849702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 1044942872669356068) (lf 1990771) (lf 1990771)) (lf 3342675))) (node (node (node (lf 9740205143286557491204) (lf 10940022812) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134152768077972) (lf 123157785346106) (lf 134152768077972) (lf 134152768077972)) (node (lf 1794139) (lf 936859779543466058) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 1044956066809086000) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 1117015863829921888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 1008922871206674508) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 7231889363602151653384) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 14764703804) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506840682645) (lf 117653516124184) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729796874249) (lf 9127583752) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 8117477200926966628372) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 134154512400466) (lf 3506487) (lf 3506487))) (node (node (lf 15503646887) (lf 9298140883638609985564) (lf 15503646887) (lf 15503646887)) (node (lf 123159329751184) (lf 107764957872176) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007157) (lf 15570108452) (lf 2007157) (lf 2007157)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056162730178) (lf 882810542673657912) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443547861) (lf 101166478721066) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537279621) (lf 12886237248) (lf 10537279621) (lf 10537279621)) (node (lf 9076653868811560468630) (lf 8265096213702441074752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 1044949475577888848) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719085) (lf 7453367412465659838520) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 8043645186436697161744) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 116562057658446) (lf 614467) (lf 614467)) (node (lf 942187) (lf 8117450172732132589576) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 120959433146436) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 6862972507520915324956) (lf 1269903) (lf 1269903)) (node (lf 44535388921925) (lf 9932890132) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 107756703318052) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 1122437) (lf 3539327) (lf 1122437) (lf 1122437)) (node (lf 131403384971431) (lf 954863182198439990) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 891820491177246788) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 134148203708464) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 138549404860488) (lf 13892706439) (lf 13892706439)) (node (lf 2039993) (lf 138546787221576) (lf 2039993) (lf 2039993)) (node (lf 51132995575837) (lf 15570821224) (lf 51132995575837) (lf 51132995575837)) (node (lf 974943) (lf 8560226100085774745656) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (node (lf 125357547602052) (lf 123159664394326) (lf 125357547602052) (lf 125357547602052)) (node (lf 8929278100447367282850) (lf 115457848393736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 127556637229126) (lf 3408159) (lf 3408159))) (node (node (lf 6509830161) (lf 105563585773596) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300559) (lf 1564708) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484331) (lf 1098979471933243428) (lf 16980484331) (lf 16980484331)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 123156241842200) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 7822284280641524072506) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 1062957271447494724) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1121531563521933496) (lf 1062960569982206000) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3422724115) (lf 1008922875703066708) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026781) (lf 14630469704) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 7748299118475156291592) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105473) (lf 936857579513495612) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569883) (lf 11677319192) (lf 51131384569883) (lf 51131384569883)) (node (lf 1035941177349128326) (lf 666607518017028104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676933) (lf 101165002326036) (lf 15906676933) (lf 15906676933)) (node (lf 3260715) (lf 127557308317776) (lf 3260715) (lf 3260715))) (node (node (lf 160531180961796) (lf 1116978477548535836) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535523155985) (lf 882810541734133802) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 936859778536783908) (lf 7852679219) (lf 7852679219)) (lf 3424599))) (node (node (node (lf 1138699) (lf 1008901984982138926) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 105558217130048) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 13557555274) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 101167015591986) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981044251920580612) (lf 702640708586242064) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581121) (lf 981902372551442508) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695200) (lf 9127198728) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 1062970465587003452) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 113254932774936) (lf 270363) (lf 270363)) (node (lf 58829979623499) (lf 1044940126038065160) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266164902) (lf 8117513229723985657876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 134155183489116) (lf 3391803) (lf 3391803))) (node (node (lf 12416508041) (lf 136349911810076) (lf 12416508041) (lf 12416508041)) (node (lf 15034097808) (lf 114362027737136) (lf 15034097808) (lf 15034097808)) (node (lf 13724918087124272316500) (lf 1062977062656868388) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 15570763942) (lf 100067235512366) (lf 15570763942) (lf 15570763942)) (node (lf 102158438020456222141603906) (lf 778288) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114419) (lf 11140562982) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269899) (lf 954870335600754742) (lf 1269899) (lf 1269899)) (node (lf 93696104730988573316399126) (lf 12885491776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139083) (lf 1062960575552520266) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084797) (lf 7748569357542543196210) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14295408787) (lf 9663873040) (lf 14295408787) (lf 14295408787)) (node (lf 96718788228421268288241696) (lf 1008926169741606988) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345474209) (lf 101164197019656) (lf 141302345474209) (lf 141302345474209)) (node (lf 3350935) (lf 7674755369545411149892) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 136347495530520) (lf 221199) (lf 221199)) (node (lf 99740291179273090748661770) (lf 81370236092436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004680) (lf 134150351650836) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 102816082649227) (lf 837769591349788726) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 12819300408) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 114360618450986) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 113262784528456) (lf 1171471) (lf 1171471)) (node (lf 66524816023577) (lf 123158187999296) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 14093639762) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975724) (lf 8707746009480191049784) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 963870385950048390) (lf 9664266256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 136353267253326) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 108860778528776) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 9003002007648207601732) (lf 3408153) (lf 3408153))) (node (node (lf 1564815) (lf 7084387479601361141788) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 12818186276) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 393252) (lf 16040943787) (lf 16040943787)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 10939924496) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 1116992771199696950) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 1004417079266902084) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710125199416) (lf 990899676335603760) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035389081661512728584) (lf 123158389325900) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 94905178124558541550665770) (lf 1117005965339246664) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890978005) (lf 15839518828) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105567) (lf 129754720993336) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 136349106503696) (lf 10537361547) (lf 10537361547)) (node (lf 47833655336967) (lf 136354072559706) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 114362765934666) (lf 3195173) (lf 3195173))) (node (node (lf 12953329809) (lf 963856087936204828) (lf 12953329809) (lf 12953329809)) (node (lf 113813078204559) (lf 127556167467044) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 491556) (lf 7449731119) (lf 7449731119)) (lf 3244369))) (node (node (node (lf 7305658333200028598407) (lf 136352529055768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 1135009369000837178) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 13288333382) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 1062963868517138480) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 1135023667417153620) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656064114716) (lf 16912449608) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 794719) (lf 828737101985251336) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 990902974870536252) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164998020239958042) (lf 1135009369000722456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 40136939708425) (lf 882810539452432392) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 7674728321559367811092) (lf 7047274535) (lf 7047274535)) (node (lf 3227955) (lf 9003002014245277368400) (lf 3227955) (lf 3227955))) (node (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 44535388905489) (lf 945860936517435434) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 13959299108) (lf 16443662515) (lf 16443662515)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15570763912) (lf 105564793733166) (lf 15570763912) (lf 15570763912)) (node (lf 102158438020456222074355730) (lf 891817741525762098) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028053) (lf 8707773021182350671910) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13624270987) (lf 1008908582051905594) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 963875879145537600) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1099000918181838922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 936849882932019256) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 954848892909928580) (lf 819734302119346192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140750441922744) (lf 15033172044) (lf 140750441922744) (lf 140750441922744)) (node (lf 9445746397716005126304) (lf 9127297032) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211529) (lf 114362363281476) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 13825064984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 882786897200971796) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016101) (lf 91263491948580) (lf 16712016101) (lf 16712016101)) (lf 3506497))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 7822284278442500816950) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 1044940129259290680) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 11945787440) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 123156241842248) (lf 9731956875) (lf 9731956875)) (node (lf 1515703) (lf 113254932774984) (lf 1515703) (lf 1515703)) (node (lf 53332555767885) (lf 1044950575089516626) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153060609204256988) (lf 8560181064089500958776) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 31337759285257) (lf 7822347307946563190800) (lf 31337759285257) (lf 31337759285257)) (node (lf 42336097181701) (lf 119860995244116) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892547) (lf 111059801817096) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 7674755370644922777670) (lf 3522841) (lf 3522841))) (node (node (lf 2214830097) (lf 8264979100320919928860) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468997) (lf 107764957872164) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 134148203610148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162443))) (node (node (node (lf 2617319431) (lf 107215269134360) (lf 2617319431) (lf 2617319431)) (node (lf 167130062790672) (lf 9150539923744552026166) (lf 167130062790672) (lf 167130062790672)) (node (lf 134705007206549) (lf 13154902084) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283625) (lf 13288128560) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14026940559) (lf 136352529055820) (lf 14026940559) (lf 14026940559)) (node (lf 138001260109995) (lf 1008922871206674504) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733455517) (lf 1062977062656868447) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056415) (lf 891820483057057852) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 85767007469592) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 138555109113976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 81367081975828) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 120959835799626) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 1134992876326420508) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 882796792805621798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 936856480001851428) (lf 16040911023) (lf 16040911023)) (lf 3227987))) (node (node (node (lf 40133852274697) (lf 954870333855924252) (lf 40133852274697) (lf 40133852274697)) (node (lf 16443187349) (lf 116560715481146) (lf 16443187349) (lf 16443187349)) (node (lf 1108007568553951382) (lf 1044943972181205062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 15570108464) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 14631067738) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 1135020364117164108) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 9127100424) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 1044949469739221052) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 12885426200) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874309) (lf 945860934235734024) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 8707745989688981749780) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 120960372670546) (lf 3359031) (lf 3359031))) (node (node (lf 11745419399) (lf 9150548916650155622428) (lf 11745419399) (lf 11745419399)) (node (lf 12396644407632502259728) (lf 1098983323848310826) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16846315699) (lf 1098992666072973348) (lf 16846315699) (lf 16846315699)) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 116559910174766) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361361107) (lf 11946156082) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114389) (lf 120957419880486) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537279627) (lf 107215269199936) (lf 10537279627) (lf 10537279627)) (node (lf 9076653869361651925158) (lf 1135012667535753280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 13959422032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 1062950674377441336) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691192343) (lf 102264245534736) (lf 3691192343) (lf 3691192343)) (node (lf 1597507) (lf 16912449612) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 7674728314962298044424) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 115461874925636) (lf 3375377) (lf 3375377))) (node (node (lf 1564833) (lf 15033171992) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 936830092729516052) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 936842186350477348) (lf 7315742763) (lf 7315742763)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 91276186993368266130636814) (lf 963870381587365942) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51132995510293) (lf 114355585286204) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 491568) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 589891) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 123151745384520) (lf 16711622839) (lf 16711622839)) (node (lf 53332555702301) (lf 14765514844) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056863) (lf 8560199078488010473528) (lf 1056863) (lf 1056863))) (node (node (lf 10330428896601853558792) (lf 8043735258429244735504) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681115943859833552900) (lf 136353669906516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 8117504215927661133832) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 8560226107782356140102) (lf 3490077) (lf 3490077))) (node (node (lf 4362346521) (lf 864776895462899740) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929432590) (lf 114355585286180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399517260) (lf 882806686598234148) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3359055))) (node (node (node (lf 10134560903) (lf 113262784528408) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158002606098) (lf 138550679928886) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364884) (lf 1044942878508122180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284712) (lf 13556596784) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 114909770817673) (lf 13825761358) (lf 114909770817673) (lf 114909770817673)) (node (lf 1126004372998078618) (lf 14362001480) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 666607514862911496) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 990899676335603772) (lf 1958111) (lf 1958111))) (node (node (lf 8043618171440365453450) (lf 1134992876326060056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 127556167467103) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443580645) (lf 936830091722620948) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 115462680232016) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 981870486714155036) (lf 1368227) (lf 1368227)) (node (lf 1712209) (lf 14966636582) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 1062957271447273508) (lf 7986913395) (lf 7986913395)) (lf 3391829))) (node (node (node (lf 9731907719) (lf 13087506460) (lf 9731907719) (lf 9731907719)) (node (lf 16376021140) (lf 9298167921729048674362) (lf 16376021140) (lf 16376021140)) (node (lf 51133398278219) (lf 1004417079669555274) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1062970465587003440) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 16644333688) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 14227767372) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 93467615510536) (lf 1843297) (lf 1843297)) (node (lf 1157563659344150720) (lf 15570108476) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 14832378013) (lf 123151745351704) (lf 14832378013) (lf 14832378013)) (node (lf 12101532530700077023300) (lf 14966390792) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577781959) (lf 8707773011286746021908) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 9003002015344788996178) (lf 3522871) (lf 3522871))) (node (node (lf 15503515783) (lf 123155772080156) (lf 15503515783) (lf 15503515783)) (node (lf 14027440272) (lf 107758515421232) (lf 14027440272) (lf 14027440272)) (node (lf 68727597867123) (lf 15838576676) (lf 68727597867123) (lf 68727597867123)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 9150593962542034059310) (lf 15772016811) (lf 15772016811)) (node (lf 8043744303020015894674) (lf 909832140437930040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 882798990016872490) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1187973) (lf 13087801408) (lf 1187973) (lf 1187973)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1044949469739343952) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 7674728341350577111096) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 8265006115321614434320) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 117661569302606) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 8560172030501967134728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 127556503011396) (lf 3277077) (lf 3277077))) (node (node (lf 1564827) (lf 95667980976156) (lf 1564827) (lf 1564827)) (node (lf 51132727140427) (lf 14966489108) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846266603) (lf 108856349163556) (lf 16846266603) (lf 16846266603)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 89619861930000) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 963870381587398710) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785989) (lf 891820484734795844) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 891820483057057840) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 113262784528460) (lf 13892968591) (lf 13892968591)) (node (lf 16711688377) (lf 954876376337989704) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 15570108511) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 8707800052675719594040) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 8265123208911926280208) (lf 3959660571) (lf 3959660571)) (node (lf 1026937276495052932) (lf 9150593984532266614870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 9002956938666584981512) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 129755660517446) (lf 3440927) (lf 3440927))) (node (node (lf 6510092321) (lf 9298023790048298139676) (lf 6510092321) (lf 6510092321)) (node (lf 131405666967751) (lf 778276) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 107756703416356) (lf 16980484325) (lf 16980484325)) (lf 3490127))) (node (node (node (lf 13355835527) (lf 286744) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 105565599039546) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 1098986074036666436) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 945870276460675120) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570207763) (lf 1008922877850550356) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311931) (lf 15033172040) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 81372987424776) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 13288128572) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 100060390408216) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575395639430) (lf 105012487553032) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 8117396136133673811988) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 129756331606096) (lf 3359023) (lf 3359023))) (node (node (lf 160535408844834) (lf 1134992876326453276) (lf 160535408844834) (lf 160535408844834)) (node (lf 53331750412361) (lf 882798991828877354) (lf 53331750412361) (lf 53331750412361)) (node (lf 7718199347) (lf 13556596772) (lf 7718199347) (lf 7718199347)) (lf 3473751))) (node (node (node (lf 5033287691) (lf 11678277678) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258023) (lf 927847081589669952) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 13556768842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 7674728338052042227762) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046450943836164) (lf 864770297587499024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222010417) (lf 1008923970718318668) (lf 35738222010417) (lf 35738222010417)) (node (lf 106390194929471084095471648) (lf 990866690986606600) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3252619) (lf 7674737355146901635140) (lf 3252619) (lf 3252619))) (node (node (lf 270359) (lf 117653516156952) (lf 270359) (lf 270359)) (node (lf 50032947060747) (lf 1044909887320743944) (lf 50032947060747) (lf 50032947060747)) (node (lf 1908841) (lf 9002956945263654748180) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 129757942218856) (lf 3506491) (lf 3506491))) (node (node (lf 15637880999) (lf 138548935098396) (lf 15637880999) (lf 15637880999)) (node (lf 1728595) (lf 114355585286192) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 1099008059235991588) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 15570616456) (lf 102266258800686) (lf 15570616456) (lf 15570616456)) (node (lf 102157552558725185994768402) (lf 127550328922160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549875) (lf 7674728331454972461094) (lf 16980549875) (lf 16980549875))) (node (node (lf 1400971) (lf 1008906383028650038) (lf 1400971) (lf 1400971)) (node (lf 101717107957927) (lf 1116998268757803072) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1062960569982378058) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889492541) (lf 120958225186866) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537312389) (lf 7084252365015470014480) (lf 10537312389) (lf 10537312389)) (node (lf 96718788228421268288176160) (lf 14630469708) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153045214564942032) (lf 8560117987306438590472) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3416479) (lf 111063828348996) (lf 3416479) (lf 3416479))) (node (node (lf 778267) (lf 138546787221528) (lf 778267) (lf 778267)) (node (lf 99740291233316286277107722) (lf 860280997248581652) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1621361843598311496) (lf 8707854076080038838292) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3375425))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 102266795671606) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 12348809272) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 8117504234619358806058) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 116561319460936) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058732695606) (lf 9298167925027583557696) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718605901) (lf 14966997074) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975708) (lf 9002893914660080746552) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13745439023113) (lf 1134986279256653840) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 138552290541646) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8117459179931387346952) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 8707908145663846449220) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 837755297430192156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132727140421) (lf 6375735332) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 120952453464100) (lf 16846250187) (lf 16846250187)) (lf 3293511))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (node (lf 35737416622097) (lf 1135007169977614390) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470319253) (lf 945863686705791044) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 1044942872669356080) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035389090458612408334) (lf 1335372) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 94905178124558541550665754) (lf 1135020364117164104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 16376127604) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 134152767569976) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 138548129792016) (lf 12550643867) (lf 12550643867)) (node (lf 56630687883271) (lf 136354475212896) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 8560280116893024223240) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 8117504252211544850506) (lf 3227941) (lf 3227941))) (node (node (lf 15100813457) (lf 981870486714122268) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717199) (lf 129755190755364) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 120952453562404) (lf 16040943823) (lf 16040943823)) (lf 3293521))) (node (node (node (lf 1122313) (lf 89620667236380) (lf 1122313) (lf 1122313)) (node (lf 12416606357) (lf 963872580610654266) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 14966898758) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 1098992666072973360) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (node (lf 1423205656265465884) (lf 954876376337989708) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 778331) (lf 74770817515528) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 1062960569982206012) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164998020038606868) (lf 105557948629016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729796874311) (lf 882780300131205128) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 7748515297854340235284) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 8707908152260916215888) (lf 3277107) (lf 3277107))) (node (node (lf 10847144907794593103878) (lf 116558702215196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750395921) (lf 945849386612178986) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 990906273405468708) (lf 16577880275) (lf 16577880275)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 9298023799943902789678) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 936853737799548978) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582645) (lf 114360350015526) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (node (lf 100617327796375) (lf 1008911876090331200) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 945870283775557712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 12348522552) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 7896026197850478526480) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119008) (lf 1117015860944044108) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564843680) (lf 1044909887320457224) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260681) (lf 8117504248913009967172) (lf 3260681) (lf 3260681))) (node (node (lf 1319067) (lf 963886874261880856) (lf 1319067) (lf 1319067)) (node (lf 129206509461643) (lf 891817739512496148) (lf 129206509461643) (lf 129206509461643)) (node (lf 136355080093924) (lf 936839987327189028) (lf 136355080093924) (lf 136355080093924)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 105565330604086) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734814781461) (lf 107764957872188) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 882806686598234160) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 123158389325896) (lf 9731956871) (lf 9731956871)) (node (lf 16711622839) (lf 116553870311496) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057749) (lf 1062964973599031378) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 7674755362948341383224) (lf 1056891) (lf 1056891))) (node (node (lf 84626873552489231146975240) (lf 8265069165716397735952) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97926681115943860034904130) (lf 9298140914424935563348) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 8707773004689676255240) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 111063962566726) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 102265050841116) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 108864469516324) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 936846584397053988) (lf 1941613) (lf 1941613)) (lf 3195211))) (node (node (node (lf 4764803079) (lf 13086818328) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 13154115652) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283577) (lf 990900775847247920) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805715081) (lf 954876381639639118) (lf 10805715081) (lf 10805715081)) (node (lf 138001260044443) (lf 14227767368) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766813) (lf 1099005865245966440) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 909834881834975292) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 1008892084880637976) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 107764958093380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 882786895388770324) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 127556905664586) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 927827290380402716) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 945847187588923430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 13153894436) (lf 16040714415) (lf 16040714415)) (lf 3277139))) (node (node (node (lf 9739988966106397196292) (lf 1008895937198424092) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12349489300) (lf 9298113878533520130106) (lf 12349489300) (lf 12349489300)) (node (lf 1108007568553853078) (lf 1062958376529264710) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 15838576688) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 963886874261880908) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 1044909887320260616) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 1062963868517138492) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345243) (lf 5100863512) (lf 14832345243) (lf 14832345243)) (node (lf 44535120437257) (lf 945830694914506760) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 9002893894868871446548) (lf 15638257831) (lf 15638257831)) (node (lf 3408183) (lf 127557442535506) (lf 3408183) (lf 3408183))) (node (node (lf 15503581351) (lf 8265123215508996046876) (lf 15503581351) (lf 15503581351)) (node (lf 123709085573265) (lf 105015306240048) (lf 123709085573265) (lf 123709085573265)) (node (lf 16309182643) (lf 14093533220) (lf 16309182643) (lf 16309182643)) (lf 3293533)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 10994736881380117200906) (lf 117659421818926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410819158163) (lf 1044940128856637490) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549861) (lf 882798990016774186) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187979) (lf 927847087293972544) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 7896134310629814681664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 14966980688) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 1098979471933276216) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838675991) (lf 864770298393133072) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 1135043453861691468) (lf 565315) (lf 565315)) (node (lf 876647) (lf 7748515291257270468616) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 8117513256112264724548) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 16643981336) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 945837291984273428) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255266891) (lf 11408850980) (lf 8255266891) (lf 8255266891)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943849737030778894) (lf 12214403126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045589) (lf 115461539381308) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 120952453562416) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 1597512) (lf 13892706443) (lf 13892706443)) (node (lf 1581241) (lf 622664) (lf 1581241) (lf 1581241)) (node (lf 68725987057693) (lf 14764728412) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 8707773031077955321912) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598984) (lf 116557896908816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 125358554259650) (lf 138552693194836) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990851) (lf 8560226073697495678984) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 115462009143366) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 7822284264148849655836) (lf 6509830169) (lf 6509830169)) (node (lf 114912858300615) (lf 115461539381284) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788191944845590604) (lf 891813885987192868) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3408207))) (node (node (node (lf 11208302727) (lf 117660831105048) (lf 11208302727) (lf 11208302727)) (node (lf 11289920815357025861650) (lf 864793387868880954) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098995421161226388) (lf 1044942872669577284) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302812360888) (lf 990902974870536240) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 936836693155233928) (lf 1135020366734786638) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1126004372998013082) (lf 1135024762163740744) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053717661) (lf 7231790284410349322248) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 1044942872669356092) (lf 1958079) (lf 1958079))) (node (node (lf 1286173) (lf 864786790262095896) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 129755190755423) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241477) (lf 9932505108) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 8560235120479169036368) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 1008892084881031196) (lf 1400995) (lf 1400995)) (node (lf 44535523156041) (lf 105014769352746) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255348851) (lf 1098986069003108388) (lf 8255348851) (lf 8255348851)) (lf 3359063))) (node (node (node (lf 9731907717) (lf 1116999920441557020) (lf 9731907717) (lf 9731907717)) (node (lf 16376070292) (lf 136351925076026) (lf 16376070292) (lf 16376070292)) (node (lf 67626206978123) (lf 945866985240674378) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 1098999263142838320) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 16644595832) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564855) (lf 1117009263874179148) (lf 1564855) (lf 1564855)) (node (lf 70925010313297) (lf 74770817613832) (lf 70925010313297) (lf 70925010313297)) (node (lf 3162371) (lf 15838576700) (lf 3162371) (lf 3162371))) (node (node (lf 14832345237) (lf 589848) (lf 14832345237) (lf 14832345237)) (node (lf 1663051) (lf 990896930509520904) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 114359142055956) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 127558113624156) (lf 3277113) (lf 3277113))) (node (node (lf 100617059360903) (lf 9150593952646429409308) (lf 100617059360903) (lf 100617059360903)) (node (lf 123159329751184) (lf 108858027065392) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727597867093) (lf 16375513124) (lf 68727597867093) (lf 68727597867093)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 12550758539) (lf 9298167915131978907694) (lf 12550758539) (lf 12550758539)) (node (lf 8929188018558074372242) (lf 936853738202202168) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 936842186350624810) (lf 2023543) (lf 2023543))) (node (node (lf 1286289) (lf 1116999922857476160) (lf 1286289) (lf 1286289)) (node (lf 35737953558553) (lf 9150539929242110165056) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 1062972121565462608) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 107764488110136) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159239) (lf 105562780467216) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 9298122896727891165262) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 8707745983091911983112) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 129755526299716) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 6863008536317934354460) (lf 1826971) (lf 1826971)) (node (lf 59928820162635) (lf 1044940126843371540) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726091) (lf 111055640854564) (lf 15906726091) (lf 15906726091)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 954852740864573456) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 981884780365316150) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 909834889686761540) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515448) (lf 909834881834975280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 116559171977292) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 981897974504865864) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 15571083368) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105595) (lf 115461069619256) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 119856431841296) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 136353804124246) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 120955406614536) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 134153707094086) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 85767007830044) (lf 10805813393) (lf 10805813393)) (node (lf 114912858267791) (lf 1826852) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554371817700) (lf 108856349261860) (lf 138554371817700) (lf 138554371817700)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 1335320) (lf 11208417415) (lf 11208417415)) (node (lf 12550824083) (lf 9298023806540972556346) (lf 12550824083) (lf 12550824083)) (node (lf 12617996332616565440534) (lf 909835989198389318) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410180968632) (lf 13959299120) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570453523) (lf 14228414548) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 1117015860944044104) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 8559955857719852957704) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067553) (lf 1044943972181000252) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478020867438799962132) (lf 100060658843672) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466157489704943750) (lf 860280996443275272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099008067021611204) (lf 9932603412) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178801) (lf 134154378182736) (lf 3178801) (lf 3178801))) (node (node (lf 1315106069256880132) (lf 7896134290838605381660) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523123217) (lf 891817740988891178) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 990902974870536228) (lf 16577896691) (lf 16577896691)) (lf 3490135))) (node (node (node (lf 5033385995) (lf 13087653934) (lf 5033385995) (lf 5033385995)) (node (lf 93694038668630720082395158) (lf 954868679756546112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 14966931530) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 107764085456946) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187332) (lf 79169937670160) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35738221944865) (lf 14362001484) (lf 35738221944865) (lf 35738221944865)) (node (lf 12987084341976450596896) (lf 97865662087176) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3285391) (lf 108864805060676) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 119852807847960) (lf 270351) (lf 270351)) (node (lf 58829979607051) (lf 1062954524547579912) (lf 58829979607051) (lf 58829979607051)) (node (lf 66527500738633) (lf 120956211920916) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 134155988795496) (lf 3522875) (lf 3522875))) (node (node (lf 15637733513) (lf 9298275991627431346204) (lf 15637733513) (lf 15637733513)) (node (lf 50033618231379) (lf 115461539381296) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250566740) (lf 882796790993518630) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3162467))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 155655) (lf 155655)) (node (lf 127555698213000) (lf 9297996778346138517550) (lf 127555698213000) (lf 127555698213000)) (node (lf 102158438002440724053245970) (lf 134153237332016) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662549) (lf 107763280150566) (lf 16443662549) (lf 16443662549))) (node (node (lf 1663115) (lf 12215148598) (lf 1663115) (lf 1663115)) (node (lf 135802102669491) (lf 1135012667535720512) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 1062972121162809418) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 129754318340146) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295474325) (lf 85771570872336) (lf 14295474325) (lf 14295474325)) (node (lf 96718788228421268019740704) (lf 1117012562409111628) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1013431976714698912) (lf 882780298319200264) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3383707) (lf 8707773037675025088580) (lf 3383707) (lf 3383707))) (node (node (lf 188431) (lf 963883575726948376) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 105013292957716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621361843598295112) (lf 9003001981259928535060) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3408193))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 1941675) (lf 864791188845625398) (lf 1941675) (lf 1941675)) (node (lf 64327672045651) (lf 14966784056) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 9002947950159027896362) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 117660831105096) (lf 5301739535) (lf 5301739535)) (node (lf 1405189058732695576) (lf 136352327729216) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 51133398229021) (lf 990907379560972370) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606910172) (lf 7674737348549831868472) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 31337759301653) (lf 9664299024) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412161093) (lf 117661971955796) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8560181037701221892104) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 9003056050843736145988) (lf 3473689) (lf 3473689))) (node (node (lf 1318945) (lf 837755297698627612) (lf 1318945) (lf 1318945)) (node (lf 59928820162629) (lf 105015306240036) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 127550328537124) (lf 16846250155) (lf 16846250155)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 107214597963800) (lf 1006706695) (lf 1006706695)) (node (lf 1369129474381430800) (lf 7896161326730020814902) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 134705007206597) (lf 945863680263340100) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 1062957271447273520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907429036952849072136) (lf 622659) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 94905178124558541550600218) (lf 963886874261880904) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 16375513183) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 8707854095871248138296) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 864776894657298456) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 138553498501216) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 9003001974662858768392) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 8707800062571324244042) (lf 3260709) (lf 3260709))) (node (node (lf 15101075617) (lf 1008892084880998428) (lf 15101075617) (lf 15101075617)) (node (lf 131405532684431) (lf 129749620613156) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 129749620326436) (lf 16040943791) (lf 16040943791)) (lf 3162451))) (node (node (node (lf 13745036271623) (lf 107212853280796) (lf 13745036271623) (lf 13745036271623)) (node (lf 16443187379) (lf 12482871354) (lf 16443187379) (lf 16443187379)) (node (lf 1108007568553951430) (lf 990900782491205702) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 14093533232) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 1008926174237950042) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 963883575726948428) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 882780298319003656) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 13959299132) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164998020239958036) (lf 105558217064472) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 44535120453641) (lf 891817738707189768) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 107762072190996) (lf 16040927463) (lf 16040927463)) (node (lf 3309875) (lf 9003056057440805912656) (lf 3309875) (lf 3309875))) (node (node (lf 10847144912192639614982) (lf 9298113862040845713436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53331750363153) (lf 12819185706) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 1044949469739221028) (lf 16577880243) (lf 16577880243)) (lf 3178845)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 11677532206) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605092925651) (lf 936846585403932722) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641205973) (lf 8117504232420335550502) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13624369291) (lf 1135009369000796218) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418983) (lf 12885524544) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 945870277333106768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 990893079265771576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910035) (lf 8043600150440423374864) (lf 1677910035) (lf 1677910035)) (node (lf 140750441922720) (lf 1135030259721961548) (lf 140750441922720) (lf 140750441922720)) (node (lf 843877) (lf 7305793433487435923464) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 8560226106682844512324) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 14227767320) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 909832138022010900) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 93461709930532) (lf 1925227) (lf 1925227)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349391) (lf 100060658991158) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135158293) (lf 107758515421244) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 12348489776) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 589859) (lf 11745239183) (lf 11745239183)) (node (lf 12953526455) (lf 117653516157000) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 1062964968028889170) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 111063023042616) (lf 1056887) (lf 1056887))) (node (node (lf 10330320810210796666888) (lf 113259361976336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97926681079912863791333380) (lf 123159530176596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 7748569334452799012872) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 8707773038774536716358) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 9150422815860589019164) (lf 6509830173) (lf 6509830173)) (node (lf 44535523139655) (lf 111063492804644) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441399517284) (lf 11945787428) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244363))) (node (node (node (lf 4765048839) (lf 13086851096) (lf 4765048839) (lf 4765048839)) (node (lf 11289668611578869858322) (lf 123157516910646) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1098999269653364932) (lf 14966882372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641238713) (lf 1044943972181000240) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14026940553) (lf 963883580894396494) (lf 14026940553) (lf 14026940553)) (node (lf 855786745484361882) (lf 1135023662652096584) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218709) (lf 1099008064269221996) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023663) (lf 936856480001851452) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 10469212184) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 115461539487826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 9932406804) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 129755928952906) (lf 3211559) (lf 3211559))) (node (node (lf 352291) (lf 954848888547278876) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 12819152934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1076488969238724782) (lf 990899676335603748) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3293523))) (node (node (node (lf 9740205138888510980100) (lf 1008913529384468508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16376070322) (lf 119859250413626) (lf 16376070322) (lf 16376070322)) (node (lf 9076798001593970114710) (lf 1098987173548294214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 16375513136) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 981901273039798348) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 91268592222216) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 1098992666072973372) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813397) (lf 113254932742168) (lf 10805813397) (lf 10805813397)) (node (lf 57729259970569) (lf 12818907144) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 108861583835156) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 129756465823826) (lf 3424567) (lf 3424567))) (node (node (lf 12282290311) (lf 119857237147676) (lf 12282290311) (lf 12282290311)) (node (lf 15034097870) (lf 12818284592) (lf 15034097870) (lf 15034097870)) (node (lf 9224480056519836713138) (lf 14764703780) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 119858445107246) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 101161445589048) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549845) (lf 828755793951522858) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286283) (lf 1008911880586788928) (lf 1286283) (lf 1286283)) (node (lf 9076653869361651826838) (lf 113262583201856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 990906273606893648) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 7305793459875714990136) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838921751) (lf 7822284257551779889168) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 7896161339924160348238) (lf 581699) (lf 581699)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 9002956971651933814852) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 16912449560) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 12819005460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 101158828245028) (lf 7181262891) (lf 7181262891)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 1116992771199664182) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 1564732) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 129749620326448) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 136352529055816) (lf 11745222791) (lf 11745222791)) (node (lf 16711688377) (lf 136347495530568) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556749) (lf 14967079004) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007711) (lf 114361557975096) (lf 1007711) (lf 1007711))) (node (node (lf 10330428900450345582600) (lf 8043744265628499492880) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 116561454579844) (lf 119861129461846) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 120959567364166) (lf 3359007) (lf 3359007))) (node (node (lf 4362346513) (lf 8265006121918684200988) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967755) (lf 115455096930340) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639378441399468108) (lf 12348489764) (lf 1639378441399468108) (lf 1639378441399468108)) (lf 3440975))) (node (node (node (lf 13355786375) (lf 119859854393368) (lf 13355786375) (lf 13355786375)) (node (lf 12550856883) (lf 864793388137316410) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 1062957277017636932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 1044946171204288560) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 981901280086278228) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 1008926169741606984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520916) (lf 7674512142180183867400) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445859000902036996286) (lf 1062957271447273532) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537051025429) (lf 1008901980485435416) (lf 33537051025429) (lf 33537051025429)) (node (lf 963883583311200390) (lf 860268901815189512) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443613413) (lf 1044916484390125588) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 120960238452816) (lf 3244331) (lf 3244331))) (node (node (lf 1466531) (lf 10469605404) (lf 1466531) (lf 1466531)) (node (lf 53331750412365) (lf 93464864096298) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679251) (lf 13288128548) (lf 7852679251) (lf 7852679251)) (lf 3408215))) (node (node (node (lf 79174032212100) (lf 95668450951214) (lf 79174032212100) (lf 79174032212100)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 945866978798223434) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 1099008059235991600) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182728842672787832836) (lf 16912769148) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564847) (lf 1135023662652096588) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695248) (lf 882780298319101960) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3187075) (lf 16375513148) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 136347495497752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 50033081294923) (lf 990866691188293640) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 115458653700116) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 129757136912476) (lf 3359035) (lf 3359035))) (node (node (lf 8486322024707295297670) (lf 9298167905236374257692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159329751184) (lf 111057050353712) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724936103172250681428) (lf 1062970465587003428) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 15772115115) (lf 136351119769646) (lf 15772115115) (lf 15772115115)) (node (lf 8929206032956583854226) (lf 936849883938816056) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 7674728333653995716650) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286277) (lf 10939367496) (lf 1286277) (lf 1286277)) (node (lf 66524816023607) (lf 9298113881832055013440) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294605) (lf 1098992671106433104) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664527069) (lf 8117450199120411656248) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642887) (lf 954842291477479440) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 119860592590926) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 9002893888271801679880) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 134153572876356) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 819740899189112860) (lf 1237135) (lf 1237135)) (node (lf 51132458688581) (lf 1062954525352886292) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 114354578391076) (lf 15906726059) (lf 15906726059)) (lf 3211591))) (node (node (node (lf 1220741) (lf 954870333050617872) (lf 1220741) (lf 1220741)) (node (lf 1071961176664260750) (lf 1008906378532192310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 909834883244310596) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872496543863466164280) (lf 936856480001851440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26939175854089) (lf 116561319460940) (lf 26939175854089) (lf 26939175854089)) (node (lf 33539064487979) (lf 1008919572671742024) (lf 33539064487979) (lf 33539064487979)) (node (lf 105181121531399715726983244) (lf 15839256684) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105591) (lf 120958627840056) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 9150566924451595370512) (lf 6107389979) (lf 6107389979)) (node (lf 47834058006599) (lf 138552827412566) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 127552476479496) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 8560280150977884684358) (lf 3522847) (lf 3522847))) (node (node (lf 12953329821) (lf 927827290380369948) (lf 12953329821) (lf 12953329821)) (node (lf 131405666967695) (lf 120959097602084) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 111055640952868) (lf 1957999) (lf 1957999)) (lf 3178833))) (node (node (node (lf 13355901063) (lf 548888) (lf 13355901063) (lf 13355901063)) (node (lf 16308986035) (lf 954865381221662778) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248672278) (lf 945864786217418822) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615731) (lf 990906273405468720) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311901) (lf 1135030259721961544) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232471708) (lf 9002677715489687502856) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067521) (lf 936859778536783932) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875818004) (lf 12214255640) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535120453701) (lf 74773166424072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 990873288056471572) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 8560280156475442823248) (lf 3244337) (lf 3244337))) (node (node (lf 1315106069256880132) (lf 113260167282716) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750412305) (lf 936853737262678058) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 1062960569982205988) (lf 16846332147) (lf 16846332147)) (lf 3391835))) (node (node (node (lf 5033517067) (lf 878307492667850806) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 963875879145504832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 990902975072010314) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 108863597101106) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312403) (lf 981863889643962384) (lf 10537312403) (lf 10537312403)) (node (lf 70922862567473) (lf 1117010363385823308) (lf 70922862567473) (lf 70922862567473)) (node (lf 141302345474257) (lf 7231952413996934955016) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293443) (lf 8117459212916736180292) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 123151745384472) (lf 778273) (lf 778273)) (node (lf 99740291233317385855918146) (lf 1098983321566609416) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1621361843598311524) (lf 127553281785876) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3277117) (lf 134156257230956) (lf 3277117) (lf 3277117))) (node (node (lf 15637880969) (lf 7084369475098456277038) (lf 15637880969) (lf 15637880969)) (node (lf 63227757764691) (lf 115455096930352) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104933028083) (lf 101166210285606) (lf 139104933028083) (lf 139104933028083)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p30176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ab4227845907f6122420680f3155e1174022804d2011117602380d31d8a021c681836f00f21e4437b879d075a1e4c37c870b1f52117408a807088bb011c68185230a3a308c6138c251d5211741ad83c30faa017c38381a50e42069c09880708f57034c7628755010e011c681836f00f21e4c37c870b0f221bdc3e387ab08e211f47ee8ebd1ab2175c2048007007e05d405080bd00dd1eae04385230a3e0e523aac437086210ac6ac8ebf1d7a03943aa40798a76148c28f8331086210ac7f58394808f30843d580471d8601e42ac8e9d1842005c00783991fd11d562918521084610ac3aa4079808e3b0c29d80d31d8a30842ac8e9d00f239e43cc87010e9236dc0e5900503bd39e618a832d08463f9a0eec6890b69011e2d68c2101a615ec2ae8e790b220774023839d1d6d39e63d58c2181a63b147ff85250a463fe474e803d005230842eb85d91d7a03bc73c4c219b6e30846ac8ff91d3a00f42ac8ec301a63b1429d8523201e3f6a808c0bd00ed30866db80d31d8a3ffc29285231ff23a7401e802901c639e42ec853b0ab23b0c0ed8c21201f108c19b41db8396076a7fcc0391ff21d2438087991b6e00dc18a8fff01a63b1429d85250a4600a48058d59086e0cc41b58fe99fd23ada805c0d70e921c043cc87410dee1f1c18a80d31d8a14ec07180e51cf23af42ec842b080e0cc422d900a9ff33fe46db500d82aa03ea805c5230a3a0d84804c35b1d51401e0678eb6a00b15646db80371d39400e19785b50f2a400640d880e9fff01542bd82029ffb1a242fd4ffb8ac216027fcc0370a763e4a069cff91b6e156c74e80370396155c761853b01a6077a7fccdb70ab63a7401b83150aae3b0c29d8ff11ff201e41974ff99b6e156c74e80370a763fde3cc87010e923e4a7f8c3a10f55034e3a487010f321d0437b879d1b6e156c74e8037062a154c760853b0a46147c7f88d5901a60cbc1d083ab074e3abc75f8eb702ea00fc05080cf1a060e4c7fac3ad076a3aa42b0804d0695034e2ad8e9d0aa63b0429285230a3a308c613836b06c20dbc75b8ea91a06015c1ac803b077a00a47da80d300ed3fc63a487010f3236dc2ad8e9d006e0c542a98ec10a763fc475783a1065e0dac1b0836f1d6e3aa46818ff380ae00e47f44ff18ab63a74291851f1fe63fc41ca4ff39b6e156c74e8037062a154c760853b0a4614741998331074e0d841b78eb71d52340c1da805706b13fc621684331fd73afc23e8ebc9fb700cc0e58fe318433a343a386890dfa20542fd480d8c6a048414a407980f21eae0438eae80f31eac29d80790f321c043a4880c8f5700dc6db438586d63b0203cc3150a76147403c8023002e1eac76285570aa63b0c760859106c23aa41ac83ad07091eae18a853b0666108c2158ebd0f563aa41af83631d6e3fac68147ab8046148400f841f08e20c5429d851d00f2005c1ac83ad07021eac37b8741101b3e4c6db47559d7a11f420f471b8f56209c3c841dd8ab23b0c29d851d00f20c640238eb703ba0e162d8880d070507760118017075a0ebc1ac8ea8808f36dc0238d590ab23b0c2c88319039614ec03c8023001e3fac6818337005e112422181dd1d7e3af43a083a308e61bdc3d58384808f156476185910632156c762853b00f2003c0e5831d1842309401980851c320cdc2118fe30e821d143a386f70df61bf437a8755101e1c6c40a82151fde0e8c75f843b1fb63af409d85d701b617ec34480469fdf16442d84fed802e003c03b4feb802e003c7f4c0cf00ed3f9e18a87051ab2007c007832d08623afc391c17502151c162a58035086e0cca088c5350a420cea023c0fb01f2002c0d4811102c61cb439787070e0a1cdc391818b008e04d27f2c42f01b603ea7f1c54d03c13f8631a812108d53f7e0d7818b09f21cdc41987f09fbb11c423e8ebd0636175c06d84089fb7072c211843b1d7a036c0f08fd981f63f5e3a38fd590221c6a7e9c7450df6203c2d84fd187e63ada7e7c6450c961b5a7e6c04106713f2e08a861f026a3f263208fc78e521fe44114fc58322063c12086cf052d3f0e17681130c420a043208fc18ed620cc40e4fbd8cda123a2dbc4eb0a1916ce1908fbc8a2316dc28885b29f7f16441d185b49f7b16a404883929f7719dc1684fb98a72173c2ef86d69f6f14542c04fb581c2037c0d243cd8b9a0f3211fc2f7047d3e1e27885cd07a11aae0b4816f012e069406f8f868d531aa435e86aa9f0f074c050802902d205bc7c347a589e20f323a9c7030ea51d463a887ef0f493ece41387aa9f631bdc3ce444d863a11327d7c8270ea93eb63cf87ac9f570e8c72147cd8dfa1f327d4c56106953e9e37c88049f4b15543b147658dfa1d923cfc6f90f3d20363d5882710191d3e414874e8ec70c7419c444d8ab6113419d423b85ee08ea3a6c8270e991d5e3b1881b0ead1c5640987149f47046c08f80289f43047408c8028861f0bc4187430585d20c127cfc07300ea00a27cec6c50d82086411f4f9b9d3a109475e4f998286051c1ca416b8d8a1b0c0b5817103493e5e0e9801d0a5607da7cac36106de348a7c9c1cb03b93e4636286bd043a0b5243ec6c50d7a05141694845913621f412288449f1f24b47c6cb0b124e0f9c55a492d925a3e2e56d83e5124524b61f083e307aa24b27c4c0591f0f01740d24f8580820cea7c1c1bb0605) (ReplayFast.packedGroup 6 0x41b627184f889ef138c27b505b863a416a82ac1bb20a9411617990449f7b13b47de430d85e20c3281ec1d5207940c61799030a0770c8c81d47018dca1c0280bc597202d3f6e1908fda9fbb0c847ee4feb8bda3faa3fbc3210fed1c1618a87048df7070437d4c2186423082088c04102210ce618e83389f9b0c747e6441389da104a7ddc2f31f7508f617b823c84870bdc12143d189e20f427c2c3211f09122e276848a866f0c7419b433b863a0cea19ac31d06690e5e190839687230c841c8438f86420e3a1e5c4f107950f2627883c8879f13c41e7429385ea0a4a14bc2f5052d0a6617a829888330c8c20c42d785e60b5a168c2f305a10b3e17982ce83ef074c0fb44218646108220dc32308350d6e18f835a88df13bc237446d89de11b2235c4ef08d50a4617a8290852b0bd414a4f9d81663e72131c1d704c508960ea822486b30c7c1ac4355863e0d521abc31f06ad0e4e1908392872b0c841ca441f8646107a233c4ef08cd11a6277846886170bc4185430985e20c22284c4eb0a11124e2768492891f13b4247448d89da1232248c4ed09213e661908f988a0f13ac283450589d61412285c4eb0a150d7618f835ca0d706fc8044fe189de3f82406c2f5101941a60208fa4889b010c2265067826241963fa872590421c9239cc7390315418e01a83308fbb1fe43ee476f90421dba830c0590349205e1988799102d417e0df830ea0bb1c7440b505b8ab20cea1aec0610aee0d7282cc1d70cde19a41315057816e02cc0144331862a0cc282ac4e30dca13e2829c4cf0a113e460a68f90a0a31b9425780f5208239e4824504b85b2412a827d04f085e10ac6b3504f9aee10dc789504d8cda1334352441d86461072825c4af207d41260d682d9208f04ec0b04f15885e3c5239ac78f0e6940fe0dd903ea08b19bc16844fd89c613f2821c7f5103f208440f504189c606bc25784f89ee7361c791842d1ee510762f680ef083940fe27186e509f21c2c182503d864216a429c42d385e60b4a81dc0e5083d40e62ba85710dad40de10b82d084a707441295035885a345a819c32301ca1072818c66f05a50c36375830ca05f0c8c20e502d90121c3e3f7870e85ab0bcc16a502b85e619bc16a502989a60fe2120c2f70481409e17881bf061140962a08582a04708f4810c5cb0b8e14e280fd01f1e360da477e501f86de0d8c79c501d86de1504198501b8d8e1af432d5019960a2c4c24d8b0aa02f073c03f8214a02b151c19947998fde1e62809c0db006610bc7f18fd701f11c763f7871c8e3f1e0c38f500f8aa215b469b46f785e21bc437b500b8de2071c18750098dd60c3a802c6df06053ffe0e1830e8d57027404b86ab00b200a22a2c315074e151c19741dd8a8a07727fccfaf0e813fd669b86e70dad3fc60e28d288a1b1bc4286421380fe084a794c21904360e523b0c8270ec1143627581c70a1937566ea854d0a923ca26eacdd30a8a37527f5c0ef084109fe176827e80f301e43c9470185d21c027f4c031065d3f9e78583ab1ead3f7604383909fb7051c0a183909fa313bc7d18029028206923adc8330eb53a3627184fb02be39e63f9872f905a1cba69bc66b0cd214e2694c0af01a930860438392955f398c1d08e50918f344c69b83a11a510c461788310901f060c0624805827a11ea1e6c4f101760f323fbc0870729104e3388413091d1e7626686a88eab138c0dd870109f61c2e3c587038ff21fda380c1bb060d1bf601f8fb500511bee27584d10a110ce602183388df3182c35246f7838e0c420efc54303bd19767c981e180de034e3a1807990521c2a023c53b008e3b042aa8db71d3a072c01b81e11d1a1d2438087990e8e1bf440a87450df6203c0238ec10aaa3a7418a8db7006e154c76285511d8614ec3448079066616d43aa85911d5d01e60238ec10aa63b142aa8e9d0aa23b0c29d85230a3e0e847f883ab1d5e3afc3aa83951ffa11f42eb8ebc808f14ec0238d030e0636dc0e586f71bfe01e474e81df06de1d0c37c88050cb901e60238d031b6e1c0c03c8eaf01a63b1429d85591d8616447c987451d1a1bec344880f0b5d1bde0238d031b6e1c0c03c8eaf0a761bdc2ac8ec30b223e4c3a286fb101e16bc37b85591d86034c76286891d191bde0238d031b6e072c381853b03be011c6818e9d06de034c38180791d5e0c64762853b0e921c043cc832f06620e7c21184370dee3afc6ac8061007e05d4805810a8def011c6818e9d06de36dc0e587030a763aa402687ab0dee1e7405e806f0e161be43a181de8f57072c3a081de8f3b011c6818ea9009a3a741b7870300f23abc18c879d1f520eb41d78fd08cbb158c2c046598cba1afc32c4703805e36da03cc0870a46147c03c8315062e0c6c74e8ea91d7a15647618395072611f41da8ebf1d6e0ea44634079810e011c681853b0a46147c03c8e9d0ab236dc761839300823e4c3a0874b0dee1c0c3e8879d155e1eac75b4aaf808e340c1b885230a3e021c1ca847101a63b1429d85250e861d1437c86fb100a203c2c085870a2a145c2b085631d5237fc030802901ae16c41d48ebf08fa3af420485f50b5d1eae7fa83b506d23aa2383d0010e8901e604385230a3e01e41ca445d8faa20cc39040798f563afc0698ec50eaa021c0238d0306de01e43c886f70f3a0c94291851f0a3a0e4c7fa8eb7074a)) (q (ReplayFast.packedGroup 6 0x6d485f4a6f8cca198c5375161856a1b04188515f83821344283515d85e605140d2515b898e142a8acc14505a9455e03590fca2ab173405d83cea2a71ddc1635151968a2c441eb8b22a25b04ec333849d058e44b40b1480f83561c5c399880e9037173480e80bb0482206c0f581ed06b60f420fac0b703ea0902801c40d08d51cc62718115200613f2096c13b05d606ac0ae87310e5a1c9437f80bf0259453e1f991378b9a44da8a6c23b033e0a628a5c06b026945263788508a28f198c34851458e521dc28a1d12d02c127d68a189f5097a2c328a1c4b5096227628a0c03b00ed44fe08c8290a27b0484236513ba0ae090289cc32306421232840c5bf210144de05d8240a18705140bb47b7a1861eda3dec73b0f7944d60a581a4a2671af43608491226306643d2512f855e0c4435f86c122451cd639a8162a25b1ccc3bd512b8e6a1a3a894c219047d449e17587770dfe0b14086824d052944960cc8490a24307a411e823b0d9e4482891c1e9048244860cf8296a23f10347f0511d842e407605d901c841301940f1857b0411446e36686a6a0a7414c18351198cee087c16a50ed85e643b288bc03b1fd200a2807d00f20d944560cc80d4a22700f419b51118e4a1e2418350f7835e03d487b9040a21f05441694aaf955e38fa886c1c50dd216da885c7df0fe54426182910782c64416399878aa20742e4198430fa19e085c187818d03224332417c6c9105d44063ea87f109f941ee374907aa1ff085c81550cb8276432a0a1c141028600a2865c2dd219543f60898134a013070c80447b58fbe1ed287dc145205543e60a0810102ed43de8328136a1eb1afc36386a6a1e71ba433786a6a1e318b436b50ef86ee170c1d850ed8ce60b4c2f3c5e70dad160e2c190eb9f4e1d0a874cf9907a1439e3608240a1cb1e2c38184fca1c7169c11250e18cee0b5286fc40d091e1b1c23550dd8cda131435350db842e20bc0cc902aa1b304ec16c8162a1af0b7c36f8304a1ab06ac868909f85ba427a869c0a5048a0312868c4b50dba13ea867c2170d7a1b0416a8199105d433641786c905a9432e33282c6a1931b7c18290c78d22431640a8786a1871f6423050818146060c84050c1837201ac85fc4fd20ca04d285ec041066d42ee03281e3040942e63a5879aa16f131428450b58cce0ddc23d50b3843616aa858c30320a7414c09a50af9f420a5a856c0a9076542ae1e98504a15319e424950a78136025401450a5867e428e31190a1822e118284fc13b096a06bc83c509d8e5e058a84dc03f01414266057882f842e08fa39ac735105d425e09f8667058d42563998770901f203c0b15093822a04d2848c1c10b6d423e1e9850ca11b051c248508b8aee0d6a844c13d0952198c23d50878e0e16d2842c1510cf21242841c0f502c11f96367846c8e571cac3f25081858e083411f507f8e2e1e2a83ec0af047d41ee2699036a0f339e40b150778e1613ea83ac66d092141ce0e28508a0e307142db50538e521e2a81bc1c10a11408e1bb833f1e5540762e6823ea02b155419a47978f9a1e5a809c66308f1403e40a87f2a00b1ff43f850038dfe1fc27fec1bf06213fa6028805303491ffe0c587fe9b5736642a58daa9fc71b747efc4b520d91df63be87fa9f8b14f42c046ab807e1aaa7e1c4e31fbd3ea618a90029f070bdc8114e8d835e3a32794c02f0cb913e637084f8907315347fe475585d21d5241bc2a11f8520d62759052906700c480e483185ee40da416c1d3201d20ae17490049053072c8094827862a4052410c3151fd1084e2cb821290370c84794480589ca2012409c1931f891fe618b8fa88fdf00cc7f147e38a9a3e4a0efc1cb03bd1be637386f8849f074412741d983960762183c2e9060d08460e78210842b073c10a438786320e1a27dc4e309f50d1e18b8346869b0c5c1a6428185da0a020f3c1cd03cd07960e681e484670bbc119438386320e0a141c2ed050509f6176827c85870bac161423585de08d2107c1cf041d09560e8825484a30744128478f85d23e0a181c2e906050c061748300865f0c54197432d862a0cb2199c3150665101e18d840686930c5c1a4434b862e0d2a1a7c317069d100e18d840288170c6c20544058636101223dc4e508f50ec627483b08e771e3c39d478d8f1e1e323bec78f0ef91dce3c787728e571e3c395418b8ff2062a399c7f90e651eee3fc87ba8f531fe43f147178ff21c5a3c1c7f90f511ca63fc87288f031e0c3c0474b8f061d2a388c7830e211da63c1876880171fbc00547ed8fde1fb23e2c7ef0f891f3e3f787ce8f73204c3dc47d990421f6240ac82d10551f7e41687de8fa720b43e94779905a1de23fec8330ff91bfe41986fe8fab20cc3ea47b390661eca3bbc8330eed1dae419876a9023204440a47eb90221faa3bfc8110efd1dd640887748fd3206c3f447c390361f0a3d7c81b0f5d1d7e40d875e8f8320a43e0473f904e1cfa37ac8270de91f1e41387c68d7720e435d4801906a1aea3ffc8370d751ff641886ba8a371ffc28d473f8ffa146a39ec8010a35062e39e818a8e771cfc0c547378e76062a37fc7370315002e37f800a8deb1bd4005506f8086112419d42c185d60b02162c2eb05890b1e17582c688f3139423c445f89ce117a230c4e708c10ece27483b287030c641c0437f86320dfa204c31b0811) (ReplayFast.packedGroup 6 0x1e64199839f0756317461c8c6c96d3152c2f886cd0d8a2d6c5ba80371f261d243cc8333073e0eac5b48b7d187316742a886a50b791c8e2a582f505ee15b40fb8019002e011400681fd23d61c8c0ba80a1017a2dbc5e18bdd80620cc403c806e97870d8c630472388461c8a5dac1fb1845074618b81d1176a150c2a08baa976b314c2a78bc283a3074465c4b678ede1cda0e8cbcf062e2ee40e891eb0d8a0bd436882f717ba18e415c86550aae18345b38c391fde16f41b4852716c601540fb4b67976a2d9c908c06504152d9e8f582f505ee2d9c02a81f71817149c2de4bdd979e2ee45ee8c0b062a00dc7c987490e861e647d3921106de20cc2118437086216048f582f505ee157c2b081f7171a319c00680190e45484e8e6826ea42317c417a82f716de01540fc81f70a52482613a920f04dd2f765e7831717ba312c8f5920897bb2ee45ee84231fde476601b91d8a33b1d2c7c94fef979e47ac18b8c390ac247da5eecbb917ba202c637c74b03b52f765ee8c0a9863155c30d852f0b79302e18b8c4a97bb2f3c18b8bb903a247ac01b8f930e921d1c3cc877f06620cbc7fd8c6f044e2f747f78b8d04d246746058c3118ce0afc25c84b705c53fbe2ab842d0866317c63385e11fdd483e17982f5241b038c131520b9f8e04c2901c68b0bf547c62ce8c20a33b155c17a82f704d61a7c30d852903ee015410550258aae3fbe34f861a976b00dc5da8f92993301340384b9d806604ac8ce41d183a247ac5ce8c3918a62eac2b08c9916c60da401791fc993347ac61c856103f2306431d81db21d615fa5cecb9d23e12ed63a18fa720492e7665c8bb9006e201e1b08c9883a347ac17982f503a22e744038fef176a006402a82630bc6316c6378b7f179200c49014bb59fde0bd417b81f70abe2ed45d591f7a3ee076a5dac2f305ea0bdc0fb852904c6038c2af91cd24162ed45c0842d006a0cc48fdd1fb0f25482e01b91fc9fdf47ac6048c0b174e00dc64cc1df0ac247da403c2f305ea0bdc4038c5b1812178c131801f003207dc2938c69844a08a2403d1eb06c20dbc5d68c6d100e3fbc60ad20104512e7617982f518a631a45e18ccd182a00dc8e685e304c609a465582670022035c00f8b9d185610b47c987490e3a1e6407d80f906620554095835f01422de40678c9883a3074465c5205810a08920e8d20503a2482c6254fef806e3fbc8f58c5d06c247f2905c0371fde47ac7c987431f4e1604904c36118c13fbe8f582f505ee157c2b081f700aa2d9a403c591074200dc7e98f9283a348148f582f505ee2eac5ad8bad17922f141b080550ac207dc29485811006201c80081d1175e0e847f741d1862a07449008ba10b261cfc2d885db24122ed2902d1f1240a2ee2904c2f505ee0eac5df843d08fa021c20f83950032481e29381f6a40b00bc901c1df0ac20da48fb520185e60bdc8ffc5a9012208928fed1f71f2547ee7d3858099070e742d84317979e47ac7e6853b0aaa156c2ac82f705ea14740fb805505e6147c00b82250a42006413191fb008a32e463082f305ee08945f38bb906d200bc66281cf0ac20c5c8fe81df0e823ec439f87f90b2e164c1d68393190547f62ec8c10a3f72dfc5be8b6716f22d6c5ae8b610b260c5c2b081cb0bb21cfc8fcc74103b547de87585809307260c8f9d1f3148547d62938392a3e70a741508a908f9b1f343d145838a86160c0ef51f1a3d631828f7c02f03bd47b63e787488017002c3a451eb85ea0bdc8f4c57700c207da8f3c59d0fed47962a48f930e0e3efa8f1c5550671478603b91df802e02828eec55520dd476e1da85b2a3b3440c7c943478ac20d1a8ebc47d0fed475602b835aa39f156c8e749ff8ee21ca4098495585ea0bdc17889ff054225528e9c5e10c35474611786fea39f111c19a51cd85e60bd48e5c0ef0bda098a8e4c59d0b7916be80085aea38f000c00282150eae09528e2caa7054228b28e1c7431f4e1d1480085430b6214542bf434d86d21584026834ca38300cc07c8fd71f2540961b08561204946fe2ed80dd080d46f636286d10cad46ee7c991b98bf246de4088746a36b00f43b151b38bb217e28d8c2eb0cca1ff28d7c76b0f0917ae0ea81d30479179e2f585e68d23199434851298052415c89451ad806607628d5c1ab02c546a62ad8fcca34f08fc120821b03da14e28d2c50923471afc23651a18b3e16f28cfc1970925464e0358d168fb7187c08a84608d63029c3ed87d50f721fc41d986b12325467603880d381a63e4a8cdc6e70c16195a8ccc6ed0cad02ae05580ad0051465e26891958dda40da83fd07f060d0b1609d86650589464e0dc83e709f9464631181170501463e0e19182a31b12d40b1518b822a187c22f51898e961cf28c3c24d0be209ca8c2c1c30611460e15b86ef062146060748028a2ff13f48b887738ee61fea8becfa10052096414a517b84ba0b4a8bccfa308d945ce0e191728dfb02140ea86fca2ef0f6c4ef5175835e04f424e9079a0f241b2896c1af225945ce15a830893e30a844f851718542044c3108280a2a704ec16e866522a545be090846ea2db06d409a516b8c3e18f24f8c11322c503a607680e90349261625884b3093227c24a9c40d08cd252e4a984b1096a252a4a9c9850966254a8b4c3d107dd459e25884b30956279a8b2c113022a28ea8b1c6e1217f))) (q (q (ReplayFast.packedGroup 6 0x1c8c01b82f305ea3e4c3a4871d01f6055428b82630bc6331206bc03705e60bd421b8f930e921d1c38e88110bf2174413180d7201a145a173c037239a0b9c211842d086610dc6588ca70aa6178c30d867d0d3e3e4c6568745200225542da858f0b262d6c5f14955995a0e8460a8c7485cf0b9c4aa85f104e9255601b807103c61c8c7c987490e3a03ec0aa82010ba700e48f045178022007c05042e796ba0a6c01b91cd049a01c417982e705ea255428b85d10bae174c1318b4f01ae30d40ff8f9317fa2dac3a0874900961d3438e81e703ca03e407d811304fe08c4094815716cd255614d8037239a07fc7c98b610e921d1c5b5879910220cc41b18c5f0ad60c6c65688391869091e3958b9712aa312c39591cd16c6091c414c42d1941091e0388037017a3e4c3a4870f10521d143af8799048e0cc2391c0d70e45091e5b78247017a01c429785e316b6301c5f5822d0491091e067829b017a473403881e303420bcc17a86d104c600641019209048e16242358c9106b60d7c630424780e2154c2c6852716b630045f38247186d2d8e2f8829b04e92556625872b06f225525b0cf930e821f1c06d807b0bae139c2034b5d84ce33124aacb97184647341338037198a2d44650807b80f63e4a18dc5510b1901ee2eb842f01b60c6c03881cd05ce1d043a487470f8e1c74408840708123f9407c85f90bf6187c08a8663095204f40d486db0c823f2c411804b0f52062c37a807b08f520a6025812b00d91cae1bc8269241e14bc29082650e56306401f81db0e821d147d7875f16b62f646168071105202f45f88247845a0bec123482997e22d6c5ec8071039a1b141168229042630f48f380870b7a4134050472b806e1cac402d19d10311cae132920f0a4214bc29480e304d247340eb872b100a20a431c8b5b16ba2f9c61b85d10bf600fc01b853500e207343f1868b0e823ebc600822d12aa084c6148c1b02ea021c7cf80a092ab01c417d822d12a92d762c68ccc96b70bcc17b9204905347341348805241e17442fc8cc4900b33142158ca08e57099403881e304010de61bc82650af62d5a2bfc63b0bf10de65cb857f006e0c540388563239a07340ef87410e921d1c38e8799102220a421b8705106632843e380db0bae3f9407c873f080e10242fc85fb035204541bc8663094e201431d872b026920a601b81df0e8a40043a487990e3a0c548e682f305ee20a45ae9201010a245c112858f16c210b44198b5a96c331d465685b1874216c25adc2f305ea0bdc04282250a5e098c06b80110af601c40f180fb066205541b580a116b62d825aec315239a0bcc17a8be317d6036c21685e301f620cc198826302aa2d741b58011003e02840678bde905300dc0ef91cd19421d243cc871d062a01c42b1857b05e60bd406d842d01f620cc198815506d620a41318011003e02845b0826716ad2d865bf80cf193d2d5e038891583c6080a414c5d10bc60c5403881cd0e821f1c39f84090b26165c2388ccf23ce32222bfc1db0e821d1c3a287430e9a20443af8fa7122a2d8c5ab8c5700e2158c2bd81e30afe20a462d8b5b84ce080a5abc039122e2f645f880710ac608b40f28249008a404248ac7410e9a01c42b1804b03ca245462b891717b208b45f8491785e60bdc2cf9204922b01c42b180650e863e9c3a388110afe15ec03881e31052316c133820690534734622863b0bae30641328c2d171210bc41c47118a5207da386cfd303b50e0e037902d0b010c5e7d6838285cb178481741d18d1a479207ecf9321720cba038cbcf062e07440fe8bb500e203f462582e5006e00c45ad42e585ea0bdc2b681f7002e00340fe91eb05e220a45d68ba316b62f241b1855317520bec17280bd014205d448a8a7885cb0bd417b81fd0ada07dc0068ba904d22e9c5ad91eb175a0d8c00b804505e60bc4037870d0e221dfc3cd82e5122e295c41082bf0a8e2e841138bc4922f0bd417b85530ada07dc00c800d013a2454225810a922b0bd417b8f9703a61b340cd8bbf07560e7c5e28baf23ce167424785e10a710b9617880a1122a05540ba810705ca2efc25b8916905330042a78f930e8e1dfc3a48799105207f45b74829a3d62f0c198882110520bec61b482985ea0bdc2b681f7001a0064211810b105230da513ca2705422a12414c15505ca12dc0ba8cb28f0314bc11240fd80e22ed407e8c4a8e47036c3c040fd85ea0bdc0fe81fb0ada07dc00c8017008a00345dc8b97006e153c7c987490e3a1c3c5ab882901f203f406c80db02aa1e043918b6096af10b43c0826c905304ac5b7478185e60bd48e682630bc632c2391c06d017a0282038cbb505ea0bdc2b681f7002e011400681fd23d61c8c3c0854b00e22eb45ad8b8106c600c40958437193201e4198407180e22dbc0958b9680e3152c01b8f930e921c3c38e8071017a01b45ab843701f2036406d8b61239a2daa038c54b006e3e4c3a4870f0e3a2dbc038836301422e340aa843701f91e065d58b6317121534017812b1f261d2438e870f00da02f40508155105203dc62280d9239a3022391cbb5189617c417a82f70ada07dc00b8045001a07ec0fe91eb0e461e04218842b2426329a3c0c54b16d200c45ba833117ba1e6c05e874b0f0202840aa8f9317522e8c5df82fb0d160b925bac0310a9617c436686c506c62eb46338f930e92) (ReplayFast.packedGroup 6 0xa8c55b5227950628d414e8974a44b05247cf52238dc642c2845cde3211637c2910c4c31955487e01e80769bef1b846ee4ddf99d6378c1b68dcc9b9337246ef8dd3073e37da7e4c6211f9243ba8d7c6e3036646ba8c6c6c90d8246327cacd3f1f2a345a037c02d00dd2f661818bd90f1148763709201836a13f26d9cdb32402338a90dc3a11041486608990bea42f01841ac521599d637341b18dd6a42701345ee51afa2e246bc181520186c636d28fec02d19cd42c60d990b0a3f7019409a519d836646728f5c0e70349479683384fca3c306ec8ce51c79f5e073a8d3d0550e161e3a8cec6e521ca1e3a8c6c4cf0d4145de0e18310a00b41b43339004a2eb1b0436786529bbb300427e4dcf8c4219026e4cddd1b9e0e8c6e44ddd87420eac6ee516f80ae1f3a8b5c14505a51c26057823a83cb08e42e7406f80960794384806ea2b70edc6105157822a42fa8a4c05706b144f61b58544a26b47ec1974fa98b223ea2355c1d30d55034e01780d28e1b152438647658bb61d92894c5eb2251442681091a68e6306d43984fa98a8e3ea22bfc53f0afd13e636d84f88d630f743585101835e4632877c1b122ad43061f390c09e1f159c7874d1b87ce346a4aac54f12a908462a3821096f314f45bc50d9815243ba85ac13f2169434e0db90d2a173153c85c4d21823a348260cc4b918310b1616e82c4a1af07048ad50d1835a435a419c1af21a10c56374883484270c5441941cf839e084a3c7c6e50f1d42e601b832ea1170d946eb4bcf885e2f3a82ec47d0729416e2a085b0a05b18d489e50118ace15a436b500d8aaa46d213fc62104fd3fe610b8ba09fef02147f7c081047d3fae00f801101a205cc0504fe58382141a7ecc52b0a4616327e9c05f06ad3f2e7e5836d06ce3bf27e5cd2306be345a799c5a1072d3c3e2cc85510a713c062b783589df71b5436784ef023e11b469ac05b0349349e69383e707c2249a693c94107c62c2a690c1ef052d346e1f28ab49a1f343c68d8d3506d2349a68dcd0f1a42344c1b28d1a9a1f343c69a8efb1a4d343e6908d0e9df734d41b88efa9a4f349c7874d3586da34d262dc0d918b534d61b783631e65349e1b883671e0134866938d3506c23482693c36b06be349a7d6c26502ed034e069806c9f2f13c405881a49dc706cc09847e9835a06dc0d988f88f971fa43e54ccf999e0eac1d08ee2999f3b4c1d18ecc999b16a404884cd072932c62e28538995b1b243d247558dca1d52655c1c72291329e0478485072932663738652992313b489a4c89835e0582641c1ad21b131d6370916a98db0e741d78ae8979f00cc5e74c678dc206d4880918a98c33f7463e4c5f8bc2108262ec3ef1929316e0198fd91f25315e3ea881c98a71b848ba4c4596322cbc1ef89348fdf072c3f78ff9042530f62ad833487e313ac27883f08f57150c8fe472382ea1362002c1cb0e461cfc00287aa8e131d343844b81884a0e7c5c04c398ab23f322c0c5430b0130d650983fd142d30b60258f289857037412a4c29875e0d2a128c76104a107962b1804b03c92f4e1b58c948fff06ec37287bd860e1c2c82a44778f7a0ec223ac47708ea1ffa1aec4ef09e22f4c1ae8c649837010c82d4c1989d613b425184af1605305615f9016981313b42788fdc8697013c2b2834a979f175c5e78fe49803410c3204bf181a632625f5c4ef09e22eaa26bc4eb09da135a5f1c55920dd2f7e297842097b3207c3204955806e25525e7d05d0bf52f260838176978b2ebc22b4bc3a18a1a3a5dfc36f06d2313c632835706aa003428e8762976b08b40f244d78d3e135a20dc4ef09da039420d4baf86463faa5d6c59d071d2eae02b83569753187c08a86e305460c1c3c487250fb2207c09a8ba788c20da43204ba18cf2054416a4b9f896218f4821906c971f074c1014b8d80c2422a27cc4e3095a17d427c90430c792e268bb89c8970f013c0f247cf8ad60d6238cc7c70e311d9e3e787668f9b1f342014b858cda122a5c0c47315dd2dfe0e587ee96fb16a41ca4b798b22320a5bac56106d201341a54b6f8cde1a8a5b5c1cb0fa21d2c3f74b698d8e1afc5b3c6150d452d8e31a916e96c3147c28e83b506b2005c1c94b53843a0534167476581ba09545a98f9280131d9428981db0e823ebc3b080088ecb09448e387650e8e07623a7c74f0e85085623e903a801309441278519001208525aec72b0c792d4e3b08740969f06b488449559fee0cca2c7c0dd0b1d245e2a785b1806e3e4a2c7c5db0811083e1078c3684230e842c885b4841f2ee403d8c4b182200dc2a78f930e8a40043a087611f5e2d3c1078b852402245c5ad8b8f173e163c2d8420f857e2554108820f0a32002412a495592aa01c25a7c0370a9e3e4c3a087611f5e01c406c8b4f057e095428c8211045a30025a7c0370a9e3e4c3a2900117ce480448b8b5b0b1e32fc2d88c7892ab08b45c348298dc618f4183872b8f1a2092391c2550ed21cf21bcc6e3060d0b9e2d68228848f1d8412940f98a3e14bc30d407b80f62ee206bc74d03c901ee03d854f189501ee1bc872b1896091c8e68b9701ae32ac173842d01b62d4c01b8f9300f61d2438e80f901f604ac0aa85d316f10b9e8e68cab085a036c01b82f305ea33342f1826704c630ac00880191f261d2438e80f9025601dc5bc40d785ce18e406b91cd1052)) (q (ReplayFast.packedGroup 6 0x348a990cd3f06ce3ce298dcd311e620da47ac52f18d823ffc17e90691f964bc4981ca8325e72b841518974a5e30bf446880b1255214947ec8095222a410c98e81fb00c6429c5d3c6c9045245ec92242fd85fa0fb498142fd812a026c1f783bb05fa1b3c2369179023e1494954930485fb0fbc1dd80d1012a02743608fff07a64c3c05e86d526364c741558229248a0bf4982820500ba3e5c0a882ff09b64bc4979901913de2a8c4f982df168d27be259849913dd0bf698e857b255241a40fd853b1c060bf417fc9c915c62a0c9358ada85fb48540ed87450ebe092c17e82ff263e29346ee8ba6949b187c3108a4ca63f2d144fc926b16954bd60dd931e9c073b446858edb1c064bd46e14ba7974e264a98fc1af036a251a98ec20b008e4aa298dc3ef01a2025404d86d50d9e0a6c10582011fb24c340e9931925be01747cb822904de0b2492253199a4245f298bcf191a7a0d8c79b4ba7967227cc5d38b46a62b3bcc768836f1a1549162d182249f973f2c9228d30a62734c4785836f1eb14c460958d74a61f1b243609303045204dc35181d525521814982801d19614c362a992a8a61715549545309a0e60fba983c56f06a9006e00d8017001a07bc7d08062a60b081410582ab25bd4c0e97493018b4608a297fcaa913720b7452d52fd835a06cc4a752fb80c23c0297ccdd719d60da46f852f7821609ca97ac36318594bce79b8f7506d234f2978cef31db60da46854a33822a044c5195179a52645e2977c84d10a60f544275043831e410a4dbc969035226da96cc5e325b14ba62e788d125d14bb67a18f0b1ea62e047ab52eb8ace4ba62b88204a5cf154495448d18daa1b2436986c120224aa428f85ce91430f6c1eb88a09187230c46883d511594ace29592b2a5bf1b5436486d30d824b7a79fc5a107253c8679f83631e414b9636a86d325c7020c04081a4a5c3016c1ac52dfa07207da88ac18d22294b7612b903125b7065c14a52d9a522115296bc01f02154b560cc82d6a5970a8496552d38db612c483652d1854612cc8d352cf85462e9a966c2a325813f0e24e813d1f8539e625a8e7922011f763ee878aa5971b6c0d480f50bea482a951c81d25454b2627491b0a2ff27c4516406f836a49e43fa881f0dc2044c8bf806f13e145ae2598e8c90ff097c8b5420985420822425c84b054221fa600d2790c3e30028a6c1d503a6075c8a652c780360d62962c1d304014b0e3c682d90f1d2e9e08a861f03661b8c16f882b21621e243ec881f174d05860d4816106054b0607a81b305be12ec41581618f121e2c392873302c1482e089862124154afe0c7846aa21f097c8875043833e0352104c1b524f2410c3708208a57b0ae43099198a5770ae495cc60d0cad4ade07a83271acd4ad60e2803f253d4ace29885cea0cb419483652b181ea482a957c145255b095c169518d8c2e4632955c1d303ae0a4a0b0c16102611f4e36486c10d4510e68c584390fa61f5a8a1c2c505ba04ec8a152a98ace1632953c02f03c247ba157c2af22ed32c62e48cb0a54b097c16952a38db617d431e52a19ace35bc1b18cdaa53f1b543698fb502154a7615c86032331071e0e391829f8f3f1c771529b828a40c294bc2ab03d24a5a207c6c90d9e103c30385eea53300fc085529784b60a4a94ac46b08ce047c1ac529386460c7c233406f80de373a948c1d7064617b429c47e5831e1f92897c2af225e4a3e0f488128413495c4f882091b9d4a3615a830aa0cf06d407a90672081471e8e387908fab1f5440e8640a51715247c9464383aa074c384463f8c861abc31f52898c3e190227bc6dd09ed4a1e16d86650bea1a3a27bc4b109ed498e236926308cd43667ac8f0b06c23cc23dad0b50f6a4362942c493032e11ba3dbc0a9022e1eda941c3771dbd4a0694083d713154a064b683db12f1403e33282c28d23403c348519d854646723dbc33f0c461eda93fc2df24453a9e75c8ea706c23a6a93ec6891eed485e68792170409059607a8164a4f70aac93b508d899a4232905d20b0c7949e637084fca4ef095c4064e2782420a62708ce27045a3842037c06f23c949d685d89f09cf339e483652738e52208c6e75271831a123a3dbc7b7076547ae0a491eb05a549be151829d14a149b6126903088bb117409a526b896a0b7c8d35269855609d2933c4cf08b1499614f8dcea48f044c15092471b9d498e08d841ea4c3359c6b783611afd497e0f4925d8556080a13fc11304fd496e2598b10a0ef1b9483b878ea4b32a9c4b58aa30dc2495e0da917ea4ab0c9c25c80f51ad1494e12682729f2b407c7ca525199d2372c1b78de6a49f0fb4838524d8c420a84320524b855607da924c0eb0349491e7e381348cff19fc3fe52459e620d8c78552438aca0d3a920c3a1104d48fe77e8b871c0d48f60a88149083d48b69168f92a47700bc8f78369009a078291cc6e1246f04d47e3863ca46b200c3a68b868e9f1d3c7c9523382420a5a6a4c36d1a9147e63a691f881af035c3a05231856a082a917c6c90d821a9a07ec03701f916be2d78744a45b471c3a04b878aca2e1a8a3c18f0b6d2d9e0d682df10551cd63ef878682f304f439a914682cf350478e83631e7505960b2817902cd05ee1e985b6826f1b243608b66826704dc0bd813282c306040b0522b86b202dc11d400180020cba914c96d14f2) (ReplayFast.packedGroup 6 0x40dc26381c10df60efc0ac905f1146025c04f829b0af64b9c44e88c310be1f5450582ef0cfd1f563718245186a1f524a0c3e5114328441228a8e877f056436088f520be217c1df88f502b21b0482f891c877f056436088f503f607fc14d83bf2122077243fc1d5240a21fc29c43bfa0d206cc360905f11461b8c4228097013e05542b3857b0daa1b4c36788d1261a163418d83f9124617141df83bb0a7614940e0903702ce48548bc816d02ea4cdc0d282291c063e4c0868fa1240a1d1c45082bd0efe208c17187290d1204d478f890d86c63cf247ac2b511e9240e87786db24e523d697381dd11ea056414d857b0556217c48182ef048a19fe0ac88a3055628b4310885f03fe0a6c2df930d261e2a0c554806b21de1b6c5b88d411a8619fc3904903836205644518a0b1406266c3718621022649945ec882305be1ca45108131231a03d450948f583fe15ec0ac88a305360aac987891d1222241c4a292fd0c420b7c5ec41dda5ce0772477c8c3127122ee45d8940918728541228aa091772a8c1228a189147250c5538245143d22863208dcf0c3e243242fc96b120609144ac41dd856a0772429cf0b1eb6217c429489d8d9e4a4c2b386d50da623442c685251f4645e42358353078e4602444cf0b1eb6217e1d08f4283bb07fc2b3815911a24c2c986858d07f214ec0ee884690b70214050485781ca113a010c0130042028242acd3126223ada429cf0b1eb6378c2a380fc909f00348ef484792461ff65078245150507767e58ddf0782349c0ee475d8bb230aa39bc8c31142228c1f088ba8d23214c42792ef109a215481188568d071b2436792848bab4a044b9898907aa25fa2cac3611ff515f6425829f108d0abe34187fc84633aa476083611d39084644e829d1111056604e869102b2084436086cf04620abc4c9885d12ea15f414d934c8afb25ac4a7926b132e26041f091e105b20aac96e8960846305649998599042202f42df87370b9e157c477894f132a25d442f895910b6257c4c9898b05de188427186e1035e02a41ed8ddd09fa15f43fa87f1103e1ecc3fe863d076217542ca873f0eba092c93591e1132e0b64118896091df0a6c99c4737842201cc96f815926664b9c4a7899304061b047ff829b12ea218442e896b24d6265c2dd8cb113020f848f082d912c2489412f903082b302740ac8691a6660844340c07500e6071436080cf01924d1c340850b099e1a7c0eb929f04e51a060e286d50da61b0406780c9268e4acc28590a70d3e4d120acc09d0d823ffc108933325ce01cc0ac8b8f04064d3496f41598d22084403285bf05360aac0ac868115b623b44778aa313e6293c97e8113026a42fc39082d90ed629c413f922524d91a0699985bf04220194348829b0556056411886810e6e0f8499689c88e6f2a3c4eb8a6714820b649a54681836a49e44f887fb134228b49618a2484631b2404a80cf044e4acc815933505a105669938a530226056455189f324fe2d1a0acc1130c420bb427181b522da48e439087250ed61ff43fa917120da1a0455489fb1442488c11881590e6d1a463608fff04222b844fc8b45266601d40398065154e486437281b511ea23cc97385990b5a1b3c99c820325be45f49a78a7520a20b645998691169616ec30b934119611a4625a8690a69f095c5a95219968a2a9c372829b16220aac1f0921914a14d3603a86cf012a033c9599318a697044c91153498aae16f29a3c5990daa1b4c06680cf019216f495985250aae429c9a2cfb5267e09ca9a1c6052683096c137533f8daa1b4c0739248a44b0534912533d852a07e414c533b811a491285fd32724462a8c54783e1217d4ce646885cf0ae2080a99bc0370066359a99ac1d701d63e7a999c21123d7025406792b3019203348f553318a5a14cc2e751eb845247ac0ea8f9ea65f1b8c18152b3863e4aca8f5c6d50d921b4c11491eb24894ba6072810aa4b3185c35242118d823ffc108427d822609f24d2c2db1349084610892592086166436792e925ce4cbc236835326094cbe10892e7040a1b241139259222a0b543609071013a2e3498d8adb13922ad45708975265b2a0c530932b85b24b4292cc211013a16641e992e90b920fb41dd831b0416081414d81e3055649642dd8fcd1f2a2b6c5708975150628d43729256a4b316f4529855924b23e5456d89c924d62b8a991d3230925294e5168a53134249ac52752b386424acc994c0b107954c9e37086e315451f5630f87d523154c962a78c2c97b31b8c5ec53238922105426f531f815a018a98ec6c905a64912978c04d1e5149be8e2899512be0a7c4b551c5a4de47120f0c02f03c2076217fc05d25bd07766988f0b1eb63d0c7ae802f0b220e847c98745200207747734211a5e2084498282fd80c20812108d2f10d823ffc17e8095013a41c404d930f2552149498e829b04220bfa98ec31f0d9e080498c806125bd0846954853b05fa41a46ef81db0e8a1d7c05e86c120e24c3c04e930d25e223441e090010422092c88a85250af64c7498f82ab0dc60c7c04a809d0d9208a45d39245214e0b4c1a9824d149a1904411881d0e061dac991899304fe293a991c3e120aa4c8658984b513ad08467858f5b1e863d7410883a10d0e25547ab842309bd4bc63608fff05fa0274838930f25e2082c14d82ff26374c6c990837106ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1524794490383ae25ca2f6c5ed1205214e0198cd48e6f151c6ea406f8d921b0403786a30c1a253411482390c86380c18e831f0b8e17346108ddf040a033c838873721b2214a596ce4b1c820d847354a25873a0e9c71e494d929a01bc8f5494d8d821b3c95d806f261d219e4a68866936f275c1ea89de9293127457748df95c20a7c51a48c982762d3a456cea706d60d9474b48a98542482a452caf3095e275a449d00513e5219e97a89b68c7f1b8c31f830690b306ec0d98858842306cc0d6894882b3056410848639af210ac6b4484b827a1274644406f813a01ba2bec54f01f910e614f82a312b905662be82a3109501be0ac80af0c8617342e5806f07de033c06885bb1f9a026c04a822718561c2494f81eb25f6289421c886185721a46306827488730fbc36792e710c610e445a887310c2232492a88de88730c8c24a84c525263e54433884d114e22a445283fd209e03d421c406f82b2190c2e685cb0d823ffc037807300ea452434885bb1f9a02541138a250e121cdc0fc81fd1cba3adc77390d905f6224a348c06f019a056405786c10a16133c95a869f044e09d40fc870880df16640ac85cd1842190c2e5822b017a1b243678ff1222a410c2dd8fcd01360254113902b0e1207a40f592fb144a0c8c01385350e6e124c23782630d222cb430b826f05360ae40fd9217116e22b40378880965b136497643bf949e0a744c941598d821b3c95d85bb077e033c0ac47bda1ca1c020acc1590b3202f497585cf07764b9c982800d008a1d8c67c901f20bd0efe04e86c10d9e4aec1df468181c6042a1dfd2b30f7a026c2dd83bf0d823ffc973876320c2019434090508f7b1b3c15592ab16590efe04d85bb02b24acc3608fff25ce1d8c83080650d021ef41df8b8f16591ef64a692e705360aac829894d05361c0481187bd1cd639046d18e5d0a820dac1d280fca0a72d145278993264e044c829506182b202f49828205008a01846878cf920bf368c9538e6a8f7b1b8c3de5051954e2a8c4b5917f209b2a3c54183e115451ad635a82c6a047408c5a2925b13f1408e3c5870320aa2d12802cb2f09722c2a4a6d2f5036606b44a648e181de1152465c21722b121d610b825f2089218e43188b710ea232c95b88e09fbf1b240a4933f05ad3cf613182729c4b085c1144e0f84720802512c6c90d9e00a4512860504c209cc07285ee9c071b2436086a3026e18148104ddf8d921b04973930d0d451df6419877d219537760a59322842308444314c35896213ea369c5a1076e0e3a044c6d50da6168c112933b011206925ecc4c90d411cae26390368c7f1cac31f4ba7809e079a596c6d50d921b4c36082ab26862894787903924b929d62908988932b12ec841491d8db63f7a488c0f3026121fe0c785089017133c35247fd8c420a845ec857b02260a8461a472790fe244238fc71f10151c5601c80a0846b12f425384b916590436712822d1c1d030e06183d3021a05643608a7520be424445d41dd8032230a0c4c113106e373c0f18823046a0812061c10d02b21b0453a905f117641ec48e8a7502b20434360905f1176070442f8845012e027c0ee86c9132a2e9c14d82ab044e21fc8ac86c120be228c31085bf18021b6c3fe81b100d643bc39087270e2a030c0c480a52362281248eca7502b20434360905f1176217c45181dd0d82417c4a281c1108a025c04f86c9132a0a6c1558ba7044e45644888113123a244c16d8c35a35e42ec9114ba7932a0aac36a86d3045207549228145174e00a47f4820525d625825cfcb9f153530ae36486c1099e4962482c1b303522412600caa9048a28825cfc245142529d60ac81dd109e174c98249898b3216f24afc1b924f10abe136826f0c0e042a146c20b025f080c02a88c2821b1b04946895f03ba05641578989171e217c0da884509e61b5436986cf0416080c1df806500724c6404b8083010225040e49279034a1fd4086828d0e4a04bc529c0f304d926260ee82af02b221144c4809f012e2652512c59913e316ec29c4995971e1b3c98c83be93130abc0ac885f12be13cc0ee81c90d9e0efc6908b8f108a4c1428b803900524b94086891d0dc20a8c4ca43bf8416080c02a92de855f056442f895f03ba0abc4a082ab131221fa157c2ab13e20a6c0ac885f036a257c42286e109c6077436486c10b7e244417686211312210c48e82af124e0f5c49785c50b920efc11385bb22b214e448986050d4a413424a900512790efe3648137077d0abe0da86e109c6251449392d309622e7c3f882af234d27c615589f102b207744af885f10fe25044c4487f90fe28b24f8c2ab02b207744af829b10be1b844888113132b06d4427930500ca241c493916d096641924c4c6e124ea495a4b9d33f0051258636a86d305fe41840fb495f82b21b0494688a292871b84600490381de107a0eec6c1251a077242dc85b04511c4e12b92db05a519fe310829f17b108d639491fa83bb07742b3857b02b216fc36788a310be1634973813712061ff40d8806b0cfe3484461820103c6011c1518a0b151e02941f180c30e261d6c11a820d045119fe8e287fd0cfe09143718fc91405240e2b3858d02b2217c45181dd008e0a8c48e48f5809e490a461c03900ed2276371891c90ff091450147d586a6018a33fcaa9120628b21dfc87f0451077647a81dd0d82) (ReplayFast.packedGroup 6 0xe1cc84e909ca138c001838125ca1eb21c3c4e909ca01fc2cb838687d708ac8f4437f817a0faa0efc0fd06d60dc462691b516e103f666380fd0ab20dfc660855503be32ea25fc6e90a09077e1b884bf03be1f0c6518423087631ec65a839d0f8b4d043f3903a8f87444c5b841df80820cdc21181df177512fe1b88365217a108c5dd87c303bf100c25f87d108921d2c0ef8b988f87147428f87f7217a328c2068b7123aa318a25fc4bf1969077e01981de897f0ea425f437f81fa331c29d851f0f8601045dd837f09d2138c1f483eb07520e7405e8cb518f6021c3fb91d70142132c65184c702ea2cbc2178b988f87156466047bf8032042a2c0c4c71fc9145627484e307d60dfe3e181da81fb03f4626417189d2139427183e90f7e1f147d9880906fe14542c040fd998e03f40b8535589d2138c1d383e882e305c41d28cb4a6a742e41968431178105c60b89351a60e2eea07ec0fd177508563d08fb10f5e1e441c08003065d03f6663817101fa0e6429d80370f2e148428f91d9086e08549a640fd8a7603f29a6cb9123ae2e529a5c74b122d08562118431196a328c10a8c7aa5cb1f041f4503b89ca138c9a8479788560cc43cb840389ca139c2eb840282e305c45a8cc4d104f0dac65d47cb819a3e5a25fc4e509ce175c21384bf0f96100a25fc4e509c61a1c21384be8f37021c014417182e23132382c085005105c62a885250a46148429d851d09c20db41af9347269a2dc46318b51177645bc02b8037104e328c972879b06661c142118431173240ec65a803b01ca120401480b5034a05c4974479b8a3a4b9402b8b510a4a148c27284e109c61e443cd8fb30e964d0463d83c316fe2e6401d80e50052023c1c581a51606071403b482789ca139c21585d72696209a9a8c687097d4d362a88cc0a6971e5c2015347874e33029a2c081010e1e929a0c4e909ca16441bf434789d2139c1a3533f8f2e101299dc423066d101627284e701b610123f3cfb30fcd4ce607280288f871f0c3a2530789d2138c98342538bb6094a999c6eb06154cb62a78f928cbb0ed48dd4519805e028405e865c84a31d2c8f7400984f2076400487410a32094283bc1bb20ed4c8e17a862b0dad2df60488b7ca37701848dd4f899f1207da8ddc57706b13616318846c9ae715348dd4d6b9b0a35ac1cf8d72a62317a42f286d6a61f15643b15307a1721e563ca83e891fb06a40d588fc8f2b1f0c3ca53058bbe177436b4c2781fe041482b484b85be212a611cc271846069297ec6270c4a14e297dc307030e1e24392914aa5ef06dc14e911121dd27c62dc89f09ffb1bbc15b8ffc818f06dc06352f59d7a3b142158e9ca0ff133c28246538c52194a063d07f018d1c7e38f80faa317045430f86e3060e1e2439287d9103e3b8c8c5842f0c7945de3779176a29706c48a54c998c163262350c6e70d414bbe1518700a5d712ac3ff52e588ca4b6e02f835aa5a718a423652c79f96405498d52c3973e24d295bc5730dad4ad6808858ca56715b4100490d9e3e24346a152a7971a09042e69306a53f1bb428452978bd600a482b805504814a160e9824298bf116462f8450a50306dc18240c5a0fe03127ebc0331f263f5c07b527f840249e62b6858ca4eb14a42c652738a5a4b1a936c52925c1499613a826d0bc6098a02dc35b00b61e9292ec043066d0e3e2d2838ea4b713543545257a40a08a23dec1bb0f79495637685b6a383153c21680db2381002e00581d88707013429e856106d20e0a8fdc31f23f5490e04891ff22f600a24fdc2db13f548e636e8aa89d572d045a384a913e53a9e21b8df895bf2b7c54082df138d22b675388ad1d420d7c7554bcf8a9a2f3a0f2c5a303c934ee2a78d3aa03f05d480f4d0d8dd2343239bc5ad0e6d24160d88904a4671bac94652198c5e4a5a13fc2a104fd443e33c910ea15b170c856508d8cda42328adc635246516862d0915a88eb139423a447789d211da1ddc3bb1e01485e56d8ad9093a2722909c69f04e947ee2b78538a3d70e7474c51df838a142a8e2c3a5073638f28c6ce411cba0d7c72550e5951e299c16c89d6964316841c743dba1ca2c841ed8ae8a303023416480eb02a521d643a9020a2ff15f46e1516d80ae3c02881cd9f1bf238fa872cb21161542fe1f08b449dbb0d7c1b58edc96430f841ea8b20a17715648da50838ade0f048a45065832e123a830c4a709662ca282fc08f0912054a4dbc9b7139127be3aa904d0ffe2b6a449c89313de2292829c257208907962b881e482c303d40b04f818ade0eec2e74ba983662ea26efc0131bbd39260ea82289bf3245c2a78037220537a613a868104dd36ae13a828504e534b62a18f80918f231c1cc83a71a5934ee2a385411bf134562a185490a9e3c9266fcde90742376266ccdab0a9a153c72441378b7604da66acd1519aa33642158cde9a2b345421b842d1a75345668f842f1a2941462ec85faa047390473784371aa9407e01f843f25d140166cd92131b313a5e2eb85fa9c9f392c720836319f130ae6158e5c9c07393c1d78e569bbf00940eb92f681a7012c06948c985b223226bcc8ed07c223123aaca830eaa2b6a680ce9b1a020dbc75c43d787ae2b02686c4cf0a1532266448d0d1a0e0dac6844c8999120dc41b78ece99133b541b68eea985733e41b68e4092e71b0436792b8929b)) (q (ReplayFast.packedGroup 6 0x476216bc0030ab605c662680030aae33042a983a7104e2ad207ec00309c60f4c16b80fd0ab605c423e83c10a0a460c56d40fd80060f4c16b85e10d9e4a4c2e285c901fa14e20b8c0030ab6154c20b8171189a209c3d69341260e2ec23d6c7ad0f824d520b8c4170006154c2ab855b190a31646658bc706d605c220bc0030aae156c196cac3190a0e6462c42d78d9e4d4c23583c1110903f61e9884120e24244010400387a6331c07e800325ae0b5c49889390a0a16dc26284c3031e0644495883f065a0cd43d283cb19761b3c2e485c513120c7c23588f1233e105c445889f0a7120fe49582d707a624e42db81930322063c96b8505098641c449880fd09c220f45c888bf117a40ea41ec83f107a40ee4bd862d0d9e32c420b846a8c5b31ac36b87a50c5a0e2429c4b9185ae0f4c49c92d70a0a130c1f18acc92570b5c96b83d312721414261907109d22e444958c7f95ca0f8c55d4b9185ae0f4c49c85b703264b5c28284c3098a4244498850d01fa331c27484e118fe18a48cc829b257e11fc36b8989066a23c4274897915d62a2496089cc91e3331c07e92d705ae0f4c49c8505172211f4478906f26b131fe59285f516452b0e1ce83a7187d24e61e992d705ae24c435f8aff12721ba43768003198e13a463f8b19158632ec8c1916f111531fe1e992d705ae24c435f903b15ff130c8018aed831e141a49cc3d301fa4b5c49886bf252625ec16b86ed127125ee294852d06a221b249cc58d269924c616b84e7127224c43768b3c926313a42738b1b05ae4b5c1e98505098641c4273897b12622bb24bdc2d707a616dc0c892d70a0a130c262909120e2143407e8cc709ce2bfc19a88f1079a1e942e285bd11de25ec5c8cb9118fe30fa4bdc18502fe139c54589d112f60b7c868910513292bfe16b83d325ae141426284e7167d24e616b92d701fa331c27484e707a62bfc49c85f526b614142db84c503222c7419687a4a6b7331c49c82d709ce1ba49ad432d865a23c249cc2d725ae139c1e9935d0986141c0e28afd09ce24e41f18ad29273139c49c535d89ce2c9a57fc63905ae4b5c66384e707a61b042829071098a130c57f893126b717d459f432d88460cec021832d196a11f49accb99085e328a9a3c14b005123c6626842b0862328c23e8cb485af03f427484e305ae2afc4789183236a318c1b38b709717105c9a348f1971623c29a3c62d25292e2e0018b8a91e3138c27482d7157e03f41ac914911e10b5e27182d715b521b665883c9079e0e240cf8d850a710b5e16b92d7158e103407e886d066a460e626835f18c521b616b92d7158e105c206832301fa138c1a8918307120cd429c886d1181460e56382d725ae103407e8335269a0f4c1e68ac706a20b5c23180fd189a0db45b8919f0f4a064405884e30b1a300c8c188baa33f1b0495481ff0cad32b62b591d511150b5e16b8ac6971715ac65d48f1801a1d8c445cc4d06da2dc2442c197033e32b424942d7a5ae0f4c9a982d70d9e1b241e0919f08d521b646c832718990b5e1e9935305ae4b5c0cf87a50716046c1a9831f09c621040148adb0136349a420c4e30f251f0e9a38c4c85af0f4c9a98351063e4b5c07e84e308d61b1c31693570f4a0e2429c88ab269a0f4c9a9835101fa11ac316903d25ae0e2c1c486c726ae18a4368831f1fc2000c66384e30a2a004c46088f1110a1d8c1f1884105ae051c242844f11b21f0c5c542d783ae13840bf84e3034a0b5c0de81c3111621b444b82d90cfd4d5e0cc83c309254d4e2348467033e1b3c1e75351a55232ea7e4c2a11f912cde27384e5166d2be61f18af8a57f495431492bea18f431c1814b07a20a0c0a4bec97d07c623fa49fcb0707c624fa83fc6e920fd4b5e89892d725ca1b0437680fd09d213941e9934d0b1a15ac1e78b1ea69b000c65d52e5a2620f4c2729071127b2b6449e83e316094b5e27484e5163e2b6458280b107c624f28ecc335189944c627184e516812e56058893b07c62c0a5c5cb8b188e10dc5ca4b8b88562e2a892c19f08dd2e2e2178b8aa1930f241e586c9224942a6245848d0d9244c281dc0fd06693f060a890a89af349347e0827e960322ac42083e311812bfe57f8b010bea2bb263fc39d18b12e461d2842b073210dc63f8b91203e31da561cac30bea2b12341c683079131ae33886750a712f062a684270d163a5a5dbcc6b06be31525c1c0b1079d1e5e2a58796958f139c2718b3892632b1c1f1893096f7023c1ca48098d9e0f0423747e786da2dea3e1c7c30a2a3e8c085846f01c615ac2f785388f87004c012810a8f2b003c96b47939af222aa28ac5690c5a14e21c0c041010e0282001c0030a2a0e04626451586d60e9c9a8421589d2139410a40038702000a1f4c6ed0a090e0607e8fcc83bf077c651437f8b361674245432f85be4322196c435173109462ce853883bf100c3e882511775000e0ef8c4d1982331c29f800318f60cb41d28087065e0dfc21b853f000631ec043832f0b3a32d48eb934d176e00fc0ba80a1017a14521bfc37f23b22f021bfc59d23ae47645db432f8a7e13a4271842b0f2e100c0158037006a1f245e08b830f8205d41bf80a0865b331c0018c7b0b3a0cbc01b853f09d2138c1f487c10f260cb49a9842b23ae2eda197ccc70a7e13a4271832e800714fc27484e30732000c197c795065d) (ReplayFast.packedGroup 6 0xcbc19384e315b505ee399815e81fb03f435f83c125260f4c19383c502f61b04271897b0f2614e41c487a50162349c56d43c189ce138c59c832789ce0c9c57e83c501fa1ba435e800307a60f0426191330a0e0e240c69349091e110431643c181fa1ba4376817b0006186c2ad800318621f0a193c3c501fa1ba4376817b0d7e000c1e98aff0c360cbc570800302f603f437486ed07a60f1435f8aff0c360cbc6188c3d0de217c435b818502fe1acc1e383271fca18b42434327865e000c2a98c310be21adc0c2817f0d6612542638487082e11f47f083c1159e29f419389c0890f26f453c8ab912da21e4556432785be0c9a1e3c00302f603f437486ed07a60f1435f8aff0c361bc419780030aa630c461e9229082e18b423e84c71fc20f04518829f14f90f168988b3709ca2b6407e86e9078a18e40bd86bf00060f4c197861b078e460c5a883510b190f1e220844715da11aa1e2c0fd226213943768b428717071428343278d1e4314997417b81fa0e2c376817b00061484294858d064e0f1461e8b50878b139456c438b89c605ec27283d301fa1b0456b852f16060f8c49d80b10fee1e920bdc0030bc203f436086bd07a60e2c0bd832710ee0f1407e86bd000617840bd848f032e1afc27384e308d62bea1e2c0fd07a61af400185e102f60f0e247818d0a0d0c9e303800282f7000c303817b064e2b1a1c5c3c926ae1e92193c17b01fa000c34d84950d82061435984e707a61bc4263832722aa0f3c05888ef167e2a844f482df169d0c9e07e80030a0605ec2f085290d8a1b0435e84e107a64d5c3d2848525b606920bdc0fd00061a6c2f085370a6a148429486c10d7a1afc1e9817b26ae1e941c58c3d1fc211ac7d183270dda131c8e4858d16a22b341e0c003187a2d4466083c7074e3132193c003187a1a6c26f8155005617842f185d109ce04146098ca3189a2e6406c842d080e1c6407d417ba24a0f3a07ec00307a603f40bd883d064e0f0c2f085dd07820f14442846a878b000c29084e509c2138c5948ad7088e18043e08b510af64d421e0c0030786178441e84e107a61f041e093528787000c1e1832f02f603f4271861915950f0e1e9883d0786121c0bd84e109c61e4c1e2448786460c8418f8682878b32c44bd886d18d614e41c487a50346219436b43c3864e20f40bd80fd0006139427084e307a623a459488e7087a111c9a9835115ae2d441978cb10a720f0c36386d10c524ad21e1c46b033e06843d285a50dad0c9e0bd84e509c60c9c5a0432f8006156c1e14327907a05ec07e800309c60f4c19390a921920c8c2f0840d08c60d4446c8acb065e121c3d2432f800617148fd832f0787154c5a84327907a05ec07e800309c2138c193819903460f141e19305090e1b1c318848f081a236441d8af0864f0e2441e817b0006138c1e9832710121b1c36485df0f260c8400184e30a72090c2ad8553104e22aa404c4e1000620f440483d3064e0e24190817b01fa138c45e88b90a72156c44f862d15e122e60bd80fd09c6004c29288b8917b1384001883d10120f4c193817b01fa138c2ab8243002622e646c8763113d20262f0848f032e066c4049304913f20f40bd800309c2138c206848f032e066c4049305113e155c2a9862d11572d44559489f907a0f4c1938389064205ec27187930a71224663585390712124241ecac702f742ac0bd883d09862cda41ec4e701fa2c9c0bdc17b017a42ac272883d098624f241ec83d01fa2b3241ec17b215603f41f18af307c602f400184e50d660f4c21e844709863f8495f8b5112fa24fc51e857b1f9105ee855800309ca0f4c0bd843d088e130c7f0850d20e2243c47f891912420a745a8888b03fe30920bdc0fd0006139427083d30b6e41c40c78191032624cc41e855b0aa62d4448f40fd82f603f4563483f82a219e4169417b81fa108c001817b187a0f4c86b80030be21adc0c2817f0d66139c2868505098a20fc53f89c312e22b5443cc2df0f5920fe8c18cad16a10b5e2b591d482f703f427284e707a62b44838893701fa13942738af881fb138c27282d702f62b5c16b80fd02f613942718b9482f703f40c8817a8fcf20fc3f38c5485af03f40c883d30b6e0b5a1e3cab9145e25b44de92cb156d0b5e07e81a309c2000c1e393050162138c1e9848710ca0f241908b0105ae21b241dc32100060f4c41d886c90ef000c65a83a5189a156c7c248658d8e118c9ab44878162068c0cf84e107a61b5c243831f06a20f0c2718b0118d6105c6938ab2890f11bc24383c8878f03f40cf86cf078e11b2420c3bf154520fe1b5837116c920ee121855b0c5b18b441d482789c218b441386d7090620ee62883a71991209e5a683a716a91eb625d912b132918b61d283a918b10cbe2ad833b002614e2193c5c906a20f3a128cbb706d60d9461d40fd81fa4b92121c3210aae094207ec4230006138427183d301fa1e941e7832107120d4416b83350c5a1eb466087c10a7240f40e98243064e2f6c5e5832f10f208b45f9432f8a0a11f495f9024864f1adc0bf84e307a60c9c1d288ab0a1a14148389091098a21dc448883b10ca22e4122832e8f834c142f088268f5b03f416b862d074e1eb2316c3d3079e0d443d283890642000c27084e30f82231429c862d104f17740d0846a8f830c842f0847d0a72141446047ad8846))) (q (q (ReplayFast.packedGroup 6 0x196a483c5990b3e41f2480d2ff120226b416f8a7692030b644fd48ff82ea3f9246cd1371e7e2362478c907048a266a474c13d16091176311811508ba4282473c3a11d5923662d9823c91ab086c1144879823621e21c6c0b50719228668a8d3b1ba614f46e846098bfe182429c48178dd62dba3efc8a1124d1c160ea8057063e00e438245fb902e17ea3b6c7df0ed9233e23e8454919b377426d47cd8a5e1f32460ceb7074e3b0a45fcdff045a386245eceb907323aca45cc5410ac644d2455c57d1b6d227e04b8794912b0214114438d871a1e92447c69f2691222e37686290cb52216057824090f318a423548758dda493a436c6351c4d1f3610d8f82869b1f341a644838b4a120c1ca481996fa40741c8408b81160ee41c848058a5214842c6438f89060e3a33cc44924b917665b083b50ec6003400791f506b1164e1da835885cf07a4120427b8cf24ab20e8c13b05ba058a0bcc4a902f1044614e90fc80133d640ff8eb6800b001460891cd194200246598c3702222e5c1348bb9198a2f042a681cd98de2062088cbb9000a30448e68ca1001232cc2148c3702b6036c01980fb1faa1d1c8d64009986e21b466280051822473465082e71896073465f868902222e5c5dc85d7085e00220e6c2e71872312a088d20f0a4241ba004c54d006620142fd4005977209341738c4b039a002400291cf04e5001661b8be7057e0b9c625831d00e21b3417986c517c6112465f8335022215242c991cf0a3a14942aa845f198a32e42ec86890ac6223c0024009801232cc0c986c50a1230dc0e68be7057e093403882f303360bd417b82f1172e09cc136817702b617c414d89a3133a26ac4cc827b03761b9411682b9060e2d744d7400985ce312c2268009005e03cc65981930d8a142461b81cd17ce0afc12680710d9a0bcc17b82f1198a09bc352868b0536281c52e8a7312c608b437287b6801332cc0c986c50a1230dc0e68be7057e01c40d086cd05e6068c0cd8009184609ac66286a50bb21f8c2a6868b0e8e29cc408877f0bf612bc17141cd986e0b9c62582f305ee47fc63c81cd00662e5c1139205197e147c2a481db0e8a40048378cb30d1a3efa0e6c2f705e647fc63c8227197e164418c8c37049a0b9c6258071039a15240e88f9319661d2c4368cc504e6176439e856323ba32e2436c2e7239e312a173cbb910ea304461b886d006e0b9c65f832500e206840d181930336083c1138be7057e00241358c2290db21b466248778aa216f2436cbb9186e0b9c65f822717ce21d460885d9006e153c3f182bf0e821d1c3b28faf1022328480b8c790b3a479c8eb886d240632ca43ac32500f50b9e17382f705e647fc63c83a10b221c345dc486d885610c4650847d196521a627790f08fc3179c13147b98a4216f209bc13710e911ee1bb8667027e42d423d87e102fa1ee41d8486582760b74880485188b2417422a473b80764ce22dac591073a16d2176c2ed02261cea41ec19705a520ee36f813d09522d3a23dc4fb221611ea413c3a11f55202637782b706151f9e33992a48faf15041b78bdc8f87183432c47c18c56196a3dbc1330f3706cc888425381ba094a3c9c54303b51c662ce83948d6f06cc8c546b39daa3b3c1b28eca8d5f16242c585388d5b1b1c16946838a5a14942c6462d8a82152c7be460f9d3a3af42168d588a6714cc29285bc8c0314c429185bc8bbb149c28f858c8b030754942453785ea046492485038c560a52270c6e3022a3f1c944448f9b023c742168f6e890f06cc0db890088f3170c3db445f93e21a8a20bc9cf15ee12d457843fd8a9a201474b43c7808e3b1475e842b085e3a748378d58878b036c21785d708110f0e02080a081af035c7c9432f828e07042638176865b063c18843278c52119a128c6af0d5a0ff422f84790fbe1f5a0c2c60f0c0214e20bfc2f70b961b5a0b8c1af20f103f62b583548007094400183d301fa05fc0b884870ab6141c282818d0dda105c2f084410c3505c607e800304a205fc2618c3c81fb03f427484e5065e05c455e417f89d203f42728b1e82e305c41e982510b020cbc07e80030d6e13a40c2817f0d66139c1938529078e26fc1e98251090e143407e80030be21adc274818502fe1acc196840d15762b1453d887912dd0cb607e84e909ce2c6a193c3d304a21604243850d01fa000c35b84e9030a05fc35984e7064e177c2f0832d152a27741e284c307850f1658e8b170be2140a196c0fd17150c9e1e98251090e143407e80030be21adc274818502fe1acc27383c503820f1c19388cf11aa21a44288895081a21e4466432787a6139c359817f030a13a435b800301fa09441e38323078a06342438c6b0a720cb4261840d064e18b457344878dd21314282432d87a6139c359817f030a13a435b800301fa09441e383c5032614342f884e10c361bb4282847d090e123c19685990dae18a458b8a95163a140e43c8986891f2a24575897910f22b92243c251038203f427489de878f0f140e0818d0a1a17c41e384170986186c95f8b17152a2c744c3887913b9105e24786bd0a090f1e2628fbc878b16dc28392550d36130c30d414f829e4d1a1e0c0390f35094627184e901fa2afc19782511f990cbe07e888b16a245bc8c1432798d6090c24842518006154c2ad851d01fa13a42718abf04a245243f340fd81fa) (ReplayFast.packedGroup 6 0xdc99687410e9a29ec13b91851dce0c2c0ac4253803a005407d807705360c8472983ff04a50d0e41e80fa868303ec00a88b5003a01dc011831d863a0c7c1a1835f06810d0e011831f116a03ec18e8f3906d60d0606790d8862743641af836b1e71094e1908ee083cf139c272840a804711cc01181e70846009c0e3c1752531008e23981e714ee0c7401181c71e39008e0f38a77063a373499b847308460c8478280fb0a6a148c01180150a923e4c3a2900104a6186c33e85b51e16033c81480a084a70c741908f0506463c4c6e681e7266e29dc18982530916176c73e82670c1e1da47684253863a0c7c77e80fb0aca15843e841e7863a094c78f8409049a373423988b501f614d40f385490a863c7478d8341089607f48128e0704d6191474e829304f2220a1a0c31d03964cdc6b383410e8246b21a0c323063a3c4c06e85db06423c1418f8efd06261f1c20383430dea01fc1138e2083cf0c8c18e8f13081203742ed8dcd03960c84782831f1dfa22d418981e7266e3e4c3a087c70b1e101c1a0834306fa1cfa0f3c31d04a63c7c1918f130812176c6e681cb06423c1418f8efd08e622d407d85350626112c39e8e9d1da2079c0fe8f1b0ac2076c3a08e410e7e0c2c2c890251e39079e6e68e0723f2079a129c31d0812373445a854d0e7a3a740ed8323063a3c4c2ed80fb0e821d1c3b0881104a615fc13c87d19e3607f4703473d863a0c7c77e80fb003a005403b81ff1e360d940678f0a88130c7418988b5063e3bf41908f0506463c4c6e68e7d0fa23c7c2048d6706460c7478985d70a9a099474e873d039a17e239ec31d0c7218ec7ec8f1a8813175c2a681cb00662dfc06d87410e961f1c203840906820d0c39e837d86fa1bd23e8c267063a3b4474e80fb003a005443980768ed30c2c720448b839615242c891891f25079e027856503ce09e41348e7c88e7005400e80fb00ee22d407d831d063e11cc6e68dd706be033c6f14473908a22d418e8321064621347828f1308e62204245844f08a209a473e8ed10b1e176c06e87d10ed21d2c12a81db057e152471082271e39122e190832311ae21bc89c89ad0916238c0c686bd0a1221aa440c323063a3c4c21384291e3e359c1358f9b1da221ce72083ffa30a0ffa426c0fb063e0c8c2a780371f261d243cc884d0666109479a835f019e3d4a426c0fb06420e7c1d280cf1e85211645a80fb063a0c7c78c8f3706be3d5c41ec0cf01f6007400a80768c03230474e42478dba3f0a0e3c69f0c0103ee18f831d116a3e547e582471fb203ec1fc83f3038e277442240fb863e0c7445a8f951fb203ec8c7889b048e3b4417d82b91d3914c636e8e788a5701bc83e40fb81f622d2185c2fb11361bbc18543ff85f6226a07dc83d063a0c7c7ca81fb063a0c7c90a854f07fe03ec7ca85230a5614c46818f930e8e1dd442686390b19213612388a7054914c618e831f242a153c1ff80fb1f2a091c1b18ea91f263f643a386390eea213415240fb863e0c747ca824701f60d8c44040fb863a0c7c90a854f07fe03ec7ca824719fa14c40fd88731a06229e17d8d0a8a630c8c69c80dd0bb60c84695831f1a46072c298831319de3e4c02787410dea1d343b0807f170e0954679822b057a481207dc31d063e485419088a706c634ac1918d39063e0c747ca852b006e03ec13382651a8633542eb89551ae60e8431c831b02cd03ee01b854f0646229c1b18d39063e0c747ca85311f261d1c40880fb04d2350c685842b0bae3a5c41c867d10ee059a07dc0370a9e229c1b18d031f261d243cc871d064234ac1918d3904ee009c29a82631f820c7418f8cdb206a470406d8333053a03ec1cf83a11136055498b81670dee484c26d48a7863e0c747ca8247110320f40fd8ea910e6213617d8eda907b0c7c18e8f951fb20ae4100440184ae0a4c14886c710790ffe018803719d5091e6d18cf9063a0c7c7278e410062392c02683231cce153c4268e2f173a3554440827716c6229c1238e6f085637e2123c31d1c82153c1918e671bf23e4c13483ff08021d041238e2a91032204439829d17e1213618e8e410a9e33e418f8e4f1c9601341918e6705360ae415582b51e5237e445b888111362134215842d0dc606dc9054ac58a8e486a561cd171a560e846a04abf9bea2af62a58bdc957739042be8da2956739041d08e52952b1b1c35e865694ff1b9c95c4a7b8aca2e9a53bc31d064629ce8278f1f1b0610b47b84a5d8d8e1a8a46dc6170d5121ce4399173113521ce44d88db10e628c615a902683a320cc3f9872f03a1236e0aa88da86230634188430d837e0c32503c3a11e89236e0118015014121be1908323170921ae43584bb096a236a435c86b095a21ba4fdc25704dd11ee24c847a93bb17344ee46b1867e1ac485249dd863e0c8405d83d09387065c0c78176937f3dac78c842b1ef126be0c68508935b051c89c49ab86d23bfa4d1c0bb1f0d26760a080ff02ed1dce0da891d0ee609fa4ccc4bb13a9261e156927692fb44dc780824092f71a7434b86d69257155c4954979a622107a4b7c2570531258e7858f5d086e35d249fc5730c52475249ec1c524a924ee3fb8939800a324249bc5990b361b5a499c5e104e524c628e8c0a9257408429c859f047d24864f28a9b165e49ac59a491f8d261a5c22c49198d321a7422c490f8dce)) (q (ReplayFast.packedGroup 6 0x19261ae84ed0c92273c2578948939f274c24b89ce86bb0d744f6cc0918f90d7660484eb09e20e6c1cf83ef166e27b2025c04b009a0d7259bcc39188527b64f683a9074631ca4f6cc8707363272324c4eb09da19244f189d5093e27b2324c4eb09da30643248af096530bcc27586e90cde15ba3fec1b30ff926c626291de934b1b3c36085c90b8a0cb658f8656862326944d8429585520c4438982950d7a0cb2590c4b120ed2c7e30886030a7117ee2a78037085617ea58ecba104c52c5e2f88270960318a432b473589521cd213dc05f1a6905460a8827a95ff1bac92c45a5a3ce0e542d286a695f718ac53f4af9817200a20c3c18702692bb64f8821f16d214e2575c09f012e22da573d23d20611cd609e90130e6a2d9a572c3a70af914b6296856d0ad6018c01447518cda1a8a005c1cb0015161e2618509031e400a2c2c56d03a6154c3258fcf260a169c29c450f8b0e143c2c2456f8ade4ada1a7c565009e08b41a78751170d005600a9242925700544954609802a18224f8c01513e12b5e00a913a8f9b00543e6473b802a1cea357c0150d5d061600a8184878300541e0445f802a117a448c01511212b5600a8c6a8a2b005428a414f802a053a568c015252d050e00a8142958f005497e4a7b802a309a53bc015215d240e00a890293bb0054912401b802a006a4d6c0152631265600a933492c30054658491d802a3c3a47bc015225102ae00a80aa91e7005488448ed802a45f237ec0150df923ae00a902091cb005488b48e3802a429a46ec0151f051aae00a86aa905b005441648d7802a3fd2469c0151fa1231e00a8d36918b00547dc48c1802a3e8245bc0151f4522d600a8f9e805300540144539802a14e2453c5b310322c847f7419b83ae074c15680fa82b3066c0ac48438a42210a298c1af0a6121ae36f886a838f0b7c0e3483b85be20ea44dc66d17b1121e042931c837706ec24348998dca48e21c6c5c50719000e0018b92912f000c5fd488d80063102443c0031935220e0018c969103000c607487b8006307a439c00317c121c60018bb290bb000c63848598006323a426c0031925212600a822b06ea415a0c4c2a10311210e29492d8906b0c9446347bd87b62b6a3ddc1a913291ede36f92868d630a8c911464989724182321c1a9123915c62b889608b030a8487744d38c4a4a72010c29d235d004e010809d002505c605887a48043004c426906b06ea00840b8889887bf4874103c2a10c7a1fd2010c013109a41ec010889911da1b9442681d703a621741ef820704de09b4032860d01e623cc15187b687bf21740dd86e505360ae4155870111e60f7c443402183ae2134010860d07630ae413740218026213483d8021113223cc99381d704de0a6c0098273020e0dd4476884311ba217412292eb0f79008644c884d0be2004c83d83b10af60dd40108171848a210a010c8f30c7e0a8c42e4013804221340b886e903aa134c1149071038a1ba427583750456009429281d30a5a004c1f680cf1f4a4cc42c682010c9220d4839810b041e25ea269c1d5045205c40e2884d0dd2074c10280cf23be343434f8dde88f71ba486e4171909a05c4804802082e323b423d889902e20b6443841718dca21c4462813b096605c223dc1d703aa2134822888c88eb0e9476b43df8c7a1e221d9c00318650ec642c8897036a21221bac87b09a60dd4321887307be210a1bac87b06ea190c421437590f60dd444c85eb03aa074c11d819122c10dd6269887b11021b942c081d510e60dd416d82d911ee21c411485eb23e223142df908d08f623aa1bac0a7037216040e981d50bd608ec36785bf0d9206640cf914d110e0dd414d829f04022e3c479916f25a622c435888e486eb1b94174878f20ee1e2c24a87bb07660ec419e837508da124447288eb0c46045c23a488190f6075c0e981d50bd608ec36492d5111921ce2c088d289a7134c476486f814e031a435c2db2501160605d85cd0b01134e43d86430bd60084360903709a621362998e4882f308a42d68178908b19b435241c78952071a41ec1d703aa4112041c01505ea048431a933d1f2e020c99a43118d8e1afc18882d2826f005409b47d18dc2373a3dec2ab1482044c8608ab48c7b188408987250ede207c098827f0c7a03cc8c347698b9a3cfa3abc54f06da30b239ec1750cc7021c84d46618a9e15046d343018dbe2f0c180465f8cbe471472a83991c85197e7288e5f073e38fa2dac493091a19b426f45b1825633e22c7c5d7237216c22bfc6e50f7914d636486a48a37198432f851a8a47188414f863c88e739cc4138e5488171b1c3524409999e3b9476b839f1df1058637182a302c10ffe68c8d2506c235121bec06f11090d0e0da91e485cf02bc1734341841a0934807432384ae09b2190c2a316cd0c7e16e9046863b365c2be8e2c804f176c013430b87de0fe412ac0b107a1094e3158656838f198c36f868e82b3067436b40fb8c560a4a013c0dd057e09543ab901680470514167401d9db60d84779401581f6007400a88b50046009c03b80fb063e05640ff8ea906be401a0acc31d01f5009e011847301f6007400a831f00ee094c0ac8dd70a9e00dc99687490f320c8c18f8f3501f6009c0678f3107320ccc211842d038e35ba0acc0fb002a22d400e834103fa01dc14d802306be0d0c72e8e0d1bc6) (q (ReplayFast.packedGroup 6 0x1c402a9115166d32665638c98872336b46f08dd91b26009c6e04099811e0e42049c093013200a2664cdc312aa3b42662ce4112aa368a661ce3f1b3e197c4aa4cbfa04632f66d18cb99bf2390265bc2df23c132ce00284f0996303fc0828028995b342c77983711dcd16be2d78f928c9301c4324448b8632122a652c54d1e5112360a7848c96f7107453946318c8e18c235bc14f16f518c649b8b1e86cb0a8c35b4313a1b20c4c77e83651e3515e631885789917046c64546b1822a1ac2650cd0119420dc41b68ea0994333fc1b58d04985313b407484548b2f1474294861a875f22dc4608982862f0e6403fc59700fe0ebc18b8c2882a719b435484d502a532762ad87629937184c61e47518ea2137a64bd1bb205932566a08f7b1be648ec79d4c939b4633e4735923b1c9525be090863512dd260e2b4863692ef46ec7e549658fce40f214fc98312ee256c14f8964992339ac1b58e40946f097445a4a278bce09ba4c1ca27053a0a8c51b4967806a352a21cc983169a10e44b34b4d969a47ca39bc0cd0e6d27fe08989ff22e1323e6428200991710442344c87800a13aa39bc0c909da22d22a5c54b0a9e1cdc6fd4c858ada231263ec8d711ca1152095c12b238131e61cf8f4e98e71b3c36086568e771cec10780e898e319cc33b86ae98df15ac6c24c6d8da206842364c6b820600a23b3c75d0ece46fa1f8c00507e13196234863688af472c22b4c618c4e07da621c005188531764068b8c98b30d747554c55989e25240a94c4f81a2032c0d24c438c5e13aa32ac2ad163e1952568c01715a131066a08f1d06de3dea61dc62b055a243a454c6e7115130de21988629867218c21b8f7295a30034568486990d218c429c4c27836a23ea611c0e9205d2d365a682a11451307e54d898f053a292260cc437086a3c62608c56f06b118be319862f0a71303e0a78490981746a432c4c09963e09c25fdcdf11b9a0d846eb4bf199d637c41b78dcc8b3f167c29c4beb89da09c25f3c0e908ad2d465a88ed097c72a0c51a8ae1004225d2196c6cf0d820cb25d8c013118e2ec2196c5c706592f860c981a301a92f7e77884331ab91ace3598edd1dd60d8476c4bd9916e3f4a5e9c00503492f1e5638654978706448734bbf97621b1c4874bbd8b6a13625dbc29d14812ece0f18071034a23044624bb18c1a1b9c3514ad180322b425d6c199174f06440bb4b9d8d8e1af432a4b9ba4a22e6c67383711ba12e6e1b5836d19d90e0e0b9816d034900b60168382972f00ec13a4b9585ee08e42b68b938b1a1516563854497231a6446b4807806e153c4034b8b855647a25c2c3990af92e0632481f696e7038c0144b6f8d0e1a3471c4b6585e609744a4802896c71a343458f6896c346dc74b499583ae265445a80e703492d76314929496ab1a3428842cd859a08920a6c14d029200a2572c36d15c92d4668583631db52d3e2838505031e468a5a6c29d0546290a557caaf1687289472c83991c8d03c608c80f087cf0f9c2bf470ba43a1c2c9774b41974217b228ac51522f10a5612b82948447088c0a690cc96731ba485b4b3780ba01640d24b0983323f6c7cc85c5079d2c1e1b78df89607152c8314af782d20692431c86315ee35ec2188d6495ef10942138d6c90c7218c6c34aef8cde1a92495c607125526b615589ac93db034436b482d905a21da4e9c6cf0ae605c41ac49cfa4ea186a4e5c447202909ee2a481da8097012c13d4585809616122b7c04b0add24de025893692f3012c4bc497b809625ea3f0c04b0fc105fe025817e8a6f012c29b498580964ad24a4c04b25c52396025931091af012c98248c580963e22454c04b26451c8e02590108bcf012c2f346fd8096457236bc04b0df903a602580e88d97012c47246c3809643b2355c04b1fd1192602590388bf7012c35545458096235a278c04b1f9d13be02588c489db012c7da44eb80961b5a0d2c04b0349135e07a88a8894306b416c8b072091125e563865687e3012c13d835886bb26144a44195a062186a025c04b084612840ca8cb709d613b43918b9a8097012c65e8bbd06ba125c1e98bd31bf1012e24b835d009613c48b783f106be31921f8c3f1177912865de849706ba012c27784f109420d7c5d58c6489430d7448b87490f3200d424b85450afa12841cc8c09190d128627884ed032a32dc5d6835d092e37e42be8423086e0e6426b8c8a892f13ac2788c5c87e337e41aecc4f009600f4987804b06ba2fac2788c651986325463689ec86bb13ac27883ee833b175c2fd404b89422dcc5de804b197a125c632804d033a41a4627854f07e202f4794419d992a2ef45b984a1009632f424b8c6520d2313c1ae84ed09e23f740ce8aaa86bb13b4278839918c1012e27584f10096150c79480bd06b912865b984ef09e212845df8cbc894341a424b8c6516e60d8c627449b97be0e5a24bc4ef09e203f220dc54d20a10d767c783f719290c4618889ca833b0ebc63e419586ba12540ca819d08362f244e7441b8d961b0c92c435d8c920d7424a8195033a106c0bb435d86ba13ac276849716062c3c2508af08837125436586c309da13c408386a708362eb460d8c4f194a2e0463e4497893612b424b8b0889372bdc24d8aee868704541a149cf86ba13ac2768949161e2c0c25489d4929325244ed849b13a5252624e84b51611) (ReplayFast.packedGroup 6 0x40c3368669084236141a88a4c908709944214a51978a09ca205c6bf0815293698483f28c4729345288623167915e61a885789b5f19244f843b9994e0ee264fc56912f50e465a083911bf2387a17ac2f50b763ac2180c2db06012b561398ad514e532366258c9f085632324f1c9e31de1230600985bb118e1a9214cc8c1053112a66c884a88c5b18b42a685431e4d2d066e08df91d9d26be16882cf0d7a26ba254cb41159e27042548ac88fbb1f743ed4b419b8a37e476949bf968226fa531ca63150d2d066d78431168136be7158f1e93c73bdc2188ed08bd32e842f682d1059e17a491e441793c6105a3dfc00d0f7d218e1328ad510c5009e6f68d951bb6009c6d74e1f9c3e39ec78180271e112f7e36386cf0da221a25a0c4271e252b565a091ca926717b4499841e81230244165822489272b542494b0f874e0e74766499993b626645874707918e1a8a361c6c317bd1446288870704f52a7605280c69497292c14e8a9c94570a841518a2a9c6f340c74d8e9c87730ee40d240b98f4a29d405c835a8cf70b2c33d4e359c7238dc3438e348fab047c3ea4eb59d9e3b7c1d08eec87bf06d41ef4eb381223aca751c17521353a6e1b18ea88fab02e43ea4aa5954a0e946bac3a71eed29e674d8a79075635d274dcea31d8e0e7c75a48f9837206bc47c4ab7899e236a53cce9f07463a620e4c1c912920282517c5a3045125b64b68a2f14f2008455b4c6d8ad615a4637926308ce31b40c7847f0a112ace472841886730ce413a45fb84de483413a45ab81fe17ea110cab31cd9040604382210b5503f601f8ff70142040447b405b80b603f2473c8e71d4647ac74d48ab91563a727a0c39f1cb119ee2d3867a9e7f041c13a4d3fa37634fa79dcb8d08013cde6fc8e889e6b15ac1e84ecb83aa168c58f4e1ba13e088a2d8ce2f0b623552700c7230a7134fe8ad83551fa615cc14b4ce1a626338469f836b1a2d33861b8836d1e3531ae1d08f4a97bf438429c45fd9bf233822d1c5a30b4e13c22fbc4ed2531144e2fe85130bed2ae60268abc821304246354a7592c20f223f0c7e114ea098a54fc5db091529b65ef8ed094b32ae453c82df137926a653689a9153e0b7452c4dbd89622b8a6c8ca7d159e0b7c4e04d8b8c0e18644754af194ce2a3c16d8b1292ff2bc44bf4a6d93520b7c16c8a6c926f24dc43b4317829e026203fc3170afa3b2c7668e0100fe386a18bcdbd1b2236ec6c583171b7d3c8e73e8f131e0a009c7104f178d321a4c6214f15a6921bcc49b484187c22102787c00509d93c0617a80e7227d3bfe2768d8e9dfb13b44714d8f81ce09b26b7c0e7005130de07382729867197c6c740e781ce35ba431cc3310c610d461b47c18dda1f0277cce411aaa10cc7344edb9db6378a467c8cf08b13b861ed8ab497572eac8ea85c902e13b7630586589db715f478548e181c623820cfc3cb079245540c8819f0111193617a862b126d0616326818482d742440b58fe49dab16ec5e34ebd876a47d48a44c6d98da21a200ac5b31706455436480149d77183475cc6e7092d3ace46c8e489d6316e43178eab80de25ea74bcf3f090613aa73cc2c90f031e041314e6f8c5623b2733cb1f18e532466488e5c9cab2a0c2bf8ada99ff051467f4e5387de0f44724cb7d107e47fa721c6c90bde2582715c4251ee12e265c489f294ab0b7c52a49e79cde39042188e68936b45fc76849a99352279c16d89b48c6319343184e279eea3c641b08f369c2b3c642be8dee9c0f25841e74dfd91d609026facd9f0afa38fa6f9c90720fa01bc2de4d8f9b1e15f471d8e3d1bfa38fc03f8e149a77275c58982df151d1ee629787b897b3116422a84c308412dee2118b7a8c8f37c46fc8f1a830b191c49b818495df115413980ef163a10824f6c0cb13d9135e0d484d6862f0d7c18b4ad7a4e62f62416c59b1059148e3718522826f20f409b45eb8bd62b5a3e6c51f0f99138615184e0908714bc42148f3802623ca46ec01311b919ce3398d3a844706bc7f140b38166088a375c6eb15dd26c637489b09bc31b848204ddf802614e2324c1e30c911eb60d487ac9bbb06a49584dd98b3a2142476d2ab11d92cc674e8eaf07323ada4fbcb31096e27da4f1c9db1662278a473cdd9074e239a6ecceb507323aea6e9c5a90d6e00526e8cf191e3e10d46b34d9ba396087c9484d8f9b3636746c48d9f00fe363a552cf1d1e160ea478c4a9992aa3c2a281c2ad0a052a365528a8d096e2a626e7ca93096a26ca61bc429186e3c5a53bd2ab14ed36b6834820a999f18046674d479e463d041b18d469b0f156c8da4d7b966227dc25b89e29aeb0e847584d739d263a2c1d38e889adf03ac0d24d6d896a2ae2598c4b9097a2cc26b2c14911c5350612e82ce9a77097c1684af1961e27549608af09a6f1b7c8634d359dc23bd41d08ed09a473bcc6e18d0b24763b6a22bc45704e525964b291fe9a3322dc2354d159eea37bc79b923b1a79298e16c8a6297cf053c01484db17cd341604d8095116e313c98f846901da238a680c075116a22dc074846e99ff02341124c339ee630cc78a886293b713cc8b389da99e703a44714cef88a203a462f4ced89be11fc22a4ce781d225e24edc417095a12bc4ed49bb896212cc4dd4cd580de22a2667ceb71d523a746db835f0af9325e64b915a90d321a42754ccb83c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c973831b0ad60f448f3814b1f7a15a42b585290196034404d8095017a45e43288423082a238c02286170d8519460028c228297065c0a5852c8c8f193c32885891181068601382cf0aa21a5c34e81a117c21d520d0c027059e1a7c34b869d0136025405e80cb0572154418d8985034201c4625820f177214b40728df90a9e30b4323475585722612361c6c31e3e37346528d168d8737e455f8cea8c8f350c2158d388c5b38346f18d31264a3c2a167c2cf004e03f41fc81fb05724b9c18d8569044e18b411e88471b3e38fc72f8df9086210cc732826b1aa518c61e78b09174d18b64bd8175041d16de2db8ce888c3188408b846118ae1f42167c0fd07f2009c11381fb05360ae4973823d108e1d5488182cf1be916de0f08dcb157a37aa254c8c50409127e424823a88af08e447b43b983d600a2108c457210a2942013c2b5004d03f67c58f8c810302044de8aad09462ac2040c0811592129c4e04081893e12e44e24027804e0812015c21114de34da013c02b004e078c03883b90a66020407e81c1013a24c42ba82ab171607dc26880590796090e1f9850681fb089c0158027077203f405e934904ce2e2c7dd83111a4503f6498884f249500ae113802707720204015809d126202f41558b8b03ee01146918311174203f44d78a5510c612a207ec31117421374211864701fa373468b862d1e5103f66fc87d719d500ae01383b901020aac49887b903ee006402c805d109e07042d586fd1e79009e0f683b90a66020431884230056181c133892b0486064411b80af01760fcc283843d004d00ae0f681e903d614cc0408227203a46ec0158459020604244718f9d07e61412015c227203a47c429980810f7203f422a8aef04e610448e588e3219e0fcc01587e50b6d03f6113901d23e203f2318c1e903c601c4566857503c601c41138ad50b564a6407080df0a2e313c7f840fd8846099421f8027804e37e47918ed0804f009c6e1402b884608ac07e823f11ee115413981990056472c361853b0c62210c6e68f1f1c421fbc78248439bf20cc46ed91c71b2918c66a78df91acd175689b888507e504de09b90da881f40745be89a287730ee40408205081e089c009907b0dd20aac67285d5159917a61e9910c8bab078c0388ad5007e1efc9748b810d2e26fa255c84720462b32207d07f0026339440543b9810241ec37485bb002608140f481ed19ca230426782271be6145c94c840e85fb00c401a8cd08103089c04042cf897212ac4e341c984722e2a0c2c1e300e2075411b81eb043235ba040c013010202740c282cf17c20bf426f857503922b3217fc7bd07ae3b8217ec0810b7637cc1679115205601bc0c2809d0136004c1028ce517162e0c8f88631053603cc17e92e9177a26fa17ecaad159629f44e08a5f0dca12cc25042cf830a020404e801305360f4c1f780cb203a08145c582cf0796137c0e48aad159e2b2c53e8d9116410b3e0408185040a004c672863101a2032c04e81e300e217da0c2c0810772027421185e905fe081488a8be105fa1ee40c2826711c20a1422c8b1d09b5061682687b91262004c13982cf0aae0614121898902e2175217ec09d017a004c1328103059e238c18882fd1a4517a604083b9222a40ac03786170b7216ec5f080130bd2247c48c8c7d04e6310c47082628bd332640378423013a02f408188e3008a17a482685d505fa2e0a2eac7bd14c23b848a885d526562e222f4cce903c2379c3eb8dca87971ee44988557048626241e843b981020f4c1dc820501960fbc80e809d017a0a6c5c582b91a46395418880c31742479c1e843b981020fbc03786170b7216ec06580950772083c22a82731bb2247c48c92910ade0f421dcc06f0c2e407404e801304ca040c82288e3040a034406581e31716017403883d1189e0ee482f844e85ff0bfc5a041c993c626fc2f48310810308140f18071002602040e483cb0aea18c66d5840e8aeb24c43188c30879702040e487b912620fe410281e300e2004c2118575108e2e2c15c91031c723e3c0fb805d00b2213c1c18af9079515d6211808103921ee449883f9040a078c0388013203a373c8dd8f8f05fe025c04f82b9055607ac0148c8b15de18dc78a42ff86222b7c52c8ba11c56136c59e41c9926208140f18071007e09942d5884f21362d4c1888dcf03920a240fb4081840a02040098ce51b5609cc17f840f95aa2b3217fc91f1232210c6d74081840a00fc2d58517021616ac84d80810cc6145c42781e300e2099401f85bb07f2108c0e482ab0246103c4238b8b03ee0bfc1e5857512f63e3c661440fa136020442780fd081e23ca758c0971d37027c0144e3983c601c41458f151b553876787929899cb1a4c34c86051b5d16ae0f180710b552f9e0688be7189d2f765ee8ce49b9f08ac80e83f51f1e47c46e08e1d1a123bac76f802f0a8648b24ddc9bb1b9d38ae24c84b31389237680e91bb11ba49b411d45ef93e2231c2f74e1f83d208126f6c1e300e1371610282b3118932fe4238cbe94c7212411f4a5588b209944d743118622298c6e28a549bcb2a9c4fc82df1695371615e82dd0621344e5418ae305be2722674cce91bf2344a6c2c36f1a552be6121845887fb1a2c1fe40b5816a2be25e2cdf91e152cf67868df91bc914d636085349017133c374831524ce113c40588c1031e) (ReplayFast.packedGroup 6 0x115e61c802681fb349c07e43cb9afa3de42178f6a86ff0dfc2de439183d6115a11ec1eb11ed068e20585ee80ff14145e1850680773d5c7ae84271ea500ae0028722804f009c0ff8008803b00747684009856a08f404e803b0026099c1358027047a01cc03a855703f2068c00485ad0536089c0678095019a0324471820f0e7624c49a491c90aea0f2c0a78fbb084600ac48086b280570e4418889b700fe2b8c25e802b150508f629981a3062608f401381dd007609ac299855703f2068c0048039044e230c107849f00a601448e48847070630ca299c0270012068c01d81dd002600e41f980b50795022604483d080770024299803b0daa1b2436082ab004e1c64139822722b202740ee87e08e33009c00986d501fe025c0b4816f0d95197e1ea83e3125d14ce01d86d5004e174c0098073019a197c38c8272833b266c4d089e908f2277a01dc027033a01cc0048533007609cc06687198192238c10780e6859f0014074419d80760ad41558027057207e40d1829b0e320c4c2e9819d1186211c107805300a20b3c1c18fe48e333fb41fc85d507e61eac197871907a2014446147ab80ca32fc596872710be228c0898905026a1ca43b8925304fd00ee0098027007605ae002865e8077009c01d82b503463fb403b8ad100a601443d58313108e0b3c0b585d28f57014400c801307f20fcc1e8859d072a213c39e8147038240dc36286ca879f02d41e7475d9c8a37e46d3465f812a1cda285c6210927044c91b41a38346009c28581f900120eec04e90830d8241c42cc86c900ae14cc9a491750c8e324455d865f119a238a0a7c14f09251d5610c849e8777015c1dd46d19532378a0d1c1a3004e142c03a8057001224c4299835906b605c42ce86b7000a025445b87ca87af1e549748d1883471eac285407b978a378a004c00900de01ea004c07b0012068c3d583128347068c03d87d1004d0bc66e9866f23fd0afe002856e83471eac03dc027001201ec1fc82f70625002615c800900de009c03d80090346089c0138039118607e400c849e8347030c03782ce8013002401381a3019e443211ec5d3004d068e013807ba0f6174a004c07b0346002455d87ab170608f472e4009804e0a6c0fc8ab50f562e0c11e8f310012378c7858e0d0ac200dc2a1804f01ae08b41138e22847b0f5c3de41a387f203f472e802703f20674423906b0ba50676113823c832339046d18d551cd210cc6fc414b8026145c1e0407b857206440a5850b004e01ec03782f080f7142c01381c500ae068c6258ba3122e1d040098bef0ec2089c04a88e3041e01ec5ea873b04d62fb45fe8c07057e1d720a5c6d100de1b4401380750322015c2dc85bb0cfa1fbc04a80cd0192004c45a873b0eaa1a7c0a58c0718962e8c0ce8bfc8fdf1b443d5c0cf004d1b460c882cf87f203f472e4191804e015c2dc85bb03f20b3c80586470322071455a82f10da2068c6258013012a238c067820f177201ec39d89b104d637e401b85ef23ce32342af83990f563202178c6e90b7216ec009814b20e50646374801305e2211c0a585d503220902167c02703f20b3c323850b0fa301d402b85b90b76004c04a88e3019a032439d8755000a052a3aac0570eaa274c68c8baa8eab479c35b8fbc8c8f45b489b80c28a17009c17bc05711850bc617882f7108d0b3e01380cf07f1052e34b869d10d215bc8ea40278572052c0138755059d106637491de859f215c0a5c7ef0fa20ae400287ef083215440a583ed0dd24b9c2c6856912f629320a5c419019603442a8858d0ad64b9c20a91e70832026c04a80270aa216340a581fb059e15a42b5852925ce19f400982ab0a16191c90a890d000a15344bd81db1f7a1d1c8e58c231022108c20d886399fa39f41b18e7e908700bc036480b895647a23f7c7ef10c6004c20c82f7015e241c113809501360344102907d269207ac48188e309da09ca3f7c0271f2a23142dd822711b9106615c87ef004e10643aac5510b1a15ac7e546c3889e1b0c210441988321f443f74419804e0fe442187ef2016154415c858d0ad61064727450b85721d54135820e883315442c685690a524b9c37485b90026142c002875512f6202c6368419137e4b0a462cb8b04091fbe3f7886390c6009a449cc011289218e1028b8b1f2912ae80e84aa8fdf1fbc42bcce1004d02ee95380b701760d5a421c2f7002616ec2dc86e907e644dc2e680bb03da23cc4638b910d4a21a4262881a8fdf0fcc113901c895723748dd851d2455068621e91d2804f06843e880268343068483d84aa8a171ba459c866d03261c8a255c2b90956009c0d085510b1a4b9c2b486e920e600144bd44ab8572089c01381fb03424b9c11e86e909561a7c3aa81930a1112ae28b900b0a1641fc255450ba016202c28b84aba53212aa0c8c1910a151f960c885088faf0b6453541a1804e06843e8c87705721772323c09b012a22dc8bc846900c61b44679419fa3fe067a316c5dd10ed068615a81a0882b032c8b442cf907a0bcc2dc8551044e025404d902b0e12065c0cc91150292238c296931f1f022e4a0d0c2cf013a009c0fd82cf017a0684009864725ce0c6c20a856b222a410c5f08b83263e47c447190750eaa1b0c31647558aa21a4c34c89848d87215c22c462d91263d2c78c8def170a18b220ac3ef059e032c009809b012a)) (q (ReplayFast.packedGroup 6 0x8a42d9842301e601e480f810f0bba1db42d9809d0422093c90282bd0bde41a42a5857b013a02543b683d3033a116c6828d1905920cf430e81331046379432086850dc62aa2099c7290f0604cc1b9803107423a046ed87651e910b267bf8f6f0ece3a1a127c09d1c4a2402108c09d1a75043e69a8cc880f3034418a876d0b66108c02280cb07a60a6c28486bd0d82221490282bd05a6065c031833d0422152c05e80791a7608846e481db0e821d143b0875f0592043c089824f1d0e39f41d58e84859302f412582491dc61c8439287b30f12233c8568b6713bd08462048cc8833b067423c85ef0aea0b7c2708b4a80f71db404e803f012a08a42d980cb01a213b4085820503c611d418a807b1f2a084203dc44900f608466898be280f702f464a8d23017a345469d83a31e9a34ac1b48f2c805b0ae4016405f80261ba4383402d856a00b483480270452084403d84950bba004c0fd857b05360aac139805f20860b240589137240a097447187d500c62dec19e853b018605c42f284608593177483482ff1842258c130c8890da1017e139809d10ce026c04a880520d2004c2bd83d3019603441f780e7226e238c131891b0faa017c16583af16f61464061841509d6179436c8b33165e41b44a187f5131a18f45234211805a41a403d8027005a08a404d876d038a177400982ab04e6084482180d51a5202b43f092048423026c04a81c5100a032c27f80e704c63894165891b11a20ebc275407b856a00b48348027045217740fd807b0122027401386a9053602f422c89191c263d5c78c8d3d0eae37ba048d1150136004c0e28ff123be035490286bd22f602aa03dc02d20d2009c11485dd03f601ec1f79137240a027435486f301a2032c04d8095100a004c14d82ab04e6097413082c91236238c48c804b075e39a4061809080f700b42ee876d184203440659069004e08a4354809d100a004c155827301ce238c1318e25210a0b2448d804b023e084420e8a73166a2bcc204807b1b2249f46a3476d838a02c41f680d48a7730ac65e45199c9e32f2130c3ef20d2177443b88050d06108c28c898301da1164428884509d6030c1304519819625c2130c221198908d61d18f0480f7129411a89e0805b027422b89fd13c609cc04a82050136443403782ab053609844628b8305fe00b43b18ce112c601ea016d10d00de2e0c17f80bd0a3a14ec0fb8045263600b428c8d3084c308140f18229012a026c354849503ae02bc71283b923960984479855d16d242f468c84c9103602ec98d876c895307147f884a893fb09cc15a82b90556278c04e89fd146623144dec9e9017a030c5c182ff137a4c6c6894a33840a078c0eb809d056a0ae415581eb11c609744808cad17c527f60e28ff1095227f4498822893fb410c102809b0952332c3f08527240915662ac802693ef2a0c4e48ad910762b8a4faca4916661ff44c749e388ae278a3aec0b3005117f67ca875d0bfa40146fc923b1c7527a605e8c9293c70344065820503a6278c0f58c3711c5278e15580d1019608140e9822904e6039c48d805d11c500b664a8df11a9e375c0168cea8123032c2758e53012210524b8c8b70faa2f9a4adc68b16de39da33dce730d1239d22f3c5e70cf613aa4aac9551aa1233e51090ad164917964678b7c822f28cc4b8811712b5118e23185730bca18da3a8c75109b112a688a84a888c329245978b2708c22cca4eacb7d0451273e28f8e06938f36fc1ce8dc691c319bc37486a28adf15bc1ad45a799be372a166c69f11c1023604681590b4e0b323b6c76d15692716647820a93833524792454b8a96375223ac1d300c200a21d4c3a908e926f66e08eeb1a1248ec76c446f8daa11ba3b6ca3515a62b645608a6123221db485a49b19a0e07846dd46739f7619ca4d7c6c5223525566ab836f19a5210e0618e52893700146278ce08913364c6c6822d1b3d034e67890171a2101e606984891b9233ac03c8dcc8913076c3a4870f1086345c4aa8333875631e203cc031066601e403644859e4a0dc468e4099890a0262076c4db0d85023e076808f0912126a4a3c5430a7e14f46fd40d39c2634f40698dee88f32a5c5058a2d08f22a82339c6730a71246e0d280e7119906ee0dd894691fb06ec47e81b1123525a610f822891fb06ec4a389688f5723f43d589d493430eac1d08d708cc319846cc85431c89104600f84111a3125fe0f49136928f06e461345fd8bfa33da3f4c7e9128d24be96188930bea228a495c00511ad24364fa890d1629239600288e4923f19240fb428382260a0a388c7110bf5246620b89db151a27dc4bf490d93ea27f42598b48920f227c75148f98b721512470c5b90d3a3b5232ac19b0ca90bfe1ed82fe8297213c0a548dd83a63392466c08d1cf1231e1568e6e8b93004c6fe45798b9215e2048c5a901211f3600987cc90af075c5b9459f83aa167a422c66d19d91cee012873a8c7b0a8431e41538cde054a41ec0d118a91fbe0e98b948cab18ac32a47e183ae2d923e8c1d317651ef62a989ce8b4b021c2d2445f907a2bb2210c01308bd05060bb8141028e10823d5c1b511f11cd637484c510891c660f4915a8dab1afc5ef46b39e6e36c21dcc219077117be4cb894f05be25aa2bacb3f05be27a2299cbcf1cb50fee1fd873488cf119c21d8b4e88cf119c23486bf228d) (ReplayFast.packedGroup 6 0x274105820300aa01da004c09d06760b2c0ac80090406015446e8451972e01da19dc2cb02b2002410542cb98720b2c2ad861706750c3647592448597496c85e417f846e08a20acc15902fe1aa40ba809d0f3a496c83d82730bda08a46669029013a405407e8a7304c109e600986e70b12162c383419d805207bc131417f8c1a02740bf4193800a11420bfd30d0bba154c009906902fe05d4107845082ff41ec07e83f920d2154c2c6815902fe07fc2b58fcb033905fe2a9858d0ada080483d8159135e05fc2a9858d01fa0fe4834856b261a177423c908d03ba185c49992ec82ff154c2c6856d02de05a410086ab11850566009907b0b7616e4165869f0d321a4c04e83f901fa30e4013830d09120c6c97389850ad205fc78b8159032601c460e817704d22fe460682790e4d12262ff86ae8597027c7d28027012e089c87d8489063620142b4856d059512267d280270b7216ec0098eb8890f3acc11444798c623082236ce3f155e398c6a98e51006a3ea2230c6bf14b9114634d869511ae380219dc09f067510760ba86a8883315242d744099ad626846b483a31ac1037e06f8c4e87bf11b423486bf0d8e12444bc43d780f637b41024105820a26b42fd43c18d8a1b3435243af8c56448a1a1c4010e2619dc0f886bd036b31c432a40698dba06d427e87f50fb21f6c40f872518ce187c1b9915712860d0c63a84f900d214fc7fd80db0e3d0dfe45486690cd61abc61d4373822a452a0f9c1b30c3e0a8c4144123836201ac37182a325f6031a03ac7890e01009603a83730b161d8c0678024821b15342a78ea4804b0dcc086809d019a03243098e1d019a0324039820f004a03a407dc01311c5009610780c9019a07fc6c783730b1200940868b5d013a162c0f9807301f6075c1e0837e81f7083c1b981fd019a01cc03a81ff01f6048c4a483b886ff1834039807503ae053c26d8c5905fe3d5a086c09d004a45bc1b9858903e607f40ff810d012a0eba086c2ff019a03248de85f708460dfc0868d9f1c7e46346fc410d80ea2a5406480cd05fe46f42fb843f09da01cc36b810d002609bc1e08c0f175d043621f862912a629fc4718c59021a0dd21bfc0c9019a46f42fb84230c720f5c5ae80c9019a17dc211807309da0dfc0eb88e287af33647328d9f1c7e163c72d437f819a032427680730dae18e407d812312921cdc1ba848906fe38421d7c0cd0192083c4ca827086ff15340ed8747102217e48d985d71d0500961b9858b00e601d405880cd06fe19141d7801f004a1cec68c82d70c06381a1d7c37303fe004c45a89a526890dfe0ff837306fe01d403983af0773004c01443af98e64d121bfc0b100e6033400f873b06e601d42c5802506fe2e0c43c82d686ff1b3c4818e4286e7033c8068683100a17740f981ff06e6154418d92e70b7a15a42b5837f111e48244bd437f97060bfc0398075000a308406480cd11c603a4276848d08a24bb21b9c6830bba01cc0ff8229019203344718b5b1dfd0b2e53b85fa8593185c44d428b800a168a0f9c0cf012a07cc45a893d0d0507ce0e281f30a0d093e7888f0307463c32108c3ab140d07ce108910d03e603240e281ff09da039c138824f127a1ef2127c5530192071480681ff03fa3c0437b893d098617742c687f70ad6093c93788e6849f10e466741f380ea07fc04e81f30b7201e420c888f1bd107ce0f9887684231b1483841f3927a17720d1c3a707423caa0cecedb02a73f9c7ad41338aa2151418d410f8ad6164a076c4c3081a161c28486c724e103562c0914504fd02b602b914081570d4423640918dc20f7a03dc2b9002901e60e28d0c80b7133c354402d89d60a2c5c0401588ae01e400a81fb056a00b4132829b00f608a404e9115007e177483480ad00b64ba426f89bf1241016e88a822920d23acc04a9043002600fc0818109015614b498f80910faa016a056c7d320622214902409185fe108c1148eb304c1016e05d848700b501ee13282291d66027404a8013007e071406a80ad01560424072807b0a4e147c0a7805f09ba0e2a03dcff1013a445403d401588ae01e415a802d04ca0a6c114809120864454114809d002600fc07690bd0f7e4ba424d810f0d521d4426c86bf0b6a0f5c17880bb0029043e48c84df1e3238546ba8f5681db44541028229013a0254009803f017a108c081810908ea0ee4022848717060bfc0768d0f0b6d03b622486a91379024688a8205013a025413282ab002607142548ff11996149c084807b8122481441f903109b901e6016807900f60814834802680f7032c06884ed04ca004c01f809d11c615640138227021601740f98449088619cc0d1837f107901e603c82b5005a0994155829b00f607ec06580d109da004c01f80f3012a027447182290216219c834857b07a60fbc40285dd226e1f54902883f01da1b0c81881530d46125409c86d9021e04cc0ce8b45068645ac4a8419d967645ac4f5413390ce188c3208df7104605ec4f9410f96222c2c4a18e8d13a101ee03c802d04ca081406580d109da004c01f809511c608a423a81eb0196210c4f44079805a032c06884ed056a0aac009803f017a0274471845702160114211807b20d2152c18a80791a2626c46fc8bdc80f3034401680cb09da00fc04e810b05360aac13282b50026238c22b807b03f641a42ee83150eda))) (q (q (ReplayFast.packedGroup 6 0x2a3c02f8b0b0fbe049c5888981054649ac116405f8fbe049c588810b151e260402f8afd259e08b202fc12716221f7c35c8a8f13020fb438689d705be017c3fe8a408d731ae4547470d813a1f7a35cc7df045a049c588898103661f7c16f92cd06422bcc3c58733071612542618b05027a058a329c6e70c16001431486530cae009403d427b8566325a093ca8f024e1f7c116c09d13ad049e4c08a110e6e0b7c0d68013057218e40938b670f121e2c3c2876f0f521ddc39d8a41022608b45338c171b621ae470b8227043e3a4c386827b0b22470c8448e91160a443c35746b985de08341178ba111d2062a116c2ef0276432c116822f05021ae40c5473b857218ac1a1873b14cd049e508873705be06b415c829d148218ac0938b0b257a2bcc07a84bb0686299c18f873b0e590d0e15c83428e771ddc09d90cb058a1994117824d224e20342738afc824f0a7452081ad05de138c25a90550fe21fcc3bb872f0e7603cc093832314ce04ec8e890ca8e7712d40d6884b063e2c140a88a668e6f2844122892700262c4c3738723800a0ae42ba860d00de16e42dd88f90b122f1a044d1ff011113c600285530d3e223c4c4859b09e218c238fc4f1063508461088f47073e3d82388c4311b051c1e1b192f08a8348d42a047018c263cfa13cc0130dce30ec13c864d0d5d0d0e009862b06851b2610b823f047607ac3648d6505a91bd663f83dd1599127e0f5849e8ddf193c98646d7912a1c52368d02d24ee2e2c4b746c58d8a28ac4c746c594962642355c79b1dc51a8637789050fd103de06c80f689171a5434d864888b71c8c32d4435876a3082217c04d0aca2ed2176c2ed104a4932214c3cb086a10a47b84407835a0de21e2cdd1183210cc7bc437b800a1aaa1a2c36d1041036e7a683a101b63c6a0e5c0df2531036e35080db0cf235fa06dc6a1239e3df406d8f6d087642f206dcdf11e9a0f14217837b0bae036c01981cb06322dfc24587410abe1f1c37a8407008a116c1a2835b1e711a867a683a31ee9191688980cf0c8917b626a84cd0bd9137e06785f881c313fc34d84de81bf038406f85168c8b041c2e943c596d60f122cac0050e6d15d6306825e8337066c38f430d83aa0c322a0c5410b2908461d38210882300442084545800a27b2296c0050dad012617c804889c300f427044b9829235020ddc8fd09e606ea075c0eb11990f660b7800515ed0f5e6e2820a8173258405c43c1803e1cea17ac2271be50bce15089fe85e32304354411787b22b02085c049150501c630586a08093211c04e804915c625d40388ae10546344c4e487fd156a12f40858a350556045a085c975054606cc415878b0e661e243928065026a06040b1405f8556325a024c07100be01242dd8c39004e1022024c05f108e01244ba807115c20a8c061846102160bcc03d8117808e1022085c2290a5a48142ee83d680bf211c04a809b021601244ba807115c20a8c06188b100ca009403980cd0192033c17a822908c20bc44d687a507824814293851f0e0e0d6402f86c51a022b6c17f811722c50f064ee86d120610bd611382f508ae151438882028217012442388b100e21aa41e085bb012a30e401382750e6e1022024c0490216185c566410b908e02744e484b91569012630b8847013a01c4024826b0c2a042c204d27f041501264238975013a272456680f500922ad461e8d5f05f6356c01382670812083e724822880931a7c423809d139201c40248c3d0186083c30a86950d3626142758605098a071488680cf0196082c1028ce705562314016864900ba3192024c847159a01c44ba80bd15b619cc6c08d5d05f643dc8338d4f0092253212fc2b909f901c603886e7108e22c432282b9076209d407180050136025439b8575041608040ce825f04f119163068071908e025404d8ae300e22b6c55a84b10c8a22c438f9227234d1916322884680e3211c0388645813a344a277c645163e24dc51740718572211c38080250eda162c2c486ed11621d44322820103c601c449b8a2f09dd1d4615c88470e0200942c585891162080404e8fcd0136025438f81f704ea1efc21192270d651c7e31589ac8e030ae4423820b00e6080c376865b0f823182379c2ab06451bbe0d481ab035a23ea368c1d5043a28da366d2b30635097e46e856d04de097c4f84685815e23ca2b9c46b08d215cc1ac467b8f1e2b6a339c6730dc21b8c540467395ba1b94542465586e233e220fca8f0dbe2c4a074d1370aee4552045d1d708fa14bc045841f1fd603a2209c413112119061da91f08c631544973858d193e24c22fcc8c30ba60144029838280b3078c038884f00b201741c145efa5523cd42c643df8052012c45b8efb07bd0a4671a895b0cf5047608e82908bcb0eac7a044a98b8e12a22dac0871d79042e01f810b03ba00942da45b7a40e08922a1c54323ed16d606680c916ae17da2d7c0550405164e05d91548b1f37e46718db5157236e22c0c07b041515d60378a268ab3001403d4545829a40aa158c6ef0562094a29dc82f106114b600982750a5a09bc0718229112a1e0447181eb110914b600982751a4209bc07188e28a0f16ec2dc8eba89fb09e45df4067855a2bea003c00700ce3f5a27cc4371605138602b807689b3350c78f836f1ef912a633590b2893731ac7bb449180262baa19dc159013e) (ReplayFast.packedGroup 6 0x29040b081e30f9a2c443718981036619fc0c4815910ee389457841618af6078c0828015034a2c444c081b3053609f457982ab040a041c5208065022604d439087290ed6208c11e400f801e058213ec015020a069404e898116221b8c0d9829b055608140328a410226188409a92370e421ca42f885f50ed6208c22b8b13047a1aa444a8ea2847b09fc8c3852282bb093413f41058572069400ac015020a1c3452041059302005411e812d02ba107c02f827d06820bac4eb81a9027604145148a451486459451d86650642139c30f878b0f0a062c8d88777210104164c0812d020a057411e827d0682275c0d4841f00be25fc0f488850b7e0a4c3bb87790f0a0fec54883030536204c27543fb85d60b045498a8915161994274861f10010b06151932e8527041402f81e9110a1b3c384820d068208f44eb813b058209341558292868309f44c0823d020a04b402f834103d21c24442821714ae29a453286b100ca0aac7074341802a041402f86b9144509f600a810500be09f435c805f0e3e288a13ec587025a260413e8015047a04140ae841f00be0fec4d981b30606267c3c281e910da1ddc1a0870887f7161c096898104fa005411e810507f610e22c3c01502ba017c38f8a4488730054096805f0e3e28a21fdc13b00be2d9c3c587850e061ccc3bb87bb2196083480e907d0e121b3c36085cb03d2290c51c8643147e161c51e83fb252909f602f829b0e322d3200ac981025a2a3c02f84390436041414e812d02ba107c0d9823d06061e243b78725002a044c00982b90a7622140f181ed04fa2c7c126827101e63b8a29dc5cd03ca383c012820288730a74082812d02ba107c0d9823d06061e243b7805f0e12078c13e824d20fa171c2e5801500262c7c1d8423d820a04b402f86b921c9005614e81b3020a04b40ae841f00be0c0c3c28777002a44dc3848885041a085c2df823d0c422c4c21c89a72592273221cd0cb14cd08f64ec8b15219629a200ac29d020a04b40ae841f03660c0c3c4876f0f161ccc0f1802104fa276458a824d000a09dc02f80af0a7629a409d88650f762c3457a81c50bee08f40fc801482bb0414096805f0d7243940ae852b06fa089c0f18575130209dc3488a8e850304ec0d6c7890f0a1dbc3bb86b505010576096805f020a1ae4872852b06fa089c0f485750872288c4cf8a2912ba290c09d81ad265e1e2c3998c8302ba125407a88db1471041608282ab148204b439b805f026e439439d810513020ae436c473b825a2a3a39bc12d020a260415c873714822a3c69d86d88e6f0aac082471f85561c62386c05f056607a440984eb020904b68b9805f056a04b2364c6050c2a14e235cc0af00261b22348ca4100422c4211ec00500be0414057823d1dfe13ba2fbc6070c321a12277c219002622d4707809b024d08f6002810500be02bc009823b03d613b411e8efd04e908f602f8105015e08ec0f1907d0b8e14ac2559173047a06940098d8b261a4d2461e820b1c4a439406788ad12d913b600280af047607ac83e85c70b96004c58f80950136238c4818bea847b00140d2805f020a02bc009823d0dee0714275843909da41f411d86cf0b96171c0f58b1f257a025404d85f7120609c2276c005047a017c08281c509d602bc0098219043613bc01288b509da039c101805f0dee10e4009854583da3022277c05f1a52026c10081eb030a151413644eb815e004c89081e91e02086444288b51c1d08f602f8105015e004c11e912112fe07a44098f0104320fbc45a8d28847b26040828bb722e62a3a0d2c09d020b041402f812d946244bc946830f1f3a426c28b9264820b017c096823d020a171c56888c2820b017c096823d020a13ac1014105834a0cec43b8e25112a230c0098ad10d9e4c34402810504e90696002801309d61f341018589163e077404f88c304ea2124029816902de0692275c1eb118504b6002805f002604b471281370166433c275893104160c6c84d84ef04e904b6493898121ca2a3c3488a41053a04b2348c05f0026497c0f48719243208043e68afd00ca1abc3588b108a0f004c2838574825b275c4c081b100be2a3c52081130d721e2c5b38b13026e43945338c17265e04b458880f30d211ae639486b915691b663fe8b108d7343bc4c044eb81661c5211ec05f033a080400281ed002609d4136820b0bc6154c47588f3046e08a4416871e840f0704268809721f23a6a0cec5ab0401058600f8754824f08f42f5407b840e190a02fc05f00f6049c5898809251a402c15a8a3116221b6435f86bd0f56260458589d70c861fd484f863d14ce1c4c5204127a466017a03dd17300bf00140938b110fbe2a3c37189810546058457e861f022a017c579809d13ae377404d80950be237a426b807a80bf017c3ef861709d6004c93482ab013602540818595268627ec137819d040105860b08af30fbe13ac0098635013602544d644eb800a290402f8a8f1302049c58886e30fbe185c04a84d7002a082c100857b03c620da26bc0050026165406480cd186e22d20b0c05f151e26040938b1105461b8c3ef842302c22904089809d0ffa275c872906709ae026c58585f111c208b622b8de882c31f7c116800500be049c061863502c212bc2518b0b0dd213ac3368b0480bf017c589416182aa049c5888a8f1302058493d90e480bf)) (q (ReplayFast.packedGroup 6 0xa4c4268001189a08542a3833107562ad2198c423042a08b4001834708060cc43c88fb1046a2db421e8b76868f000c2258445195100061498c4d16e208540008547046a3ec43c88821075608b46518335996a001463d43218526313210ac293189a0d8c5b8400189d2139c2a383a103c208547d983490f220002149c0030ab608b419a8441194508b600191a9189a08b4211842d084a21345cc8cb502ea0082116c22d080a03740018b9904d2304a116c7c90f3e08d419982a516e22f440fe8cba8397450410540ed81da1afc0e541e78aae1a642de409980260c82025c099071e140427f804b0525077e2b681d306361674244887683971af40e540dd8bb603740f3410f8b3632ca001c10f00824cec0878041066e0d1c426810f0006331c27284e303be10ec1d98b99198232d41b0868718f60d345b880cf029608b45dd434d909a043c2ec8c630ac2000c66084e916ea0da47d888031f8908b60aa822d16fd077e0879069069a32ec0ef8cc6869b0d1c229884d09be2dc21a3c84d021e19141a68423068e2dc21a6d0bd021d0d1e1d9810f198e139427383471946175c1d1834d18c50ece087906919750e8e087884d0006331c2ec867924ba108c63d8cb519820d861d187c485eb014c02883d8821f043c62682f5069f32d460183ab0029043e0878c4c85d7021c04282ea821f213466383b316e200c41a78b9906c2043c3cb84f919461e4423e8fb11fba08d41da8c62821f0d8c1b78c63021e32ea1a7cb710062000c660884d198e10541b1836f18c632ec2b5901f194610ac1a78c7b0e7a0ed406883f0882b000c660884d198e1e5c651843f000a31ec5dd83a10af9100e018803516b10fc604c83f0821f0ed4087809907de140402543b389be21321b0c003198e33045cc8c7b006a10dc1a7c1e10e3649021a3c44324b90cce27484e711e90bd60018cc085d72f6c1c38c3e85c311fc64342a7802a300a116c7490fda1302001ccc7044e000c44b8bd7174a08b40678b5f005e1f8c3a08fb11f660e1c5fb864117ea30e411a8bf2845b000c5d28cc7112e089c5eb8c39054e0fe45f98c05122e15443a08fb3070e2fdc8f387352391000e11384e709c6000c61c8027045a21cc438888d122e1d047d9838710ba16748f891e7203a0b8445d8809266618b414642e19872009c39a8877051908b661c802707f20fcc805901d11de0a3411682010ada0c6c166c6ed160108b614188c30ba6047c0ac92d30c59000e00180cf008a1602001c003008a221a001c871198e0ecc1138873013602743c987410e921d1c7d987c70fda20441c3885d0b3a08b427284e30846100c42c91d711061a2c26085130836056c31d88810006099443d42a798722e945f980370fc61d047d88fb3070e2fdc3208bf5054b0d841a342838ad600941fc831b03fe24fc8cc423589d2139c0268363069107861d0934083b313a4273834e821b0ccc11a8f1c81a7126c78c406d859a1834205890e808b009461c80270402025404e809b230a20b40368045044e202c2b6831b002602f42a8859920fa32cc6f4842301a636cc0868ea91d3a1c1c68140d38216163c716406d8ada066c18d4045844e202c2b6831b105a078c61c8027230a004c01280bd0aa20bd42cc907d0b0e32cc0fb91c90f72011402e854500da07840858cf880db034c3a3877f0eea18e405e8fcb1c9e034420a82eb05f6466494f81390c3a125413a826f0bf603cc12682bd00da0a9c0d482e081a7076c48b81d90a9a00bc68f406d80da0a0c3a38759122e034a141c7750efe0a9414182a680db00bc0ec87490e8e1c3c3ba877f00da0a94141c2e1050642540af459998e61664304898885eb009490a855105ea042c6d14545a2ee009405e8b510216078467a452b81b63d92062c1b7018913be4d18088830f1abc80d40c7830e031a1bec0f304e90dd6509867f05f20dd435c80af013a26a41be8095013613b46f484d703f61602276c6150c0a23ca11dc0af110a14ec11d4375942619fc32183750a56089c2ba89f486eb027450986430cfe0be41ba84ed183e2482276c64313ea02bc0e282b909da086c277853b01ce3c3c2a288848d2300942ac467fa2e62a6a321c0af03d20aac92f88850476009470746318a92421c7c94429a01a16ba213d00116f10f2e21483cb1b06109c6bb45f995a201da045c2051716082a002c0050115137e00284de88b7001422d40df800a037a1efc00507bd160600285808bef00142fc45e7800a18c2099c005026515be002856e805b001401645bf800a179a2d1c0051389161e00288f887af00141eb4585800a2aca1c1c0050705148e0028eca896b001461440e7800a039a21cc0051d5510360028e9687f700146734341800a33ba190c00510d10bce0028c8485d700146274293800a304213fc005166d012e002804a84fb00143e5427b800a1b2a0eac00511a5072e801840d20c906960028169196205bc0254189841600140ea87bd0b46162458f4161800a08e42c24135896a06bc0e8412d88661c42088c1fd1f95041643a827a80bf06cc0884021800a072a00ac73b020a0054096805f034a0a6c4c081b316221b8c0b082ab148245c4089802105e620dc3b8876b01e615ec394881d026a148c03285f1040a115c1398e250452027c0c281730d522bc20b0c12d00be005408281a50556) (ReplayFast.packedGroup 6 0x42c3a0822b203a3ebc0e791f11d5d0d1e19283631a0616b41d5860109be3afa18dc3f90789043e1b18d03021e403474e410f9c5e0d8c68183471d8607f475b8dff1b6e245c3a0874d06da0094009834b1d5215ac16b80fd063618a495f810f23310d2e6db89170e823ec4192835f069622ac08583ad0dee24b21b6cdff06c6340c1159137170e45bc7544347868e3ada1b1c327008e01941ea8ec107b20db493f8db71d3a3b0c5728eb707423abc1b18ea90cba08021b1cdb707b23a741b68ec315ca3adc2a783630e0e02f41eb436d87aa3b041b681df83be20142ff87b886db0f54760836d1d6e089c1ec8e9d00ca0e941b182011d5215b44168061063601141c343a59d8a0f6474e8db7122e1d243cc8df909f210c497a8d59203e3afa1b6c3d91d3a36dc48b87490f32153c1e9836d068a37e41d28b311d7e167444791d7078d0f661ea90691d810f5e1ea8ec107420eac7578ebf010e168439e84831ab232cc7538ec487ab15ec908410f8bc2043a1e2c0fd1d6d0eee151898e87672cbc1d1c3e515e50bf601b82fc806b00d401991fc81db130c076439fa51e13aa1c7c02b0b190e1e1fc83f323321bb480e862b123d0dee8f4816110150da64db83d516362c8c4c58b25259e2a5a1b0ce610a560052120c5ab14f609021acd1b50a3a475208cc11911c50d3e2a8820a814301040508c391129067e8aa819e869b3bb43438ee886932e34100401b9a7e006a1a3c3a70029003e00788d8850715ac14183bb063632cc2ef81de867b00fc7878474866b225404f89ac86673d843448f6286631a5434d8c86823b07bc08e4093837a43e4009809283b342740ec4327802a38ba190c0151cd90c7672388271c790bd6113907c803f336c81a8d38802300940e282f507da004400f91bb004a053e2ac8200803f025404d80cb002207141f686cf004a053c6398683100a23448bc8201045607ac00f8f0f11c5053e0088690803f071400f8375096a2f6200fc4230ca229ca008c6cf261a4af41f681c50d82142437780cb0022026c00c801f0a76127a00fc025261a1bbc962856707da154c2cc93010b9d004637780250d824b1498685670aa6027436788e30022007c20682cf029e1c8c26e42f5a6160bd4327855885eb4a7c4e58c72818b24940628a8685db0c9c2f0926285d7485401992a085cb113c47286c285971584692411f80a20f42018c35925c2047c01842a7a07a08a20f3c1e70ba50a962d98228849f00bc42942118422093a14cc0d300290a1e085831c846b3c4c1d08f48842b0a1c14782008427080c1058055123d000600082ec83c3000489341d980021ce20c5c001031506ee00086fe82db000435d41598c0a18544b040dd81ba259c6cc40dd806e00cc6a8400980120cea016cf95021500260ac8009040a06ec1658027013a225404f816d02e6004c1bd81dd005100260dd82cb004e05cc0b6822901ba1a5434d800902b202742458059005a08dc276402d83f200b41eb80c283770b2c013815921ea0a6c00480dd0be20274009906b20f61814306861504d6099c44a8bad013e076414c85c90e4e22ec4518621040a1b840dd885f00ca124a0ecc2cb004e0374133929b04d62eb4114922f00120274835907b0c1a13b48ff8b8b1176228c42f82ab07a21c9c7c7809080130374004833b03b208a4666826b04ce2eb42768e4883b30cec06e826b013a41ec1fc867d20f60274165815900122abc0ec8d2715750766648846c81bb037419d41cb81fa3972096c1eb039504ae80e88a681bb0b2c04e81d9205241ec835809d01ba076426a8457099a078409680dd03b2135422b82730bda19f40aa812b15e62d0c666822883c34b0c00a809710320f34622888883b3115c35440dd825a0b2c06e812d04e617b4539412d883a009c0838c1a8257367c6a985331cc9043633085fc81bb37441e2812d1af9034e08680d280630e0c42740038aa624ac29c4001846a0784426800119820a9c1d08c7b23b608a2000c031196a000427880028063078442682a5054d00060008c63109a084c0ec8003046a00c46128bbb194604ac5cc82691826245c8f680dc80632eec00185e103b208d401882e5197632d41b7843d066a08546608557204a18e448b85830e82157c7d9859f070e2fa2172c23503b232ec1b7857d054b0e7c1d58c7b0c823302109c235109a07640018cbb17760a94651821305c90a9600182a505cb09ac5cc42a586de0c94583842308660cd410a8027198107860008c6283b32dc411a8bbb03b24d2c3d841d9909a000463185b518f60e1c0f081d8846b000c626855b04690a4e62e880a842710b499f8212846b3f34626422d8026069210acac50e3607820f3c2f522810006190800119760a943d38bbb0e96416a0ecccc1044e2fa2000c00303b2178400081df8026247408785270ad224c40f38693190d043e48e85530636043c29c4001800233020ecc001045a32bc1168293188e07645b682350f421ebc3d387530006089c5ff8be5085e0e1c5e681df18ed0766116822703fa2f945e681d917fd00061168ca30002009410a85d3004a000c17581dd05c90bae0128fed002600e40018553067a45e428a81590c5203e210ac00103fa0094001843d069e000c21e8423052613942718bcb18a20ccc3d187a10fd61ebc175871502aa13043468c2e8003)))) (q (q (q (ReplayFast.packedGroup 6 0x3bba00bc1070572227c15a88ff02de005c072801302d209ec01f826b034a4b1c3398cb104fe05d414d8559005e22dc1ef87d517a63e3c8f880a310923b9c7ab8f5d16c6002449780c4805f05bc00b80e5002605a413d8cb104fe40cc4028204802f027413588ff002605d401f802f002e021c2468392805f03fc47f801302ea05a40b7827b01fa378c7738d311eae3d7401d8f53005e0ff21c9c08701fa0cdc976438786d60e9c45c4029805207ac2f54385937e306c1e5428790be01ac143437b804a0fe21b6c2b504e90036006849e86d3189c22d411787c6045a10fc677043d093e01b824e858306cc16043638b7212a20c9c55303250d862dd8586853f0f4c65642879146217c44987270db6491a141c29f050d01d603a8369139212cc55a407585060db4336836309e6125403a8aff209901d61f0801506c226041b6836305060dec520829d00ea0d841f0828306c60db41bd8a41130213d439287d9103e017c4c0837106ce49348518b110ca62bf21bdc3e10cda0dec88f8afc86f70f8400a898117523354588436d86d20db41f0932086db0da44e48dbd1ad90da604e836086c70d8404e88a509660f844e4436189e603f2141c36106c60f841418b0486c70d8c5588283893a0a0a1b1c49915b10d861b084b107c22b8a1b0c4f32031057e36e8c3482631fd43f987250e5e04c40c0815e86bf09d401f8de8862f1bc47ff4293a6864b74829863308bd083e1fc8e5c83af266420b417187a60bfc5c180fc82d7302c2aa8c9b0671052e2a685491ed1012e1da804b07dd039e019829b004a2e3c073816b0295039e14d8025171e033403980c901ce238a0a5c033053609b2078c039010e052c01280c900e6033c0668083171e080c014859501e22df42d98e491272046c2c940f1852603c43b4823e81e303c4293852f0fa2273c18b40f180520e4c35b8b8301e215c2019c033010e052c02381f908ae23641078083819a075c02740338ba600e403980cf01062eac4e98033066e3f34292835e8067033c012803302e239147308e5719222e120b8c0cf004a00541c2802706c60d82041c0cf004a00cc994808302e20da4113836d002a0dec1c2c8bd1d410dee0fc82b50e12042a1b6c033004a033c994808302e20da42d68e311cc20e1472b436986c20d8c00a8e0315550d8e06d8f5107323c920b8c0cf2652009461c836105fe41c428686c11cd6005408580db110a07e47644083819e4ca40128039010630e419b836105fe443449e850d08ce0da400a8e6a8107033c0128312806715ec1b680330ba6033c18985d3019e020c0b8927300e6032406789d31756033401c809511c60b3c68c40838ba615ec1b6803300e6033c066808303f203244be80cf19220ae4061408380e622b41018bab237605c41e6808325bd00ce01985d28347109c3a2403386da00cc0d1836306f60e145c28e2c870b115c5c28e4686f70db401981a306c603340678073019200541cc839b0026238c787837b03f2115c70485630a850dee4e4897511ce3a7c6ac810f01ea1acc8b98d1286c7033c72e8047019e07e415a810b0e120c9c1138eec834700cc066807301920db40d181d303f23a646fc89751392238c07a8f0f1ab1068e03980c90af6080c15a81a308ae39620d1c10b08ae08ac4be8f071c1615047974033819e03241b685ad0066068c55a88e7074e289415a810b064e3b320d1c0731d5a3c0c72e81f9056a201c00a810b12fa068a019c5ad019a033c03980c906da0d8c72e801511ce0e8400988e303f20b3c78780e71c0a3c246b18e7b0ac600cc54f436d8ba646a404a84d686c70e7455a435f8822238a1acd1a904e50d3e4fc82a3129d0d2e87289b4868f49dc79d4289851208dc5e9402da3d200b2195c26b0ab10ca61bd82cc843f087c1684153954a054a0b0c56d042605840854327815e1ae4188806f09da1a447fb84d70b010c6e643901b0a46195a17bcab515d20f7449342838012275a08fcd870506047c0678ee6823f0bdc0fc811f2176444c01e83d305fe0e2c838915f127a016c805843b0d7e1b047198763002a221428e810b252a0da2141d0bb22260c6c141811f07e50c6e08f8f8f07de3b9a17bc42905ee450485d8013112a165217bcd8704e90a0e8af86d6823f46d428f82f70506191406788c30ba63fb408f8395065e0fe217bd1b50b9a156c2aa82f68507361c1418fcd0aaa173417bd175018638ca141d345007a004c8da851f0506015c1ac8029116e13840588171019a24ea141c013170607741e742138aa6163208fc057023d073e2b5858c8267122c2cb412d839e043c34e86970d3e09d40998213025a080a099c6970b72004c34e802b0bce25cc09941cf821e1a7c0e7855105060d3a0e7c5b9039d0a0e10181ef08a1073e009869d0d2e310c9a1891d0a7207c4101410f80261a7434b869f0b7216ec24b85e708721b3c31782f50425035e207810a809f22d406480e6808f0d8c6818047236a3a746db83631a06004c02780cf01920334039809511c6043c2ca83c10c1e37e2027c3631a06011c0e791b5009e0bdc118404f808e0d8c68181cf236a3a7419383471d860cac194810f03fa0a0c6ff8ea9009e15947178db701ae089c45f410f9d6e043c1c241cf864e0d8c6818047039e46d474e41cf86360d1c76182271b6e38bc37b8e19122e) (ReplayFast.packedGroup 6 0x544033816d9492044c0be818a81e718a40798b350dce4aea079c2b9131e02a449a8acd00d619f40798b2f0dda017c4f28b670f0e205436f862905f2004c166888b09a617c435781c71656061c64385c50b8e2c6437a8b9f10dd03ce59a805f13ca03cc65b41238dc60be4054893500be27940d5840716ce0c0c96182931669017e4c78009166a05b454d86df015224d456681ad00d6048c59792010fea1c9402f8a4905560f3c0234123815205b454d8acd126a01ac0048b350dbe004c09182b903022c9c08a81b1036a29ac16d83cf216106c608a8acd015205b454d893500d6002459a86df036e292460f845d25ee42c419f92c305b6076458c4181815205b454d812305721bb40e08acd126a01ac0048b350dbe06b40098629059a222c92a872b09a61844176858907e625841de831b07f640747f08a13173e307c54e4123815205b454d8acd035a24d4599812305464b0c0f9818082db07c40048b35035a1b748138ffd131e2ccc900816d0fe90606054907b166a1b7c49a81b1079e38941148a6b041a0b6c33283030f121e143928777058e425c0c08b2b01ca3b8a0f8d00b165d05b6054893503620aa4160404d8736424c026816c835b02a40d6893483b344745354131a11e02a41d9893481e702a41d18934815302a407981058572011a054c0f3008e0aac0828a9b01522cd404e89e505be27d2082c0f3056a011a079c29b01e6461454d40f3853602a44c782f90546307c59980f3165e04141e789e4820b2cd44c781b305be04141a18a6a820b2cd457984bd131e04145938115038a18ac690837505de004c09880a30a6e238a098c13b03b103ce0548b350dbe0be45668af306ea0bbc4c783e109ee1fec3c6809d0686279453590d104ee1df409d8b27045e1cc2054c98f0026402454d80a9183e0a8c0f88b3281532b348048a9b001227944c781b315e602a459786e507c212cc83691e10fea0b64535813101e621843798b33058318f452440a9a0122a6c00489e5131e06cc37485e9221a0fb4526837507da2c6405485c315e60bbc115898f092a1314595813d06ee1ed423b8a6b0226045452486d1164d0a4e09b87d684ef2a6c111926b0fe21ddc4c7829b15360a8c60f8b33101a261c12682c514d507ce22b8046835b2b341f18af280cf06b4033829314d506b69998a9a80cf0cec4f2898f05560b640aa867d00ce0d7c3c2860d0eee2ccc1518db1035a08a4749820d0a22425c9688b2b08f62cba0d6c1df030723741014067931e0b040338b3282fb24d40528a13014e2c6480e820d226e078c88e8a6b030605f40f989e5035a2a6c15a86f726662cbc70d8b34835b05f40c18935014a284c0538b19223a29ac89b81e3203a08340f989e50b9a0f2c13b82f905b2307c00981ad10564cbc59a8b3306c215d20f9c3cf001228c459a8a9b0dbe0b6c0d6830282bb1e243b7878b05be24d40db82e905f205440ae8a4903c2062c08a8b270e3249dc31a92c307ae29aa0f0c0a5014e284c4bf8b1882bb1e243b7891522e1054609d813d14d62cac0a8883f02ba2922036c8091536078417c92c3126a06dc009806d166a1b7c18387890e4a263c566837303e6222c59341e1926a284c05282f9258606dc009829b079e0eec4f2806d166a0b7c8688c1f0f0a18ac1a18a6b0cca04ec0f0406d80da2efa1ddc3bb16650f5e0db866510d607843c243d580260a6c1518b3324be448490c821b0d5d0f3e14d90271536307c4c782a316660e763158d21073907ce59783e7159905b636f82e925121f6c0f9861f0a7e3fec2b085f310063e9c7d8873f0a361fe42e0816c879707b489b43c782e2397208bc11705ed073e2aa81ce878b19ac33486af17390ab661082ac874b000c325821286930664874431d9f1e0caa16bc2d706910ab618e847283fb0dec0ff802503ce0e942fb85d304ea465498681fd007200942fb88c30ba60ab402980510382465437e82290bba48121d6c3f31842397455782f6874b0e941bd802520f6070443b85f7253e17721d2c0250ba50dee0ff837b004a079c0ef827486f700941bd855303fe079c13a437b83fa08a41bd83a5004a40340428715075a17740f3858d255215ac2fb83c188f20caa1d6c025010a1c541bd83a5201a16241d6832b001e16a47cc8964875b00942fb43a5804a03f218ec5e506390e7604f8097118d01ee36d81a900f50e6e0d987dd06f10e5646e91368727148429486e7176204b4178437f8a3e14bc2ce8a74869b23c44dc4245940a09144894033813a00ca195ce5d04220052180d069184239744448014830f19c433a8186855b22142fc42a58a9234b214cc55108250a4657082a31505043e205810f08c107c6037837e836b100412b92af03e221f433b81b484f7199418041d7897a203a0dfc2a10a1506962528e6882ef1e5401f819a82eb0a74023416f93b635ec0eb41699d6a2c3c77283991dad03fe07f86f6823b041c19740ff837e051c00b817681cb03cc19740c58546011a043c62b0c260ab48cc403b84ae1bcc9a7811d007e053435688ec804f12f45b382df220d005e2d58017010e00ea00bc017004e41a43228204804f05d40b78509232a025c04380270452031489b81e7040a1774112826510f903160ba8027054a0a64004826b020e0a444f38b34810f005c067832a80770fe400b402f869a)) (q (ReplayFast.packedGroup 6 0x42a067c06f0022030c03280cb1e16108c6fc808f80223c2c48b87450ebe019405e8ce10042023c02340cba35241a42c040c3802234c4008809d01ce378a047c2fb0495023622b86cc80df004472e405f8b9a0b9a025c04b1f29008600085588023008406780450aea00442ac8581029e017c93f40118042033c02285750452032c00883ef00de185403f84ed0812099c0458e4904a9018e551805d968a0a8c4c940298b9a4262010c09d019e004c06580d101360254022822900ba082c100856d00421ae44b4803b0fa2052407582af04de1abc0314021819e0174100820b0ada025404d80d101960434046917311320274008886707a6240406184fb20ee1fcc397802124de0d3c321816302721f42010c0cf0402082c2b68045012a034406591730052023c0109227067a2d42061c0cf00ba0804022822922e60274480820b0ada0434046802900220f4c24a894b02de4674486808f0c26162c1d88d9b089d01760869173011a02741e9829b0572037c02e890120ee4674084405d819e1564133800105720114114808d013a004405e86b9107e022c724835d09b60174061830a821b02348b98899013a004443383d3155225ac4dc8013137620cc3fa81d114b6043415c82ab154e18f4516410d819e011411480d10d7202348b9889907a6082c100803b05e604e40758a531d19011622b804504150426008890c81bf253c4cb8cb712d502368b9808c811f033c15c8201258a037a046c09d0022033c0098b4713e6264c55182df011a080404782a3077e2d1406fc1ef0232140c12c88e2811f0044551809d13e60b7c023808d93260ae41558b450ffa293a02ece7119f6393491d8da4805300a406791a90ab100a60678dac8037006408d85728023033c00885590002081406780110ab246a400084570136025406581c5062e0fb405e91bb04d60ae4155822903ca006c0a6810d08463be409984ff0fa224ac0cb808d0c6e11a424083fa803715640008f95013a02f41938d228023033c105801b0ada0114008802184ea08a429182128037033c100401187da033c10091bb041601140088dad258a026c04a809d0196071401080df021200a400d827f00ba023c261816d230208a2047c1c5062e0fb494f91a50296023c9378a7902220a0a0b6c44b04dd052e04e8021038a033c94f8063089d040e29e8fb708310156785810300aa478c1014103889a115c92e84490846110c77391e31eba03ec08189471bc63d4c5b081da8207379c081814b0399040e7b38f5f17823d5207dcb630665015602a845703f211342ac889502d901560218337089a010c0be81810416040c02a80fb243d06062aa927882fb3e9432c4171807e215a0b6c017213505a604e80e682cf445469485a282bb00940a780010401055e03a857e82a306cc08989110479053601682048263186c34d86950add048e1228a5a822308c40fe8e3681af093c7c940939cba215442f407f83fa018e000801f8aa649fa002c005003d000622b864f0452225404982b50002154c2c685670ad607fc0fd85dd00c641a403f85d5044a048c2cb842301ae005428c40d788ae193c2ee85530b1a159c0498229112a07ec03181ff0ad6000415a807f0baa08940918267107e0af400983f30136145406880cb20d2308413580d70216059c90a82eb10c615243b281108247004c0c990f28223165c1a081a10469035e32780010aa616342b3856b03fe1774009806308ae0ab40c984dd0846146203fd0691842004c7e580d7002a042c0b48e2500fe064c18840d7875a2abc8868a591369024e000864f0bba115c1f782ff06010006000864f0aa607ec133858d0ace15ac22b82291d660c2c1e44001856a0aac327855303f644dc13582670b1a15ac29481ff0bba018c22b857b0eda1a8444a8229044a20fc8348eb30bde028c0cc9031032a108c28c80d7069a228c42f872716a24a84143889d02ae0002031c64f00121ef42a9858d0ace15ac0ff81fb0bba09ac22b906900c6070419784d1133a270c6378c5e80c705c408889c3175a0f04031809307f104460b8842309961fdc1858260806b00d46a64105802a224c25e834c800b10f400240f38ada017c2c640a987ea0c7202fc05f0aa2148428f87d308c207ec1148895240a17ec0fa8dab00db00fc476405f8aa23894079856d0a4201b47c886a90a3e1f4c40b88e1021602a402f83c68153074c05440f38ada14840368f910aa21aa428f87d311c2074c03390cf01530fe406880cb01361f44653814d00c20c2a036c66f0841019e2b680670aaa15d42c6406783f6044403381e91c4a12ac10d87ef0a4217ea033c11100bf07ec8f484fd045217741a39204804f009c54d805f24662cd202fc0671666009c54d813100be27940548935131e0ad48058b2f04124354524829514d5019e01388091535009e01383bb05360be402f89e5015224d4009898f183e078431583d506862e7c0368a6b0b120b6409d83d7166a1b9c3068393078a1082013c027020a2cca013c98f004e2c9c174805f13ca02a437181230f121e2c3b7881f02da4a24033857b02ba2cd2013c0a9126a017c4f281ab131e03cc59981230f121dbc0be8151004e2bca0bec0f31666048c3c4876f0f16263c1748b3500ce05b6054893500be27940d58151055605b2033c98f015224d402f89e50356) (ReplayFast.packedGroup 6 0xfe203cc06700f2248c26a89c9092a2b6c30b807480f3019c56d800d1a36397203ac07520122a0a03ac00d05f240fc3ff82d90536489c530810f25b9019e03c8ae3099e01e457186e9156a1414033900b1506013456c80751392129c570800d00f22b8c98184070f161c5c399813d07a6004449191ab05b20c548698a61031a43fc5074079a0162a0c03a89c9009a2b64006883a80eb003483d8ae309a2013456c81a51569019e0268ad9001a465c4e48067099e2b8c41d8071a0162a0a033d197195625d4541806701062b8a033c60b0dda0134033845700b5019e3058edd23362c0483486250d850136009804d098601d4571866d0dd2019c038929f0c1641fc22b818d0cb229341b4829880cf019c026807515c61ba498181f3059101d602680ed15a6130c03a919700f203fc541407992ea2b8436d8115001a0a8c07286aa80eb25d403380831505019e910804d809a2b6c68d80bd00cd0136491801122e62a0c0268ae300f201d2026c92312ea011402681bd028e132c5e44075808a2b6c00684c90cda402454186f925e601d44f74083801a272402681b30dbe19f417c8d13060a1e2c022892303ae2ad2026c1b30dbe003433e82f91a260c143c587330e0627240418027009a088c56d408389760592026c00d05f219f44fb83d303661b7c68983050f12207c3ec87250f1a22bc45980ed09862b4c1f48ae105220132039cadb139214c45714063804a004488a400f801e00940088c2a806701141f08062804b02540418073004a00cc5c7859504e100ce007829b0066368a039c045001e00948d480730536115c0fc8033014e09ac06e4073a2e602548d480730192033404e8045001e00940b48b8f1b2e369c6cc88e30b2a0dac1678d4b01e236846ce842d07322bcc3099228814f369c6c48da9070e3662017c0fb005d019e006820e80cb0ffc02fcf2106de26aa02ec6c5008d01562d7921e809f0c4c00640298a9a0a92007c04f008a02bc008809d0026003404a809b002a0f8400791370b9a03a480e83cd22aa164c014806105ea23dc106821b103222dc35b917304fa24e47f881a7209a27cc53882d90276015464483a9074a058c033872d22a62d1a02ad069053d013e8b98045001e013c3b6904d001a0054008809b012a0194065805500ba47a47e5405d8556011a02ac3e11082066c02e404f801e0254041802501620044006801309ae16548d4826d0626115c0fc82b90c8e08a475987a4801f0114006809b012a00441ed8013038a003c03980250192165445a804f059e09b4139845703f246a41148eb30626274c1ab8ad708d5003e008800d00ca032c4bb400d801a029c113820d002645cc0858055008a004404e801501660a6c4e4800f03c607e47f8808f12ea413402f8327146a19ec089828114c1003e0228011013a45cc89b800f011e3fc419380e7138d02ce0069173021608ec00691730216005404d80a7044e086410d801300aa0114008809d0166023c4ba904d079a164c1cf81eb0d6e22dc51a827d053a032c1058d7302c20c4427e80f28167029c00691730216086400980af002207147f88ccb0a5a013c13640a7801a45cc085801120fa40743609071011f0bfc0224055808a02bc84c8029042e1c2417f8011038a3f7c66588e2809313b446e817e801b00340378a82801b004c17c8049124606dc0068a610166015457180c3011e1ddc3c2882b01a2086c05b8974811f030c0248013014e033c2e385cb011e448473388de811f383c11c808e81a30be406840cf8026012417c80c3014e003453080b300aa2b8c06780d1a242489a067c665041a432c16189c9049a090413640a792460034530805515c619940598049019e0b1c106901d1582029c02480c31246003453080b300aa2b8c33280cf036e1b7c181878b05d203444ba40cf8186248c0068a610166033c56d8d1b07f23a2a068c18b058e044c10691211469033e061805515c6003453080b3027604fc4e48ad9098e0cbc00a8e8f020e12dc56640c3801a298405982ab057225d451a87fd15c102de913829124be486435740558012003453080b30092030c56c805515c225d405b82ab0ffa28d202ac2b910c218342ba87c30e6a089c80e80548187030c0068a610cce00244e4813b016608a410682c7225a1dec56d8733156e320c2518acc818700240248457016d02ce16d82d915c600244e4400d92460be40248013016604dc0068d12816f030c27686150c1a02dc4618408818709bc13a80e3007e049c42d812d0a69003604f8217097200343ae40b3809202cc7fc8ad8816711c406789c9009244745608217036e02cc06882d5033208fc79980c281a3085c3378ae30dbe05e2067c049223a2b044658ff9016619dc1cb8ad9018700541f981172505023e0fe820280df28c491982b50dee202494683090d7e1af40c6897515c6272456d8e1b14c21c4c169824d15c21dcc51a4055802a00fc1bd805508ae02340378809021616ac1bd808d0b12115c009808f12e60d82047c5512342262428b8a6280ab0fdc7c78055011e005c2d5806e811f0c9433185a7042237e4211890680df07f41004045802201146f1406582ba0812022c0111dce030c03280450186019403780cb22e6027404d8229019e03440ae8065004245cc04781611bd10346061806501960274105808f064e))) (q (q (ReplayFast.packedGroup 6 0x39c2a8887723921ee48d080b302360e341e680b900c2202c31482b100da024a059c00f028a46ec61c80b2828b07f4098414399c2003209fc13f0261004e2e58012827f07f4046413188ae03fa086c89502e1040e3f391191bbd03a601f812e81a309bc0b88274819f16ac09740b18596351204cd1ef21d6040a042c23711e5008e22b808520f6042c30b8c3d0002008c042845708f6275422b80850c2e41ec0128c3d0002004413586150c0a183405280b11f2a003404c826707a20664818822120160d2a058d07b076a04c48798cab01a62bcc8728a6c813304340124085810a029c0288617187a09ac22b8153002a3be457940858c2e30f400080a70047338401140118012004201ac2fd049e00d2008c4570452004405286050c2a000422b8085061a02c434a869b0662026431a821b027d02c604280d10022185c61e80010162438c02482048163115c13380010d4e1ba410280b100923922058c0dd014e0caa008c617187a099c30286150002115c818866f15ce20fc1688831043e065c0748b7d022a033c5c580b10af22ca41988010827f042c44a82290b6e0812031cf9500c504f698d800c8273408c65c41379f2a0032059cfcb0019003e00780b28027004c1964055801e0152099c00f120d04be007885a8247003c0914093801e024a090c00f0785041600781048237004c1bf4119801e197a08bc0130369045600986c88077004c01d40a1801e0282018c00f0061044e00781e68223004c758410f80260cd2001c0130005043600981588217003c36b41098026081a07fc00f051903f600782f680b3003c02c40fb801e0d32079c00f048503c6009819281db003c27040e9802611ba056c00f0159039e009836081cb003c0ee40df801e224a06ec00f01f903460078714816b004c05a40cf80261b5205cc0130171033600986b68197003c84d40c9802627c2061c0130d5d02f60078380816f004c0a140b1802647ea057c00f0e4d02a6007889c814b003c42740a3801e217a04ec00f1175026e00989ac812b003c461408f801e228a041c01312c102060078fec80f7003c6934079801e145a03bc01303a901d600988b680e7003c4854071801e24a2022c00f128900ce0078908804b003c1f94021801e0fd2008c0a9001f011401980b1001e00942ac80110c32181c0098e07001e00940108685011500ce019808e808b003c01280210ab230f4012801119c2008c007403380220e2c0078023001e00940198559002200948e78ce08067003c0008690801f00cc039816b001d00ce0388045230a01cc8268075006603144c04033a30a01c40398033008d01d602290bf162101ce031807180e2074c0e28025002241c435f809b012a26b40b34071804a0802028c0250bed0076012804d03f2453c00e804d04d6009401c807700a2015c02981ff08ae3fb438a81c10dfa01c47e68b2d032101c628f8c6880df00942e9401d804a00e403b805100ae014c02681f903fe32ac012800d08ae099c1358229003a01bc0e086fd07e6121c277406f869a0284713815b24c1019e012812e809b00940fe812e803b047c00e404380ce2b8c01180630dee2a0c4ba8043009a009c009800d156a12dc041806f0be2180c308807104f629840a29119158e051488c804300c61bb401180130d5e196a038c9750046018c37b8a8300ce2b8c0418043073a489a037c9750046018c37b8a8300ce2b8c36f80430dda00341668ad3022a01bc129922680df0df4355406792ea018c0218023009a009c006907b139203d40378a830c1a0b34569811507261cd456c8081027a09443558279244d018e0318adb00860134013800d00ce27240378a83244e412c1a18a6080cf010c7fe804d004e002457184ad0086008c009800d1506489c81f82db036a2982021cae100e22a0c37180671392008c0268027001a25d498180f506ca1aac6ac8ad3022628d493b880d14c21a0413482d90942010c74484311d2901c6805806300ce2724570804d004e2b6c25781af1bc21fcc397897501ea0a8451a829514c20c7c9198ae280cf008c03190272605018e023802380c601c4026897505722b840118ae300c641ec4e4845708f62b6409e8027094603d40d4829b001a0de40bd878a80c72b6c14d800d056a2a0c0ab89ee80470a6c0268027001a008c56d84ad056a27ba011c023056a2a0a011c04d004e2ad425b8975053600340d986df060e1e243c287870eb6205404181c105722b841b2863d0f6e2b4c51a8a6104ae04840a2896f00461bf40f1820d0512028c1198a0e809b02744e4804d14c2018c57182dd00e5018e033933300c5019e04e89c900c601e40338adb08ae0adc15488db15c225d451a807b15c5013604e89c900c601e40338adb052a28d403a8ae3009a0adc570807b12e90136031830f141e0a5451a807900ea2b8c18482ef009a2b6404e89c900ce2b6c03181c3124625d40528113048d01d630b86ea80e7013456c809d139204f4033921715b602bc629807315c2182c03a409d80ce003404e80b280c700340338063016703f410740639506018c4ba804d013a020c57189c900ce485c56d86e500f200344648a612056089c46d407980f22b8c057897501662a0c04e8082816702bc15a8975004a108c00685b1089232f2057c067001a072c03383f880f3019c03c80a78022) (ReplayFast.packedGroup 6 0x20e4620401f803e099c1328021001a04e2010c01f05720ad4155826504ce0934023857b007a408c013801f04ce099422c84550572011c2ee82ab08ae00a40108e4f02323e04231800f09fe130c2df8228808f00a40458f94807b028c04780af1af20354054401f803e00f4014819c807b00a4105827503be154c100856d003e027c023803d01d608a2023c28f012e026a00fc029008e09a410582010ada178c2a98ddf03be08a403c801e808f011c0148201041615b405281f6808f09d401482010416096c10a81ef008e0434029c0290119011e014820b152a31cc061919900da04040b8403d83ee040c00c9264807300947e5402f876a0092014c113009a07e422b80390052029c01291b5226e147c028806f045205249024029807200f402682ab08ae07f464e91130052076c3a3877f00de01442298155027e09cc08f802f016d00e602681fd03f2115c0728047014e009489b8ff300720254028822900de02d402981c102920222023c457008e003c72e80b3012a08a4037805100ae05240cf4047801a0c4c01dc057012900ce99b874f247d00c62878f1a8013219c04e80df01f6074409140038012402c0014009801200c403488090007000c50540318012000c018803b141900c640480910013000c50480b9101200244ab82b5052a280415080468013286c0048092800700c4510800300762862018c083133600c401984d1038204740838a11142e430c2528a0505b63bc2019c959010e287c151804712b2021c5098a1f0bea1b7c01981b70556280c0df806b0085021e15c803112b200cc0438a030686281416d804300d6342c0fe87c0810f05d44ac40318106266c4ac867d143200c403480e70572021a041c0ab12b2020c50182df05721ff450f40ab92b2020c043c1751405020e155808314320b7c0aa89590dbe00cc0db8087142612ec96680f5143e0d0c0bb8a050cca04ec8a187ad049a2c5a043c959010e031450f408382aa19f401980310686020a018ca21140a00c40558032806300cc04980b91132281450582db0062284c50883e516420a6c380403185b619942568423037213cc0368a1107ca057c59087f30536205434785f10062044c13a40b98172031c919900b1439031e4048090817328148058033143201a415d90270157266c05590d48077046c004c0092466282a004ca1f017225648ce800913360b6401d40b9815600ca049c0691441024615a84f300da409c04840698066287c034809312b2282c38580ab87ca2842034c0831462020c0aa80a31282282c151895f233a01a43fa82db142a1c943b7881f0246054493d8a02812728c4041c99b010613cc0074083802a0f9409a808281230ad444a80cb02160db403f820a8107287c01dca050076280c048895880f30a2c13a405d851608a202dcd851e0900de10b8900803b12440e084d1021246948af83530049004610e83b880070044001805b0265004600880230022115c374907b04e61a8c934807920b1004613a861500061a5430686e9071e014410540038dd20044353866b21e6000c92b40118dd200742d2803701721a4c3638011004a02ac0648351018e016c00e86e90b76004401280ab0106161404984570236045c02e40c7815603242bb84570dd221fc14b40b98b76004401280ab01061ba43f283d0806f02ac064845702361ba435280370c92080a055c5b90dd214a408a82f0803b1ba408d87350cda00dc22b818280070044001847b0e6a0e5401240038006115c01186a8800703c41b180110dd200941e585cd05e2000c00e405b8c2e016c05c8011004a133c374873505e2102c29a850905ca063c05540b98b76115c19c4011802202e425f40118dd2004435184bf099e41ec03c813304e609d415590588023004425f4063815e023c05180910139013e0d983070f121c940634031857208a400482010b56062413a402b8382134437d90f9013e0512010c02b1cba30ac01081cf057230ac2aa816b24fd0086725836719f10046010869f0022133c223812d01ba2222008c043009e00c4031860d0d361a5401b8ef3187a0c4c15f907b00421a7c052835b002204cc03786f71942270493780db01d1018e01886950d36013c61e860d006e41ec010869f06d60dc4099806f006a12145cd81311a2100c661e867d0d3e0084018404fa39e008434f867d01ba00c201bc553071d00c67858f431bc63d6c44480370b2218c2015ce5d01e639aa010c69b0d2a1a7c30a8605004200ac15340218256473c0108031009e3972018c0630d2a1a6c15f803107120452095c14d01b903c65be812a80c72df434f82288043053401083b50012050434f80a10452042c2d480f100c5053634f84c513a905061db81410da5052e0798e5c8283131401040f38caa010a05bc2e3057a472a02ac0550082115c00783370ec6005c28f8521014213445d689c303821bec22980f317a6050436080b706a60d2202ac055041505260e090c2828f115c00b40e98646439200bc01701d105163608126827f444c8af80dc826314f40d18f92825b0054007411b8c1a141c22b825e82332adc007411788460e1207ec2b3075d039e159811680770aac01d40b988ae04b2018c03106a902ce07e81190085007600e820a812701b422b86f680db029c22b8145040203740a2813f0262162422b81df18e6)) (q (ReplayFast.packedGroup 5 0x368a002c5cd000500060008011000e00140ef826e800f00040038029040200fc0674007800200441364005800200a4105400188ae005c00284571cda002c00389170e823ebc00f82ab05720ad40088029006600041028c41026e050c0168df90846123c2f08463004603e421a80d31dea00640e48237002a05cc1c184650ca1005607082e109b9002e22b80050641001e0028457003e3c72002c147003e115c0148007006617c4011802107a600545618029003e00d49458007001600cc01180011a16009c01085f107a600540128df9000a00a400f80352516001c00580330046000415c8d0b004e00842f883d3002a00946fc842301f210d43a18fa71a8a02c47e24025874200a4012805b01b50096012804b076a019200ac2ab05720ad414d80151302107c547804f036601cc0df8070804300a400f80352516002c00387490f3200cc68580270002115c010802f106a0e9c011801f057200a469980311bf2108c21680f923ae34ba018c00119c100be014801f006a4a2c3a48799001600cc0008ce12171008666e913d19ad002e00f80291a2e001e014801f006a4a2c3a4879905720ad414d8007001600cc2f8800100423bcc013803101b6010c025802e806300a485c801500622552010c00706de010a005c0070052007c01a928b0e921e640058033000200841d381431cb900862a4802080670044139400b8052007c2bd800a806342e44c08a8f025201ac31f8070805f00bc02f40278e8a40041d58b5480430d147ac40078022001c00082728017050c0a54007803e3c6c0148205056a007c0088273004200d494587431f4e1d143af87490e3a152415582b908ae0a6c7688c491cfa390406c8143005a04dc1148895045607ac0248237006e476c124802702aa027c0888f05000e030405f8f1901ee316c7f583190b22002c092919300ee106403e81bb0062188c95140278d1a265c04c806b008900866b3801f88ae005c008835880333a1c7148c151e9d0046008801920d200a49184011803242f400c9069005208141058457050a0044114889504ce015402082650572114c00f80ef23960f4c05083910292018a008c229112a0104050805902e600440c285b6803f114c07784750279004612e80108033009c13384570a96007c01081fb05560ae41328e25239629cc00f9137045600a4402826300321f3c01980391bf1009e010801f005208040f680270bc6154c0ef88d51bbd009e010827501c6007c014820103d600fc08681270026014a010c0290416115c00f8e250052082c1328267003e387c8e58a7308ae228406b8747102215741028229010a1744021931509b2) (q (ReplayFast.packedGroup 4 0xc00081470415000e003800d000202b4013864500310006000800900fe000413a81fb0012000c046880520d215ec1b682ab000e003400f8273049a00ac0108023004a472c00d8262800707f4000c007001a000c1058205055600a4000803500c22e348dd880b000a0044005802f001e005c02080bd00ea0cdc066838321be1fda007c003040a001c00680012376082c01a8005005e2e3401480a7217a00740904003800e0034001806708ae039411487052352009a001c007001a003c076801900ce020400790bb1f9a42f405380510452147c090800304e600b40e08fac801f001c006803b004d002602182b9101203fc8348009002600cc007804d00620802007c00901fe004c017858900da08a40fe852304020054068400981fe162c2c490690012134c6ef800f0dda18ac326805d2331002607f90690012003e0fe800f04010026036811b068618ac08780088063007c19482d6801f0fac00f400980f6003c0188008805708ac01e400984560022001c02b0005000600092f8806b08ac462403381fa000a009c013000500c61158104805f3fdc001402d845633fa014c00117e1009e0008bfa804b02ec0014023a26e000a010ce250005007e0009214803300048454017879a000a00ac1eb0005004611b80028017086c00140078002) (ReplayFast.packedGroup 0 0xc8348007001a000401f8009000a023400f8895045a04ba002c1fd0007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30176 : (runProg 6 (evenMask 217) (s30176,get4 s30176 0) p30176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h56 h70 h76 h82 h84 h86 h88 h90 h94 h100 h102 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),Z5439,(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2087,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2087,Z2087⟩,⟨Z2994,(R Z7343 u94 94),Z2994,Z2994⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4432 u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1366,(R Z5713 u100 100),Z1366,Z1366⟩,⟨Z2328,Z6618,Z2328,Z2328⟩,⟨Z3183,(R (R Z7607 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z492,(R Z4747 u76 76),Z492,Z492⟩,⟨Z1628,(R Z5806 u102 102),Z1628,Z1628⟩,⟨Z2495,Z6822,Z2495,Z2495⟩,⟨Z3326,Z7738,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z5026 u56 56) u76 76) u102 102) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1893,(R Z6102 u82 82),Z1893,Z1893⟩,⟨(R (R Z2670 u20 20) u56 56),(R (R Z7165 u44 44) u108 108),(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,⟨Z3604,Z7852,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1059 86),(R (R Z5507 u56 56) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2135,(R (R Z6473 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R (R Z4556 u100 100) u102 102),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1404,(R (R Z5740 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2354,(R (R Z6654 u44 44) u108 108),Z2354,Z2354⟩,⟨Z3224,Z7649,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z557 79),(R Z4863 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5832 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6849,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,Z7763,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5124 u56 56) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1930,(R Z6174 u82 82),Z1930,Z1930⟩,⟨(R u113 Z2738 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4034,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1180 u88 88),(R (R (R Z5622 u56 56) u102 102) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,Z6543,Z2170,Z2170⟩,⟨(R Z3096 u44 44),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z370,(R Z4606 u102 102),Z370,Z370⟩,⟨Z1468,(R (R (R Z5765 u56 56) u100 100) u120 120),Z1468,Z1468⟩,⟨Z2371,(R (R Z6683 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u127 Z3250 127),(R (R Z7679 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4898 u56 56) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1773,(R (R Z5863 u56 56) u120 120),Z1773,Z1773⟩,⟨(R u49 Z2544 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,Z7793,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z788 79),(R Z5150 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,(R Z6219 u82 82),Z2015,Z2015⟩,⟨(R u63 Z2820 63),(R (R Z7241 u82 82) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4112 u56 56) u76 76) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1271 90),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2214 u44 44),(R (R Z6582 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3126 63),(R Z7549 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4668,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5786 u56 56) u100 100) u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2401,(R (R Z6750 u82 82) u88 88),Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R (R (R Z4999 u56 56) u76 76) u120 120),Z694,Z694⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z7129,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,Z7828,Z3553,Z3553⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5173,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2041,Z6323,Z2041,Z2041⟩,⟨(R u113 Z2946 113),(R Z7272 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5460,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2108,Z6410,Z2108,Z2108⟩,⟨Z3002,Z7360,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z232 65),Z4464,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1375,(R Z5717 u102 102),Z1375,Z1375⟩,⟨Z2339,Z6626,Z2339,Z2339⟩,⟨Z3195,(R Z7633 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4810 u56 56) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5810 u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2503 u108 108),(R Z6832 u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3351,Z7748,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z739 15),(R Z5032 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1911,Z6130,Z1911,Z1911⟩,⟨(R u84 Z2682 84),(R (R Z7174 u82 82) u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z5599 u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2143,Z6478,Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4572 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1421 90),(R (R Z5751 u56 56) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2358,Z6659,Z2358,Z2358⟩,⟨(R Z3228 u94 94),(R (R Z7655 u44 44) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z576,(R Z4874 u102 102),Z576,Z576⟩,⟨Z1724,Z5843,Z1724,Z1724⟩,⟨(R u113 Z2531 113),Z6856,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,Z7768,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),Z5131,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1938,(R (R Z6190 u82 82) u94 94),Z1938,Z1938⟩,⟨(R u113 Z2745 113),(R (R Z7213 u82 82) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4078 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R Z5635 u56 56) u120 120),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨Z2180,(R (R Z6549 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3106,(R Z7530 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u70 Z380 70),(R (R (R Z4612 u56 56) u102 102) u120 120),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1490,(R Z5769 u100 100),Z1490,Z1490⟩,⟨Z2380,Z6695,Z2380,Z2380⟩,⟨(R u127 Z3254 127),Z7685,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4911 u76 76) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,Z5871,Z1787,Z1787⟩,⟨(R u49 Z2548 49),Z6881,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R (R Z7803 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5154 u56 56) u100 100) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2024,(R Z6230 u82 82),Z2024,Z2024⟩,⟨(R u127 Z2849 127),(R Z7249 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3699⟩⟩,⟨⟨⟨Z152,Z4158,Z152,Z152⟩,⟨(R u90 Z1324 90),(R Z5678 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2237 u108 108),Z6590,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4696,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5793 u56 56) u102 102) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6757 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7714 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z5008 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨(R u113 Z2622 113),Z7133,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3561,Z7832,Z3561,Z3561⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5180 u56 56) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2051 u56 56),(R (R Z6331 u44 44) u108 108),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2955 113),(R Z7276 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z5478 u56 56) u102 102) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2113,(R (R Z6430 u44 44) u108 108),Z2113,Z2113⟩,⟨(R u90 Z3006 90),Z7382,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4514 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1388,(R Z5723 u102 102),Z1388,Z1388⟩,⟨Z2345,(R (R Z6634 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3201,(R Z7640 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4835 u56 56) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1657 u88 88),(R (R (R Z5814 u56 56) u102 102) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2510 49),Z6840,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,Z7752,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),(R Z5040 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),Z6139,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z7191 u82 82) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1135,(R Z5610 u100 100),Z1135,Z1135⟩,⟨Z2153,(R Z6498 u94 94),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R Z7509 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4578 u56 56) u100 100) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1427,(R (R Z5756 u100 100) u102 102),Z1427,Z1427⟩,⟨Z2362,Z6670,Z2362,Z2362⟩,⟨(R u63 Z3234 63),Z7663,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4883,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1736,Z5849,Z1736,Z1736⟩,⟨(R u113 Z2535 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3454,(R (R Z7777 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z763 15),(R Z5138 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2001,(R Z6203 u82 82),Z2001,Z2001⟩,⟨(R (R Z2776 u22 22) u56 56),(R (R Z7227 u82 82) u94 94),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4090 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1257 u26 26),(R (R Z5650 u56 56) u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2184 u108 108),Z6555,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3115,(R Z7539 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u70 Z394 70),Z4636,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1495 u94 94),(R Z5774 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2387,(R Z6731 u82 82),Z2387,Z2387⟩,⟨(R u127 Z3259 127),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4919 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,(R (R Z5935 u44 44) u108 108),Z1808,Z1808⟩,⟨(R u113 Z2568 113),(R Z7085 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3505,Z7815,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R (R Z6275 u44 44) u108 108),Z2029,Z2029⟩,⟨Z2912,(R Z7254 u82 82),Z2912,Z2912⟩,Z3706⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4178 u56 56) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5702 u56 56) u120 120),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2295,Z6603,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7561 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,Z4714,Z455,Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5798 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6783,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z710,(R (R Z5015 u76 76) u100 100),Z710,Z710⟩,⟨Z1837,(R (R Z6011 u44 44) u108 108),Z1837,Z1837⟩,⟨(R u113 Z2633 113),Z7148,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R (R Z7836 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u84 Z952 84),Z5186,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6362 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2965,(R (R (R Z7284 u44 44) u82 82) u108 108),Z2965,Z2965⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1052 86),(R (R Z5503 u56 56) u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2130,Z6454,Z2130,Z2130⟩,⟨(R u90 Z3011 90),(R (R Z7429 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4542 u56 56) u120 120),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1393,Z5734,Z1393,Z1393⟩,⟨Z2350,Z6642,Z2350,Z2350⟩,⟨Z3214,Z7644,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4854,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5820 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6844,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R (R Z7759 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),Z5090,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1925,(R (R Z6151 u44 44) u108 108),Z1925,Z1925⟩,⟨(R u113 Z2727 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3886,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1168,(R Z5618 u102 102),Z1168,Z1168⟩,⟨(R Z2159 u44 44),Z6534,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,(R (R Z7521 u88 88) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R Z4586 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5760 u100 100) u102 102),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2366,(R (R Z6678 u44 44) u108 108),Z2366,Z2366⟩,⟨(R u63 Z3242 63),Z7670,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R (R Z4891 u56 56) u120 120),Z618,Z618⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5857 u56 56) u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),(R (R Z6869 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3462,(R (R Z7788 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5145 u56 56) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2007,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2007,Z2007⟩,⟨(R u86 Z2788 86),(R Z7237 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4106 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1264 90),Z5656,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2188 u108 108),Z6563,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7544 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4658,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,(R (R (R Z5780 u56 56) u100 100) u120 120),Z1503,Z1503⟩,⟨(R Z2396 u102 102),Z6742,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3264,(R Z7698 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z681,(R (R (R Z4963 u56 56) u76 76) u120 120),Z681,Z681⟩,⟨(R Z1814 u100 100),Z5959,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2573 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3522,(R (R Z7824 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5163 u102 102),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2034,Z6310,Z2034,Z2034⟩,⟨(R u49 Z2921 49),(R Z7265 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3719⟩⟩,⟨⟨⟨Z194,Z4354,Z194,Z194⟩,⟨Z1343,(R (R Z5708 u100 100) u102 102),Z1343,Z1343⟩,⟨Z2318,(R (R Z6610 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4733 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1606,(R Z5802 u102 102),Z1606,Z1606⟩,⟨(R Z2477 u44 44),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,(R Z7728 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5021 u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1879,Z6018,Z1879,Z1879⟩,⟨Z2645,Z7159,Z2645,Z2645⟩,⟨Z3591,(R (R Z7845 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z5190 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z6374 u88 88),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R Z2989 u26 26),(R Z7290 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R Z5440 u56 56) u120 120),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2104,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2104,Z2104⟩,⟨(R u90 Z2995 90),(R (R (R Z7348 u44 44) u94 94) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4444,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1367,(R (R (R Z5714 u56 56) u100 100) u120 120),Z1367,Z1367⟩,⟨Z2329,Z6622,Z2329,Z2329⟩,⟨Z3184,Z7612,Z3184,Z3184⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1629,(R Z5807 u102 102),Z1629,Z1629⟩,⟨Z2496,(R (R Z6824 u44 44) u108 108),Z2496,Z2496⟩,⟨Z3328,Z7741,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5027 u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1894,(R Z6103 u82 82),Z1894,Z1894⟩,⟨(R Z2671 u20 20),(R (R Z7166 u44 44) u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1063,(R Z5589 u102 102),Z1063,Z1063⟩,⟨Z2136,(R (R Z6474 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u63 Z3037 63),(R (R Z7469 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R Z4560 u100 100),Z300,Z300⟩,⟨Z1413,(R (R Z5747 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2355,(R (R Z6655 u44 44) u108 108),Z2355,Z2355⟩,⟨(R Z3225 u94 94),Z7650,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4865 u56 56) u100 100) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5835 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,Z7765,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z754 79),Z5127,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,(R (R Z6178 u82 82) u88 88),Z1932,Z1932⟩,⟨(R u113 Z2739 113),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4038 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,(R Z5623 u102 102),Z1181,Z1181⟩,⟨Z2171,Z6544,Z2171,Z2171⟩,⟨(R Z3097 u44 44),(R Z7527 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z375 u6 6),(R Z4608 u102 102),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1469,(R Z5766 u100 100),Z1469,Z1469⟩,⟨Z2375,(R (R Z6684 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3251 127),(R (R Z7680 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4901 u56 56) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1774,(R (R Z5866 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2545 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,(R (R Z7798 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z792 79),(R Z5151 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2016,(R Z6222 u82 82),Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3691⟩⟩,⟨⟨⟨Z139,(R Z4116 u76 76),Z139,Z139⟩,⟨Z1287,(R Z5671 u100 100),Z1287,Z1287⟩,⟨Z2229,(R (R Z6583 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z7550 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4672,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5787 u56 56) u100 100) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7708 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z695 u6 6),(R Z5001 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1822,Z5990,Z1822,Z1822⟩,⟨(R u49 Z2598 49),Z7130,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3557,Z7829,Z3557,Z3557⟩⟩,⟨⟨Z917,Z5174,Z917,Z917⟩,⟨Z2043,Z6326,Z2043,Z2043⟩,⟨(R u113 Z2947 113),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R Z5461 u56 56) u120 120),(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2109,Z6414,Z2109,Z2109⟩,⟨Z3003,Z7375,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z233 65),Z4498,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,(R Z5719 u102 102),Z1376,Z1376⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨Z3196,(R Z7636 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R Z507 u76 76),(R Z4829 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R Z5811 u56 56) u102 102) u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2504,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2504,Z2504⟩,⟨Z3352,(R (R Z7749 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5033 u56 56) u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,Z6131,Z1912,Z1912⟩,⟨(R u84 Z2688 84),(R (R Z7177 u82 82) u94 94),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3618⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1129,Z5601,Z1129,Z1129⟩,⟨Z2144,Z6482,Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4574 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5753 u100 100) u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2359,Z6662,Z2359,Z2359⟩,⟨(R Z3229 u94 94),Z7657,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z579,Z4876,Z579,Z579⟩,⟨Z1725,(R (R Z5844 u56 56) u120 120),Z1725,Z1725⟩,⟨(R u113 Z2532 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3439,Z7769,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z760 15),Z5134,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1941,(R Z6194 u82 82),Z1941,Z1941⟩,⟨Z2750,(R (R Z7214 u82 82) u88 88),Z2750,Z2750⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4080 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),Z5636,(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨Z2181,(R (R Z6550 u44 44) u108 108),Z2181,Z2181⟩,⟨Z3108,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u70 Z383 70),(R Z4616 u102 102),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1491,(R Z5770 u100 100),Z1491,Z1491⟩,⟨Z2381,Z6703,Z2381,Z2381⟩,⟨(R u127 Z3255 127),(R Z7688 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4912 u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,(R (R Z5872 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2549 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R (R Z7808 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5156 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2025,Z6255,Z2025,Z2025⟩,⟨(R u127 Z2850 127),(R Z7250 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3701⟩⟩,⟨⟨⟨Z159,Z4164,Z159,Z159⟩,⟨(R u90 Z1330 90),(R (R Z5690 u56 56) u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2238 u108 108),Z6591,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4698 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5795 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7715 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,(R (R (R Z5009 u56 56) u76 76) u120 120),Z704,Z704⟩,⟨Z1830,Z6006,Z1830,Z1830⟩,⟨(R u113 Z2623 113),Z7135,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3572,(R (R Z7833 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z949 84),Z5181,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2055 u56 56),Z6346,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u113 Z2956 113),(R Z7277 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),(R (R Z5491 u56 56) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2115,(R (R Z6431 u44 44) u108 108),Z2115,Z2115⟩,⟨(R u90 Z3007 90),(R (R Z7388 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4516 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1389,(R Z5724 u102 102),Z1389,Z1389⟩,⟨Z2347,(R (R Z6635 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3208,(R Z7641 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4846 u56 56) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1659,(R (R (R Z5815 u56 56) u102 102) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z6841,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R (R Z7754 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5051 u56 56) u76 76) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),Z6143,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2707 49),(R Z7195 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1150,(R Z5611 u100 100),Z1150,Z1150⟩,⟨Z2154,(R Z6507 u94 94),Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4579 u56 56) u100 100) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u84 Z1429 84),(R (R Z5757 u100 100) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2363,(R (R Z6674 u44 44) u108 108),Z2363,Z2363⟩,⟨(R u63 Z3235 63),Z7664,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4884,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1737,(R (R Z5850 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2536 113),Z6865,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,Z7779,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z764 15),(R Z5139 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2002,(R Z6207 u82 82),Z2002,Z2002⟩,⟨(R (R Z2777 u22 22) u56 56),(R Z7228 u82 82),(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4092 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1259 u26 26),(R (R Z5651 u56 56) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2185 u108 108),Z6558,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3118 u108 108),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z397,(R (R Z4638 u56 56) u120 120),Z397,Z397⟩,⟨(R Z1496 u94 94),(R (R (R Z5776 u56 56) u100 100) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2390,(R Z6734 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z7693 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z669,(R Z4920 u76 76),Z669,Z669⟩,⟨Z1809,Z5943,Z1809,Z1809⟩,⟨(R u113 Z2569 113),(R Z7088 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3506,(R (R Z7818 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2030,(R (R Z6276 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u49 Z2914 49),(R Z7255 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4180 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5704,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2300,Z6604,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z7562 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R (R Z4722 u56 56) u120 120),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5799 u56 56) u102 102) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,(R (R Z6788 u44 44) u108 108),Z2454,Z2454⟩,⟨(R Z3316 u120 120),(R (R (R Z7724 u44 44) u94 94) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z5017 u76 76) u100 100),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1839 u44 44),(R (R Z6012 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2634 113),Z7150,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,Z7839,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z953 84),(R (R Z5187 u56 56) u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z6363 u88 88),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2966,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2966,Z2966⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1053 86),Z5504,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2131,Z6462,Z2131,Z2131⟩,⟨Z3012,(R Z7434 u94 94),Z3012,Z3012⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),(R (R Z4544 u56 56) u120 120),(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1394,(R (R Z5735 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2351,Z6643,Z2351,Z2351⟩,⟨Z3215,Z7645,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),Z4855,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5825 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6845,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R (R Z7760 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5099 u56 56) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1926,(R (R Z6152 u44 44) u108 108),Z1926,Z1926⟩,⟨(R u113 Z2731 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1176 u88 88),(R Z5619 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2167,Z6535,Z2167,Z2167⟩,⟨Z3086,(R Z7522 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),(R Z4592 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u84 Z1438 84),(R Z5761 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2367,(R (R Z6679 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z7671,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4894,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1763 u102 102),Z5858,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2541,Z6873,Z2541,Z2541⟩,⟨Z3463,(R (R Z7789 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z768 15),Z5147,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2009,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2009,Z2009⟩,⟨(R u86 Z2797 86),(R (R Z7238 u82 82) u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4109 u56 56) u76 76) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1265 90),(R (R Z5660 u56 56) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,Z6566,Z2189,Z2189⟩,⟨(R Z3122 u108 108),(R Z7546 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4660,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1504,(R (R (R Z5783 u56 56) u100 100) u120 120),Z1504,Z1504⟩,⟨(R Z2398 u102 102),(R (R Z6743 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),(R (R (R Z7700 u44 44) u94 94) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R (R Z4981 u76 76) u100 100),Z690,Z690⟩,⟨(R Z1815 u100 100),(R Z5962 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2575 113),Z7114,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,(R (R Z7825 u44 44) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5164 u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2035,Z6311,Z2035,Z2035⟩,⟨(R u49 Z2932 49),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4358 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1356,(R Z5709 u100 100),Z1356,Z1356⟩,⟨Z2319,(R (R Z6611 u44 44) u108 108),Z2319,Z2319⟩,⟨Z3175,Z7590,Z3175,Z3175⟩⟩,⟨⟨(R Z484 u26 26),(R Z4740 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1617,(R Z5803 u102 102),Z1617,Z1617⟩,⟨Z2478,(R Z6802 u88 88),Z2478,Z2478⟩,⟨Z3322,Z7734,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5023 u76 76) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1880,Z6019,Z1880,Z1880⟩,⟨Z2647,Z7162,Z2647,Z2647⟩,⟨Z3595,(R (R Z7846 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u84 Z1005 84),(R (R Z5191 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2083,(R Z6375 u88 88),Z2083,Z2083⟩,⟨(R Z2990 u26 26),(R Z7292 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R Z5451 u56 56) u120 120),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2105,(R Z6391 u88 88),Z2105,Z2105⟩,⟨(R u90 Z2998 90),Z7355,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4454,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1369,(R Z5715 u100 100),Z1369,Z1369⟩,⟨Z2330,Z6623,Z2330,Z2330⟩,⟨Z3192,(R (R Z7623 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u90 Z502 90),Z4757,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1630,(R (R (R Z5808 u56 56) u102 102) u120 120),Z1630,Z1630⟩,⟨(R Z2501 u108 108),Z6826,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3331,(R (R Z7743 u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5028 u76 76) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1896,Z6110,Z1896,Z1896⟩,⟨(R (R Z2672 u20 20) u56 56),Z7168,(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,(R (R Z5595 u56 56) u120 120),Z1075,Z1075⟩,⟨Z2141,(R (R Z6475 u44 44) u108 108),Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z7470,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4564 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5749,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2356,(R (R Z6656 u44 44) u108 108),Z2356,Z2356⟩,⟨(R Z3226 u94 94),Z7651,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z567,(R Z4867 u100 100),Z567,Z567⟩,⟨Z1712,(R (R Z5836 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6852,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,Z7766,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),(R Z5128 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1935,(R (R Z6179 u82 82) u88 88),Z1935,Z1935⟩,⟨(R u113 Z2743 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩⟩,⟨⟨⟨Z88,(R (R Z4040 u56 56) u120 120),Z88,Z88⟩,⟨Z1190,(R Z5624 u102 102),Z1190,Z1190⟩,⟨Z2172,Z6546,Z2172,Z2172⟩,⟨Z3099,(R Z7528 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z377 u6 6),(R (R (R Z4610 u56 56) u102 102) u120 120),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1470,(R Z5767 u100 100),Z1470,Z1470⟩,⟨Z2377,(R (R Z6686 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u127 Z3252 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4902 u56 56) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1785,(R (R Z5869 u56 56) u120 120),Z1785,Z1785⟩,⟨(R u49 Z2546 49),Z6878,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,Z7799,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z793 79),(R Z5152 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2019,(R Z6226 u82 82),Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R (R Z7244 u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3694⟩⟩,⟨⟨⟨Z141,(R Z4150 u100 100),Z141,Z141⟩,⟨(R u90 Z1317 90),(R Z5674 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,(R (R Z6584 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7551 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4682 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5789 u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6753 u82 82) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7710 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z5002 u76 76) u100 100),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1824,Z5991,Z1824,Z1824⟩,⟨(R u49 Z2610 49),Z7131,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,Z7830,Z3559,Z3559⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5175 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2045,Z6327,Z2045,Z2045⟩,⟨(R u113 Z2952 113),(R Z7274 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5463,Z1023,Z1023⟩,⟨Z2110,Z6422,Z2110,Z2110⟩,⟨(R u90 Z3004 90),(R (R Z7378 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4502 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1381,(R Z5721 u102 102),Z1381,Z1381⟩,⟨Z2343,Z6630,Z2343,Z2343⟩,⟨Z3197,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z512,Z4832,Z512,Z512⟩,⟨(R Z1655 u94 94),(R Z5812 u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2505 u108 108),(R Z6836 u94 94),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3355,Z7750,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),(R Z5036 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1913,Z6134,Z1913,Z1913⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7181 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1130,(R (R Z5605 u56 56) u120 120),Z1130,Z1130⟩,⟨Z2145,(R Z6494 u94 94),Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R Z7502 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4576 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1424 90),(R (R Z5754 u100 100) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2360,Z6666,Z2360,Z2360⟩,⟨(R u63 Z3232 63),Z7660,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z586,Z4879,Z586,Z586⟩,⟨Z1733,Z5846,Z1733,Z1733⟩,⟨(R u113 Z2533 113),Z6861,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R (R Z7771 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5135 u56 56) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z6198 u82 82),Z1977,Z1977⟩,⟨Z2753,(R Z7220 u82 82),Z2753,Z2753⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4084 u76 76) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R (R Z5640 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2182,(R (R Z6551 u44 44) u108 108),Z2182,Z2182⟩,⟨Z3110,(R Z7535 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u70 Z390 70),Z4622,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1493,(R (R (R Z5771 u56 56) u100 100) u120 120),Z1493,Z1493⟩,⟨Z2384,Z6706,Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z7689 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4917 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,Z5915,Z1789,Z1789⟩,⟨(R u49 Z2550 49),(R Z7043 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R (R Z7809 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5157 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,Z6271,Z2027,Z2027⟩,⟨(R u127 Z2852 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3703⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4174,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5692,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R Z2240 u108 108),Z6594,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4710 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5796 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6761 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7716 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u70 Z706 70),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1831,Z6007,Z1831,Z1831⟩,⟨(R u113 Z2624 113),Z7136,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3574,(R (R Z7834 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z950 84),Z5183,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2065,(R Z6350 u88 88),Z2065,Z2065⟩,⟨(R u113 Z2958 113),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1048 u22 22),(R (R Z5496 u56 56) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2116,Z6438,Z2116,Z2116⟩,⟨(R u90 Z3009 90),(R Z7401 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z4522,(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨Z1390,Z5726,Z1390,Z1390⟩,⟨Z2348,(R (R Z6636 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3209,(R Z7642 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z519 15),(R Z4850 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5816 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z6842,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,Z7755,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5054 u56 56) u76 76) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),Z6147,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2717 49),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,(R (R (R Z5614 u56 56) u100 100) u120 120),Z1155,Z1155⟩,⟨Z2155,(R Z6510 u94 94),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R (R Z7518 u88 88) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4580 u56 56) u100 100) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R (R (R Z5758 u56 56) u100 100) u102 102) u120 120),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2364,(R (R Z6675 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3237 63),Z7665,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4886 u56 56) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5851 u56 56) u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z6866,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,(R (R Z7782 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),Z5141,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2004,(R Z6210 u82 82),Z2004,Z2004⟩,⟨(R Z2778 u22 22),(R Z7229 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4100 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1260 u26 26),(R Z5653 u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2186 u108 108),Z6559,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3119,(R Z7542 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R Z404 u88 88),Z4646,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1497 u94 94),(R Z5778 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2393,Z6738,Z2393,Z2393⟩,⟨(R u127 Z3261 127),(R Z7694 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z671,(R Z4955 u76 76),Z671,Z671⟩,⟨(R Z1812 u100 100),Z5947,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2570 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3517,Z7820,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5161 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2031,(R Z6294 u88 88),Z2031,Z2031⟩,⟨(R u49 Z2917 49),(R Z7256 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4184,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5705 u56 56) u120 120),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2303,Z6606,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R Z7563 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R (R Z4724 u56 56) u120 120),Z472,Z472⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5800 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2468,(R (R Z6795 u88 88) u94 94),Z2468,Z2468⟩,⟨Z3317,(R (R (R Z7725 u44 44) u94 94) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R (R Z5018 u56 56) u76 76) u100 100) u120 120),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨(R u113 Z2635 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3585,(R (R Z7843 u44 44) u108 108),Z3585,Z3585⟩⟩,⟨⟨Z960,Z5188,Z960,Z960⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6367 u88 88),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2977,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2977,Z2977⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1057 86),Z5505,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2133,Z6466,Z2133,Z2133⟩,⟨Z3018,(R Z7437 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),Z4548,(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨Z1400,Z5736,Z1400,Z1400⟩,⟨Z2352,Z6648,Z2352,Z2352⟩,⟨Z3217,(R (R Z7647 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4856 u56 56) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5827,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z6846,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R (R Z7761 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),Z5115,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1927,Z6158,Z1927,Z1927⟩,⟨(R u113 Z2732 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1177 u88 88),(R Z5620 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2168,Z6538,Z2168,Z2168⟩,⟨(R Z3094 u44 44),(R Z7523 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z353,(R Z4594 u102 102),Z353,Z353⟩,⟨Z1447,(R Z5763 u100 100),Z1447,Z1447⟩,⟨Z2368,(R (R Z6680 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u127 Z3248 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4895 u56 56) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R (R Z5860 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2542 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,(R (R Z7790 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5148 u100 100) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2010,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2010,Z2010⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7239 u82 82) u94 94),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4110 u56 56) u76 76) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1267 90),Z5662,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2211 u44 44),Z6570,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3123 u108 108),(R (R (R Z7547 u44 44) u88 88) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4662 u56 56) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,(R Z5784 u100 100),Z1510,Z1510⟩,⟨(R Z2399 u102 102),Z6745,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3267 63),(R Z7702 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4982 u76 76) u102 102),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1817,Z5970,Z1817,Z1817⟩,⟨(R Z2593 u82 82),(R (R (R Z7123 u44 44) u94 94) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3545,(R (R Z7826 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5166,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2037,Z6314,Z2037,Z2037⟩,⟨(R u113 Z2940 113),(R Z7268 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4360 u56 56) u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1362,(R Z5710 u100 100),Z1362,Z1362⟩,⟨Z2326,(R (R Z6612 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3177,(R (R Z7592 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4742 u76 76) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1620,(R (R (R Z5804 u56 56) u102 102) u120 120),Z1620,Z1620⟩,⟨(R Z2479 u44 44),(R (R Z6813 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3324,(R (R Z7736 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5024 u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1891,Z6022,Z1891,Z1891⟩,⟨Z2661,(R (R Z7163 u44 44) u108 108),Z2661,Z2661⟩,⟨Z3596,(R (R Z7847 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z1006 84),Z5192,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2084,(R Z6378 u88 88),Z2084,Z2084⟩,⟨(R Z2991 u26 26),(R Z7310 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5453,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2107,(R Z6398 u88 88),Z2107,Z2107⟩,⟨(R u90 Z3001 90),(R (R Z7357 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4458 u56 56) u120 120),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1371,(R Z5716 u100 100),Z1371,Z1371⟩,⟨Z2338,Z6624,Z2338,Z2338⟩,⟨Z3194,(R (R Z7625 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4765 u56 56) u120 120),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1631,(R Z5809 u102 102),Z1631,Z1631⟩,⟨(R Z2502 u108 108),(R Z6829 u94 94),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3341,Z7746,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z735 15),(R Z5030 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z6114 u88 88),Z1897,Z1897⟩,⟨(R (R Z2673 u20 20) u56 56),Z7169,(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u70 Z1112 70) 86),(R Z5598 u100 100),(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨Z2142,(R (R Z6476 u44 44) u108 108),Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z7473,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4568 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5750 u56 56) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2357,Z6658,Z2357,Z2357⟩,⟨(R Z3227 u94 94),Z7653,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z568,(R (R (R Z4873 u56 56) u102 102) u120 120),Z568,Z568⟩,⟨Z1723,(R (R Z5840 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2530 113),Z6853,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,Z7767,Z3436,Z3436⟩⟩,⟨⟨Z758,(R Z5129 u102 102),Z758,Z758⟩,⟨Z1936,(R Z6182 u82 82),Z1936,Z1936⟩,⟨(R u113 Z2744 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4072 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5632,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2179,Z6547,Z2179,Z2179⟩,⟨Z3101,(R Z7529 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z378,(R (R (R Z4611 u56 56) u102 102) u120 120),Z378,Z378⟩,⟨Z1471,(R Z5768 u100 100),Z1471,Z1471⟩,⟨Z2378,(R (R Z6687 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u127 Z3253 127),Z7683,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4910 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,(R (R Z5870 u56 56) u120 120),Z1786,Z1786⟩,⟨(R u49 Z2547 49),Z6880,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7801,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z794 79),(R Z5153 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2022,(R Z6227 u82 82),Z2022,Z2022⟩,⟨(R u127 Z2847 127),(R (R Z7246 u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3697⟩⟩,⟨⟨⟨Z146,(R Z4152 u100 100),Z146,Z146⟩,⟨(R u90 Z1318 90),(R (R (R Z5677 u56 56) u102 102) u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2236 u108 108),Z6586,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4694,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,(R Z5790 u102 102),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R (R (R Z7713 u44 44) u94 94) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z5003 u76 76) u102 102),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1825,Z5994,Z1825,Z1825⟩,⟨(R u113 Z2621 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3560,Z7831,Z3560,Z3560⟩⟩,⟨⟨(R Z941 u20 20),Z5177,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2048,(R (R Z6330 u44 44) u108 108),Z2048,Z2048⟩,⟨(R u113 Z2953 113),(R Z7275 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5470 u56 56) u100 100) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2112,Z6423,Z2112,Z2112⟩,⟨Z3005,Z7379,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z238 65),Z4511,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1382,(R (R (R Z5722 u56 56) u102 102) u120 120),Z1382,Z1382⟩,⟨Z2344,Z6631,Z2344,Z2344⟩,⟨Z3200,(R Z7639 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z513 15),Z4833,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5813 u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2509 49),Z6839,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,Z7751,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5039 u56 56) u76 76) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),Z6138,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,(R (R Z7188 u82 82) u88 88),Z2700,Z2700⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,(R (R Z5608 u100 100) u102 102),Z1132,Z1132⟩,⟨Z2146,(R Z6495 u94 94),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4577 u56 56) u100 100) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u84 Z1425 84),(R (R Z5755 u100 100) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2361,Z6667,Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R (R Z7662 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4880 u56 56) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1735,(R (R Z5847 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2534 113),Z6863,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,Z7774,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),Z5136,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1978,(R Z6202 u82 82),Z1978,Z1978⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R (R Z7222 u44 44) u82 82) u108 108),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4088 u76 76) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1256 u26 26),(R (R Z5647 u56 56) u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2183 u108 108),(R (R Z6552 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3112,(R Z7536 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u70 Z392 70),Z4626,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1494 u94 94),(R Z5773 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2386,Z6710,Z2386,Z2386⟩,⟨(R u127 Z3257 127),(R Z7690 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4918 u56 56) u76 76) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,Z5931,Z1791,Z1791⟩,⟨(R u49 Z2551 49),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,(R (R Z7810 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5158 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,(R (R Z6274 u44 44) u108 108),Z2028,Z2028⟩,⟨(R Z2855 u120 120),(R Z7253 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3704⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4176,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z5699 u56 56) u120 120),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2241,Z6598,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4712 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5797 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6774 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7717 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z5013 u76 76) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1834,(R (R Z6010 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u113 Z2632 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R (R Z7835 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z5184 u56 56) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z6358 u88 88) u94 94),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨Z2961,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2961,Z2961⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1051 86),(R (R Z5500 u56 56) u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,(R Z6451 u94 94),Z2121,Z2121⟩,⟨(R u90 Z3010 90),(R Z7423 u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z4538,(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1392,(R (R Z5729 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2349,Z6639,Z2349,Z2349⟩,⟨Z3211,Z7643,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z531 15),Z4852,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5817,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,Z7758,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5055 u56 56) u76 76) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R (R Z6150 u44 44) u108 108),Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R Z5615 u100 100),Z1167,Z1167⟩,⟨Z2156,(R (R (R Z6514 u44 44) u94 94) u108 108),Z2156,Z2156⟩,⟨Z3068,(R (R Z7520 u88 88) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R Z4584 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1433 90),(R (R Z5759 u100 100) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2365,(R (R Z6676 u44 44) u108 108),Z2365,Z2365⟩,⟨(R u63 Z3239 63),(R (R Z7668 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4889,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5854 u56 56) u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),Z6867,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R (R Z7787 u44 44) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z766 15),Z5144,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2006,(R Z6211 u82 82),Z2006,Z2006⟩,⟨(R (R Z2779 u22 22) u56 56),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4104 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1262 90),(R Z5654 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2187,Z6562,Z2187,Z2187⟩,⟨(R Z3120 u108 108),(R Z7543 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z406,Z4656,Z406,Z406⟩,⟨Z1499,(R Z5779 u100 100),Z1499,Z1499⟩,⟨(R Z2395 u102 102),Z6741,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3263 127),(R Z7695 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z677,(R Z4962 u76 76),Z677,Z677⟩,⟨(R Z1813 u100 100),Z5958,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2572 113),(R Z7092 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3521,(R (R Z7823 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5162 u56 56) u102 102) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2032,(R Z6295 u88 88),Z2032,Z2032⟩,⟨(R u49 Z2920 49),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4330 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1341,(R (R Z5706 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2304,Z6607,Z2304,Z2304⟩,⟨(R u127 Z3165 127),(R Z7566 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4726 u56 56) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5801 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2475 u44 44),(R Z6796 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3318,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5019 u76 76) u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1873,Z6015,Z1873,Z1873⟩,⟨(R u113 Z2636 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R (R Z7844 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z969,Z5189,Z969,Z969⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6371 u88 88),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2988 u26 26),(R Z7288 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1058 86),(R (R Z5506 u56 56) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2134,Z6467,Z2134,Z2134⟩,⟨(R u63 Z3024 63),Z7446,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R (R Z4554 u100 100) u102 102),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1401,Z5737,Z1401,Z1401⟩,⟨Z2353,Z6650,Z2353,Z2353⟩,⟨Z3220,Z7648,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z556 79),(R Z4861 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5829 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z6847,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R (R Z7762 u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R Z5118 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1929,Z6162,Z1929,Z1929⟩,⟨(R u113 Z2733 113),(R (R Z7208 u82 82) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4024,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1179 u88 88),(R Z5621 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,Z6539,Z2169,Z2169⟩,⟨(R Z3095 u44 44),(R Z7524 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z359,(R Z4596 u102 102),Z359,Z359⟩,⟨Z1452,(R Z5764 u100 100),Z1452,Z1452⟩,⟨Z2369,(R (R Z6682 u44 44) u108 108),Z2369,Z2369⟩,⟨(R u127 Z3249 127),(R (R Z7678 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4896,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1770,(R (R Z5861 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2543 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,Z7791,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z787 79),(R Z5149 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2013,(R Z6218 u82 82),Z2013,Z2013⟩,⟨Z2806,(R (R Z7240 u82 82) u94 94),Z2806,Z2806⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4111 u56 56) u76 76) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1268 90),(R Z5665 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2212 u44 44),Z6578,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3125 63),(R Z7548 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4664 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R Z5785 u100 100),Z1516,Z1516⟩,⟨(R Z2400 u102 102),Z6747,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3268 63),(R Z7705 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z4988 u56 56) u76 76) u120 120),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1819,(R Z5975 u88 88),Z1819,Z1819⟩,⟨Z2594,(R Z7124 u94 94),Z2594,Z2594⟩,⟨Z3547,Z7827,Z3547,Z3547⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5169 u56 56) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2039,Z6322,Z2039,Z2039⟩,⟨(R u113 Z2943 113),(R Z7270 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4428,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1364,(R Z5711 u100 100),Z1364,Z1364⟩,⟨Z2327,Z6615,Z2327,Z2327⟩,⟨Z3182,(R (R Z7600 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z491 90),(R Z4746 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1621,(R Z5805 u102 102),Z1621,Z1621⟩,⟨Z2494,Z6819,Z2494,Z2494⟩,⟨Z3325,Z7737,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5025 u76 76) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1892,Z6026,Z1892,Z1892⟩,⟨(R (R Z2669 u20 20) u56 56),(R (R Z7164 u44 44) u108 108),(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,⟨Z3602,(R (R Z7848 u44 44) u108 108),Z3602,Z3602⟩⟩,⟨⟨(R u84 Z1016 84),Z5432,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2086,(R Z6379 u88 88),Z2086,Z2086⟩,⟨Z2992,(R (R Z7338 u44 44) u108 108),Z2992,Z2992⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30176 ok30176)
