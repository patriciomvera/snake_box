import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 13153894460) (lf 57349)) (node (lf 1315073083908046852) (lf 7822347307946563190800) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 99740291179273090748661770) (lf 9150593966940080570422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 15839518828) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268844169) (lf 3252619) (lf 10268844169) (lf 10268844169)) (node (lf 12550758539) (lf 927825091357147160) (lf 12550758539) (lf 12550758539)) (node (lf 133605092925651) (lf 9150548944137946316878) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114405) (lf 666609716033650700) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 107213658619944) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 136347495530524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1062926485121916940) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 91263491948580) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 8043465042451602014224) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 9298113868637915480104) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1044940128856637490) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 120957688315946) (lf 3457297) (lf 3457297)))) (node (node (node (lf 873778601320824964) (lf 3359055) (lf 1062970465587003452) (lf 873778601320824964)) (node (lf 127005875364007) (lf 9150593946049359642640) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710789) (lf 963875879145537600) (lf 59928551710789) (lf 59928551710789)) (node (lf 2072813) (lf 666607515668217864) (lf 2072813) (lf 2072813))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 9150593950447406153752) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995624981) (lf 9150566962934502342742) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 828739301277106188) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046451145187346) (lf 927848737836482614) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524816023607) (lf 1117012562409111580) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 1044940126843371540) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 101160438923300) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 6715371526736136437776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 9297978763947629002798) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 129749620613180) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1062957271447273520) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 1062960569982255178) (lf 13221601413)) (node (lf 57728185999399) (lf 6862945483724127797272) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947084) (lf 9298122889031309770816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960233) (lf 91268592222216) (lf 16040960233) (lf 16040960233))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 9731956875) (lf 9731956875)) (node (lf 1369129474381381648) (lf 864786790262095900) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 121510330671253) (lf 860268901815189512) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 8117477196528920117260) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 981891934036115520) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297241) (lf 8043600163634562908200) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 1826852) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 127550328799268) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 7895990169053459496976) (lf 1826977) (lf 1826977)) (node (lf 97926681115943859833552900) (lf 1008901980485681198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 909835982755938374) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 107764085456946) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 9150368770466037219352) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998018190) (lf 1135023662652096588) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 882780298319200264) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 107212584878104) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376620322962) (lf 954865381221548060) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 999917328870719638) (lf 1062954524547579912) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 990873288056373268) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 1135020368882270286) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 927833887450169384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958095008) (lf 14966669354) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162371) (lf 101166210285606) (lf 3162371) (lf 3162371))) (node (node (lf 4362346521) (lf 9297996761853464100880) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 9298276001523035996206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 778320) (lf 16712016103) (lf 16712016103)) (node (lf 3522871) (lf 909828285167910968) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 990902974870536252) (lf 155659)) (node (lf 1315106069256880132) (lf 9150512881256066826256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410416439435) (lf 8265006138411358617658) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 1062970471157170268) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 15906201741) (lf 1134990677303197720) (lf 15906201741) (lf 15906201741)) (node (lf 133605361377491) (lf 9298140911126400680014) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549845) (lf 76969840771084) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403094675) (lf 878307492130979886) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 981897974504865820) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 105013292957716) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 11408850980) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 756683904920027152) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 9298122875837170237480) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 12348809272) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 101160438923312) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 8707773037675025088580) (lf 2483101701)) (node (lf 1035923583082487942) (lf 783709901133414424) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59928551710733) (lf 7822347334334842257472) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960495) (lf 747672307484622856) (lf 7449960495) (lf 7449960495))) (node (node (lf 42332338626565) (lf 107215269134371) (lf 42332338626565) (lf 42332338626565)) (node (lf 131403384971431) (lf 837761893560287260) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 9298276023513268551766) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 101164465455116) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 864793387533336634) (lf 10268876947) (lf 10268876947)) (node (lf 35737953443865) (lf 1135043453861691420) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718491165) (lf 12818186276) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105567) (lf 5369200676) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 7600815242275805528080) (lf 270359) (lf 270359)) (node (lf 565315) (lf 8264979110216524578862) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 909834883244310596) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 655408) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 990907372917112912) (lf 2617319431)) (node (lf 57727649128485) (lf 7895963151853741735960) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523139599) (lf 9298167925027583557696) (lf 44535523139599) (lf 44535523139599)) (node (lf 15973843176) (lf 74770817613832) (lf 15973843176) (lf 15973843176))) (node (node (lf 11745222795) (lf 1135014318145765392) (lf 11745222795) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 963865983540641820) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 990909030104334484) (lf 860285394489851912) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956185273) (lf 1044912086343876620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429659287) (lf 1116999922857476160) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 837761894768394280) (lf 12416524441) (lf 12416524441)) (node (lf 1843423) (lf 129755190755364) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 16375513124) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 6863008529720864587792) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 7896134300734210031662) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 14966898758) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 882806686598266936) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 22541666230281) (lf 22541666230281)) (node (lf 127554691580040) (lf 7600878297068635340824) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412305) (lf 1008926169741606988) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 1044909887320457224) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 1135014318682636312) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187349) (lf 927847081589604380) (lf 16443187349) (lf 16443187349)) (node (lf 1794139) (lf 76972189581324) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 9932603412) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094462613) (lf 1008926176385433690) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260044443) (lf 1008898681950797864) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 115461539381296) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1044926379994873894) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 7896071233846752313360) (lf 6510092321) (lf 6510092321)) (node (lf 15637979273) (lf 7600923349557583544374) (lf 15637979273) (lf 15637979273)) (node (lf 15638241449) (lf 14966997074) (lf 15638241449) (lf 15638241449)) (node (lf 3391803) (lf 12348686392) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 129749620490300) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 9298113855443775946768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 1135009369000869946) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792478797) (lf 5460866824533992112136) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 15839084684) (lf 9150512885654113337368) (lf 15839084684) (lf 15839084684)) (node (lf 8929206034056162730178) (lf 8043744303011894837332) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 9395535884) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1116988373152940067) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 963886874261880860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605901) (lf 891817739512496148) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 5369102372) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 79169937702928) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 9150593959243499175976) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1098983324787834936) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 107756703416368) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 115461874925636) (lf 4630618117)) (node (lf 26940786663461) (lf 83567984214040) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625501773) (lf 9150512907644345892928) (lf 59929625501773) (lf 59929625501773)) (node (lf 1958119) (lf 882780298319003656) (lf 1958119) (lf 1958119))) (node (node (lf 9887797112474035109892) (lf 878297594512916496) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176664227982) (lf 954855485616750620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200348022960848916) (lf 9298276029010826690656) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528306077753) (lf 990868890009960460) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108257235077) (lf 981891933633462330) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511056563710617518104) (lf 7600842277067709333544) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 139103053766869) (lf 108864469516324) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056415) (lf 909834881834975268) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 9150341744470226436112) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 7600923345159537033262) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 13154115652) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 990907372917112880) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 16375513168) (lf 9597689991)) (node (lf 31339370061833) (lf 9297915701458217795608) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929432590) (lf 981897974504865868) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 990866690986606600) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 878297595049787416) (lf 13892968591) (lf 13892968591)) (node (lf 12550856883) (lf 1135002771930857500) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 891817738707189768) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 129751768203276) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642887) (lf 113262784528460) (lf 14429642887) (lf 14429642887)) (node (lf 136901614182553) (lf 9297996775047603634216) (lf 136901614182553) (lf 136901614182553)) (node (lf 1843297) (lf 12819152934) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 882796790993518630) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826959) (lf 9150404794865009737744) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 9298086850338686091310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738601) (lf 945866978798223434) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162419) (lf 990893079265771576) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9731907719) (lf 3178861) (lf 9731907719) (lf 9731907719)) (node (lf 32438747488267) (lf 837753098675372056) (lf 32438747488267) (lf 32438747488267)) (node (lf 1513254010252525584) (lf 1135030259721961548) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 68727597867093) (lf 1044909887320621064) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 720655664502898824) (lf 107215269134364) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134152768077972) (lf 1008911876090232860) (lf 134152768077972) (lf 134152768077972)) (node (lf 121510733439179) (lf 882782499154460684) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 111060607123476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715094446217) (lf 6198790635077291409424) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998013082) (lf 7896134297435675148328) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942187) (lf 1826864) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 990883183661285414) (lf 3178761) (lf 3178761))) (node (node (lf 12953329809) (lf 9298023783451228373008) (lf 12953329809) (lf 12953329809)) (node (lf 127556637982856) (lf 9298023804341949300790) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016041) (lf 14765514844) (lf 16712016041) (lf 16712016041)) (node (lf 3350935) (lf 120958627840056) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 15570108476) (lf 1597575)) (node (lf 127005338443943) (lf 9298122862643030704144) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140427) (lf 9298167921729048674362) (lf 51132727140427) (lf 51132727140427)) (node (lf 16980484331) (lf 7231754255613330292744) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 8265105198911463276568) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056095482002) (lf 8265123246295321624660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 828739301008605196) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 878304194132918326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 981902372551442460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 12819005460) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 129749620228132) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 1008885487810871312) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288176160) (lf 819750794793762862) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693637) (lf 1564732) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 909834881834975280) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 134153572876356) (lf 9463472261)) (node (lf 31339370061863) (lf 1116976278524887064) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132458639373) (lf 9298113881832055013440) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 1062924286098178056) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174300680324) (lf 878304191582781456) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416572945) (lf 1116985074618007580) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470319301) (lf 107764958093380) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259515448) (lf 8117450174931155845132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 107215269232704) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9150368779262130241576) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295962) (lf 115455096930340) (lf 138553499295962) (lf 138553499295962)) (node (lf 1958111) (lf 111056043720740) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 7084333429808762830864) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 9150449847353957941294) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1044942872669577284) (lf 7449927751) (lf 7449927751)) (node (lf 3227943) (lf 1044956066809086000) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 127558113624156) (lf 11208351879)) (node (lf 89464347826477860678582308) (lf 783709903146827800) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 131405532684431) (lf 963886874261880908) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398543) (lf 864774695835664408) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308986035) (lf 1008906378532012060) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248573974) (lf 12818907144) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 747678905225494548) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759301653) (lf 138546787221571) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064487963) (lf 7896071247040891846696) (lf 33539064487963) (lf 33539064487963)) (node (lf 106390194929471084095471648) (lf 882810541734133802) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018049) (lf 1098969576328527910) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830097) (lf 7600896307069098344464) (lf 2214830097) (lf 2214830097)) (node (lf 15503909063) (lf 9298113871936450363438) (lf 15503909063) (lf 15503909063)) (node (lf 1621361843598295080) (lf 990902975072010314) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3326259) (lf 107764488110136) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92918464454789) (lf 3178869) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 8043645190834743672856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 8265096221399022469198) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 134149546344456) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87970662170760) (lf 123158389325852) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772796967) (lf 116553870311452) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 9396019212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 120956211920916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 828750302635278484) (lf 7084234350616960499728) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860061) (lf 9298086847040151207976) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 860288695843356722) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 101166478721066) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 981863889644388368) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 8043708257722201391158) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 15570108511) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 8560280143281303289912) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 990899676335603772) (lf 90117)) (node (lf 1315106069458231330) (lf 7896134284241535614992) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 99740291233316286277107722) (lf 864793388137316410) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 16376127604) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342585993) (lf 3375481) (lf 11342585993) (lf 11342585993)) (node (lf 15772115115) (lf 954846689524023320) (lf 15772115115) (lf 15772115115)) (node (lf 118211795902611) (lf 9298122896727891165262) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114389) (lf 81373255860236) (lf 16712114389) (lf 16712114389))) (node (node (lf 3422740499) (lf 927848736896958504) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 138546787221532) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 105013292859412) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 882796790993436708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946378259) (lf 8264825971336519286800) (lf 1946378259) (lf 1946378259)) (node (lf 516155) (lf 8043744278822639026216) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 882810542673657912) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 990889780730806320) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3408207) (lf 108864805060676) (lf 1089541)) (node (lf 127005875298439) (lf 9298167898639304491024) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336231399437) (lf 1008911876090331200) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 666607517010395144) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 9298167903037351002136) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158341) (lf 9298140915524447191126) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 7231952416195958210572) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981044251920580612) (lf 1008913531129298998) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 1135026961187029020) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556749) (lf 1062954525352886292) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105595) (lf 12348489764) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 6862945479326081286160) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922720) (lf 7084387489496965791790) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906709733) (lf 891820491177246788) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 13288128560) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 115462277578826) (lf 13221666949)) (node (lf 57727112241161) (lf 7084306412609045069848) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 8265123235300205346880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248919785) (lf 8560036922513145774088) (lf 17248919785) (lf 17248919785))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 95662612267036) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 105012487553032) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775456441) (lf 8707773006888699510796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893331) (lf 1008913531800387648) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 8264961092519480180776) (lf 12953526441) (lf 12953526441)) (node (lf 778331) (lf 120959097602084) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 14093533220) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 8264925050528321617936) (lf 1269911) (lf 1269911)) (node (lf 15369674949) (lf 1116988373153185838) (lf 15369674949) (lf 15369674949)) (node (lf 15638257831) (lf 945864786217418822) (lf 15638257831) (lf 15638257831)) (node (lf 3260715) (lf 11946033202) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 9297942723055982067736) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 981902372551442508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 74772159889416) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509529617) (lf 927848735823216664) (lf 44533509529617) (lf 44533509529617)) (node (lf 12416606357) (lf 1008908577555300380) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553951382) (lf 1098983321566609416) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 101165002326036) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 981902379597906006) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550600218) (lf 954855485617045544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 105015708942384) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 8560118003799113007142) (lf 3187075) (lf 3187075))) (node (node (lf 6509830169) (lf 864770298393133072) (lf 6509830169) (lf 6509830169)) (node (lf 15637995717) (lf 7084387493895012302902) (lf 15637995717) (lf 15637995717)) (node (lf 15638257833) (lf 1826896) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 111063023042616) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 655420) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 9298086833846011674640) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 9150449853951027707962) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 1062970465587028060) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 1392780) (lf 7896134288639582126104) (lf 1392780) (lf 1392780)) (node (lf 120410953375891) (lf 9150593980134220103758) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443547861) (lf 882782497342259212) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 107214061273134) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1008919572671741980) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294605) (lf 81370236190740) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609606975724) (lf 101158828245028) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 819734300642738192) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 8265123222106065813544) (lf 1564859) (lf 1564859)) (node (lf 1089999768121016514) (lf 14966784056) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293461) (lf 12348489776) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 13153992772) (lf 4630585349)) (node (lf 1035927981128999046) (lf 819738698689249304) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132727140421) (lf 7896134310629814681664) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927727) (lf 74770012209160) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143965709) (lf 878285499884830736) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780147877691534) (lf 864783491727163420) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 9150593986731289870426) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 8560117989505461846028) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 878307492936286266) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524816023593) (lf 6715398561528040243240) (lf 66524816023593) (lf 66524816023593)) (node (lf 105181121531399715726983244) (lf 105015306240036) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105535) (lf 491556) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 7822176171160722800656) (lf 778273) (lf 778273)) (node (lf 581699) (lf 9150422825756193669166) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 945863680263340100) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 120952453726256) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 14764703824) (lf 4764803079)) (node (lf 31338833158153) (lf 8043537104443686584344) (lf 31338833158153) (lf 31338833158153)) (node (lf 43435743043599) (lf 9298276011418640646208) (lf 43435743043599) (lf 43435743043599)) (node (lf 17181819116) (lf 882780298319101960) (lf 17181819116) (lf 17181819116))) (node (node (lf 13892706443) (lf 107212584484888) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357227327522) (lf 981880382318559260) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098999269653364884) (lf 860288693024784392) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284712) (lf 1062926485121794060) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 1135012667535654947) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 7600896320263237877800) (lf 16711622825) (lf 16711622825)) (node (lf 1827035) (lf 129749620613156) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 1044956066809085988) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 7084369458605781860368) (lf 1237135) (lf 1237135)) (node (lf 56630687883271) (lf 8043708253324154880046) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 990900782491205702) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 891813885987225656) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061023700435124228) (lf 3228009) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468488) (lf 8264961083723387158552) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750395921) (lf 1117012562409111628) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 107761266884616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072136) (lf 107213658325020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12349489300) (lf 954868679756480540) (lf 12349489300) (lf 12349489300)) (node (lf 51133398278219) (lf 860288693293219852) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 990873288056471572) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094462601) (lf 1135030264486920288) (lf 101715094462601) (lf 101715094462601)) (node (lf 855786745484361882) (lf 1116985074618302504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942181) (lf 115455096930352) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 882796791798988838) (lf 3293443) (lf 3293443))) (node (node (lf 10805780625) (lf 8043645186436697161744) (lf 10805780625) (lf 10805780625)) (node (lf 15570878660) (lf 8043645207327418089526) (lf 15570878660) (lf 15570878660)) (node (lf 2040041) (lf 1044950575089516626) (lf 2040041) (lf 2040041)) (node (lf 3506491) (lf 990893079265935416) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 14093533244) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 8043744265628499492880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 8265069188806141919290) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1639378441399517284) (lf 630578717038575624) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 15839084684) (lf 9298086838244058185752) (lf 15839084684) (lf 15839084684)) (node (lf 8043744303020015894674) (lf 8265105231896812109908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 6789149493632830849036) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1116988373153112110) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 981901273039798300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398229021) (lf 909832138022010900) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 393252) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 927820693310242832) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010417) (lf 9298167911833444024360) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 107764957872188) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 5369200688) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 120959433146436) (lf 2483200005)) (node (lf 31338833174565) (lf 927825091356753944) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132727140365) (lf 9298086860234290741312) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958095) (lf 74772159692808) (lf 1958095) (lf 1958095))) (node (node (lf 9887797112474236461060) (lf 878301992559493136) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 35737416622121) (lf 963862685005709340) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785989) (lf 105013293342740) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926621024313) (lf 7453367388276404027404) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14295441557) (lf 1008913531397734458) (lf 14295441557) (lf 14295441557)) (node (lf 12953526455) (lf 7822203205952626606120) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218709) (lf 111063492804644) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056383) (lf 107757508788260) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 9297915697060171284496) (lf 778263) (lf 778263)) (node (lf 1630403) (lf 7822284274044454305838) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 14966882372) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 14764703792) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 1062970465587003472) (lf 10134560903)) (node (lf 57728186064937) (lf 6715398552731947221016) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532717255) (lf 1008919572671742028) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1044909887320358920) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 878301993096364056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 837769590141796380) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 909832137216704520) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410180968632) (lf 8707854071681992327180) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429905047) (lf 123158389325900) (lf 14429905047) (lf 14429905047)) (node (lf 9150449853405433495704) (lf 864783492532666408) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 12987084341976450695248) (lf 11140849702) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050817) (lf 11140464678) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 9297978747454954586128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 7896161322331974303790) (lf 14430101703) (lf 14430101703)) (node (lf 13282196222757368004648) (lf 13557555274) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227955) (lf 1044936275599523896) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10268778631) (lf 3244397) (lf 10268778631) (lf 10268778631)) (node (lf 10994520702000933650442) (lf 9297996766251510611992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1513262256791076880) (lf 1135043453861691468) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13724918087124272316500) (lf 120955406614536) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 720655664502898824) (lf 13086851100) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16376021140) (lf 1116998268757737500) (lf 16376021140) (lf 16376021140)) (node (lf 138003407855819) (lf 891817738975625228) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 9932767252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101715631349897) (lf 6420151563962208682000) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227823600260169882) (lf 8043708250025619996712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942147) (lf 120959097602096) (lf 942147) (lf 942147)) (node (lf 3211529) (lf 120957419880486) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 927820693310636048) (lf 15100813457) (lf 15100813457)) (node (lf 15570878600) (lf 954863182198439990) (lf 15570878600) (lf 15570878600)) (node (lf 1925227) (lf 14764728412) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 127555697705016) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 15838576700) (lf 1204363)) (node (lf 100616656707719) (lf 8265123208911926280208) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162635) (lf 9298276008120105762874) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941739) (lf 76974940848136) (lf 1941739) (lf 1941739))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 9150548914451132366872) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 9298140914424935563348) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 76969840869388) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 864791188308672547) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1008923970718318620) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 9932890132) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 11945787428) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569869) (lf 1116971880478375952) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268019740704) (lf 7600878309163263246382) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693605) (lf 778300) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 107757508788272) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3293523) (lf 8707854102468317904964) (lf 10000343173)) (node (lf 26940786663433) (lf 1134990677302804504) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 8043744292016778559552) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 6789149491433807593480) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 3154255887) (lf 3154255887)) (node (lf 11215908654132681310224) (lf 1134999473395925020) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 1564767) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466164280) (lf 8707745985290935238668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910035) (lf 927848738507571264) (lf 1677910035) (lf 1677910035)) (node (lf 106115288719529) (lf 9297942731852075089960) (lf 106115288719529) (lf 106115288719529)) (node (lf 138553297944788) (lf 516132) (lf 138553297944788) (lf 138553297944788)) (node (lf 1958079) (lf 13556596772) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 783705505100316688) (lf 1319063) (lf 1319063)) (node (lf 11953940565911115702338) (lf 9298023799943902789678) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 1062957271447494724) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 1062970465587003440) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 129757136912476) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 7600842268271616311320) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1071978770998051014) (lf 981901273039798348) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 828737103596027912) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 878307490654584856) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308920467) (lf 1116992771199516700) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 9127583752) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 828743699055116308) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 138551552344140) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232307) (lf 8265006128515753967656) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976450596896) (lf 891817740988891178) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105569) (lf 828753594928267302) (lf 2105569) (lf 2105569))) (node (node (lf 4362346525) (lf 7896044212248988041232) (lf 4362346525) (lf 4362346525)) (node (lf 14430036103) (lf 8265123225404600696878) (lf 14430036103) (lf 14430036103)) (node (lf 16712016103) (lf 1044946171204460618) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 8560172056890246201400) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731907717) (lf 3277173) (lf 9731907717) (lf 9731907717)) (node (lf 12550791339) (lf 8265006119719660945432) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020455122562727954) (lf 9298113889528636407886) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 8707908112678497615880) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662154376) (lf 136352529055772) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772796951) (lf 117653516156956) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 14966423564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 134150351650836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 828746454143238280) (lf 684626313297985552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311901) (lf 8043735271623384268840) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 882810542271004722) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 107763548586026) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 1008885487811264528) (lf 319523) (lf 319523)) (node (lf 58829174317131) (lf 8265069186607118663734) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040960235) (lf 15571083368) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 909834881834975292) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 13288128572) (lf 155653)) (node (lf 10773348921001831055364) (lf 8043708236831480463376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 7600923351756606799930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 16375513183) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342651529) (lf 3408249) (lf 11342651529) (lf 11342651529)) (node (lf 15771984011) (lf 1008889885857775640) (lf 15771984011) (lf 15771984011)) (node (lf 133605361361107) (lf 8265123242996786741326) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 76969035464716) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 864786790262095907) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 954876376337989660) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 81370236092436) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719069) (lf 11140382756) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 9150269686876188377104) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 8265105207707556298792) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 105015709139000) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 101159096746032) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3457359) (lf 909834882237677636) (lf 872488965)) (node (lf 819750800968704134) (lf 9298275985030361579536) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 59929625469003) (lf 1116998268757835840) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 783718697226534940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 9150593984532266614870) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7453313345080875483148) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 1135014320695902262) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 1117015860944044060) (lf 66524279136297) (lf 66524279136297)) (node (lf 51132995575837) (lf 1062930883168428052) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105591) (lf 990893079265738788) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 7084306408210998558736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 837765193303277614) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 13556596784) (lf 3473695) (lf 3473695)))) (node (node (node (lf 882786900221427845) (lf 3359067) (lf 120959835799626) (lf 882786900221427845)) (node (lf 31339370061861) (lf 756688305382555672) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 9150566950839874437184) (lf 1695823) (lf 1695823)) (node (lf 140753462198504) (lf 8707610875103090622472) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 11745239183) (lf 1008913528579162128) (lf 11745239183) (lf 11745239183)) (node (lf 63225610002451) (lf 927837185984806940) (lf 63225610002451) (lf 63225610002451)) (node (lf 134704470204565) (lf 860280996443275272) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283625) (lf 9395896332) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893319) (lf 1116998268757737507) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 9150404808059149271080) (lf 12953526425) (lf 12953526425)) (node (lf 778327) (lf 120952655151140) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 14764703780) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269903) (lf 9150368766067990708240) (lf 1269903) (lf 1269903)) (node (lf 14295801989) (lf 1135002771931103278) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 13289119814) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 990889780731052082) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541129293831) (lf 3342691) (lf 22541129293831) (lf 22541129293831)) (node (lf 101166412513416) (lf 7084369463003828371480) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412365) (lf 1008923970718318668) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315731) (lf 9127297032) (lf 16846315731) (lf 16846315731))) (node (node (lf 82208726765350394861289480) (lf 963877532842246168) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16443187379) (lf 1116994970222805020) (lf 16443187379) (lf 16443187379)) (node (lf 1108007568553853078) (lf 666609717040283660) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 8117396136133673811988) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345582600) (lf 1008923977362178134) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 102816351084699) (lf 963862685006004264) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 107764957872176) (lf 140752589668512) (lf 140752589668512)) (node (lf 3219847) (lf 8707691956389057855526) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 7600923328666862616592) (lf 4362346513) (lf 4362346513)) (node (lf 13356277897) (lf 837769591349788726) (lf 13356277897) (lf 13356277897)) (node (lf 16712016101) (lf 14094426194) (lf 16712016101) (lf 16712016101)) (node (lf 3326265) (lf 8117477220718175928376) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 120952453726268) (lf 1106053)) (node (lf 30239724216359) (lf 7896161305839299887120) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212802) (lf 9298023806540972556346) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 1062977062656868447) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 3539321) (lf 5033271307) (lf 5033271307)) (node (lf 1933482) (lf 8043708241229526974488) (lf 1933482) (lf 1933482)) (node (lf 133605092909203) (lf 9298167932724164952142) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 909804095509135372) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161191059) (lf 927848737299611694) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 1117005965339246620) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605909) (lf 828743701672427540) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975708) (lf 4026925092) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 837748699420655632) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 9150566937645734903848) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 990893079265796152) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 990893079265738800) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 990899676335702084) (lf 1409392645)) (node (lf 1035927981531652230) (lf 837753097467166744) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162629) (lf 8043708263219759530048) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 828737101985251336) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797105876965343236) (lf 107212047613968) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260774) (lf 92364077334556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 9298167939321234718810) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393785) (lf 76971183144972) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295408787) (lf 107214866579514) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023577) (lf 6862972514117985091624) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890978005) (lf 12818284580) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056439) (lf 120952453562404) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 7895963147455695224848) (lf 221207) (lf 221207)) (node (lf 614467) (lf 9297996778346138517550) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 13153894463) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 129749620490288) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3244381) (lf 15570108496) (lf 2617434119)) (node (lf 57728185999397) (lf 8264898033328603856920) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 954876376337989708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17181819112) (lf 74772159791112) (lf 17181819112) (lf 17181819112))) (node (node (lf 11745222791) (lf 783709901133471768) (lf 11745222791) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 1008901980485435420) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098995421161226388) (lf 882810539452432392) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315284664) (lf 120955675049996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 1135012667535679552) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 8264979106917989695528) (lf 16711622809) (lf 16711622809)) (node (lf 1827031) (lf 134153237332004) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 1062977062656868388) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564823) (lf 819734302119346192) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 8265069182209072152622) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 1062958376529264710) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309873) (lf 101160438956088) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061028098951421956) (lf 3309929) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127555698237576) (lf 9150404799263056248856) (lf 127555698237576) (lf 127555698237576)) (node (lf 1513262256791076940) (lf 1135026961187029068) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2007157) (lf 9127460872) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 107214061027356) (lf 79724190736521) (lf 79724190736521)) (node (lf 16376070322) (lf 963875879145439260) (lf 16376070322) (lf 16376070322)) (node (lf 104576584825608357357961290) (lf 76972189777932) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250171) (lf 882786896194338836) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520954912905) (lf 1135043458626453624) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078634) (lf 1134999473396219944) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876647) (lf 1564720) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 107763280150566) (lf 3318163) (lf 3318163))) (node (node (lf 12953329817) (lf 8265006115321614434320) (lf 12953329817) (lf 12953329817)) (node (lf 13289160840) (lf 8265006136212335362102) (lf 13289160840) (lf 13289160840)) (node (lf 16712016041) (lf 1062964973599031378) (lf 16712016041) (lf 16712016041)) (node (lf 3522875) (lf 1044936275599687736) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 990907372917112892) (lf 1138823)) (node (lf 100617059377319) (lf 8265105194513416765456) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 9298113878533520130106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639370194860933196) (lf 6789032397843495747592) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 1933452) (lf 7896161310237346398232) (lf 1933452) (lf 1933452)) (node (lf 8929188018558074372242) (lf 9150548947436481200212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986798647) (lf 747674509326467084) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1008922871206674460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 909808494965243924) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 120952453464100) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 954842291477118992) (lf 33537050976269) (lf 33537050976269)) (node (lf 96716463925156082222497824) (lf 9298275998224501112872) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258149) (lf 107758515421244) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 491568) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3195219) (lf 127556503011396) (lf 4630683653)) (node (lf 22542605918217) (lf 981868287690506264) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 7896161332227578953792) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958063) (lf 9127100424) (lf 1958063) (lf 1958063))) (node (node (lf 9731940491) (lf 837748699420712976) (lf 9731940491) (lf 9731940491)) (node (lf 26941189333009) (lf 981877083783626780) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206611) (lf 12818571312) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515496) (lf 882782498147827724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14295408773) (lf 1135009369000796218) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 7895990182247599030312) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520916) (lf 111057050353700) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023663) (lf 13153894436) (lf 2023663) (lf 2023663))) (node (node (lf 516111) (lf 6715398548333900709904) (lf 516111) (lf 516111)) (node (lf 1663171) (lf 7896071250339426730030) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 15570108464) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 120960372670546) (lf 11208302727)) (node (lf 57727649128457) (lf 6862972505321892069400) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813078204559) (lf 1117005965339246668) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1062924286098276360) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 878304192119652376) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 864791188308672540) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672326) (lf 909801897895477256) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056315) (lf 81369229459476) (lf 2056315) (lf 2056315))) (node (node (lf 7896026202252887867526) (lf 136347495530531) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 7600923341861002149928) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600452128) (lf 14966636582) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105593) (lf 990883183661023270) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 7084387473004291375120) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 8265096203806836424750) (lf 15503843527) (lf 15503843527)) (node (lf 1621353597059760168) (lf 13556768842) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3277107) (lf 7453367412465659838520) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (node (lf 10994736881380318601250) (lf 864774696439644184) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 7896161339924160348238) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 127552476479496) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79724123619464) (lf 113262784528412) (lf 79724123619464) (lf 79724123619464)) (node (lf 16376070292) (lf 1135012667535654940) (lf 16376070292) (lf 16376070292)) (node (lf 120410684874907) (lf 909804096918732812) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 990873288056635412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6789122479188201341064) (lf 6715299469142098378768) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026781) (lf 8265069178910537269288) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 129749620613168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 127554489745446) (lf 3178765) (lf 3178765))) (node (node (lf 15101075617) (lf 954842291477512208) (lf 15101075617) (lf 15101075617)) (node (lf 15570862216) (lf 1116992771199696950) (lf 15570862216) (lf 15570862216)) (node (lf 7315742795) (lf 14967079004) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 129754720993336) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 16375513148) (lf 1597579)) (node (lf 127005875314855) (lf 9150566924451595370512) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921869) (lf 927847081589702720) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484325) (lf 8117197971152999383048) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060971) (lf 8265123213309972791320) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132995625029) (lf 9298167936022699835476) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 9395634188) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190542357) (lf 864791188510081078) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558569) (lf 1117010363385823260) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057741) (lf 14966489108) (lf 68725987057741) (lf 68725987057741)) (node (lf 974959) (lf 101159096746020) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 1134986279256293392) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115624272032) (lf 7822239238048180518958) (lf 106115624272032) (lf 106115624272032)) (node (lf 7852564549) (lf 120959097602108) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 13153894448) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 13556645962) (lf 13221568645)) (node (lf 57727649128487) (lf 6420223625954293252120) (lf 57727649128487) (lf 57727649128487)) (node (lf 59929625468941) (lf 8265105220901695832128) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 747672308961034248) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 107212048007184) (lf 5301739535) (lf 5301739535)) (node (lf 1369129474381430824) (lf 819750793317302300) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 134704470319253) (lf 120959097626716) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259417144) (lf 909804095912099852) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691192343) (lf 954870336271843392) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 7084369471799921393704) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553499295956) (lf 1564708) (lf 138553499295956) (lf 138553499295956)) (node (lf 9445859000902036996286) (lf 655396) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 7600842263873569800208) (lf 1319055) (lf 1319055)) (node (lf 11953940561512599404548) (lf 927837185985052718) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 1098986074036666436) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 1062977062656868400) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 134155183489116) (lf 11208417415)) (node (lf 101716168335497) (lf 7822203197156533583896) (lf 101716168335497) (lf 101716168335497)) (node (lf 999912930287337614) (lf 1008922871206674508) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 101164197019656) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 83567984271384) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 864793387331960860) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 14966390792) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 81367887380500) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 963883583041880142) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064422427) (lf 9150449844055423057960) (lf 33539064422427) (lf 33539064422427)) (node (lf 141302345474209) (lf 12819185706) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105537) (lf 7231952430489609371686) (lf 2105537) (lf 2105537))) (node (node (lf 6509830173) (lf 8264979093723850162192) (lf 6509830173) (lf 6509830173)) (node (lf 15503777927) (lf 9150593962542034059310) (lf 15503777927) (lf 15503777927)) (node (lf 1908967) (lf 1062960575552520266) (lf 1908967) (lf 1908967)) (node (lf 3424567) (lf 108863999754296) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10268778629) (lf 3309941) (lf 10268778629) (lf 10268778629)) (node (lf 11745452171) (lf 9150449835259330035736) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222074355730) (lf 8043744299713359953998) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662549) (lf 666609713080860684) (lf 16443662549) (lf 16443662549))) (node (node (lf 1204243) (lf 878297596123529256) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 119852807847964) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 91262686642212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 828750302635278472) (lf 7600743184681767469072) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1423205656064114716) (lf 8265096200508301541416) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1876163) (lf 891817741525762098) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 11409162282) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 1116971880478769168) (lf 352291) (lf 352291)) (node (lf 99740291233317385855918146) (lf 9150512902146787754038) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846266603) (lf 15839256684) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 107757508788284) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 13556596796) (lf 286725)) (node (lf 10773348921001831055364) (lf 8265069165716397735952) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 7822284280641524072506) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 16376389748) (lf 16846250187) (lf 16846250187))) (node (node (lf 6198790635083801870468) (lf 3424633) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944579064422538) (lf 1116976278525280280) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410819158163) (lf 9150566958536455831630) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549861) (lf 828739301008506892) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 864786790463569966) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 963883575726948380) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 860280997248581652) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 1044926379994693668) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 9297843639466133225488) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 9150548923247225389096) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 12819300408) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 882806686598234160) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 111063828348996) (lf 1409359877)) (node (lf 1035927981531660455) (lf 756688302966538264) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 51132458688525) (lf 1135012667535753280) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960527) (lf 8117233999950018412552) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 819747494782369820) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 9298167937122211463254) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 828739302619283468) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187332) (lf 864793387331960867) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136281) (lf 1135030259721961500) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 105014769303588) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 1044936275599491108) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 756683907336044560) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 7600896323561772761134) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 909834889686761540) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 1062960569982206000) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3391835) (lf 14093533264) (lf 1105927)) (node (lf 26940786647049) (lf 7600815246673852039192) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523139655) (lf 9150593972437638709312) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753462198504) (lf 828737101985349640) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 13892722831) (lf 13892722831)) (node (lf 63225878437907) (lf 954858784151683100) (lf 63225878437907) (lf 63225878437907)) (node (lf 1098999269653364932) (lf 105012487651336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641238713) (lf 990868890010124300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282175639) (lf 1116998268757762112) (lf 12282175639) (lf 12282175639)) (node (lf 16711688377) (lf 7084387486198430908456) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 127556167467044) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 15570108452) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 9297942718657935556624) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 7822347324439237607470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 13288333382) (lf 16040911015) (lf 16040911015)) (node (lf 3178801) (lf 120958225186866) (lf 3178801) (lf 3178801)))) (node (node (node (lf 22541129293829) (lf 3178857) (lf 22541129293829) (lf 22541129293829)) (node (lf 127555698237606) (lf 819738700165857304) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523155985) (lf 1135024762163740748) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 990866690986704904) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907356971112272592904) (lf 1008913529116033048) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443138197) (lf 105558217064476) (lf 16443138197) (lf 16443138197)) (node (lf 9076798001593970114710) (lf 105012755988492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 81369229656084) (lf 16846315739) (lf 16846315739))) (node (node (lf 84122774184073) (lf 1135024766928781398) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 981877083783921704) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 111057050353712) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 11140562982) (lf 3252619) (lf 3252619))) (node (node (lf 6509830161) (lf 7822284257551779889168) (lf 6509830161) (lf 6509830161)) (node (lf 15637995657) (lf 864791189114060854) (lf 15637995657) (lf 15637995657)) (node (lf 1908965) (lf 14093639762) (lf 1908965) (lf 1908965)) (node (lf 3359035) (lf 945857082321141816) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 127550328799292) (lf 1138821)) (node (lf 56628540203047) (lf 8265096187314162008080) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 1116994970222952506) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1099005865245966440) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 3187075) (lf 5033287691) (lf 5033287691)) (node (lf 15839084684) (lf 8265069170114444247064) (lf 15839084684) (lf 15839084684)) (node (lf 133605361344659) (lf 9298276019115222040654) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 76971182948364) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 1135020364117164060) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 882786897200971796) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606910172) (lf 107756703318052) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627467) (lf 864770297587531792) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 9298140890235679752232) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1062954527768805432) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 1044936275599491120) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 1062957271447371844) (lf 2483134469)) (node (lf 1384489) (lf 864774695634042904) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 8265069192104676802624) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958123) (lf 74770817515528) (lf 1958123) (lf 1958123))) (node (node (lf 9887797112474236461066) (lf 878294295977984016) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1071961176664260750) (lf 927833887449874460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 9298276025712291807322) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295481) (lf 9395732492) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268876933) (lf 927848738104918074) (lf 10268876933) (lf 10268876933)) (node (lf 66524279021593) (lf 783718699239850024) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218715) (lf 107764957872164) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 127550328635428) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 8264898028930557345808) (lf 778267) (lf 778267)) (node (lf 680003) (lf 864786791067549742) (lf 680003) (lf 680003)) (node (lf 1099008067021611204) (lf 13154902084) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3227941) (lf 14093533232) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 15838576720) (lf 4765048839)) (node (lf 57727112224777) (lf 9150341748868272947224) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 963883575726948428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17181802728) (lf 9127198728) (lf 17181802728) (lf 17181802728))) (node (node (lf 13892706439) (lf 783709902542848024) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 1116988373152940060) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098999269653250196) (lf 882780300131205128) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1121531563521933496) (lf 127552744914956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159239) (lf 1135014321366990912) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184553) (lf 9150422822457658785832) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827023) (lf 882796792805621798) (lf 1827023) (lf 1827023)) (node (lf 2105597) (lf 828753594659766310) (lf 2105597) (lf 2105597))) (node (node (lf 1564815) (lf 8264961079325340647440) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 9150512897748741242926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1098987173548294214) (lf 1908841) (lf 1908841)) (node (lf 3326257) (lf 12348522552) (lf 3326257) (lf 3326257)))) (node (node (node (lf 84122371432583) (lf 3342697) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 7084387477402337886232) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 1117015860944044108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 68727597867109) (lf 990866690986868744) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 88520417976457) (lf 107214597963804) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152768077972) (lf 981890277923356700) (lf 134152768077972) (lf 134152768077972)) (node (lf 104576584825608357357895706) (lf 882810539720867852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 107762072190996) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349909) (lf 684626310076760080) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078618) (lf 7822347321140702724136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942183) (lf 778288) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 11140726822) (lf 3350935) (lf 3350935))) (node (node (lf 15100813465) (lf 9150449830861283524624) (lf 15100813465) (lf 15100813465)) (node (lf 127556637982856) (lf 9150449851752004452406) (lf 127556637982856) (lf 127556637982856)) (node (lf 1908905) (lf 1098993770618060882) (lf 1908905) (lf 1908905)) (node (lf 3277117) (lf 115461069619256) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 14764703804) (lf 1204359)) (node (lf 96218610196615) (lf 9150548910053085855760) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388921925) (lf 8265105217603160948794) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788191944845590604) (lf 630578718649188360) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 8043744270026546003992) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 9298122900026426048596) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 91268860657676) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 1135014320159031342) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 1135023662652096540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767885) (lf 945837291984273428) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007735) (lf 127550328537124) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 963849490866077712) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 7084369475098456277038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 108864469516348) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 120952453562416) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3227987) (lf 129755526299716) (lf 4630814725)) (node (lf 57727112241189) (lf 1008889885857382424) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468997) (lf 8265096213702441074752) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 1044909887320260616) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 837748700024881168) (lf 9731940485) (lf 9731940485)) (node (lf 35737416622097) (lf 1008898681950502940) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510330785941) (lf 105015709261880) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 107761535320076) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 954846693886673028) (lf 1135014320964337722) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639129) (lf 8264925063722461151272) (lf 12416639129) (lf 12416639129)) (node (lf 123160135155924) (lf 115461539381284) (lf 123160135155924) (lf 123160135155924)) (node (lf 2023615) (lf 13288128548) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 6862972500923845558288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1044942878508122180) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 16375513136) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 134154512400466) (lf 13355786375)) (node (lf 57728185999369) (lf 7084333434206809341976) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 1135020364117164108) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 828737102253850632) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854093) (lf 864774695634100248) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550824083) (lf 100060658843676) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672278) (lf 945860934235734024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615723) (lf 9932406804) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253401) (lf 136347495530563) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 7822284270745919422504) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 1062940778773078054) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 1044926379994775590) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830105) (lf 837748700628860944) (lf 2214830105) (lf 2214830105)) (node (lf 13893165191) (lf 9150539919346505515054) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757368004648) (lf 14966931530) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309875) (lf 882806687403638840) (lf 3309875) (lf 3309875)))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736874783047434250) (lf 7600923333064909127704) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 8043735292514105196622) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114419) (lf 129751499767816) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170764) (lf 119859854393372) (lf 87970662170764) (lf 87970662170764)) (node (lf 1499191) (lf 113254932774940) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 12818939916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 115458653700116) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 720660063086346376) (lf 6862873421732043227152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311931) (lf 9150512894450206359592) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 134153237332016) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 828755793951522858) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453030032) (lf 963849490866470928) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663051) (lf 7896134305132256542774) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 15570821224) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 134152767569976) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597587) (lf 3539277) (lf 1044956066809086012) (lf 1597587)) (node (lf 100617059360903) (lf 9298140877041540218896) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688581) (lf 954868679756578880) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941733) (lf 666607514057605128) (lf 1941733) (lf 1941733))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 9298140881439586730008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327672045651) (lf 8265123247394833252438) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 990868890009862156) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 878307492667850806) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 1008926169741606940) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555702301) (lf 990873288258060308) (lf 53332555702301) (lf 53332555702301)) (node (lf 974943) (lf 882806686598234148) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280084) (lf 6420223621556246741008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441922744) (lf 8264961095818015064110) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 120952655151164) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 990899676335603760) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 990902974870585418) (lf 10000375941)) (node (lf 31338833174537) (lf 6715371531134182948888) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 9150548936441364922432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040714415) (lf 7231871349203642138632) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 927848735286345744) (lf 5301985295) (lf 5301985295)) (node (lf 1369121227842846736) (lf 837765192095219740) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 134705007206597) (lf 129755190755423) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125199416) (lf 111060070252556) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838675991) (lf 963877535526600768) (lf 5838675991) (lf 5838675991)) (node (lf 101717107875993) (lf 819747496258879528) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826911) (lf 778276) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 120952453726244) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 7822203192758487072784) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 954858784151928878) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 909835989198389318) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 101167015591986) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 8264925054926368129048) (lf 128105521160359) (lf 128105521160359)) (node (lf 1071978770998050958) (lf 1117009263874179148) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 8560117987306438590472) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 83567984533528) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213598867) (lf 102259682131996) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951430) (lf 990896930509520904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 9932505108) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 1008919579315667022) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67624059232299) (lf 9298023796645367906344) (lf 67624059232299) (lf 67624059232299)) (node (lf 140752589668572) (lf 11409285162) (lf 140752589668572) (lf 140752589668572)) (node (lf 17248821441) (lf 828753596270444582) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214797329) (lf 9150422809263519252496) (lf 2214797329) (lf 2214797329)) (node (lf 127008023109831) (lf 9298167915131978907694) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257833) (lf 1062960569982378058) (lf 15638257833) (lf 15638257833)) (node (lf 3506487) (lf 8117459206319666413624) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11342520453) (lf 3342709) (lf 11342520453) (lf 11342520453)) (node (lf 15772016811) (lf 9298023787849274884120) (lf 15772016811) (lf 15772016811)) (node (lf 120410953392339) (lf 8265105228598277226574) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582645) (lf 666609713886167052) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422724115) (lf 878307491728326696) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 123151745384476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1044912086343999500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 828753594659684388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 828750302635262088) (lf 7895891089861657165840) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564735) (lf 9150539916047970631720) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 12819251250) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 990885382684540970) (lf 3408145) (lf 3408145))) (node (node (lf 417827) (lf 1134986279256686608) (lf 417827) (lf 417827)) (node (lf 99739700883462732043010058) (lf 8265123229802647207990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726091) (lf 15838576735) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 945863679390810172) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p29379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc2367c6d30e4a1b3a2ecc0291e4515ce2b990c11fee15f42bc85d907520ebc7ec8fef0b563fd420984f109e63fc47f486f3086225643a787088bb315cc1e18e5d0b1a15f42bc8fbf1fb216ac7918ff5049e10443db8ea9008208143da876f107a3fa42be85790ae6104c27490c11fee16343d687af0eca1d9c43488730baa17642b6856f0b6a16dc7ee8f6100be008407e861508623fc42788fef08f619c430947b7888a093c10287ad0eca20ac7f484350f6d420e86b87aea0df2104450878e9f7f0f0c1dc85cf07e91ede06e84708ec712bc25484a31dc63fc47f7810d217515ce1e18e5d21823fdc2c6801b01323aa401285731fb20ea43b190a3077e430c85d8ff08ec70f0c72e80991d5200942c688070eda1ecc791824f040915ce1e18e5d01323aa401280890b1a16ac7918ff5049e08143d787670eee3fa4012843501ba02b21e1c7631fb216ac7918ff51f7e1edc3b18fd90b563fd48608ff72106194c7f785730ae2022400d858d0afa15ec1e184971fd213a420d840320de18523b1c7631fe21edc86183b9216a431a3b1d0c11fee420c2b985710f6e006c2c687631fc6026485d8ea91fd210bc85a83bb1fea200c40ac76710e618523b1d0cb0f6e43047fb90830ca63fbc2b985710112006c2c6857d0af6428c3ff88070ec61db440a87b3080613a424b84b71dc600d48648f22a18f43042e785aea1071edc8418ff50b563f6486390c3219a3fc2861c439083e430a866c58d21063fd486d8f231f1642e43d9876d100e16ac7ec83a90f6e006c8608ff7219a3f8c85d83bea19b420c7fa90c70b563f64865c4171fd142ee2be857b0936128c85d50c7a10642d47fa50b98492081285ac58d21823fdc3db85ab1fb2428c403876d0f663c8c0fc90db2195420e8418f22a1470ea41de83bb0062126c75480952169420e30790c10b9e16340fc85af1f7e0eb42fa83e51fd23f7420d85b50c2a15d4438888f10bd3efe3db8fe301323aa40518f790bee07e42c690b90f5e1d9c4398615086a3fa23dbcf23218e3c8c3db8ee3006607e42c682070f5e1d9c43987ad0eca21a48518fd90b563fd48608ff70b1a3f3c37a90828f6f43442be90c11fee3c8c8518fd9007a008407e81f90b1a15e46c38d8b02163efc32a90cd04061eac3d687630eca1f443e482cf06aa438c7bc82870f6e3d8415390e5020e3aa407780b88f6f15e48608ff721a23c8c2be90a31fb200f4010810b1f7e03f40fc86550b1a433410187ab0ec61f44167835521c63de414382970f6e16dc108804f21c1439614b8f8b057e037c7f450e39e4607e48608ff721a215f48518fd9007a00840858fbf0caa16342d58ff5219a080c3d58763021a3fbc42f83af0bee15d42da90e187ca3f72101c1f9040543368638f22a16f07e485b50b18bea1852851d0b121823fdc2be8579219a1eac3b1883321c200e401d8ea91dc6108c21c84af1fc63fc48518412a1c343343d9876d100e3c8c01b83a921a243047fb858d0afa008486e8ee3095e0efa86fc4231fc543763d9876d100e0ea48608ff70b1a04347f784a3077d43368668f22a1633c8c01b83a903f243047fb858d21ba00ec77190df21614376791803703f243448608ff70b1a15f401090dd21bf201c3b687b3219543761d490b107823b8c251810d1fdd436e2d58f23006e3f62868c0551ec207ec2c68f23046e434410150d99006435e4408872a1ab42147f150d180aa3d8411b858d21a1434e37a8674a1a31eb43b2886900ae3f74867c5b50ba943062d48ff521823c8c2d68fd9219b00dc2c690c8a197431c10350c9840a431e1248f8aa18b108421d90c39fc6026475450c18f661db44038f230b5a3f6401b83a90b1a0ef42168fe8a17f1aa40a98314a17b07e410450bb9fde13c424b50b99e4642de0178208a16b0ea48588ee30036003c6c38d8b077a00c40158ea91cba024c09b90b382da059c0e950b18b3a00d425783c0a15f16242bd83c6a15b190c320873ca157129c0808124a153167c10450a78d52054c27150a583ba06dc2ab87a111422142851c4e909e23fbc1d78653020211ea850c1250f131ec4362c8750f111b0636086c50e79427e09f8691213b058c35e909b8f26216c44550998c66192a84bc1bd03760ac439a8316a12b18d41585093870a04f4349830121231af43ed88a11105423e37184faa11b07040dd84e30e7a1204304858aa11715242b25085876a4212844c5c304be0c24327c05d0455192632487270c9d421e2fa84250c2d421630580a30821420e30990818ada1752083c109020e074a83ad0750f6d41fe31f845ea0fb0e3c157507b828e0cdc0ba50798a9e117a409c84f102541de447881490171d8c4054007800e00042db8210a0eb223c433481d90ee2072262c3b109891efe44787be8fcb1dbc3f248398ed220e2839c5b507a141c63b288688fab1da43ea480d8eca2032837c815111e21c2262c5ad098a0f1a155c38f05551f4e44787b68f831f4c44087c0a0db215c3c0c8770f0141ae0a68151004141a60a7814b0041050e0a2814300410e8e1c483a2a0cf192c2d1864ca0cb017c115439987020e62102c1f9040939f602c805d03a5387e02083c69c27384c70f8025005239f270fce131c3e00bc7084e13804e00b40198e12a0c34184831ced10872416a830c43b086e3b3282fc1e9072d) (ReplayFast.packedGroup 6 0x100a1fec3ad07f911ee1d7847aa2af15042ab45538a82154a2aac5410aa945061d89140a26b07a489a5129871644a2847c54b211d15962a485649c3f0ec470f50f58a9a43d2882c38b2209444e1db911290e71d2c43950ef8bf243ba874c1f121d1432e1da90caa1c319a487050bb876a42ea8aac59b216d40961da9024a15f010485750b58a9642d284ac38f21290ab61c782ac88c7153c2315153876a387a27bc54b09ed45461d883c6882b0ed420a440f876a103a206c3b5081911762a7845c88b7153c22d44618a9e1182189c38d06250c5e1c6831686330e3418c437387160dca1b6c38b06d90dae1c5836a89330edc24c4493876e124a273c54d09cd13962a684e489c715342714311871a0c4218ac38d06290f861d983e088230ed42084413876a104a24bc3b7092d137e2a684de89c31534270439f87120e7a1cec389073913fe2a584fe89f7152c27d44f98a9613e227ec54b09f915862a485608abf15242af45638a92158a89dc3b3227512461db8490a14f153485350bf871a42fa262c0430989453e31a864ca29b03e402c8228a297057c8a4c8550f2322243c842af844a08ac2e382ae8f471e8c0db478d8f1a0efa3dec8890f791f7644487dca28f18d4323514583d603e23ddc7c50f75450e0f683a2a28316ac1e3513f8c3218742c5513d80aa017c1f8513b80be172c1f05139819a032401043bf87520efa89bc583003208a289ac5410e96155a899cee11f2e065474f512d8e96146c08e8e27218a44b277bcef7094e128c7774ef79dee12bc8184495876e125288dc51b223544c61c780c5212944be0a4911ca25b076c1ba8185033d1e7e3fe879ea23707a488d512b83d605d2894c6e506d9156e2a0855aa24f18c4317858aa24b2154443c889110d389e2a081dd0a36155a710ce211c4e290c1908a3e9c4f0cb41938b3c9c430cbc192832b14c938467108e270332066c7084e279c4e065470e4e219c42385c0cb8e66a247015401d8086a243162c8179102a22b0ea401a81230f1a0efa24ac669092929b688a8a6ca23f1d3c310870aa23b153435283d909c9125608b8494a23715043a585571f7e0e6288cc3b50c16162a88bc583003208aa1b7c38b06dd445688a8329063e2d1288acb5d06462fba536ca6d149e0c7453e5113821a125a888c0130032021a887cf43093a3cd2886c18f06e1442e02a822a8923152c2a68490a21317242e3873ca20f09ec1b642cd83fe0b32882c6e506dd440e3a7876ca2030edc24a50ff8b86089a1d0c38903da0e8287ec0bb05450dc61c58370a1f30e2c372837085630e3c1584ed38b26175a31ec1fd011609ca31cc2ad0c7a18e42c545658eb61592760cec121f23ae42108ed2a1f33b0487c841f1d7543ee2c983bea1f31094760cec31d8210dc75947758f7e1dd287bd0f71c8e037474c50f781be038470a50f58292138a879c427084640ea878c1b9038605da877c1fd012209e242cc5990781201e42788068f6f06e40e1817c8f2f040401984a721521e24091478b909e1e2a3c6c8090fe21e32177c74b06ea076c0c4838310a2214c42c88a1112e216c3f387970ff21edc0cf905f0586046c18d82eea0cb172c83250eda0b6108421490331c3e3b323afc3890ebe07d41d050eb8ea61c3a874c0c501ed439e3a28396a1cb07c41d150e38f7e1eaa7a8c3b30a9e15341f046c98ebe3d42361c6c30d921cf23e8c09104ed03ee44787d081eb03ec0de80f49ea315240fa85649e1f07ac079c0c701e53c0e123823b1e0505fe78782351ea105ee0bd81bb02fd438608b849885ff0e1417f44dd89ba2002439c38110e5437601583bca1b70ecc02d80d107c14346815843720950b76010906905ba0c52866d02b08763b12865c099081d43263f987c591421f12863c5410ab20674862c8532183225c3cb5041829205f2817c6e10dbe162a812c09908213b2e765902f21824092765d041084610847655041a08210ec75e43a587120e92861c18709dd430621484211d6941fe2a780d120fd42ee04c841288bf0ecc158845f00be0f8285ac6e7090a13ea851d0a3205e10e476550a3886e10f475a4ff79d8e414c21d902c9f7f1fe44acc85b10b121ce0f4839a90d300fc08380208f6f1b740c483608ee70e2c376876d8c5e1cf23b4c54b07161bbc39e476786520c8c5f342078b2a081a3b2c1eb02f91d8e11a8623840a176603585738f5a13764488772878718d432542098b1a0f0c7f985a71e463f640fc803704123f3c3d9876d100e1ec43b4887b0f5e1d9c43983c31fe6169c7ec83a91e4600dc2d28ff70b463fd42c686f509ba0f0430b87630bea3f8a26ec3c31fe616947fb85a71fb2168c7fa858d0afa15e421090c5086e3f8c7f887630826434c27886531fdd0f0e1e18e5d1e46093c2ec85731fc6163426e85ab1fea17d410287af0ece21cc30984dd0b563fd48608ff70dea3f3a26ec3c31cba3c8c12781f90bb2163410387b7078639747ec85cf218216bc2ec85731fc60eb47fb858d0f661db440383bd077e108c20f849b095e128c3b28ea91fe23b8c7f7803f21ba137409b817d03de188c29e47b7878639747ec90c10bb215cc7f183ad1fee16342be857b0f6e1ecc3b68807077e126c25784a31dc63fbc86e84948f6f0f0c72e8f23049e07e42ec858d040d1dbe0fc87ab040d1d961e186d38b9e)) (q (ReplayFast.packedGroup 6 0x11ac8e1906d01d104c60a08697036e1f7c17f40cd819a087c158412b825604c401051b183ce46c4075524f88fe138a926c541027e43f42ad524b8092084a91bc63f246d49260e58318a48f1b643805245a456067a592d245164a14a463752458a4214745805243904a215a920c15309c948fe8ab91070dfd48f605e80bb179d456e3a1915aa47744e41585239876e0ed427c523781a20ac291ac18d03a548ce3918727246313f4917c1c520f1487e19d83a50e4a1c9c90f522da3220682915c79d0fd5464e0c286db23260682914d1910dfd489e13e907ca44b0524854522387061f9c3b5836102720b0c18a5221838a13f290fc2150562072c18b521d84f645860689160a4371dec4045219a0e2200290bc0630416173c135521585120f0a909c04122814846376828306e147561c591d4a1f700ec87d8020a41f441c8ab520d838a03e2905c7910fee0e6a904c1f30ac9481e310864aa3c3077408e91e11c4d481683283f2a407030407b520183260dba8ffc3d708c147f61e983eaa3f704740ce51f9873247de0d091f58f3a1fe28f9c0bd01d147c68d983bea3df06f484551ed8e9e18841e151eb8bde18cc8de51bfa38209ec1d181b9037a46fa8f4c72f232943963ae90e4a3cf09bc1b1c18506c547960a484e486c70de41b1481f827a058a3c2c785103d208e4238822a3c7156c8f0d14902c9477e1e48450a3bb0a1c14951db8d421cf28ecc3f923af18b422751d58dd20dbc8e9c6630e7947463ae83a2a39f18b415045d78bae473683887aca3971fe44ac855aa39306141ba81a0a38f07648e1869586f21a528e2c0bb056e03a28e1c5210e8615628e0c27b0e461c9c1b881c5232946fe8ca872f06e10d8e36d8362a3771d148dd51bd8eba19328ddc3990e0246e643d87f4a36f156c8a48162a36b018c1058268a3671ed440451b1a0da156a8d7c6dd07f213ba03cc079016e03d28d6c39722ce058a8d5d069062d46a604180f4a34f02fc22851a58dde13fa8d1c5ef0c99468630f858aa33f02dc05a80209fef13fc27e847f0a7921c60a084d88d2b1b6c0c283830a421d0c0ee854110a2214c3f390c110f60d8c1b0819f03421c0437f8ff7011617dc32a80ff0156185443887bf01f6217c13b82cd0d2a18ac430519d828e0c528cdc03f0171465e3749196a333030c07c519783160b7c1b9519584f641f28c9c70123231e7c44e518f818e03e28c6c26f051d462e0de81cb02ed46260a38316a30f0f542c5518580aa08a28c1c3e701f1456e8ad8558a303170c114517f827e058a787c0811e1d185e8aa90830c2d45f608e819ea2f70f4c23091798e6a13928bbc36304de41f28bac7830ff145ce062907ca2e31d2c1cc516f818a458a8b6c1a1218a15628b5c32905720e528b4c1f32115459e3c987f8a2cb031413d91638c6a41f28b0c63f20f9457e31682a2900b20e44024f3388463cca8aec1cb02f9456e380910790f6214a3d3c8070f4d440e4308850a1fb1dac42850fb80a2014c0e950f380161e9a873c1b710c943763198460a18f005404350c38c66191285cc6a921530f4c27248898db22222852c0bd01d5428e319864ca12f1d0c849c52122ad41ce31a82aca0bf1fb442e4ff78dfe165c380445f871e117a177c50905dd0b761c682dc9e0715048524639871e18e2710c1dd218d1d8e014876282ff3c0c0bf45578e8e155a536c3272125229e8518ff6914b10a487948a3805643ea370c6e122050f1e1da83c691430e1c87e489f871e441a44bce2114d922561c090e68f2f07e43cb485987522162448c3a921b91f462fc87d0911f1d7432548898a86430a440c1bf212d21de1d5907290b700cc854484f8b3e42f2103c1f9040d212e2ca90b8859307fc164420183f208021cdc38107350a861c382a084eb07f413a427983fa09e213bc1fd04ed10161d684048ab315042ac43cd87560f32180c3850601084e0fd8212842307ec10842a3870e0a8a14fc387053d10061d68400854b0e1c152427383fa09ca167c1ff059d0b2e0ff82ca8ffb0e0482f439787020e5a1cac38107290ef61d483bc87770ea41dd43c187520f0223cc3af08f10f3e1d583ce87a30eac1e84477875e11da23ec3af08f913be2a184ee889f151c22744ed8a8613b23d0c7fd0f411fee3fe87fa8fdb1ff43f647e18ffa1f823c2c7fd0f0906de42d81b68f3b216c3ce482790b6209a3f8c85b10951e0e42d87828f27216c3c947cf8fe21f3a3dac7f10f691dee3f8877a8fb31fc43ec400b909e002a417c84f105d1de642787789077213c41d482590ee209241fc889107d210e444884290f7225c44a4847912e211a3f4c8970fd1218645088608ed722843b5484591422112420c8a11081208645088208fcf22843f347db91421f6a43ac87510f51fbe43a87ee8fc721d43f1484d91022132416c8811059206644088188f9722043e5477791021dda415c89110551f2644887c890bf223c42f4761911e1d82419c88f10651c86451872090cb229c3904863914a1c82430c89f0e4115d6430857490bf217c2ba47a990ca15d23d3c8630ae906de3d381b68f4b1e940db47a18f5206da3b5c7a1036d002e3b5800a8ec31d840055159808613048a8436187060d821b1c38306c513562a284d489af151426b44d98a8a1362226c547089911462a3845087ff0eb41ff4403875a) (ReplayFast.packedGroup 6 0x36fa162c65d021a12f488041ff84ba4afa023c2c525c6011c6d18db71a5e16d40ff8ccd049e00a497d41ffa5c6368c2da92bf04ba08bc6c186b10bae080a023c2c5008e37146fb85751a9200dc0ff8ce1257e09741178d8f040a1ac43d69071258d07fe01b85b50caa07fc1d4804b049e4c04978880b10be0efc1de83d10952128c22283fb1c1237b46ee84f125b515d66fb8d3d0caa0e2c1c6838f101a08bc1278225044e4afc2ba80150afe17dc1438cc4808f0b140238d471b0200dc96788391bd608bc3d3404787524b8c0238d311afa37340fc8037259e20e46e1822f0ca6128c10287ab0f661ec440388751146216433a8d330c22217a023ccd1259e20e411780471a9237b401b87a7894607f68f88204808f20e411792cf0b6a0ea41c5838d071e203469b86530946011c116857f0b020b8400d810b050e340c693803503fa17dc1d5c7a7077d011e1d4838b071a0e3c0238015002e01541708cc30b0a228c14387ff1a4e07f41d5483987160e341c78225044e005c41c480d806e4c12162d2e307160e341c782c5101a3344673801700aa0b842c0865f044e36f46e78ce31a9a08bc015930499cf33441c6838f044a08b411785b119ce34bc690d2f50405339e1c5838d071e08b42c082e1021616c4112822f259e334c69b8d03094a00d41df8cd7a5ee2002669c03725f53346971838d071e35ec6be8d2b006e3344112822f040e08bc9814cd1806e0154664824f260920366db8d471c1e360401b92cf05ce37ac69084a525a90b161628df6858f025c14342c5858a0b1c6d78dfd006e34cc6738cd325fe20342fb8cd1198920366738cd30aea195c4064cd3806e34cc6698cd1a57e08bc97d480d806e0e341c7880d045e089411392bf10ee00542bf8cd71016104c3ff84f1077a10dc66f480d806e34cc97d457599ce00dc1d48d3303fe15d43d4880d0f6a21dc117820690ef4b8c1c6838f044a089c95f8047002a15fc6688cd30822111443b4d33a5c60e341c785b10b6a08b402a8cd099cf10845f2c037217a21ae3d9880707790b1e16292e3071a0e3c6978cc31a6235346a492bf00aa16d4117822d0b021754433886b21ae0b1c699842121610b1e1d481ff25fe349c2fb885f058e1852162c1ff25c60e2c1c6838f260e08bc1278225044e34bc6988d4d1a92011c00a857f0b0216c41d4802b050e349c2fb82c51a6610442228877101620343ff857511220b1e32b8ce71a6d0b162fb83a903fe0e2c1c6842101220ef43ff885f0ec20b1c1628be4a60f37149838d3c99cf0e341c784370876350c67384b509e2026424b8413002e15fc11652f180524bc2983c029260b081c981c5b525e94c0601487ab040d4bfe1c5838f25fb182c0518286a5f74bd410252f7a0e21752978d2f110110eae2da83ab25ed4be620d8614a5ef202c42f88770bf217dc22284111bb94bd68e685d4a5db4bb439d872b19b20fa432652eda5da3542979c00d22a14bc63da8206a5df00448a852ed80c64b8c1c6838f07e64bae2f790fe907316041704811907220426e2d2e31b894ba60148206a5cf151c05f81b6a5cb25d41908978a59303fc964483b90761eca005c00b0f654b8e1c6838f25c3172c02f822ca5bf361c70186b11bed4b762f586caa5b70e341c7840d081e15fc00a822ca17717fc85d50838b3642f48419086a5b3005405c4815902a1eba96bc5a722b14b568f890bc879b16d41e652d189e242ea3efc5ad25a11e4e3ef879302bd4b4e32e868ca5a312fc70f52cf87160e34966c1170cd20b82309d0d70c254b2e001800504f21f0416747778eee1eba964c1230f12081a963c5b51da54b1643a87b0a58700f48a852c18cba444a95fc38d071e4af602a8224a5770e0c36d8860a5731f6c3f952b7891a139a95ac7550bda191a8e9c66723a54ace36d8700a44f008489c9226a56300cc10052af815607640d046b58d221ad2956d157224a1afa955c1c309fd475e05f91d6a55305240bb52a78e8e1ae2952c72525471cd432352a18d2204fc26c529fa41e1bea94ec1ed073915ce2b982048da71a4409f874703c6057c3c787931082222c26c86bd07921b4a94dc1930dde13ea91fc743247d4a663ab86cca52f0304061802080ef01dc0378020a52b45d41cd5293830a1b6c1b052918e86141c2ac528f8a0a0fe4232903ea3e7079c23491f28d2f1a5c0a08300a51b14840d044d7827e1a4426b4fbd8e4a49f27a6c2c30cda0bca73dcfbd1cf6091c7a6528b83e20e72944c52117014a1e1258f16a3270de48c95285a50a4a1c79382471f1d4a1e12a824f1e154a167238e5f049238b2941d05f22ad4a062ad927f9d821f863f0885ca4fb41a401082d3062949ee16b836ea4f341ac2724869812e21a293bc693064e1ada934c5150a1e3272830c32724d13b06193813d0d260c02452cec1114a4184813527582a6139a939c507147549c61bc915aa4df1b648ad526d83c6058a935c6910d7149a609e91b68223045408881d2a4cf147428f85051645499623f84dea4c7498c28e85211461498e544851f147549860968020a4bf147428f8517162d46de3a381e3236d497692e8a2108ca282292ec46b08ce322a8ffc0cf0c6647fa92dc7230dd21bb4833858aa4b327bc2348c30a4af18fc0688460a4ab0f941f18268a2e307a48b852538bde1922928c0ab03b2))) (q (q (ReplayFast.packedGroup 6 0x2c5223dc4eb08f633ca42dd2131bd51f460fc885b21c61f42409c8130f6547e62ca82491aee473a3b7c1f90fb2217c002876ea3e3097488551cf8b2a09242ea44158a96153c04c8414995f141465751b1833602c2889c85f0b6b16dc2da8d54a1c348641de476380921d8a425c02f1095383e2238e0e859703ec16542118b6e01241218210a1a707a43a5839b1f7e44d2867d21b0779386625f8e18a16f2c042848c6ea16311a405e91b0a1571f4c1094d558a9a153c6aa913b1b91427e0219140a10715242a5850f0a3631a2769c595216d3a162a5854f21951e1e3c381249c3315242a585369c1f013c2dd83d09c131d1c8ab8defa24a1af26f6c32f213d37ae39887290a92152c38585348923124c248857b25dd37762d591588783108c1e04dcf8e2615626e6c8870d792a8e21c83c0953f0c5418b82d5043a162a51aca3515462a742908a9e9547142428a8aa2940702fc8e745738a9215342a78573142a27dc2328a028ae715342a7857308d211ac62745738a9215342a78c7f08ce3192036c02501b615cc0364dcb821a124a6e2c3b721c1370e2a5854f1b7f17fc2064dbd962e141c5894db78dde064c1b84da786f60de45374da38a8214643388557224a1ae251aca3524e628da6cbc7550da133ce046842719e511ee2b8847a9b274a8c3654d918dc613da6c7c195214242f26c0c5ff082135f60fc885a9af715fc1144d798c16104a6bbd1cd040935a63da91549acb093c9744d5b8bea4be26acc303045535462db924a9a9b09541278e849a931a1c3854d478142028c1b84d378d5249d2699c3e100ae0fd2689c02f005238623eac281031e0daa2b5c105059e344c85e40098faa15ac10187ab0f7e03ec00447d585964b2c3ea87b104011f0e019835701fe09e43e187bf0faa1eac167856b21791ee610882bf0f961ee2164c4f12225002616582c90ae2002413c4d318e920e5c695ccb50d71348e2d0803709364b52689c0fb0f55342600d82869a0f076c8fc4cdf99be0f02681c5a119c533be2d08037217909ce1398d9884eb4b9c432427399ee34f40918daf1afe00dc2d090bd0f5e435c3d580fb0f7e34241398d0725fe340c6988d131a4617cc695427386ae33bc13a82730ae2349e00482ce99df33bc0234d09806e168485e87ab01f61efc02380ff1a120d5c167857104ea0a646b64d09806e168485e87af21ae357497f8d031a6217cc6fe8d2b1ba533be14c8d08996b1fec44647d9859e1f643d4488b8e920e6a339c60f0519174e3b5879503410aee2bc85850d19048e69e81230b4236ba0fec011003602e2091c2bb1a32048c6d792cf03fa12946f241fd808e00dc0fe437f81fa174a091cdaf0576349c0918d191b0e4b3c17280371c0632ec6f2808f0409048e02382311a12011c11881231aee0b946b14123808e08c401b92cf217a35a465a808f8ca6129c08083af008e07ec1bf87ab0f661ec4419878b10ea11e423d90ab024619cc33a8691027e1b6428a818703ae1d0435e909f111601243f881b70ec2023c27748a3894e194c86942bb808e33842c282e3114633bc6c1803f0466080c3d587af0f7e1f2c6988d591b26011c69980d51aca0a641c982ba9a6735946988d59008e07ec14c87d11b4e34be04c80b891470b8c17392cf058634bc451803723e2213a451c037008e228c0fec23303f934c61c5838f058d34be70184a31bc934ae21086149a4f011c11b82030f5a41c40238d118b6e08dc2ea4d0387160e3c30082c699e713ac2014ce7902a080a666c3572595331637c9082914736441738d7890d721ac10240479aa2011c1c6838f25d521de06a80b88f4f19742c545d78b0a0a1a2e9c10107160e3496782e10cbe37ba2bac03703f90ea614a828b0c020a1a023d2ed008e0ea42ca85931a5d0ea66db85a11a8d011e0238df683ff0d7c1ae90e6808f354469e80470d5607fc2eb85750bae0e341c78037040a1eb483885d300c60ea42d8826d044d174e69985d28baf08bc126824f257e332a0ffcd510d560e341c781ff0696089c2d885d70752093c66c43a9806e0ea22ebcd5103fe4bb4666824f0ae90ea610287ad20e23b4a023cd511a7a011c2eb83a9006e21dc10287b30f5a201c83887a71146126c25784a3198a1754971838d071e16c42da8227045a34441a48cc9801a005c09b4cc58cda4b8c66285b51b864b3c1764cc58cda4b7c76947a78cda0e341c78cd900aa07fc11685810f4d21de01b83a903f20e2c1c6838f045e093c1128227257e20e469980150afe33241438655198a42f43d5880b10be17e443b47a785ea338417640479a7a011c24d87a719c700dc96a4cdf90121ed485e47a7a5da35442ba822f049e4afc66645759aa24b8c9768da30b6a3482023cd5125da34f402387a70aea21bc660c7b504051e9e1c6838f071208bc126824f044e4afc41c8ccb19c615dc2c08ccd19920ba41a9868d1982055c38380ff19be12ac88a45758aea175e9768dae8aeb35449768d3d008e4b8c01b82050f661ec440387ef077e0ef48678dcf0aea356c2eb8d1105ce1e9c6be8d971b960d5c292852306f9175e2d484a50956370c6e5865d0bad33861c5838d02160b82668d09b02bd216637b8674901b17fc81247a78b520e341c782e90e0e1a342c08227045a015413646118b52175e383868c8aeb0a2497f8cf30846) (ReplayFast.packedGroup 6 0x4d329dec1bb27794dce19682fea6cf146c9b35357a6e62642337c66f03054a3629093572519485e1a1921699a3334435e53d18db61b6460492011885014e0298154a78b19c49e253cf8cba043417953cd85d204626f7d3690d2237ba699cd3307d54f2e1a3875ea7931c9c39a92dca74702149d14175825205d29ccc33727314f1e0f384690ab54cc61238e408e4306ec2b246d78a8e46bc36e872085ff04740f0837b0a4e22543fb87f90f221e7499841838d2604f41c3874103ae1f6c3b588611d820bfc0c186d6a78b04f43499370a78706ec271520185b248029e0c3150626053c11453bf839603e29dec1cb01ed485e0f19369224a485a9ddc2c32751485e3a39216a773120427153b783720e8a9d1c349274545268a49156a76b078c6d153b3823a4dc29d8d1250d754cc6998815e908f1cbc393870a8e43211c3905245a5260de40c29244a75f0f4c9ca46378c7618da9d6c2d906dd4eae39d8739020e04da21dcff51fb210ec75453a98e5e1cd4240867d0cd54e9e8fb8396a74b00fc09b53a3826605ea9d0d13b07e54e7e1db83b309bd054e0a98319214e487e1db86690b1545e60dd917891030cec90f82151101485e9409061242e02ca9cec343073d467619b919ca7370b5418a539985aa46728a5c1e3023a452c71353158b3608127bad31504923dd29cbc2c30cd53dd61188f748d7f120487a46bb8d7e1c4435d53958902137a977d2ef04a24a129c9c1ef0ac9154e3a18552a7230d24136538f83ba263a9c6d2091721154e28e8552a717020407a521ba43615529a5c4e52696137a9c4cf6f05323df2411d1af104647629c3c4ff0386139a9c2c1e3027a4d9a8c8d191033d1fa609f91ac8f471fa43d1538388ca490a907d20f25654c2619693088fb309241188e428daf1b5c10787d8a703179c324537f848e3d1a8a6d18522994df612a823b048e3c1a9bdc0ab06f645d29bcc9e508ca278a9bbc11d03454dd692e89fc937b26f423289c2a6e726642328992a6e3334435c536f8d264aea9b6cbc308ce2f3a9b5d36b1782119c5e6536b88d211ac5de53698e8e156a9b3d14b0aa94d960a9831899a716dc66953638aa211ac97653618a3e02ac763535f827a1e44443816304aa02ca9aec06920c14d6e8da9060a6b3078c0ef89aea6af43148ab521ba18a486a9aac7430a32455a9a9c2d105e54d463c080e6a69f107c75a506fa0de058a9a6c52106f64c2a9a5c14d092d4d2619a82669ce339c412a82491c654d1e09e82fe9e8313f427b818d220139c67a082471ce14d163a3928183c64a026a4cd490f1d4d0e29784fca6831a4c19386bc8b5f1a2c2d7533fa136058a99ec0291aca012c2ec533b8e8e4ce60b1909b0d714cde0a98316a66b1a1c2d7533389fa27aa435c03710d5184e30987aea0db41b40735091a1221a5a6a4c7db06011f263e487ad0409069e0ed837b112906960c3922d248d068e0d181a70349059639787271a9105860b281a902c14cc60d6819ea65f061436d9316a65b12bc66f532ba276436c155532984a608e478353278e9246b2992c05f04514c8e714823d1c6d4c8671a823b1e0941d62db821120ea175295cc74903c24ae298fc6931b454c761cb8dcd9b9a1fda98dc7270e6a1b4298cc0df1d214c5e349813d21cd4c567a3823d1e094c4e02a805306314c463a381e30ab544f689e822aa61f07bc84552b99d824ae41cb51ad83c246b2984c1e126114c360f4930881e3072c078530ba26a3efc3fe53098e96472c3fe53078e4e1cd43655305842a0c5a059c6930d7902be0598003015d137601584dc9123064c27f44dd80d6137444852f9a24a156a003c5b70baa219c43687d3100e001c1de52eb99ae0ef222fd0db08bd339e2cd8ce68ad7195c2b541318a8a04c28f1c1e323c5496e397925aa49b078c92642dd8b120b72964c6a125d546c604591b080db091c0364d8f805e363a6d1c7411b4549be283926ea57f00cc964528d83ba4a326adc1dd257d337e2d08cde878300c41e04aa380622a8a2c7c58f1ab54b9e1c392e6a4d3142493451d9817e47628d7c189235d47160f291c4a2d7077c8b545578a82155a536c74714d94b6e2d092f8a583053c96d50838a4a420a6a8c2431aa1344e01b8d12a56f1a8495b529386f24a4a8e1c1dd238541060f790408ffb1d2c3fe44bd897a4b02981c0c721b94c063a99142a5f300dc1de52f78372071407b517588ce02f40f2889522ea039a978c5a10956337a977d285048a094c71b52ed96c211a45b452eb8b1241ac01083db09c94ba6065845ca4831aa492045bd8b7a16fc39e42ff8d260bfa971c097012641f2921c5592486114296fc7350e5e19ac89352db84360c5a943c25104ae4a1a96ac0bd08d21132965d2cb25aa03740708e9ca5ab386c06f8e4ea5973ea473680db1d894b1e02382350462331a95fc50922ad2396472858a909b076c0f281e112dd20de4268836884b109421b84212011109680184251ff532962a0854519494a8e28d8ef88c6f18dc2c552758e5e41e2939c65f0d19337e01b8cdea46b152c91a524b83e603da8bbc181038a45da90dc1dd034147260ed91c8a4330c8418f8aa0a1c71d1c93544918a9a152c6fa84b30921428632a82cc89d713ac2138afc9bd7432c6eb44158be617d420a8dd68933197424c4dbd806642841024cf39b7a)) (q (ReplayFast.packedGroup 6 0x4e45f78c2f18462edc5788c090a8e02f41c381850f4a1e0423380e697df0adc5668bdf17824dec5e645d38e764b642f793ff007202e400e944f00c64c9c0fe84d10c6618bc053936d289a48f453e945103b214a4929861f1fee4d6c18d93ef17722fbc6058c31070e04f40c283790a8e174a9f7c2b726f62f3a268c73b0bde1344310828d012e4c9c30251c993d6061c4c744d1a39218cc31785ef014e1cec39792d903fa4c9c9ff8063007202e4929801d012a50848938ff725ca4d6c268942893b70ddc1bd898c89a3183c3178633204a4b6431880a70e5e1c9c2b2855f03aa06ec268878fa42614ec1f584ff09120f82268c7270abe1404312867d0a5a276c9f784d10e820f841f5915905e60b0c3c7896f232625da3c7c7410d221514312813f02c61e3c3ed92bb268e27224edc5010c4a1cd429693ef0e824ee44ed9193132d4fbe4ff89f1143e282c4f089d307024fbaa14c99b13fa261450489ef138a28940eb85292861472619f85ef0e7627b451089831332288c426832d06f64e843fc879d1332029c99389fb13ba14a48e45327a5b21cbc9ff80390172025c04a8370a36b4ae48da93269fef0cd49a4821d0b160b547fb525983c2075c4c7433f8e4e4e7419f51ad941611944ff433fa8aa0cfa7bec1e726d10cfe2f78633067e2ef47be81e724b21d1c053855b10ae1e048d6806304d946b60f380e7235a02f405d8bb1065a296a5dec46b08d22ef415b8c1c9efb0d247be4beb97ce2e5c5f491d917d54d469f680b89efb029c92c8633067e0c6c0f387470ab6215c3c091ad00c63df28d6c1e701ce4d4405e80bb14b50cfe2f7873b067e5084136826726b6021401c86310c5e15440fb81fd01724fb400e830d0b163fde17582ed0cfa04da4c0c2090b150cfe2f7873b1302021496c833e93031cec31989810bde18bc81286490c420a2492c93790e8e15440fb92d906361544397833527fe018c01c80b9285202549f68ff706e204e4a1c930b235a28d2a1cd41508ca50e24c0c3491301515e4bc928113952606a0192590e8e156c42888210aa21cec0fb831b0c6618bc39783351efa018c01c80b9204a50a400e809527da513c09c8ff7236e25f44b9898123b225ea7bec5ef1ef951562f79390a6a31d1c2ad91b710ae06c49a8535b84da099c02a93e6a5031d1c9ad9280a4b317bc92c9391810a4e4248ac915118d514e235846918a9513661282b717854db657982b7159d496639d8727273a496453e8984a4b35134393939d0e762454a2794510e8618cc91e81e30aa217bc05392d9164a4ffc031906d24b20adc9b6506da0da1562a28cbe1056e312aa26c1e30e761c9c9ce86330c6215442f780a7118e27bca278a25289a09b41338055045a510c4ef937513fa0ddc28e921b13355136463944f0e4e4e74a2689eea89f1cbc9fe862102ca449aa26c31b13364d345124def8e8e37baa25c3d32481512608b8496a88f4e241465445a3ea4e82a21c72f0e6a4f8e16893e306dd510616c82eaa87f14a44fe543d827204f49cd89d0a85f061c0c2942e94a70adc52952e5a87a4b941968327139550f64f78985063e2742a1dc2b703ca4e84514837b14c524564a482b7122950e64c9837b141550de0dc8562a86b27bca13930b1441234646d82b711a150ce0dc853b0ac550c618d833527fa2744512813d06f622543fc879d25ce47240c3942f93be28769008a1ca84b04f4a12542d94f60adc52f542b97ba0adc6234a7d94fa0adc53053af8e6a4ebc31b5405851a0e8c04b81b9280950a60fe92d9017205549f65389812e02e27bec73b2851056e736815b1fd11f4679e93891efa40f477987d120a150a69ff92d9801a4b62a13ca21144a14844cd53878e5e1cd49c3542586f646b2a11c0bf054950862f4861f0c91339e2fa8ce6945728bc1908a2aa437061490d53158e8231223dcc02f26291cee041873a809f013c3dc520f8a42483aa0fc26f0515507604f8604a31b46341525413a4461fca657ccaf2825506e01b80331ddd4e863a483968e77494c39d872f0e721cd430f90ad01ea01e49df80b52742506639a939f09c6449c24692c8a74309a431993a0a82f2bc4604837918915056a0a8b0315bf0ddc56f5415a69a0dd46085413964a32c2657cb2518e62c9465754118cf618daa07c10d026d5036344870ca81717141f05407a80e13faa04c0c708b94c763a4931ca80f13f4243853ca80b1cbc1b786048c4700a431145d980521764100540383d207740f18a2ea5834b0493e4f819f020a647b946058c0a0a1a052c0a50041056e0ad8ef281e306ec07854018186053c03053ff84d209b419a93e6a7fb19ec88f42dda5820b7293cd39f24f11b5e3a086d6a7f71a4436b53bf83764efa9fcca7b03ae2bc28d3cac1234e2ba29fbc12b02ed4fd61b78286a7e714a428a8c6889bb166426e433f8e761cbc39c8727067d4f9e39d872f0e721c9c9f353f18c06104219fc26d04d20cfc9f353ef8e921a4c36b53ed8e761ce49f5c0950126074a9b1d363135211944d353e98a3e2d8a9f3d109045905d60a1817500414dbe9b787f2a7cb45140e58764a41b06e490653e383860c529f0c3b70762131a9efc9431272119449d53dd803604da9edc6910d262bb456a82d527514f661db83b51282224449553d78e8214748ab53d5865a147c98553d3865a) (ReplayFast.packedGroup 6 0x187c13789f3224e0d8c29489d9248e480450242758e7618cc19f85d30dae1a5413a47858372159236bc46728991a56319873b067e245409886951d5a02aca2646958c661cbc1bd8379052a0a2c605861f289a421489380ab24023af41fc8c448ba71cec319833f0a8e09d40eb873513de27143a2837b017e174c18d92e52886277c0c286db2446224c929860f287e4aca2e9c73b0c660cfc4e280bf04ea27bc1bd87450702151c48a81d7072e1fe4a10912703ae1cbc39a942f036e04f4a1e833513a10cfe5048bcf056e30c213ad451144904ee393939d02761a54a16813b0d2a251431987850ba61e3c39d813104ea189439a81df0f4a30245788c2f07060de40c286db0a8e4c5c36b833524461e5419f92af18451e960ef878507020cb415b8acd17522f341bd81850db6151c44a87f90fe606dc09e8b9f066a488a34ac73b0262174c09d82750c661d1ca0187a5121e1a5415b8a77145e29bc46c88d708d2471a34aca29119a233c52a8a5b0a421a5423485588f4b500c2e987470a821cec098813b04ea18cc318862f0c4a1e9448989050176246c18d8327120e17bc9a48bbd041624749b48add10a24aec3e288210d220a948d38aed04de0f2485f828f1a6e187c90f491d81763dc442887c5283e0a92483cad5120e3dc248dd403120a18cc318862f0262189439a891b066a17bc9a48bbd04da082c03191b702724e6c48e88f11301247605d87471ee2148442a88510f221f14152906d02c209bc0558195051e183c9078c0292370e1c3a3854112362b7456a8ae90db61a4c88193c692371d1c7b8885510a2221c4838ac9016630142e784692501241e48e891b0d2a2f8a482cac1120a241c8be8ba29227150431986310c5e189439a8c33181a2bd45dd80bd08d24f1c1c18185249a214462087c510421dac2288139027a0f243e884e7066a42fc99b921f0416187c8c647a5865a0adc489934d157e2b141bb87a492272b445d68bd106ea1e96234930884eb18cc318862f0e5e244414a860f0c82187c9ad831b12261e3c3d286d70b161a4c90082d906de0604a168945070a1cbc31281df027a251c5db8c43185e4f442a18274928f0adc5f78acd17822f6c06d837b0a5206924a2cc49056e2f7a489c74728062ef448992630ab2214442e88210ff650ec53b88db14ea295c2c591d9240229e2489d3692502214441087d11226247c5f592010b15244e15b934d15791f465f882b7174104ee2e986330e76189439a8913027627b44c189c3144626644ee8a07109a0cb44ed87d1030a1b6c2a380bf112a0cd4a09413b9226174c319873b0e6a1d1ca01813b12f225bc4b98977130e25f44ed80bf0db60614290854123ce4d3209dc747045e25145658947131e26e416089e513aa3dc429083870f8e02fc0c286db10a23c0c07d923f0fce2b2409d90a12525251e1969309269a4d5a4a2c9f113c226741ba91ad2611244e2e986330c6218bc098873b0e5e0a54320861f12224b9448989ed139e260c511899906f62882489c947122625bc455898712fa25ec931837b0b16119480692010a71244e489934d1289251e9bc9456928b4d5c940898a922746b494089d292230cd4a2145d38c661cec2e98a1d26da514491e891128a6470a488c945056e244c4888695175525164a289470d2a302a91ec73b0ba64db4a288521122a18cc318862f02621cbc14a861f177a51342c580ab240214e47634a1d8e76174ca0189150c6618c431781310e5e1cd44cd89ef138a2894504837b017e28744ef8a250db6266c0c289ef0e960deca1394030a8250d48f3d15706364b949118850943b0a54307861f26ea162c9378a1ca36b04fc99f926aa2fb1a547b850938a4e45f27b8c74121252f263f391e697370d8c3f388932566140428a93329597276c4c7837913a92b263ed87e71d820a641b14a638d260c9c98e85cf144304f419391b482635154098490f94c60adc53f47d18f1e27b45038a23139e27740f085470d260ddc95d87f327411e96462890f056e250a26bc4d724d611d433692de8f1f1d2498a4785817a02ec5e646d797da0adc5cf45d3a8562882268c039017104c6393939d02610cfe6118529189104c639d81fd25b21344317833f0bde4ffc01c80b9003a174c098831b26b6494c30f8ff68887183c8c94131a5b24ffc01c80b9003a513c04a80630c5e4c9c1638633204a07f431880a702621e14929860f0c3e449c7fb93e70aca07543c78a2f14ea29fc22185290dad1e3e15b8a2914c629649bd8a5a8f0b2fbc53d4131a5b24ffc01c80b9003a513c04a80630c5e4c9c1638633204a07f4318872703be1e94929861f224e3fdc2b281310886157a36bcac90f0a1b5c23387d08daf3dfc14c8f70888706ec30780a70e5e189439a85010f1e14b49dc83e107d60ee42218ae715822bd49ed8aef15ba2ba41c386d688872b2405d878508861f4661387d11805110e23384428f0b30cc3a08aca8887039c3c28442959730cc8c98c0495932eec5d187d18e82464a098c7270abe1d2415b838103764f9c30780a70e5e189439a85010f1e14b49dc813115922b2c5618ac527f62afa098c5010e920adc0ef8b9b056e077c296867d27720f841f5915905e60b0c3e884670262061c5e54131856e0e0406c846702612e6e5e29193174904c65cd813117911e9605381f727da)))) (q (q (q (ReplayFast.packedGroup 6 0x4df43ec93229327264c1a945d9848e17624ecca4516d60cb45a949d3a8160fca4e7c101094a44524e4ccef23664b6a4dbc2f513270c0c179425784ae264c71b8e29048238b24c9c993049a08cc72149939326397a12bc9b704ae08fc1258f06936f26dc77f82431e4d26de12782351ec5266e2e38228932708dc71d498d9f3a3edc2578ede931700fc25b940e92fb394c1268e2a92ef194c33a497592ea39a471782371c7925d64ba8f2f04863c024bac235049e3da24b9ce4f1ea608d4789494d9c9e3ed41218f529297045c17949479c9e3c4c1278fb4928b397479182351ec124a6343892882cb1cbc393870b02ca24a633d9126921f0dd448749279cda3cf411a8f6e923b3fb47af82431cb5246e7b08ff304863972448c32114d119a633494488e1f188439787270c5e18cc31a9209052a02d4146870b0e1e40941438689289e14dc1db8890921b106c2168f989127224c4864917865a2a1248ac72f0e4e1c2c0b294109227077490d49118a12316a487c1851a0d241e1938be88f47241c3d1490da8064fe20c1c74903060e6a485c59b0ec5241e1968a2a8d5b4864356832d14d5241634484c690d7168443548eda39621ca46cc10b026d235e08e92a291a3075c8fd48cf83d21d2c2ad8fbf22e12336a07866a917b0cd454f48b7a03a1ac480c44d58d22135245ac8b5085610647fd48b5a012105c801489d87660ec41f8489587660ec41f64893a80607840ed8a36904f209c1bb837b15c5209e60c8375164d1f4636d81850f4b464438047a395b60c7c51c478585c20bca39dc27b05191c0e8d78c44842b085419a808304c91bf68e1905f06c51b5e31a81308d5b48646004695831a501a027c5bb009d04ee09d837706f62b9209dcb2906ea306a098c1310c8204ea337c74725f2438a328cacb13e1135e298870884eb079c13a43fb8a421d0c941413ba72204ea19fc87b2565083e45f8465117904c60988294827704c4107813a84eb02ac28f916c841f188414a4183996a1aea09dc20f030604ec31986310c5e1c9c3128735273a50844878a7d0e820cfc2a380bd0ca207642f792530c1e234434a82751b4e0e0c36d818509ae0cd4911858b11260fec9cd86fd0d5a04e487344d7921e1b6c32887410c4a135a328ca2f056e28a226bd35b06360fec95d869314a629921fdc90f0e821fcc449943b0e0214a453a433f94b60adc53b427594de0adc52a420f8e4e4e740c1873b130a261c319897d12e622ac4b7813b12f22134929860f0c3e25ec294820f0d2a25da107c37b0a8e1d043128735030a4acc44d8893113a4b9c3f392bb0ff604e49498693072e0b0c4ba831b0629060e393939d0305062605591928307060c09d8131041e4db492982750c662ba45738467158202eca1081df0c662ba42a38ac1070e2bd43a088f10c8218bc397862505161a548428605283a2b74007801b0db63fdc56a8693262e21940c4882715de469c27e83c90a5a45041f542758c82077ca10832d056e18cc562854711da2b443a4862f0c4a0a2c34a8605157e003c00d83771fee4e849b78abc841f1cec098813b0306263c92c899b065a494c32086331326151c4ce898f0e8a22b4a10862f0c4a0a2c34a898d159618149d0800f00361fcc7fb92bb0d26262a0dacea701b6396a0c1c1b504ea04ec0989421041e0fec0c1833f0c6624ec26b8938867f04c409d8275036a508410783fb03061d040eb86330c5e189414a828b0c1e190434a8287001e006c7fb833f070e02ec328854709ae300c9978be68ca31d045f48c05183a1b6c564852911261c0219fc69503ae18cc5d18bb1172e0cfc1c181850a8e02f409e87a2830718cc3978379051642140c1893b12724f6405584670ba70fe475e418385160a54320837903ae18cc318862f0c4a1a542c58ba3050e301449489271806194405d800f002a006c2a380ab08ce4ffc7fb8e8f1d92018c5f1859501ce0c9c0c1877c87f7075c19682b706f622543f983fb052a18cc486801906f619049ff890b00c602ac8ba43fb8fce508419fc633051609bc34a8363174e135c5d2420fa8420cfc4a786310c5e162c3288bbb129a252c3198c33045e0a541458641210a1a5461386050156119c007801500363b247478ebd1fee165410183fb0fa24f9c3da87a9041e3a5219fc2b7067e18cc5e88bc509af02ac2338eac867f245c1ba8695175906d613a813b02621ceca1084d70e82174c0da88bb0c661cbc14a828b0c1e09bc842869513aa50745cd41b58e7604c413a942109ae174c19f854703ae0cb444a87f510f61fcc3f387410c6218bc31282950516183c320826f06c61b5c0da828713ae22d445b89b71172003c00d85290b163fdc38186510cde272236bc131052a1904a10813b0d2a0ecc1d883ea8d2b18c4317872f0e4e162c16c836f0372422a19fc1d7065a22543fa887b0fe61f9c3a0833e8ba71d040eb86330c6218bc397862515960dec48889b913ca22ec4e5858b070e02fc2a39201239227ac36c931689af508413a81d7027618c4317873b13e223242c5832d0e92174c9d087f71086221c34a833505aa42fc26b8a188d2b27c453189d28ba71cbc1ba89e105b21e141b741b58a8e1d040eb8625036a02fc4dc88b1136e0cb49b98895224e1b6c4df87f310c21f9c34892932776270219fc633117e1cbc14a828b0c1e) (ReplayFast.packedGroup 6 0x3cc36489e914261514297899714321c6c0d781ab0e2a15143388a1718360dec4bf811d0f4916ae0538e050e36151c2a181ab0a8a15042d58c65189e318c07986c91be627dc610852f01be2bec633837b237516ae2a385430a820f4c6298c4d18a237cc2978c570ce216ac62a4ce387620b2470285470a8a1404219883710ee31647148c4c90ef12b468d48378a8e150c2a28541099620dc6328c4f18c6157c1ea8485246620ee2ff858a906f151c2a183d308fe314241ac5cf07e51bce23b883d05970b2c69f4591905a203a2c6c83b08ed0ffe1e6881108ed0eee6d88dff1c0a16441ff8dd5077610bc2158cf90132163437984af0b220ffc6ea80990b1a17fc6f992d1221a34e46b5803f017203546be46f38de6338c6a246f38bfe4b446718d388b1b16442a3854109461bcc23b8023106a20ac43b43bb9c0a0ffc6ea85ff0b1a00dc01885910a8e1504674846d105620041dd883709464b4469c458d9c0a16442a385410b190ffe2c885470a82105c1ff858d9d960ef21ffc4170a8e150c2a080030b1a0ffa202c5470a8602442fc84049cdb151c2a185450a82327c1e98c849adf0a5c97048318a8e150423682cb106135a62a38541083642dc2c6c46d1056205a164c2c90b1a40a26b3c7551cd916ae3ab8e6c8b1b16346b485ab1ace35ba850c3cd1b8d359e0208d3f0492359c2a3854108da11cc20d80d51a5e37522d5c5ab1bfd3fee21a8cf89ad334fc67c85ab1ff635d42a38541086a11b46b48830a0530b242d38df89ff7151c2a0884b01be40a26bec5470a8209242398d679ff6080a164c2c91b612f962a385430a8211b4414882f20ee21b41fe856d239d0b261648be49a17151c2a0842d08d92f96237842b1be520de96d83bb09523512237cedd1a7d0b2669f8e0508de20dc20b858d006e1bcc2bd857919c612bc67c82c9221920de2c68be488df163401b86f30af610bc1de846f0ffe202406f90770f6a42846b38d7d1ad620dc68550a18a8e150c850510d9a2a4b4468b42c9893612a46f98de70592375241bc4b7059120162168edc8de7128c1df880508ef150c2a2865308ed14ae2a185450ca6127c295883708ed14ae2a185410de6127c295510581320082881c42d1bfd438e2a3854110ef21dc23950d98126026483c4b618a8e15145b083d316c942de2a385430bea0ff21e6c5470a8a0f32850c08d07fd42360868020a0fb1d6c2af505f8a8e150441a882b08d911be2a3854125b6200c237502988e63fee41687ae9dbb151c2a08edc9fef195c1664fb78ea60e7a31ec357053218f27dac49d19bd3ec6037876485971ed46b2400984660be410080090f5615c41654f99871a1a7c39e4f758c3646826f6c1df00d237b26bcc0a31af13da62f285db0b153d8e0de84609cfb39f41164a5b9eea296a7abc6a509c93cbe115830b0e793c660c2836324564aba780d0851e021042330c6650cc21cf2783cd81210a3c06064907c9dfb212c12487af0f960af276ed2db1d97200c23647c98f920af2761c5c30455362e0eb81d912f5200e41688029b0f196c32c873c8e232594031806927ee2a621cac0bf22bd0c066c58d8703a509368b7875b242a09320cfc62d041a22820aec13d033e1e6486087910fba1fd40ae8397072a08ec38883009d6718843244e958d361a642c54e2b865238aa075c1e501d53a36299855e9cdb1a743654e698d3a394e1e990a91c87072c2304e3d8bd6365a075d29501d538de3198e2d8eb61932715c069057249b48b388729c530f4c1f94d8587a6495a6c1c32d10e533ae6c28ceb085e360a6e6c0471a7a08dc6fb4b97818e460c9814af18d3a1392247c48f09fd0936062924a84832bc45cb824d04823bf265ac021227201541584789846209147b14499899e1264264439983ca0e6208fc789023d060e0f2818295e33e3c5788f0a98d737341cd4c499f3e3ec42528ee0988b1cbc3918646988717742f3902e91db07a44764c418e5e1c8c32545e98bca176c81745df8bbe17a48174c1b83de049e3ab908a8243049c0028120801707e411a804900160802604c377155130060cb819b1db917161d985c497eb028c97e927b00412fc65748c0506f230ca5f7caab16be0de45a34827904e505a451c59711452fae140910c8f1f1d1c3c74be983be49625f1c6a127712f4637193428dbf1b7c9fe4bcf8d464e6a5e6c327268d2ef6350939490b71f7c42d4ba98d464e6235fc6a10d7d2e9e3549336974b172c9924ba1829a4ada5cdc1bf2119287650e8ba1173630925d0c31d06562fd25cdc32517cd2e5e7ab82331e2d2bc611b8f4e95df3fa420d8fe28b8b17142c54abd9d962a7e54f842d086a106c75949d993b22bbc55e8c2495df0cac1978a7495db43641dd4ac9a0663b342119044958b42dc6354abd86522a1a550c60308192a7e54f841d085e40a254fcebb082e3b0a53ed02b14d710e47624a6982d6074a532cec5207a108c8154a6384fa0a2a52dcf131f6a08dc7a94a5580764eaa4cdc0551335294e397873509ce070c27d4a398a26147c64c4a379d1e105c7464a2b86562a82079c1f301e528a67f9823d1ec1171e2e38226929b2c2c1ba8c128fb31f644a64a2585a244a2510ca4516a60c7c59f4a1d96d62d4c1908b3e93d7077408e936693bf39541278f1893bb0b9417490f12209276e2cf87628fb3)) (q (ReplayFast.packedGroup 6 0x124c6454b838a8e15044af86e30dd632342f08b8298c715142a0854718fe31e45fc8149059205745cd848b114713c470285470a82228c6294bf99c0a15142a0854718fe1394578872d191619c45ded11f19192e6e2a3854112be151463f83e5007a2dcc8a84b838ce2322a5b9c47f177a4994270872d0d4a070c835858b081613fa58cc63708b6118420381cb1eae162a54bc1c3039649d427f4a8da556138a509d1031b61120e0e2845509fd05762a385430a8a15040ae8483193e3214736896389c2137c0e5873508c1124e19385be8907120c24982cb8a8a150c1658ca2906f049c34e93c28927057424987f58e42138a249c15d0e4a422c0dd84e103de157c28091690d3a120c36483d30a8e150c0d781ab0e2a30b45848a0518a22a346438c89065a0dec1cbd2af23ea0e5a241c6c902ba01e47028bcb0ea2422c0dd81ef0906429c67184e30d3a0f4c2494799a27e192a249c5470a8630b463b8b09151a2fe4643811d063e16fa241c2c90a8615144b18c7d205e447a0aec5430a8a120c0ae879919462f2c3a88c9109262c648b4930f0022006c0868a13152e02e4631811d015633923ccc48302ba0b2e3ad86c90a8a150c61d871b0e2a157c8b4930f0a02284c58c8a9706f60b2c860879d0fea226c8b58701170611d630792528597150c2a281af255e318a0aec4830d9201e470285470a8606bc0d58cf507a6136c6168b9b18ee11d41658c890eae306c94c86cb0abe2a3418d85f11612140408e8b7306720dec0ae8bf888eb150c2a38e05059201e42418cd119ea0f4c5cd8c7709b611d41db853f035e06ac3a8902f1612157c8b4908b0a0228140df81ef18a21cf454680ab154204748fd88370f3220fc2584b9b9c0a01e42418cf507a6151c2a18b9b19122f2e3a88e8c9737151c7028079090633d41e9854318a2151c70282c900f2120c6688cf507a6150c58486c9185a0dec2b281f3140a06f424084db076e06bc38a80ab0a52341c3ad9127056e2e6c8b18bca99eb338c2b286c90a8e150c0d781ab037606f40f981ef09ca2bc439287350abe3a342308501191231446168c87151a2c24502837b065a51149574ce38d92151c2a18ce3037606f40f784e515e21cd42308c77185a321c5468b09102304744084ce3824e422c39287270ea2139472182ca99a3159463ec5470a8615140dd81bd223a31f41ea863b08c1181e03c8df88597151c2a182cb18ed120e2a085430a8e32142a28c9f076e0b24736924124ae2ffc5ed86071932120c9d7845b08c2072c04e80cf1eae42a42098021045a1c9463485ff078a19142f78b8b041a353c2168d568c0f381473685470a8615046428545193e18cc86e845b1cd2072c04e8413195642a430385ff0ce21c943858cac932f265c6d584af1a2d265e251899698cf116c22e873517a3072c2734a1988b6117439781c509fd285e37184fe932f129c687498b88b61174397922092ff13dc27c872f245d25de0c991a4914715042a38b0b09362a3c41b811d1b52343c20e8137007e33c22d5c5470a8a16aa41ec751107922366ed84171b710b2e2a38543059520f6297943717a120de21584a3085e105c2578dd919ea34544c58dd0906b4e1c22d46eb8dce1bac2c548318c6641e2416c59f093e1bdc4bb48298a8a15044148c3d105a0c6c1ce482d8a8a15044148c3d08de018c8c78a1500d247ac5c248298e3e06ac38a85450a820cb435e846f111a018c3fd839b01c2463c50a4811865a16fa379c4af095a36d22dfc71f035606cc38a8cd08b5731d46408671190511de025847710220f3a295c0a1082511be38f81ab03661c5484e446d8e6a114c27343cd801e4f721e3c5bf0d42162a1ddcc570ce23152165cc870ce23222079c431086a45440208cfc80f301e407985cf0592151c2a082cb1ad211bc2958df3078e0f34407882d08da10d41dd8db0878f36946e084b3078e00f41f9452b8a8e1504218846d1052202c850446f9c0a01e40798db10a5611bc6f942cb9c0a01e407982cb1b6216ac6f9852b886214ac6f345ab859611be03c82c91c0a379c8ac8d1b094e11dc41988791146366a1ffc0411a5d0b2e03c80f3059236c41658431086a37cc1ddccf90966387a165c07901e636c416583e519b50b2e4188d3e81e710b42374079877637fc03c80f3242633e2079ce0501e612cc24d83ff1bce11dc1f2883d0596336a079c0f3007a0f9467c8dc7079a203c41688190512357c2028dd50132438a2c6c0cf004103ce1d885cf059238146f98cf919b601041f980f3097620dc20c8dd5217602646c0848707ae0082079c49b0de6379a03cc3bb00f20ec41648e05007a45441f2849b01e616346f984b307ff371c1ff8de68b1b0b242a385430a8a15042808433099616346288c6318d24ebc7b185608b1b151c2a28541090a11fc6328c4f0ac218dc7b140f3859200f48a8849b1c0a45640794079877637fc1648e0500f2456484f849b01e712ec6f9843320be11dc6f34079877637fc41a85cf1c0a338c03c849b19b637cc69f84b31aca16346f340798b9e0eec6ff883519c6029c1648e0522a2003c2d5841d00f203cc06e8cda81e715142a0897f07a6324c0798a0c80f310740078cdb01ba01e44bfcd811ba901e666d8df3014e15142a083d312fe28547878a99163604746828079049e2e124bfc5430a8a) (ReplayFast.packedGroup 6 0x1bce22c815d09e6258c361c72d09b6120a279c1cf039614fc39e83d309ce13cc22d445982ba072c39a845909c918ee1fe85ad0b5716ac6da842d1c15181e65c842d197d178e2939229212516ae21584311b75114e2d2868c87bf18ec1ef846082bb01e40ae83cf08a6197423ac3d312c5114e39a849b07a64d2a1fec3b50b5220ea0aec15d079f0f4c23043bb876a1e9a0aec07902ba16b42d283bb08a60faa0aec07902ba197439a939f0c6d0eee03c85ad072e0eec6d883cf216e3b7469a43cf902e20ac68543bb872e01e42d285a91bbe38346a58be51ae90e5e03c85a90b5a0b262f18ddf082e36ea0aec73512c6138c2298a9681e31224271407980f203c4303908b037a0ff41e990dc80f303c40ae86070abe14b4297850122d21b2438d8547035e1c5403c8c2918f62c145008c4d06f602ac9578d070f3a0ae444d8b6f08ea1c0203cc0f10c0e422c0f781bb02ba157c297850122d20ff436480791c0a151c164924115e216ac1dd83971866323c587881115250e5e2a381af03561c543388c31161a2a445fe837b063e0e5a164ce050592057407886070abe0f3c84581bf037606e41fe853f0766447437584ff0912136c893873c879f13c44cb9159079d178e20d842d1b5116ae5058671141111de39387251ca510162c083df16310ff6078875b01e21b240ae8e050e36151c0d781ab0e2a15142af908b0a0214bc29681ef07fa31d42d58c2b19062c1c545837b023a1e942f5860f1b250ff6078815d0abe14b4202854507fa325431985eb0c990ff6078908b037a057403c82c91c0a0ff44cb883087fb0ff46fc83e308b91016078815d059238142a38545080a11dc33886070abe422c29781bd1906178c83c46078eb603c22f1c3fd132d11de078815d0a8e151423b858d98ea1216296907c88ef1014078815d059211dc29693e10abe158491981b9037a101c85a918708c111de0ae80f10a8a31643ad85450d9230d40d781ab0e2a157c8b4908b0a0214bc5068b1103de325c0558a9506f60cb49d344058d5603c40ae8e050e4e157c297852d0c6616aa078c15d1c0a03c423b8405132e20c42f180f1019615142a0858d07a612141db83d7021a008422c853f039e101424d82c902ba0f54375849500f237e40978a990c0e329436182ec8c0f03c42c683d3037a01e441445e3859205740788485076e031c2f184050b1a01e423b8df907ce336c070898c8b1b03c4702815d08ee10144cb84cf8c66116a242ce0502ba11dc202899701e22864702815d08ee10144cb80f105920ecc1ea86eb090620c2202c47701e2057416485450a82101424283b307a60f5c1ea8c930dd6131c26684830a0214c408d8ca71636133c204813524c1133e2a28541035625dc83c8c170e6a18dc9cb9244890b1014078815d0a8a15044b18c93090a1024974448581e211dc1f583ed12c6133486e803b0a8a15044b280c7019e04ac2f78086880b11dc078815d059214fc2a28541076e16341f684051926121c242863708b6118420484f509e206f40e790fb099d16361db847701e2057403c82c90a8a15041e983d707aa324c24286370b16101c83c81bd0396031c06585e318ca22341f385ef170a1c4466a8417199d11de078815d059215142a083b10c0e11dc2c683d307ae324c2438485078a008431b8409019641e22c6c3b10a8a15042028c93090e12141e284b30c6e262c23084090b1911de30380791c0a151c2a286f31bf20f8c66d8de708ee371a379c3e91bf1181e70282c902ba03c41fe80791bf20f8c22d863301e1178e2a28541142a0f4c202c48916310ff624d9151008621dc6f984f1079f346c2538de681e3057403c82c90a8e15142a08c7f12be1bcc4518bf90c0e0f3c70f80f0879f228c30383e30a8e1504164807902ba151463f895f0de6178c2a186eb177a12242c585f31b8e336c6ea804b079e203c40c83fd080a106c6af86011bfd2ef627f81c3177a13822f1c8a30a8e15044af854518fe057403c82c90bc631e45fcc3c516e62ef61f18df89737063401045e380f237e416488a30936454c37985470a82257c2a28c7f02ba38145de80f125e62e6a078c5450a82151c63f911d225e178c0788a8f16ea281c0348cda977b0b2445183e30936454c37985470a82151463f84e101e2281c66d80dd19f12e6e245848909e2162c2058021008621dc6f949979b62128c2548de709e237ca451c5470a82257c37983ed07ea1704164854518fe057470283db11461bac4cb8bbc970714fc0be81bf0dc1265e2a3854118f219c42f58c8a8be32dd42f88c8a914715042a3895f0dd6151463f847f098e133429888a309fe1a540c881350041228e2a385410a62323428088a3026a151c2a0895f24c1228e2a0854712be1bac2a28c7f1616046c23f81ab0816162c1e3866b05860b649228c128de7151c2a0895f0a8a31fc0ae807905922e6c379847f099a00ec6298b7307ce36e4446842d085e38344068cfe8de73814164807902ba2e6c2a3854112be151463f853f18f237e41f38b830de6138426f8997038606ec0e6814d078e13fc20590fa8de715142a0854718fe05742458c791c0a0b245cd86f300fa00ec43b88a31be51bce70282c902ba151c2a08c7900f22e6c1f58b830a8a31fc9208bfb0912257c5fc81c3029241ac5478c630de613f4205858b0bc2))) (q (q (ReplayFast.packedGroup 6 0x151463f8543190a01e41f583ed092611bc0a491e500fa2bc4392873516e61e64346446f879e05742a385430a8232144af8b0b07d6124c37583ed00c6151463f924117f6173c03c8a8f0bc216fc34e846f191516fe2a38541151e173c585854518fe150c642853f09ca49940dd81cb039a31e408e85bf19161b1c3608a551a19178619383230be1124e2a385410a8a31fc9208bfb0b9e150c64286a5225e17849328a8f191631e408e849289eb10d42168cf089e73fec6ff44058dd60ff427e43cf879e01e42d485ad0af205742a38541204a101462980790b5216b43b444059a0233a44028cf0879f05742a38541072e314a165d22d0dfd05760ae847709e60f3c0ae807905960f7e3aa874f0d190b2e0ae874f02ba0f7c2a2854118ca0b2c653875d187a2c6c294837b1b3d0b2e279854507be15044b282cb079e0574393872300f212fc25a8405080e162c1ea85dd07d513ce1ef85450a8201e42d485ad14263192241c37b08aa0fac1fa832b010a2d8223ac37b08a90b2e0ae85430a8a15041658477193d0b2e23a815d0ea20b2a23ac47702b9115e0f98560879f05743ad83ce88ab1bfc8dc93a0879f150422a854302ba1c9439380790cba15141e78c9e88ab01e432e815d0e4e1c8c202845508ae1c0423a815d0e4601e432e845509f6070c39285450a82138c632447582ba1c8c03c865d08aa11b627d81b90ac1115e33e807888ab01e433e815d00f21c141ef853c880b116c241907887bf1d6c0ae43cf87a62f44230415d80f220641e7865d02ba0f4c63343cf903201e41ef85ad0b4a47f20aec15d079e19ec40c43df90320574202853f07bd10161db83b5076620d21efc637080a2c64375858b080e41e40e786c30e7905761e788190f4e057403c85430a8211d464c43cf90320f4c40c8079079e19744b143cf8a861e9c2a083cf12d220640ae8c9908aa18dc23081cb07be01e44b18f5709720ff42d58c6888ab1e9403c43df8f4e15042a183cf12d2206403c845507be319c22d865d0c6d11562a18541072e31a21efc3d310310f3e40c83cf07a6262a1e7c8190f4e057403c853f0a820f3c0e281cf08ae11546c384f30e5a1a9427d847f0e2231721e7c81907be1cbc1e743df90320f7c1da87a702ba01e429f854108da0f4c2308a5308fe13d462e863b105511b632e84fb0386071c2368d8690331e9c0ae80790a8615142a08c9f12ca324c40c8829194e19e437186850c6e48c4203858b107615042a287a712ca057464980791052329c34286790a86327c40c86e30c6e48c4203858b0a7e07140e7845509f616f425c83ea90531e9c2a0854510522c6a41dc3d508c120ae375858b080e13f2414c07910321e9c2a085450a86327c41485450a82367c2948c64903305743d385410a8a324c2a18c9f00f214c46538b1b103220a61bd8379187a305c0c986ef06de0b941cf481980f21e9c0ae85410a8a324c2a18c9f0a6219f458d8c65194e12fc280866d0e3606bc0d587150dfe226c3ce92af034228542178435083a4c0c8518dbb1b5217041fe47a78abe20643d3852d17960b2a3d3c0790c6615140ae88190a8632442af852f0a7e1e9c4148d868f4f18cc3d3868d0aca17ac0de90c3102241e41ea83fc9033422c0dd81bd22f511d625a84748cf713c423a43a1823a20620aec15d0abe0e8403c870721310e8603c849b07421aac33d868d0cb2196c0ae86330a7e1cf4414c1bf21151da621a842f1b7519ee03c85a90b4a430a0aec3a10d56057403c85450a8219ec3b48b1b0a8a1504653849b0a7e149c65e86331b0e1e9c3464769893614f433dc5430a8215140ae8c9f093601e429f86e30ed21c1c632867b072e20a483c845b039e031c2418d87220200440fe9151157920a62a2854100f21c1c4b289148cf7057403c87690e0e19ec2d685a5266919ee2a185410a8a057464f840700f21da438389650cf624542c585dd0c89206603c8d25086a10b467287df1a1d1da62a185410a8a327c371849b0ed2319458d85251b3e2064847929b0372305c1ba8c3d26020e9454c82e9023a346a40ccd9f0a8615042a28c9f0dc6126c162849509ea347c1b7811d182e2a641ba930118791da67a0865d12fd1bce0c986ef06dd0e86379854502ba150458d87691532329403c867f069a329c40c837b074230f240cc15d0de632942a08545163601e433f8ca70a4e126c29e8d9e8ed305743798ca500f215142a08b1b0a8a15044b28543193e19b438d81af03561c54340867f0cee329c31b85e306f2305c3b48db68de7057403c866d0e36150c0d781ab0e2a1514987908b0d92157c0de81bf0de601e429f863321ba17ac6c3907907aa205e1fe86448ed30a0c74a87688de7328454d8c3f163a14bc65483bb86f6178a0aec15d037a072c1dd86f32116150c2a08cab101f1a7485446f38a82150c03c815d07761bcc1e980d117b6031c50d81cf037a071429f880f225e258c9208e7d17fe12f46a992a9041a02145c5481187d64b0c1f9480f893601e4336871f0a8606ac0d987150a822a744078bff064e4dc408e8b1e901f19b469b8669217e0c6c19a933900d22e2a3d3c5a90b4a1912379d1ef02b911662178d008777057422c84f30de61b0c22d84070d4a01e41dd87a58b5a16941f54711876a01e431d8b188e0301e46f9842b086636c467c85ad22a5) (ReplayFast.packedGroup 6 0x16a42bc815d072e409422c41b381e6159403c83730b4a05742a380f307ea018c3648ae90a8a2c1c336871f035606cc38a81ef1466101485388370f464ce4586440582ba151c1b9840509e20e5c57b440580f20dcc0ae85470b5216ac57b437381e6057403c85470a8a0dcc2c08189037607bc202911d160d101688e83bb81e6102c364815d00f219b438d8547035e06ac38a85451856320c54583bb0b190dce079840b0d92057403c871b0a8e06bc0d587150a8a0dcc32d865d080a30ac583846f0a5a11b2237cc8318ea19b429383bb06f62a2c60d8c81175211541908bf6880b01e432c865d0fea03ca1e7c3db15ed0dce2a28715035606bc2a3871b00f205740798373076e06240dc840b0dd6162c1e7852d08fe10142d58c4e88171d44297855e879f151438a81ab035e151c38d807902ba03cc1b9818903de06fc364866d0a7e1a343ab855f09e20f3c1ed82c90bf61cf434e8c751856320c1dd8a8a87b7307462b8a81077631321e7c0f30eae06fc0ae85470a7e1514583869d0ed90dce0c481ef03721b243368373074214b4346883718ea30ac6418a8b07762c1a1d0c4fb0e46157a1b9c52f211d06268458561024e1c14296868c81e7057403c85470a8615142a08c8518fe257c1e78b0b08de0f6c1ec80f307ce0f8c0c48373151e0e842f0812f21e10e862a3854102ba01e41e7854518fe11bc1ec80f307c62c2c1ed83e703120dcc54781490742138c32c869d0d1a4c04617895f0a86321437584ff07fa44646ff90f918a610b460983751b290e862a285410a8e057463f8079079e11bc1ec80f307c62c2c1ed83e703120dcc547814912be14fc32e84db0b160e843468b8305d205dc0df9120874317ac07943738a8e150463c8b0b12be150c642866d0e3606bc0d5871507421b1c1b9865d0b1613d433f8c8c86e715142a0854718fe429c5fd84931b1106262a385430a8232144af86eb0a8a31fc38d81ab0e2a0dcc547867d03110dce23f895f0cda052487a869d19160dcc27d8501098614c40bb817b191a07b418d8475185d0dce0c8812b21e106262a0854712be162c2a28c7f0a86321423f90a717f6173c375866d0e361c542498189191649dc44188850fb621ec5e682c306e6064c2f08c130d1204d464684c906f2140437f437392be1bac27f84fb223214042988373191a304c1bc86fe831311fc29f869d0d8e493c65b81c30d82180c27f40f380f203cc34180f300f219dc2a3854102ba31e42a28c7f01e61a7423783d916160f3c4af8543190a01e4336871b0a7e06bc0d587150b160624547811d081632cc27a86e1191913d62f1837918260a0c6db440b951e31e4585866d0cfe0ba464686d10bc61d641bd8c2e831315142a0854702ba31fc079869d069a38f2079c46f0a8a15042a3815d18fe0f6c585895f0a86321403c818901e606e42f083a1151e01f409792a88743151c2a08c791916151463f866d0e3e06ac0d98715023a4ecc18d84931a362fec17390be81e70f3c0ae85470a861504642895f0a8a31fc23783d90dd603cc27f84fb0742003c0c480790a7a3604382860681e70e842a3854102ba062463c83cf0a8632144af854518fe11bc1ec8b0b00f21974205840518a614942d580f31c15102e03c81890cba15042a3815d0a863214278861118a6102c02084f288170fd401c8a9e8743151c2a0815d031231e41e78543190a257c2a28c7f08de0f6437583db161601e48a884f50cba122c2c5802107ea314c20585f109fa2a3c09b8611074113d603c815d0a8e150c2a08c850a8a31fc4af83cf08de0f64375818922a213ec27f8c530a7a1c1c38286070132116627a84591b75181e0ae93f10c8917c61e7815d0a8e150c2a08c8512be151463f846f07b21bac1ed80790a7e0f942f8865d0916136c346858b0042102c62984fd0c221c1430381650e7917c6040846f07ca15142a0854702ba31fc1e78543190a257c1ec86eb00f213ec27f90f50cb2162c308840b1bfe314c05c84f483130f3c0ae85470a861504642895f0a8a31fc23783d90dd60f6c03c847f0c760fd40c48a8f0d7e43d403e87250e6a17842f8463b897e0f1427d85e183222e6a0c4c5450a82151c0ae8c7f0a86321423f846f07b62c2c4af81ab0e2a0fd42f08191032606346098021007601ec01c84c9140e14042988c53191a13d40c445e18a8a15042a3815d18fe150c6428c8b0bc2493c39a872517c611fc1e7895f08de0f6437580790be3205c27f45e18a82151c0ae854518fe150c642847f214e2fec1e7895f08de0f6437583db161601e4336871b0e2a070c0a684fb09fe140425f853107ea314c8428c8d0b7e13d437d88990fba2f3416183730cfa304c1fe83791b4116fe01c910488df15040ae85470a8a31fc03c846f0cba196426f446f8a8205742a383cf12be151463f8543190a01e423785e10b7e0524578868d22a215142a0854718fe05245858043007a0104629817702f607b40f58c2f140e2774055894d19d916fe2a385410a8632142a28c7f12be178463c924117f62c2c336871f035606cc38a8a8f0b7e124c9d98c8a8bc30f145b945bf8a82151c2a28c7f24822fec54784931616150c642869d15e249940a68c79023a16fc68686c7102116fe021813689270c6c193831f0bc2322c617869d0eb21b42237c54102ba151c58583cf12be)) (q (ReplayFast.packedGroup 6 0x37c42508d990332040402381cd039e06fc0e38033024a1b143c587b110fa20b470182e5060208cc958402f9b32023c70180091afe4b3c6f282731b5e00bc6fe86f5035e346469e8653094e0232017c08f04e636bc0048d7f259e37947018cbb008e377468c8d3d05ea167c019884f063600ba0d7cce10af64562047c0091afe09cc6d7838b071a197c17080110b5902362cf80330cea4b1485e402f8f5a023c8388d10801334f46cc82c304e636bc0178d5d0012023468c82f300661f7c67b808b092e15a43e1408d9b3235741ab82731b5e0ec4023873307161cac6ee84c11bfa0a4c70f90af0b3617dc3ef85770b4e06bc7018df71b9a195437a85b7126a1dba004c0091be206fc39585631b3200bc6ae83570586011c1c5838d071e0e2468c82f305d60664336831b15ba2b4c5718abf07420bf40f4874b05320d2c1cd8d2b15c900261398daf098a00240148cd9023637c40df872b0ac636640178d5d06ae0b0c023873307160e3c1c48e0305da1c3437b831b02e22eb46068c1914e60a643a5853e801337c40df872b0ac636640178d5d06ae011c0e687330716073c0e3800906020ba4701870d0caa213c2cf86f70f62306443a87ef0cea146c1be402f9b3209cc6d7804707160e3c97e8dd3011a00cc0178d1919ee0a241638dfd0af235b42cd823104061ebc86b91591be21be4843408d871e0e2c97e8dd3011a37f42fa81fa811b0e3c1c592fd1ba6366416182731b5e011c144860119ee0a1c6b6800f046208043d98779011a37c46ee85ad05e50236046819b084e02c20fdc3ad1b320b0c1398daf008e07ec2cd8cc5217a37c43d987b50ef20dfc70182f30caa1ea42db92d71bed0dfe2cd82731b5e1f7c67b808d08520e5c2018d1884e70f0469e837f1afe00dc2d0838b071e366413984bd217a1ecc40384971aba4bf46e984230779125e85e87ab01f61efc045835704f215ac87785711bca374c167865d096a13c407e849684e734f41bf8d7f1b32185c6fe83c1006e0ee402381cd039e06fc0e38cf704e60a246ae835700120ba418044bd9be234f41e080370b421ccc0e38439217a3ed497887b31bca34643bc84bd236213f497f8d5c878334f41bf86171bfa380c31e8d9905da0bcc3108037109e1ecc40387ab0f7e0dfc6bf85a1008e19cc1e08dd325fe130c6ae4673806e213c3d987790c2e37f41c5838f093619cc6ae92fd0c020a1c6e980891ada108c05680db079a05c466c46738936168401b884f0f66201c3398df10f561efc1bf8d7f06ae43bc6e987150a7519ce2548aa28c7b34f467b8d990c2e37f41448d5d06fe35fc32a80370b42213c1ab87ab0f6215ac3df88751bca43bc6e985ff21764b4438a88591be1130e31e8d6c86ff4b3c6f2837f0986380a1bfd2cf1bca0ee409185a10cda0b9c68c837f094a363c6cc42118532084230bc71b0ce5100e04685f522aa185c3d587b320ee1de420180b109d20de425e856b1bc91c6e1c7838b25fa374c21080471a7a35b4118886a8e2b128c2548de509e237c22a6c54d23b51c468e982e0890f063424384f88b5b12fc2d691508e0f00ec8464705870a04f43d04701808e330c11d8d288d8706fc0e681768d83070c1b7467b8e8a061c28a8d068c771a8c16a8318873f1d641a3839e8c0f08fc12186bc8c071d741cf45f188d2470a2f1c6e9275909d623582748b57171c87f864c8b1b19fc36745618d3e1b422aec9390041150e47080208a7f05840f0920a884b22d4212901089eb10cc2188eba89e704147fb44db89b63ccc79c44db883a10bc79844c38946340a249c5ff0825120e2418ea31d4e105c7524483a1be3f5c20e8fd488eb10b483140af885e433c057446f9fb23fbc2528ee288db433421a842d1d6d1166802900b088e401a205d0a720c910169208ba5174d0f6e1c7875b0c6a1cf21e7c69f06290eee89386468743011c1c5838d155208345694397805a065405843738b3620543dc42cb86f2300a164c5b70ba907ce0f081e5130506ce19b9188835f44fc38541ab980239fc0cc8e9a83132be4630852118b905763ae8646824f06ec1d240f3a24e193203cc0f300f2049c0d9815d081616b42b0855f03721d5c1d0865d09721a320aec0f30366102c03c81270b5a1b240ae871b0a8e06bc0d587150a8a14b40f98c2b160e0eec23781ef031107ce03c81270b5a03cc0d9852d22a2003c0ae81f32116062439287230b0a19742088a8c83e7049c03c85ad01e606cc2969151001e1f7c20583b10d920574336871b0a8e14fc0d781ab0e2a06e40dd81bf03de157488e81f309e60f3a0f9c6eb1b0213fc32e86110b161a742fd873c836701e4093815d0a8e150c0d987df18a207cc38384f283e701e40d98715035606bc2a185470e36057407986c9185a19b40f9412781e61b240ae80790cda1c6c2a38543035e06ac38a8127185a06cc16481f3991207cc2b242c982ba01e42a385430e0e314416490cb08b107ce58481f3140a14041bd82cb015631420d9d07d01e5049e07986c902ba01e4336871b0a8e06bc0d5871508160dcc2d481b3024e06e40f78397074216ac1dd847f07b50e5e079815d00f219b438d8547035e06ac38a852d072e0f6a093c1b300f20dcc2d280f308161b240ae866d0e36151c0d781ab0e2a158409385010a5a0e5c60e8c5718aa120c1ed439780f2) (ReplayFast.packedGroup 6 0x100620082b50566279a200cbb3057226fa1dfc755279219321cbc6950a710d762338c2e84e7161413941ff87660f6435f858a82b30ae415989ba81b306f4158400181b200040ff815885fb119c5ba41ff810a0f9c7f982090c92186c791803723f216c42db8f6105fa07fa198cfe9085a3fd217ccf6105323de2162c3b307b2053416242c9a6d626f2162c4e3091a162a0acc2f90d560b1416480830dae056497180b882b30f9c326872504ce172c324805707664b849608099012641e41f08159217d0b2616282f907ce192400080d900ae0cc45148f23059221aa198c3b3174a419431a914f25c63ef2164cff30b4200dc10287ad20e20ecc2ea8fe9041216dc20b8f611fc6419404c85ff20d207fa162c2f9000203641f380570592021c162833086b73fb42178eaa86634ef432483b30662172c5d290650c6a45cc5e7860113010b2600080d9045e0b221acce87085e3c82198ca2910d63a1c7938eff05f700c42c985b725d507fe1d985cb03fe419217cc3e70c92000406c8039007601fc30d820907660b2451485cb20ca162c166c2d505d50b2610982c59fd210bc75442c18e9e193215ec2490f11084e4358f228263105c210904e8007402c20b90068003000c000824501b200dc2d082050f5a41c420984bd07ce1aac098808500fe020c13386d704250a6e30b85f484f310ac53542778cba0ff2109c49b042609dc17583cd017109de1f3864900ae05662e583b31eea0b5416d922725c104c61f386030c92168412283b3026205642e58ba50c6a19343928277217e0b547ba427780ae172c7a88ba5076644ec22f9161014649f401c8213a01610bc7574159a0320b247b3413187ce4194355889701024e4c05780e308d603f64d283211341038e82682c91edd02be5ad83211685000e1c98001048a036401b85a1040a1ebc3e582c101aa1f2414b87ad20e212f424d841307ce1aac02b83b30006021403f82670b964b8405780e3000a00840fe829481c7038c010927d021607f435182ed0c2e0ff42fa40e389360f32057c2eb05ea197c324913f012f16a49394005852a025c146400387ce0ecc00182eb05ea197c324861f07be03ca001c00907ce015c1d9803b010e4a7409480210aea192431085d517de16c492d8bea8003130c1298f2b072600042db8f05000600142788ba4800b000c26180010b6e3c140578ed700763cac1c9825307ce1aac02b83b3057a0a5c09892e1000a49f4392864c800b130c3588f49015e3b5c1738f1b000216dc78286ab04a63cac1c98003057a0a5c97082f70ade42fc1628f43020a0b343eb8807227604c406c859300ae0ecc00d85ad01960ef483c80310b7e3a42001c4c3000216dc78285b30ade15b43588f49015e3b5c1738f1b1e561acc35780d90b261f1c3e680fb100e001416682fb05ee000c9704005898602bc76b803b01b2164c02b83b3000a03f41de85ad0041000e3e3883301f634ec69f8f3d07ca015c1e483b3059e0d6c1ac835710c6219478488430fe20a9c43880031e76028c3838f4308f211f488784ee80071f3440387c720ee34ec6a08d3f0012105c1de800300621004748844910d207540db400189861ac47a480af1dae0b9c795839304a603642c985d510ce21bc07d87cf0002038c17b856281c73c6c1c982bd052e4b8485f82c509e63d0a000c4c304a603642c985d510da201c43387d30d623d240578ed705ce3c6c01d8f2b07260f9c1d98f0504ce0be414d82130622000483485ad077902be79580d90986094c07180350236164c79e82eb02b23a4406f8195015d056601a859300ae0ecc01c8021022e0b4c7a184a5077e200483885d50b6e3c1483280830171038e1c980d9006a130c35986af04a6164c04485ad077a1ffc40488010f7e1f943bd87cf20e20e5c2ea856d0b6e16cc74880971e7a01e469d8f091e0a09e42b482c106ba0cc4071815904ed16b606c85ad1e7a10bc7484617882e108c76245f5a07a10bc75f45ad8036015c1d985bf1e76105c79e457587ce413401d8dfb00ae0ecc043929d0252059c0b689a500424fac2b8c0df1d9d130e1f38f4686bf1c9439a864c8537180c59e40d987ca0f9c81a83e501b23f6213bc35f04ee0a6c873420786ae349c13c40d987ca036479a41ff979e162a06cc3e50d6240e46d88dad20561acc357825307ce015c1d9859509863f04173900128363bbc1c9820723f21f243d587b10f5e16dc2d982970f7e1f8c3e58f6d174a4b84160856900fe0b4c07180df01b20cc40108eb702b216fc04b90271ef607fc87744c38b2a1ac481c82530766080c26187ad206241c432e91cf0b623dd4324456985ee0c842b1d2e109e30a5c15e44c3820a080c3d587af01f61f2c7fb82f706420be415e8d6f1ed912f612284978b4215d2209c24510d5102e79e8ec51dfa4132201c33325390f063ae914e874304fc83792a086ff15943ad81bb01e619345f1837d8c66502a180c0c710610bf60a3864e82431e3409042938d524d92139c27f0c7107ee205913a8343104c0d08d7a835f179474a41a19af2458420741258a52464c047860f0f2a2f24146408f830a0de40d0408d863e207a017c24f2679002602381cd039e06fc0e380091afe4b3c6f2802f1be236640468d1905c60b9c69e83011c0608cc416859f198221fa046cd3d001235fc9678de5005e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13428e8521155901360f18001000e4bdc03d811708be15b402b806307920ecc2ab88550f22210c950804d16ca038c59f856f252e0292071c13d064e49b2026c3e7022e117c003800125ee0f240f1855710aa210c950804d0e8e44c403d80810ada0f9402b83b301c6030407b81f1097a02961d982770ade17fc30080a481834ef406092971b0250642b7829b237a225c1a98fd881c72cd401b8b70809b0f4c31991bd16b24f4c5594031800e482408b913100f6020422f83e707922e445278b9516d62ce40f187430a3a00dc5bb83d3060200c405184090a723e0201bc0bf0c5a4e0a018cb910e86293c0f1805700c60ecc5c3837d027e455c32691bd10aa1c943c8926d063649f444b4007822e117c2b683e700ae0f24310861f01e2049402b83e7009a0f942b6811708be000403e803b00c6003c310861f01e2186c0d28037000e0a5c07191bd0c664fc49b18a650061038e31e846b01c63cf201bcb69006e29340ff8b5a806f46f43198ab716ea02ac2338eb51d923a3c2c9803683ff2da431082b7065a2cdc91b83de81e30ecc1bf85650eb606ec326855f01e61cd41be80f10a7506961f3805700c60ecc4d98971034a26bc364837f134a26ac9b98988834b269c1e481e327ae215442192a1135a0f4c13b936320c22682003c47907fa165407180df08d63adc0038e9681c711e42ca8036806311e4762902b0b2600c487080e2809b015c0438001022e117c2b683e507ce0f241d99393024a18840d289af1366269c28e804d26c60f4c1ea8633135a3dd432691bd0d221c944d2913510aa210c4389399134101364d3862113664e4c4d783c903fe26b434885531ede413481588550b6e164c42180e310e21364433804d215506962b6862100ae021c08b845f07ca0f9c0d2833f246e0f0431a90731e0e4d8c13d8a6516da2d4c5a483770b650cfe3a381e70ada188408b845f07ca0f9c02b806307920ecc19f837d237a185c31e846b0a3a11342ac863910aa0f544218f750c9e2cd4348887117522caa327c74703ce11ac15b80bb20da02ac555463d96a60adc597463996620adc5aa444d83ce02f4226461796760adc5af444d8e8e14742ac8851104211341fb8a64867f0f4c9b181ff87a60f6430d861f0c424e4c1d981ff1eea1a8487a84891b7e14d419f8b6316de4a3c5bd433f94ca412c28c8b6c834b4e4c0d28b37056e11245ad41a596d248dc31a8f0716ea119c53241a1a69a2622092cb9116d626c40f3860f08d604941e081a120e62d745ca874b0a3a09ec2ac8b4f10a60ddc19f4125936211ac0f38b39056e02ec3108b5d172a46f43a1851d0c4a18cc9218b768003045c22f856d00ae018c0538039024a021c9c982890c4241cc0008b9513622ce45c88b6b0e8602ec0f3846b0a3a41b2000c12507ce069430b864d0e561ca402b8039010e02e49f5816b0001185e02b8039024a185c04341a580ae00e4092808706fa069430bc173000106960a49350824b045c22f856d01020a2430b938d014e183c87292090c42224c3c78b9316b62adc5b4837b024a14a40d28b4d1b6e2e2a30bc56d022e0a2404080a708be183c30b8a4f15722dac872862103c6147c5ae8b950e960dec09281a5169e36dc5c646178ada045c1448081014e117c30787470c2e289c52290e50c42077428f8a4314a2464c1bd8a41034a36dc525461781de47442b6811708be0f9c310861f0c360d7c0f1805707920ecc30b8b5f1556467c1628f7116b2215442192a08c2f078c02b806307920ecc19683a10c724d3430b8b888c730ecc5598617858a467a2fac521157116b606c83a2897b0d4c000427787b2054e3548152834318d4160411784ee2e9431a83e70c9a1d6c02b8117010e00e489185cb20ca15b41d98f75136e19f40d043fda6323cf2185c27b051509de13b906507ce015c1d9807d066e0d7c93e427780ae172c83281170ada0ecc007808717523dd20d0c117224641945d285cb0ada0f941f383b3078218d4326874f0616111483f83fd1eea14f425e81a10b66209c2d689b705aa09dc175831b0bea11aca0a8ae68beb411c8258f3d205629f47da45b39d5e037c80545ad832a066476644bd897a2b2c4138a11133a235c4c343fd974a0f9c2b6811722464874185cba50c6a19340fd830b136e41921efcab716ea4dec5c9430b8b5219741ef41a19de6037c741411780ae0ecc03d8083174a045c31a9226822f020c5d281a1277a4bdc2e590650ada045c0fd907f06160ff4351865f279a0c5225eceaf2016400421784bc8617020c83281170ada2e940d093bd25ee0ecc2e583e70b5a042c176830b229e3dd4391866a8b5b0b4c08c41178ada020c5d2811720fe015c00d83b30e0e172c13b894a822f045c02b801b07661c1c2b68083174a41942d6913b0d520b142d482f28343020c8328ba500ae0ecc8cf814b034116b62fd860122e5068602b85cb1ea2006c0628083071e03bc91a8111034215d683f81fa8ae300cc8fc4569a46e4fc42b44037a09a00dc7b58eed0b6e00cc97d456f8526045c853456d87ce19222b4d0850559158e13f828c89e306f40bc44c3a46e421225eceaf2016400480c84710b26200c1de414d829a138a246c18b06dd00de07180371aed0ef62178031077911f68e791cd109511e62b8904c88bf0f9c52d4449868a4a72209c75501e5) (ReplayFast.packedGroup 6 0x14a401b890907f22224424882523b2119c06cd2091175035e1d983b5099d00de01b91ed21ca23c4126894322de09bc4a780d70dfa459449540d7806e439412680d127bd02a61d883b5114a24e201bc0a9070600dc06b82f7041e034400c85830d9223d447c8469074e08ac475909501b206f44658345073903660ab83b1076608bc9ae911111f617ac1f840d7806e02a413c88ee806f02a41c1820f0a02097c06b803704f2249201bc0d1006e09e4490403781b21b2401b8279124500de1bc86db03b211a401b91c30dfa183c429826f21820a44053808e81b346fc13c891881af0cf48df820f03b2034400c8583076a0edc17b8385027a1b2420180d7125e24cc2a380bd08d2470c428876b0302061c49884ff0e461cbc9ce83a30456036206bc13d070a076428080d1030a0de40db895f0e863c0c94680d71f2906de0c2813d070a07642a380bd0ed606dc3ca87eb011e0d8c053941e880707644b0893712d6151c05e818508d21c1442e9311073e25b219ec20f01a20cf405e844911c50cf6107833d089209e4469433d81a2100c8df833d030a112446a440387660edc2a2854711c60dfc4ae433d81a20cf442e844911c623a436485f111cd0cf61c282f7237e07642c480190afa161c2c183b3076e1fb43d0813902820cf4115840308922354472836309ce09bc39a82ac880723a41d08966867b16242be85870b060ecc1db844911ca139c392939c84bf02a43a98fb7074606f43109095228e097c1999116841f083c36488c4841f140400c858307660edc45681dd0eba46fc45c8403041e112c8a385cf08be23247db831b23a206f484a825f045634dc19e88c11bde231a22fc20f237e22e437e826f22c606f48e8444b83ba183c31092711191083e068820e88070ed41db86d50db61b7446488c30ea64edc27f43a583720e921c1c0a90706117c4568333073e231c22f840311562204457832f07660edc69b88c1027e1b24462874701a222fc1da839d037248e44618509030e3f7c7f28d8d08963c0a22fc8b308be0e7c46384bd115a230c36488c50e8e1d748e89143037a22ac84a820b24fe356a22fc8b3073e231c36488c50eba23248e89143115a07540de88ab1ee2425442a820b0fba3b021c1c0a9003a004c05c838287570c9c90b4383874e03441d883b5075611e425e86c908be0e0c0558ebd269e3b1a25ec3b5076e364223cc75d0c6a46fc1c785890032161c2c191d10c0606e40de81c1247242543788f2e88bf11ac233895e87570a5430780d112a223cc1d5895b237e1b2449689530db60de42348036875723cc1d38901003e006400e83b100260edc98091110a8601a47088905026d0e9e3ae939c87070ed447a88f311f24a3c47b40a98c6a034449d80a9125624e41db83b512ee25041fc88bb08ce0e9c2518ebc815302a44a1907d0152250c45d80d1127624e4220894f0706077c1d54441917624e4233845e870714041c180d1127602f42a383b3076a0edc36d88f1030a0de421f87950fce21143b591af027225048bb84ff0e5a139c49f813f07574e4c46d40a99176034449d893908ce0ed41db81e708f21404054894112ee24ac1d5894f0e86156442990c111e210fe055808e87570edc1da80a9128225dc49583830a9611e428088bb03ce034449d893908ce02f42a3838f0e9e1b8c29888f10e7a13fc49e80ab030a06e40e183ab12921d1c8368e2100c6046c08e817711b50eae7cc869d123e24fc0a090fd0aa90e9e05588f0815311e428088bb03ce1544068893b1272119c05e88a9074e13a41fc84bd0c1e1364220843f015218844a785350e864a4436c849b10a2214c410884510f64b5422784ed0df616e431386530b3a0eaa26cc81b103a208442b8dcf089d12f6068893b127211e428088bb03ce119c25184d90ab212f442844d98e7e1d1c8a385eb129112f6068893b108a46bc495827b0521128e00e8013017111e6068893b117624e4233801d002623c405c936088bf24e445d801d00260ed441e88f10172250405585d2889b0de495940d18c7e0ecc1da80d108c50ff61fe82b9056622c21fec8af056e23f21efd0552066128c82e43a187660edc1bfc14909c10cfe2bb85810bb60eea15ec5eb1acd09e6199860281ef03dc5b441ffa0ca48da0f8cc370572283a0d4c9f50572307a0d2c9fb0572308a0acc52715fd04960ac8baf056a278a08bc63d134d03de556934d16d903061688318815f40ac82884af1de502961bb92b2809b141428f8517162500de29081dd22b500c615e9329145100062b6800107ce1d5432687350e4e17ec36585a90cee1712003c5fb0bfa1cf2000c56d0c4215b430f80072412045c000808108be15b41f3805700c60f240188037149a2e4c026837d170a46f45ad81e1065a0e82026c74124122da40408a4d25ee01ec1f283e700ae018c1d983d3018203dc05281f1015e2d0c5ad9425156d00de0188007022e000403d808108be15b41f283e700ae01345288a450a3a44c451e8a450e8e4ef40928a4906fa1a448de8a43226a214442083c90766136443881a9147e00dc31d8a4707aa3dd2092d131147a29141e483b307a6030452380f703aa00da026c0310e8e001c08b91310002117c1f283c903c6013459d8b6d01e2155c01b885516f2210c1e992a1171103c613c8a7d08663ada026c11708be)) (q (ReplayFast.packedGroup 6 0x33ec2a5854f082e37aa283c32b027511ee83b883308f510a62e083e086af0d5c21441218a0e2ad201ac03502410416082800a8d3700cc8fc8d70887b1a6c280843d0e621ca4a0646cb93fe141c4fc46c596da141c5b346c18d8214642818c6c8d8331842838c5a887b10f42a4854b0d7e31c4634851515fd1afe35c8b030a0e2bf235cc5090a4231b234dc43d0a961a6c359c6b30a362442359cafd0a062be221ec43d0d66375a21ecdc308791ace20c8de284231f4c108443d8a96153c8658e01087a33ea34dc5490a961a6c58a8aff0a162c7a34dc5490a96420c22f8c5c8d331a6c34c87350b124ad2063c0c723061182150c0bd0c5a0adc15046b18e9e481a357c6750d991a066d38a2d06ee28ba1d2c3772615049e19983a527c60c5439181268cf7003c00a809f010e05cc53446758d0219dc27346738e9e18842be864a8caf0e243ae86608b2f0adc15c8b36840f2e9492040fb8caa165c37a85f70cea21e43df80fb040d193e06580cf025518fe25d909e8c7b36dc170458d8bda163231cc633234518de3a487e88327064c377929b092a0dba313c0cf0041058e0d881628c2f10b443540618b8617040308020882718b4a1140138026104a2ffc01317e90cfe009833e8bf7004c91d41af802606ba139c01304e517c600987068b7f004c2df45e980261baa1e3c013078d0eee00983ba8bc3004c2f040f3802603ca2efc0131969174e00985de8b8b004c2f445bb80263a522dcc013235516ce0098c428b17004c7b4458980263dd22c3c0131251059600981648b07004c45e457d8026513a0bac01302e915be00986368adb004c96f455d8026489a2a9c013252d151e009927c8257004c09545458026496a2a1c013233d1506009912689e7004c87644ed802640ba274c01320d1050e00981428043004c01044e78026162a1fdc75507f513862f5869d1b2d1366397864c81a3071c068447383ba11ca225c1e50895135e1bd867a89a71b8c26b419f856a067a25ed2c70e01123e3ae83c2828b05147d841f383d207ca1edc54907b506360c6848e80f301e46f044b1802644e2251c32326bd11e61bc87d088e71d0c90742dd8d460b7222fc525147111460eb8f70889f0c7c95c444da2c24caa225c2b70735110698883b7864e0edc42a42a3a2e24324151400b8052002a21fc5650a7110a632b8ccd0ad504fe09f8743065e1a4499d926d0dee4522211c7430ab5107e11f8f048807052457843fd817a03aa061c79f01850fee2f590c281870774290885d04bd01de3a480ea80df004c0f580c300de01dc8cf92028187004c07a91450186467a1fcc1d707f64a4a1d2c72d0e4a0e941b740b38e8e02ca1dbc693027a1e443ee888702be2f3435c811b1e990ed62e1826122150ece04c919a876316842c98f16874708dc95f43a18a1e149c28d8cac835706ac89943939d5a40340cb8ee6870b2df45588b57269a2e021c1c08304d90cf63aa914686231d5496e42cf8e9623b2148c69f062d097e3a19156841f1a4c107424d8dca447a120c70f0c95029605291072269083e19393b48153119405441c985a20baa06cc32b2699035e1058394803f195c00f40d183921cf201bc037048a08e478240379e2608cc7a9401f820a0d5c16787c121dd00761988fd88007000c80040199592083c81384271d6d004e00c80d11a0633bc24d87b3100e4b6c01b83b50536225400f801d002602e40408136806f0edc06b8417006e411a06bc3b5076e410c2528ef081a30ecc79b83b51e763cf42238019082e035c4a84037894a3bca00cc3b11f3a0ec479a8895049a006422490e5222100661d88037048200dc1db83b120620ed481383b32046225400c85831fb2036411882b91eda47c489b8d5905ee03447e084f30fae40ac8f6882f088e11cc47a934d12c103661d883b5204e0ecc81180d901a2097a06cc03707620ed481383b320460ff406c825f9206111c815424d87623cd41d99023112a08bc1268fd904ba098c7b690350b761654690424d849a0e9c01b424d876209061c99000841f107c21c8ebe836f3cac1238e6482830b4418983110e5a1b02074d32104624cc2073cef720723bec2529056806300c412040a98a0a208a01bc0a9003e006400e801301b200dc2ae40d987660ed4a044037836e250c2a080a901b2253c01b8909070e24ec9ef862d017e083c4a084bd0a6203a44788501127a06040dc81dd0aaa21544288853107e20843b590c108a2113c073893f027e134c0a088db123e020483d811b033a108c25840e787660edc69b83a101cd083e0db93df12760fe41da903c836f4824054c01f00320074009855d0152083a074c3b5076e285a054c8bb049a250c0db81e70152140425180d9129e1d3c01b89090c4203a44a091d91046208449588510dca156438587470cfe2522074c0d9129e188401b801d0b0e0ed41db80e8849b03644a780d7088224ea054c4a301b2253c31080a8836f11a410740e992ee477206cc0d911e1039e48f813d11b5036612680d9076e0ed412680d7127606dc4bb892b006e242405f89390a5207640558467087e1e6c3c080e901ce0ad403188ff0bde2272126c3b3076a133c4a181dd0e8624e4294803712120ed41db893b27be156442888531042430443d91d923ae25044bb892b011e10a4226420f81ae24ea0dbc9411272) (ReplayFast.packedGroup 6 0x43941a9483f8312146428d8b02906b14742e9851f15a220d455d45d38a3a147c57a44f389e6411214cc5d30469084e1098fd8809f0a64027483d85aa15022a6c54d04690cfe3aa833e9077082c023914d230213641e544ed871a1d3c276864a88e70de42394837833236f208cc65d023120d615982ce8b8f18d42e3483390463e2a417c5e709cd20b67398f45048e3eca415c0e912e520a67868cdf1f21209612a82491c691b560008824806f00dc36a48259e26340c7ce48239cba091c791470f93923e1a33ac5eb0e1d0efe2f583be8c9b1d542f586750c99207e71789c91cc11e8639687a0903b04bc09480208ceb18bc31886748c2b16645768614846f3fcc7918ea91ec2165476985b7046e4bd2309c613217908ce12582331c81081e103829290373cb4733824f203d20669448ab0902f141428f8ab48fdb14743f64495892a039a017cfcb1cae3c740178fd290130e34274802103a6044c18c415582aa074a3f2ce891e5210cc796452b8bc214aa26dc4db0fca3a2a402c3d52605200e5aa846516b52006168919c8d67146c28c8aba8a1f01346348c5d0a1e2bfa026c04d0d651ffe3ff87f116d11ffe3ff8aad0a2e2ac23ffc51b27d11fd63a4890e8fe32e2c2898ab683f307e494247ef8a961a323f6c529156d1b4e5228b6b16d21b4c5b247eb89ce1dde35287768fcb136c51b4637948e2d545bb863716e11f8e31a899a8e373a647c48f8f1f0e00c438d8f4e81ef03dc5a947dd98c20e1460f8af918be036462e47db82fe392a3ebcab9154e0c8455545038a062c8a3e8c4e902860d4a2bbc5770b021a323e7c081112d1f36094817688e3383c2238470854718b4151478d871a139c353843d27811b465158a7a8b7b2cfc5b48a450b7a2daa30ec69f06721b420bac1eb02ea44aa30cc681147513b630c861d09da1e32120c74f04811f2614d8f9c8f8f0c543e087250e6a419a3e1c1df13311f0635383148f2704f43c98ec089e3072c27847bf8396422415847b1a4924252162d2c9058a2e823d4c071233105d609781748f4f152c2a784cc8f4b465c01047a3871608d43bdc2610ef51e8630683c68f3f04b4010479b97ba2b3c5f086fd17551e662dd83108f2b00243c64155802a055226cc72309b11e3635382348e7b005439e46758cea4c1a2e4c38f046a0ac435385c904551e2e55686fd16911e2600083ea8f0f2aec5af8a51172a2e4c9ea8b6c861307dc1a9830903a517f62fe877b8dd2139a39ec00d0e7915362a686a509cd1de64ca89e7141e4d34508477787b217323b9c46b0edf11a460e444f93fa25ec4f1844f13991d8e5f68763188d1db625784ad20651a9e35386a309cd1da62f084fc82ab006c0aa4763864e29ea07cc1bf039e03e23b0c09b01a51d4e00481d28ea322dc7e7430f861e3ab2385c74f0b661c2a187c0df01b6398a003c20b008e10f4187800709cd1cf600b85de8b23152c21e82f288e3164423842df85be139a39cc7530b591cce16c82ec8e6309748c247298b264baa38fc17302d615ca38dc5b70b26335c1de44158b4617743ae864108291c5618192e08e230cd497045458a8a0dc2387c75526361932386c43d0a960bb2116c3cb04591b3e6cb86cf0b5216ea20ac41509cd1c2616b80208e0f042c010470589da1c22380c38b05ae15cc01046fb8dd60c5a37bc5e109f51bc6141860c8ddf17a427b46eb8e4a1cd432546e1821e05522bfc57f050d0c7e618831f17f91b764e182b313d91b66050809d0a6d198634986608dab3e2c79182311ec11afe2f484fc86d30da4143447b856a0ae45da402d8202065c016847b0f0d1a6e1c4875d092119ee7b98f4504623eca0c7c18f0c2f062c0104167848e185a02ec16702da017220bc90d1f4e105c7d0414b82960462330c20d064a42420a3c38d028e074a32bc7550bda451a329d3111f7e360a2fcc129025e12c22e0c3c724f1049e168812680bb15cc8cd405980ba01640e945bd8e8e4d0484d80e28017002c32b45b5801619ea003c00b000d168600587108ae7002c9f5454f801619822a5c00b1b0d15260058f988a6f002c8594491801616f221ec00b23a504460058110882b002c8ea440f80161b821e5c00b22110eb600590ac84c3002c3b941078016041a11ac00b0e79074e00581d283f30c6c94392ef12f9074615982b513d1070693386be80173504005843d1bea15242a58d230a6d02b602a82612301024692e8c5513fa11a4637400b9a8210f46fa8db3001602441f48dfb0b6a377434d8d1c812336cc00583e90e721ca4322400b83a2070407c85a11b66378c66e8d410052152c2a78091001633ec06e81f91bae370c2078e01011202b43bb915483f30374048843d1bea153c70c89f31c0e111c2cf87631aa9002e2d08db31bc633746a0802903f210f46fa8e8510b61f7c2b984911bae13047038de9075a34742cf86530202002c7008415079635546e4823507c608146fd91130f550f2e2d08db31d0a375c6a08cdd1bc602442a7844713e603846b8400b8b3e0eb401481f90015024601481f9087a37d42b98e190922381c6f4859f075e194c2e08cfb1d0a216c6eb84c108363474700810100170a246b085f90122213c3d5800b10be1d841e58d548b83152c2a78435083a38046df8dd68b43378c66e8d41077216841f683c91aaa08d43b1886b01ba))) (q (q (ReplayFast.packedGroup 6 0x455c21984191d7d097e428885d0f8a1fec1118bf108ca104c2058fa8844721a4439421f9e563abc80c847d1f29052e2ff828a828b209c1b840c780de000c016916f22621eac31a822104fa192403d92f7277a0d7c26c87c70b12177c062d3cf0cd60ba40a540a58b221622037c0f5052a187c30d93bd000600b403780ad0d4e0c62037c2950c86085432083e72606187c30d8621277a0fa4001802d21d203347839131018a08842e487c109ce196c33285e9063614e426380190a1e0f7c3ee400380061d54052802d0c92192c2f2883c800700b40378003042a4c0c0168633014a19243758301028a031c5d2916104fa017c10f80032606029432483e701e9087e05b8546818f0c5c0dd80c6828b0c0c182923701824bf41464061848a393a001c2150586029411180a7016e02d401684e900064a2c1688c410dd619cc18b820b05a6150c10f82df028a154c03082d50bce1504273825f0c961cfc16a84e705a20b0c419889313b2115435684650ab621443e288210df61b445d18ac117760fe452b425f846e1e1c44982410fda069c1c1825f10a21f1441085c308ca1b5437dc41323ae09bc1fb860c8dab28f455283f91659170e5238b4b07f22aba0d3c7ed034e4c2c4018b4712262aaa0d3c7ed17222adc5ad8b4d0fea06140d345079cb6091c790440f899645420a2c0b5016e13a41c681450df5000e11180a5042a00b41c68307060644c416f850721ca0b4c1688543051a5004163908507c6103c415823700060902283c02d06060c1c05a80b701de03b43d4880885bf0294324424193b203da111c295014b0294016861f0c361a9c16982d50a8616242a082230bba0f742e6414581de03b402a814503a502960529303005a0b541ea8588814b00b4052806f85a601ba052c02d0c36090416f86cf01490b7e30f861b0d4e0e343208643087a4ef42c485c3062d029601682d50b1216c416882410c3e186c35382c3277a03cc18b8221042a082c39f928b11261884307828b04de029416f89d908aa1ab423286d50a0e174c2ac88510f8a104c3cd832f14ad1b5680782531f25029611b86d5046e1e1c4ec87ed014a402a36acf1d1fa63e1423e8ea08da30cac1948a608d5b1ab46198ae9180a0fe453b46ad86560ca454844558da20ca41978c4687070e0c5ad40a590060e0c23280a516950e0e5c8832d14990dc66328c230fd22a121acc3591e3d0b7e7f98ea91f1611f47914241805a0e3412086410c8610f42ee858885bb03041d44241805a0c0c182861f0c361a9c10a863b05ca0b8c2c485410b9a03d400083e5131a1b5210ac02d066a085211fc74108a9085601692530c36187c10a80b7016a0b742c486a7043a16e210ad253005a085410e8589277a2f3a10ac21501ea4d2430f861b015a4ef40bac6a7062d05160898542824713fc25986be815329e45378a7b14ae02a453b404f8bde09b2016c02d0bde00b44208382806f1ab43b1402f90b22c9c2918b14805b00b43108240805b2104945802d0eca00dc8988ec3005e051444b402f806e44c401683b5005e45bc1448841106605d201bc76510824a2c11f8037005a013c32086330e5e1d94420928b0245013e027884125161d9411fc89701024f92027c037009e05d20f5c2df06e105d66208765005a210494581750247048c9068fcf1fd221d47fa8237083643541b8412387d2048a0bac765005a2104945930307c6048e00e8874809f1d9401780b7016a029c01688412516013c44b81eb00de050c00b812902ea0bac07683e9024603e608981d2809f2104016802f006e0a2487f80b7016a190c2ee858901f24a2c06a804f00e21e9411b4037908200b487f80368473011c11f8239198d08ee0238d630476332a386c84b104d03e607c870c805f00bc07a47ab84fe45ba3c4ca75063a299a3b2c5eb00591abe5b4930d16a516f62ed86430c3606bc357402f805a0fa41da806310824a2c9c585eb0f9e00dc2e785bd1d523fa42178fd8805b1924017802d0eca0a2426c88628ecb192414484d906da0dc408980710a85084630d86ce80632bcc1928ad4805f1924018802d016e02d443888412516035414481f922de08dc017889702861d92017cf1d1fa63ddc7c2802f1cae359497087ab04223d6a018c02d10e2210494580d50c920a248b792bd006208dc3e7804f9eee3d6c7c2804f00023f2a38dc7890e3500b6016864890975054425486990da21aa432c3eb00023e247c3842f1d3100b601680f4846f21a4432402d846e18d430d913120ca4c0c780873d0c3e21c4420928b00f620441f587cf09b2157424d8397025a0bd425c8ea91fc63fc4771802d1fdd08de43892bd046d21d650e80f6846f210494587cf046d21c6420867490db0acc1bd8375175921ae1598abf06ee2b42434cbef06f60dd45a848659576302455548598a4a14a464e41a790b2069c0ed852923ed218e906837090bf0b641b6485ba752150217fcb93149a2df45ad82ff156d216656682b3156d03c60788ecd209610bc81946858d0a150216fc28305be0dba420c84124a6216c420828922de21642f783f325c209a242dc0f510b3020c420470398161c0c61844878a020704243883e909f027c143484190821f360f58081277e1f34037484b98062b9c1bc8c26907f154492f883e822313240888498909319f42c448418c9a) (ReplayFast.packedGroup 6 0x269201ac195006917065d283f28adf2e941f6441f826a1e7a119ce4f04963c4a112c233083d01860308e3482a310141128ba5044e05447ab441f883e38d228cc56f08b5083e55d8ab7144e083c55345038742146428145758aea302c1bc8c4a8b7730446138375160510762dd841d18720de460344f5846e402a250c4a11ffd11d6453847509e916ee20e837b06ea30521aec35d08d611944f2435d86ba27b227ac4f5207610d475c45b9a6d626ea22fc45f162916d68248f7f207e007c7e245799f8240c4813801f1ef515d609d8af28ad314f40c484188ac3178427f45538012041a2a7c5751749043e01080f9821e03e20b0c52102c1150e3ab85608a57092424b416182c2078c8a444f39d8a40f4213904a89671fb43c344ada01a3b1c0ca8ef4892b421414544878ad211520ffc1ff24ad11f61c5823688df0d94236c5d705c1088613f822088ab35e437992fc889b127482b402d805a2882217d00113923caa212c281004110765708b1706ee2baa20cd03313923d1204bc09705d5104e81589c91e79102e2b7846087f314245c74383819a1572110c22109cd0c9e5d285cb08990c4624d849485e3106c67342438e82090a16ec51f0d7109ce32f863c847715e413941258a52049211cc23904750b36374885e854b077484b418d8dce063213bc07f00ea0082121c327278907ee13b9240824b0de478c40b7848641d205ac9e30ede308a02ad36316d1004e00180b7002500f630f85890a821732009c0b50c3e186c01e85eb002616ec33b8310807b02d430f861b00060f2c01e83890eba0a2c8e881b900aa19042ee84150b120ea42a585ad224626dc1da4055a3a206e43ae91bd01e618d42f18604807b049405a861f0c360d4c35381fb00aa00f41f58001054a0e0a02ac35300060f2c04387d100a2015484a82dc854b0fac0008f9d1d3a10bc7d441fb8c36000c30f86a7071a0f2c32186410bba0eb42c487a30cce16441d491230f61073e41f88591629049605a80030796049401e83e9010e01448ff8055212a180c1af80030b7219d444b81cf022e3e2a0e7c67506be16e444b861b08223fa4754841d1fc504963018675016a187c30d81cf13b2049415283eb0e36015c5d285cb045644ec1fc81fa854b02d400181cf0cea276432186410bba162415281170e1e3c2a152c38f0e7a152c21e82a5010d049633a80b513b204941f580011f15073e0018675016a186c1e581cf0822120c16683eb00021f22166c61b0006187c44b86a7071a190c32085dd075a1e3439e85890cb6021c33382a580760bc20e7c0030cea02d48ff8087007604941f5886507aa225c1668588824b000c8ff8087007618cc30f861b0c8617741f3858921ba495c0e7878d0f4e153c44b82a4822f049408b435b86b63f6a200c32f13dd094e12282531e950fe685f8221243d0f2e00790c687073c4c4e48f9c83d711b481b8ed1085e413a0c5c18b03d50dc662e8c4d08d227d218ac60b0a5617fa180c42d0c290b7e8199039095a3bba152cf8b08de01ea12fd2cd0506487a10ac5730171046614680032711044604d85b481f740dc81584312065031e84a80c58bf213c205fc88f0c5e15048e88295051a06e42f182c6816f00e496c8086816b000c054c28d052a00e49c4407b88022d5c4d582b7166501be32f811880074824001402d8ece1e22001c06f005a000c3aa861c80df17ac001c02d00de000c03d861b0c3e031a03dc06f005a000c375919c80df0854037807b051245bc01680b7016a13a4001861b0c3e1a9c18c8ba526061f0418d90e50c4202a4053838d241a0dac1f983ad0bba17a429c82df046e209c3869267105901ee054806f016a02dc0018215005a439427488930c924e049068c410dd6173c2ee836f02220c6418d820b0ce603141148ba523fe0fb4103915109360c0411b88270e1a01ec12f8bf108ca412c2aa904f1f86087c3ef88510c5a02fc82887c501f60a92180c06f016e4e040548215005a02d427480030dd60c649068c410c921774062822923fe4394088867306360dbc05382df9cca3e5407682471e55097e43490d2818b00b4001806f016e02d408887ab0c6a03342ae80c509cd088e21b8faa843f2ed46f78bb8834f3eac73782471e7d052e613852115cd03b607680f6822313a418a40ef88aa0e0a076c1a70f0d02a6016838d00de03b407780b7016a13a40e990e51126018c00182150222188430d861f05121f1c353916f06364c4c404918500421784295918110762e94402818b022a042421f873f1a6e26dc336814b046e209c386848722ae214442e88450ff6088c5f880a90e064a3c8da8c3a8297018c80c8f951e5611641248636822300b41c6806f01da03bc05b80b509d2074c8728003042a192462086eb07d24c4c4048315004217843f1918106360f9c2f38b970316042486586b10f5617041cb81110296209c386883f09e5052e212850f202d05169bf8e7480df01bc07a407189fe13f4259853c80df01c4037861f0c3600b400180c78d4e4672037c071005a01bc00192a5233901ee41a851f0a3a1194587407180c601bc0018215005a0e34063807100f64bdc9de835f1d66136418a831906361cc410587e30b6220141e591bd0e7e081c0a5836f043e212c0a2414ba5ee052c449831b25ee0a2c1b7826f043e08dc413825f0ab6)) (q (ReplayFast.packedGroup 6 0x16fc68482e088c7020c0fe8462877b0a2c1de80a3021609da1dec3bd0515176e2f082f88bab1cbc39a82e311990aae03f827704fa0aaa2e9ca63083d17361e6807f017116fe14082d704ed16f63ba90ee810707f42df4081810602040094313862609a2286c4b525a5136e1c584bd046d0f1e1e391e485374b2c14d85bd085d0a6e26d829b0a1916f64f1899106ea275a289cc710a2632b22dbc82b08e50816112820480b7016c06945698ad20ac2261c19903363a020dbc1b71f2912c626192fc855712c415545a3842e0082107c20f15610ec65ca85f5172102661d886b30131164e04f828a8af33eac76380db1cdd02ae55c80ab136115a62fc918a8a9b436c158449d9e56340c8004497a2f2422a00fc01f092e15e4800401f803e3caa243cc491f5e12747ce4437851203d2154c2a90625043e1058047054e085c13e810e81db08dc07643138e222e92026c04d06250d6e243843686270c4c1ad414b8ba6052a293ca5f00d22cda292c7d5087105f629e818902fa15a2291cf151f72093c728446388c6143e06586268a1b39ac81c89db1ed905f60be90328a17205c3f844e98e4e173224fc1bb0c75121e80a8eeb094a400a241c21109c511361c5841d0899117e4f38a1106f62652226cdaf092e34b2220cffd092e3ca221cc4e9063110de40d84019e5a125c80143df87be149c2928b6c87bf2aec2918aac835f0f7c20084a9035d10062269038876320645be435b809a117c28743138a1e142c2928b1e839f2c9c2868b1e8313073c0c4430f80d2478a00fcf431e123cec00f8f1a84870d3400942118e5a1cd439b854c84070cdc00941af893e40c20becd031d2210e47a24099972226bc5268b431726077c121402b80560264108835a805702643aa802b0bb6080c320861b0b1206bc366817d0a950be62f484fe8407080c04c403180621f5a04cc09907e900c6018832b063a2b6a12bcb5316d22db45568b6306f6446a0acc83f02b231c2112c30f01be038470b42059d363e4c06e8e4881330994112802b040a04a409785e50ce602641ad861b0c86168c320929d00064e4c2ee878d259603f40d04099800600ac102813304ca089494e83b32336025404c86410b46436400186732726177429e80550d7e10dc3ff8237201908160bd802a832b10040ca41178006045a015c2570056084412b820485ef1d0c94f4257805616f401582038bda02620dac5f709a900ae17c802b036a09ac30188970c36187c353831305aa16242d882d10c42095c17b8237203240042c982030ba90be610281b58056180c1328897013217742f386410c86186c2c4878d0d4e1e5433387b0816f38942578e78809326844d989b112e226bc3a081e3088100ae0da804904d600aa024c1b5123601241d88e5d1ec23f647f982f9016d0ec67c38f4f1f1e3c2c1d88cd280930a240244473935e26244d98473134506d62f789450bba06d483980031f1639747f482f901c2267a0dac0490c86168c320860109ce0a240da8003128a269c6758483087a0ef60518486834326944d781a113650d6e132809886b326944c4837b13650816135809881f703ec215842d20b500ae12b802b06b60d642ca83bd1a260812015c0030c1a00ac4d342fb96d22db45568473169100ae2db802b01ba396417d8e3a80573854751802b0c5a3a4a2dbce5f01ba3aaa1dec7b30f5a201c83885d50b6e3d747af83bd1d2518b62db8eab0e523a8a05bc593016d187623582ce8c1b24747f68fd71ebe0bec75345d98e8e42c22ebcc23122e31ba2d3c72d0b9911f623e87ee8b3307644c142fd83ce07744b7405585fa0152090c521024115165f5870906d908a696c822889bb08dc80b4099813219220a6c2e1259a0532101c86710de1f4c3da82031e0a354471a435d83ee085218bc35d12e102662f580990eb61d7c18b85a70aca4e4c26e81bb0c96225c5e7854089bb0c5c2d380990eb615940dd83c30c96150426e8bcf21fd13763ad90990c960f0c2af800309ba387c2eb44dd8ebe14b45508f8b022e2bbc7fa431781321d6c1e184dd01321d7c2b2939303761bac44b856f062d137604c875b078615bc02444d58b36205485e44538a96114a200c4d50652100226ac979065626121e4c0e10bb10e0e31a8382809308947c58e5d1ec201241e444378bc6151414184e6813302640bd812f0006511c14a40998bd602621e4cfd91fea3fa400e80e109b90d7652182b7147904c65ae82b71671026600186030c3a01840ca889701de17742f386eb18824b2c09880410c2a4f0416a854109ce02e404c82850c1904c60ca81e707da0f244ec846b2056413c0988599086e40f42aa83b310aa2144779815b1086208452789cf25aa135452383d3149102d61ae80b48c3b173c72e8ff500c23e2c00186731fd203844d789b112e226cc3a193591f9e1be437a92ac8c33045c1ae82b31379185631a80cd0c29091612282511c6518562a3801b0ab917fe25d84de8bcb18d42fd45d79cba3fd47f48f611d523c8c06e890a8b93079c6f742fda6c60bf44d7410781a6041a2bac6810c3229fc1ba8a72827704ec2ba45c38b4e45420e6c4971f9105f60df81cd02f908ce0de915c81fb03f44d840619066018441982510465033e23080cf2301092e7888e4d04963e220dad0f7036a3e22112c225128906564b889b1065a) (ReplayFast.packedGroup 6 0x5416882d90b1217742d88603003204cc0444019912e3c8c72e8f8b1fe600a48fc401585ea0bb4085861f002a04cc84f83f50bba190c3208504802b0bd4176810b0c06187c00a85dd0c8619042c4850505aa10f484f84c1112e08e432f401585ea046c301860f03f2224c11b87510f0e2ae41d88b5d169e1d1423c400b8636002c1c5801508920d2419b801905120b346db85890bba44bc00f804582de00fc0b48214803f0bcc8c592d9003e0abc3ec4019802a0cdc1a4815700160c6c00c82e302661bcc29e909f009a01b200cc28b0502112417990f123160b641b385890bba44bc00c87d9003e01c41ee83d50a1e0112038c3f121ba143a00fc5391b8a132c02685f90709006617982d90b1217749024015801600542f7826900320a2416686010b11006600a85ef00160c2c04a40158016005400c82e3007e1f5405c40198016005414482cd0b12177430f854108de4d4c8de8352802b002c00a82e30de6186c30f846f0a72007c35380190bba190c32087a28033187c18582e3040e186c353828b08aa046c18d85c10a4a010c00c401f85c6186c1a991d103720dbc20a84d8802b002c145861f08de0bcc9a982d906ce0d4c2c485410d3646f2005c61f001611241a48337002a007c0b7803f026605a48a8853d042a12f426d8d9d07be113200fc2890892055c17986c323164b340fe92d905c20abc3338663075a1f6411b840a802b002c19b834908920a2c00a8133213e0fb483284b105350056224861f0c1e43c4361918b0af2005429e882d02a9005630f82f3259a0a2c26584cd0a720054832920521ba177484282f8802b0a2c258909500e20ea4391872f00361682005c00b0bde0cd400a8289003e00fc05c809322c6025618983f2803f0bcc96685ef0c3e07f417083f50b02484c02083ff0bb6132a00ac00b0bde186c30f828b002a0d0c0fb801f0113427c1fa401f84d2082c0238335042e0c4c04d83f1042217fa00ac00b066a0bcc96683430bde09a418d81f707ea0fcc96583130c5a043c1ec83c50ef1002e00480a5002a00fc14480a7063611bc0fe919b25b20ecc09b8089012a024c8b1800b061220ac41880ec80170024171860f06660abc41582fb003e18fc1fa85dd0c82002c2c4401f8936041400f401588de029400a831b023611bc25381b70c5a04ec2ba870d104e0f5c3c7830e802b0c6c30d861f0c1e474419981b90336177496585b708e63b0c832801523fe33241f684110982048c256882c833747440de81b903aa0a2c307819b259611ca082c4c1090641547b98fc71e8a39cc1d78104890713e4285419b82361f640db851f041641941fa90dd213e12ec2609085105a13e40cd8502814b0c6c30d861f08de0bcc05280a70512120c1a986a705aa26dc2c490730bba1f6401e83d501d9120e1c491d106661d740dd81fd25b24b342d084830c6619044e940a585e611bc052835305aa26dc2c485dd0fb2129a052c38906661d7428e85dd0c8202922bcc2f3259a1404265804d031213ec07386670c4e454228ec60f2596147228fcecf1a9a386a28ed2050b6d1466732901904aa3e520e9c30d03a5100620e84008a2726844d589af134a26cc4d880fd0d2612ce0f48da2814313ec37b84f7014247fc20844a78c1e129a240c2fb046e12ca0aac473046e120204dc287109e026c0aa44ad895a286c28989fa895b12b436545138a22288a287d08500e111962328a0f08ce31e2232c46508d62802220c23708811416176802b1072001c2d04503946a0704657879315b113ae5928b290a3e32c2240c4811f2d03762bc86ad01b912b628e8505143d12062408e66891313641af820b008e1d6c71683db20fa08b41be853b0912429a253c473046e0812240c0db1d6111be30f861b0f3111761538760885310a41f6444180aa1102205d01d20263cac3cb8ee887b3407480984a71dd10e4e275839300610f5e413846b0c590f361ea840a863f12fc3084107879a041c09b42dd8a0a147464d412d825a0c7a041d2d901050b1616e851284cb027c23742258d4a0f62101c3350405086e2bd82c483c71cd43d041238bd2048a09fc1e3027d073e6798503039d083e5c685091721066628c845d05b6143a09ac4810fd5011617980450e1104b6196890681470f5c2f6409985fa155a024ce71009208942bc8099076206641074059825a04d414592ff0146107c13b82650b26086c237805887270e4c25646ad81c2037c70e44eb9f9a3a9c7f08feb09d63f9a00cc7d900321b4a17ec1e305f91a8e2c086a32781084639282108d03026c145467587be062232fc23704821e1c3f68fd0839b073478e465183ce4e3a31ec51f0a0a2c822cecddd07d901b68198ecd1f6639cc82e8f450b3a01b22d1d2d90dc20d722c1c6a70b05164e13e85a28a6f01cc02e85370b260082192c32b064a272a31bc1fb24821c541034513a7e6144a1ecc3d909bd18b63288acb13c20dd44ce46278022010c3c2460d98ae2bdc28a8c50881f0b849668011081d176e96c85db0a71130e7d48edf1f463d4c7898fa52562204c70744279d5e401c21390168727130c1c9410f85e6043c14540dd9ca2037474f46018b960fca2fccef920ba129c82a45f58c9e11822e9cf951f4a3a747d98faf09d7066c2754217842e174a248c0090921090e1a582428bdb143c23045e58c02)))) (q (q (q (ReplayFast.packedGroup 6 0x12e42628603006a05ec1f2807306be1364050804f007a00c414484630a8a01641298fb280630bac027828b1af20664018880100b2094c2e94031872600c402a8253035500f67fc8f8d1e4a15c47724035800e007c25c800b0c361b3c25f907d098a126c301860f002607e401a88970392120426e40359e463f3c7f78ee31fe63fc42ca8101106d007e00f85ef0016001c133867d0b12172c1f5401f800e007c011c5dd1091007e005861b0d9e001c00c801300e601f49c981570936180c33e81330b120d7c26c83eb0b960f5400081b3003e008c14481fd05d601c41704023835600c4011401f896a14e400f856080473e247c78f851db63e1c74c80550122174401a40198056082c02380190b12196432d83ad07e900662ee85cb07e1002e00382e900320d2c00580190bde08bc30d80070b520b9434692d3066a0d241a1865b102200f4029915124260f9492a80230626082c14b889f259618b422787e504021ebc3e582bf1f2e3e4c2198e9a80a741f42f783f500fe02840278fb320b241548198ef91e8a1294295403d800e0064005861b0b5200f43ad85650c7206e429d801f00a500f629e800b893600642f7831b0c36001c2d482e5068619f42c485411c5a0d7c26c808904d21ddc01e83e500ae01fc1ea801f00da13243b48499022a0dbc24e81fd0015022612e860080db12d42b0853880934c340a54019800e0ba400385a900321b1c2ee86430c8216242a5865d0cb619f41c4838d06a64e4c02381c7071214f427d804f1b3a350c6b9823108f90066024801300fa4e4c0ab8203000e090c172861b0b52136400c857725a6454429e881122160284000804f1f72312478a8f831dc20e8c7aa401989b20124009816b02e601cc03e84492726080c00382e50636186c2d4867d01e61cac10a828b02220084246801300e601f4010828b050e07fc00f83970d2a013c02c8a5b20ca006202cc23700aa4032024c00705ca186c2d480490eb638b407986330cba19f433b801f09b21d6c02c86f328660dba02cd3930d920d4c71686310c6a1d6c07980590a7641f202cc2f90386064431d82290751014e2bb92d305f1012600382e50636012437987d50a72124c02784d906da0dbc44f82890372071406e91d1106206840d386190a45013e16281c115fe2c9c2888b1e8093001c18d85a90092013c19b834d00a614f496992050fb208dc2898205070a484c1ef835a80a7001c2d4867d07e6462c2c49065079a1f6402a84f4809f0124027860f07ea484c965862d0a3211ca027c00709361a0c33e858907e6172c1ea87d9046e110402a82410f0e0c7c3f6904a8093001c172861b0b5247441cf8333068a1d740dc91bd01e618cc31a86310cba19f400f85ab05f214f43ec87ff00aa40347d585b50512012200fd0250929001e3108007009e17bc03a807f003e0bd4176870700a613645f54053809e17bc00f82670416011c00380750c06186c30f835f09b2014c2b2875b07b606ec2c1822c80a70bb403682f500ea01fc383810b010a07dc46c805900a501b6966821d243d014e0fb820b008e158429c84c707ca066426f80530516168c186835c80a7082c023827d08ba027c0e9805280b3021403f88d90106016200fc007009e01fc04280750bde187c1a1806d05c6024c044838b003e1f5413d8277083e04241b781f70e4618e4083409385c61d6c83e8e2d01e615b425b85d4811301b4171804f0686001c12e820300fe021403a85ef045e186c30f81f70112024c08685f1281e0aac004805310b604d2029c053013615cc145409381260f941af84d90cd600f2049c095098e06bc04940958a72178426c84fe8113020c1de406d809e001c03f80750bde0bcc04485bf00d9022602782f3000e0974101807f00ea17bc117861b0c3e11bc96680890eb641f42b28e2d0c720d7c0dd86310dae138c69983e122a214b420684c28113001c101804f05e64b341a1825d0bde08bc30f80890c6a0aac83982db096202542c4840f072e0f942d34089800e080c02782f3259a0d0c03f80750bde08bc30f8089012b1334073853d01270624200404f800e004c03e8073009e0bb417a810b0e0e0176004807d00ba1a0429b404f800e004c039807d02e605c40b582f3009e1c0416b84250515013e003801302e20bcc101807300fa11249c992cd012617741f486410b120b6c2ae804e8127001c101801302e20bcc966817300e601f49c98093071e18d42ae80f905b60252052c1e5252a039204ac013071e05ac0b88173042a0a2c153809501ce13340be40938406004c0b882f3259a024a04ac3e506be00f2049c0130892187c0278089a2a2136426585390bc213fc0418315051501c6009807300fa01b626c8544809f039c266807b0312107429e8f96803f0dac3ea86168033002c80b8459084e1832005c70d07ae13ca003c00b000e17bc1368e2d07e618d41894007801641f43ad861f00320bb417a8ddd00560fd41f685dd0c82001c8324019801615940de81bb27261b2430d861f08de0d4c00c828b22c64b6431b801f0bba460431d8588803f38b41be83f28033187c30d86c927260d4c3538565037e06ec83e875b0032177432083ad0b121b9c332863b0b2235e42a7859c80334e4c1a9856503761d6c71680f307e60aa431d401583a22702005c00b009e002c17a82ed08de) (ReplayFast.packedGroup 6 0x278c0f381170c6a0cdc10181b714ea209405180e900d204fc06981290f7e080461081a9051a2f8c2d2822082eb0c6c00540c9834a1d3c06440d98e9e03da064c2b913fe03644c8401b8c2a045a00bc1170c6a0334009807d00220e0c392801b0a8d00460018007042d002e00f80030016278c195814b034a04a410b874f13fe4d344c8400b8006052c00f86ab022e0ae40088a1d000e03240009257016a082400b800a8193000c003801f0d5628741048e5d0016038400b40118572007c35580110026276453a80691cb900460308117002201f41c14011822e18d406680030022006c00382170e4a151a00bc20b042e1d3c392814b0006007c8328017034a01bc4f189cd13fe07a40e9897b23ca27dc3378ff50dea4c32037c2b917ce074c53a91e518421a5c3f08f7c802f269c5b48b6d167e079c9a28a4523ca2d9433786af0dea3fd2005c2170e9e000c0a581170c6a007c3559095055a48dc11d81cb04de09ec0058175143a005c52d89a716d22db4976878a802f1c942e7801707c600040154017822e42540e592370296000c00f84e5002e269c5b48b6525da172200bc117246e18d415690850296000c0d28117246e3d847f18fdd1fd211c415c87728017045c91b8635055a4214001827b212a032411d82170e9e052c18d821b0026000403e80170bbe002c273806f031a08740d28a5b07d2015c29a81bf0cf508765a98b6916922db436283a480171774005421b8636045c0018635055a09ec11d9237042e1d3c0a5801f0d5607fc10d84e70bba296c4d38b5316922db497683770d5d086e84a81cb0c75085e1e18116842b208c10942118ac6139a0a5c003022e1d6c06fc0070785007e10885eb0422045c5b5801f000618d431089fd0572309439c805984f2052c761401f96d6000c639811713fa0ae461286c90eba11248df8c6f003e303c58080590e86085406f8443078508565808c0f18e6255c4aa91c68423045c1088b6b000627f415c83c11849084600181170eaa18d408741178ce6084408b800313fe2f1415a8b6c822f045c10a83a70006045c36489fb16d20ad45e04215822e112400185510e86084413c8059073e085410b821b043a128c42a845113220ad4561421d8006273415a8b988437045c224800314b20ad44bd42178e862ab45228b3f076e114210ac00313fa2dac15a8bc284230e9c08b42078c424a9410341178006045c107c5ef00b9081e00486210e9e0a6432341c58eb6066a0ccc6330335033e3199257019d05f60be91cd0f7105562548efa825b09ec1b581c502a900f6096803d1521011e0cc8be9008d01be2c28143050e17ec15881c500dd081636b815c8403399473c86f51ced07fe2b4835283e72eec5af82b513e1076616f876d09564172043c081010d075e3ae819a83ab06b442990c111a105fe5d2918107dd009e0bf8ed5004e38ca0e9d31110aa221c3a393450d26181c83041bf837e1b020e4c323041a096a0e3c069057214fa0e1c581175208aa050c59b014107062c2821a837f145c16e41ab8eb6426204ac1dd0129044e0898264834f07a42a888930f9a19420cdc1290c9506660eb81d903b625e20c8c081086d05fe01480331c4505f62ca843521020dca0b9d2d9230105c6131801282d71d6c8a7416985aa1a8a0aad1e9113d052e96c8294828b1d2419582b918d504d609a86730b7504de3a6867f0c4215f488f85c50c8d04d609a8adf15cd04d61bd82ca8253000c003412381c2188a08ac71f079504460f9839a82171d748a341098212042a02bc00300ad043e0038646821b0d3c2c6410b87a611dc8f7846082130f4c082c727092d04063e691a9002603d2079c42907e903c634484d281db4344827409781da2adc5c98b8508fe025a076c0ed0a4214245c4847f171d03b65598abb08fe0482073c6330d61034e33893b126a9014602880d281bb117c15b8bd906f62b1a068c6f30afe0be205fc20f1571027e04f80d10c120da2058c4ab0941008602f80208147251c4128144814317dc1ab409b8aa218f456240978a2a14845c5409583ae1662049c28305190246056856e811716cc62240898dd6479203fc42b1f4101d64f190d313f501b617e8e0880bb001c32440599b160bf457f405780ae0b8c003805880af133400386490bba179c02e8057066e097c1794057800e19242f785e700ae0efc1a99353002619cc24d89b7105601b2038c7db02fe38c41188e3e80db08dc24e405d800e0a3202cc295000a466c1794057891e02fa029c73505260c640a7837c802f05c4009400d801a005c0514047909a28ba01ec89114ed00d6004854a8063092c122850680470ad45dc401f964a13ac63940078c42001a00cc08b0b7a02c2005c72509d1001e003801f001617ac32186410012114a005c019045e007c00586030c36001c2d4826d04ce01d4042807f22a21b3c34692d324e6196c17583eb0912008c050803101e2084c2eb86c1083100c604285cc8047007c29e4019803e002c30d80070b521b3c93980230032004c039807d006204a402e80208063001c00f800b0c361b3c04b4023a13e0baa00fc0070046002c003801f097e41f41e284b9098a180c33e8589044a00c49d1826d04ce0bac03a820b0432087402385e50dc20d741454031800e19f42c485b10b521504005801f0c361b3c25f907d078a)) (q (ReplayFast.packedGroup 6 0x394556806922fe1e443fb888b0d922b9a012c01101ca2ab40058afb0d22000c4c8844915ce4e4c57f81e7028a173c02e401b80023e2a00cc01902962b9a00cc011065a0cac51894551559002e0088001000626440058aff00322b9c03b8a31065a360c32987f708d2221c57b944b15ae02cc2e780031322002c57f801915ce004400080771462194c2348af707a6360c3fb87910322038a00cc01100162bfc3a3800313221d7400c8449146218e457b8469278e21443e2801b07562b5a00dc001067622045d380d7158500660058aff0006264400886ab00022ab42248a3100d203241e98d8521ba2b0c0e5801921722b5a00cc32f0d26038c09e820d1a91002e3648003002200045738077109a1d24518832d07361fdc3c880190016490402c8ad68017000c107800b00ee004a005c00315ce004403b8a31065a00043a480190aca06ec426839b0fee1ef435580e5155a002c2e783e304b6082c01583530d52030409a881e8017000c4c8810915ee02f4573801100ee28c419680010e92006405280a7109a0e6c3f987c502d62b0c150826f00150066001807714622644034809c80232c04008801915ee18cc0aa4019803200440018991010a2c040008469004a018c09b8aad073a17bc086826b037a214410587c5072a2b0c32b801b22c504de001899100d204da012c011004a04de2248a30804b2c04008801900062644042846903ce0004852877d0f8a1e0442b810d155a009456b8157073a2ab43aa8001037606f414883cf04160e54561863522c6152406c80130c12162c0fc410d80220214001899103ce2c04086842316050096000822f073a07b40098a310646391a00cc011068e2c02008c01115ee000c09f8b00802304dc0018991010a11a4573874b03ce2c04000855b119e42c44288857026a1f14410878106aa47cc012801900222b0a00cca030032475a09bc003132202142348ae71602000455682cf06360c7471e869f15ad02165808aff0006021404ec20f155902162b281f515ce17ac60d8a31000626440ef80010652021457b809d158604dc581874507361fcc3e2819f15ae0ce42a1409d8bd605aa042c5eb1c6d01de5738077225e0214580869d057a17ac71e8177098a0d441a0913d14b62ab2042cae70f9a2644000814927262bfc042831b06560c845568ad7174e1aa4982944b1002082c5618af7026a02ec15140858d5606948f2868f00021f344c881e50e920e6c3fb88870d561af42e781a507e501de0428aad00ee0c6c19584e1160101de3e6899103ca000403e8063029201dc57b8109101e48941e9819715fe2c04347873506fe0e6c3fb8887036206a42f6845b0d7a027424584930b9e4a920d8c001059d05de9c98aff029200040bd817723160c6c0f68ae7059e06a63e68991029211a48bd8af6834b000458087490f9a26440f2839b0ff225649c98aff07a64f1c57b41978e96065a03bc1e5000202f40d283fd214a01dc389877d160220848ef8402834b11a40cbd39315fd048e09186dd135d064603183f2831b0794698417585b20bca087c0030b8e0d4c3ae810e828f3b5c2578f48826307bc0a3402382620ae4011407980f21daa0b1c07910c101fe0b18fad00fe3eea0b1c1631f3610c47cf4163885a088a037c2df03b201bc77c40358b4a00d427341018202001a091c59716b60ad45db402d86362764016869f1c79047e0258122806700cc08f90bc82ab17ac8de414b8636180a09fc00707f5037632680dc81d704a432440dd81ba2ecc075844914b903ae06e8bb3027e000c4df80eb00d22ccc2f783431f16001c10240eb81ba2ecc3648bd50eba000c4df80eb08d206645e340eb81ba2ecc5eb906104f22e7206ec13f17ae000c4df839103ca1d2406e8bd527262974072807b16660e6c03487f70f2203ac8bf8bd30212052c5e340eb800626fc0f28bd70e9204fc1c880e500f60e6c3fb879101ba2f549c98a5d166601a40b180ea8297119c5df40e58006083a06ecbd700060e4409f815514ba03942f7814b059e4c2436b820701b903960aa8a5d17ae1d2400189bf03ca0e4409f807b166621cc8698e2b00d2071c3fc81b10f0603940cb8ac682ab000c4df8391027e515403d861d177d052e00189bf08d62efa09fc31b17ae04fc52e832d0c062eca09fcbd708922ecc19594551665002600485f0822f18cc0e241158b9e296a083c18506c1002600486d8808b002402240f98012041a074c00901f10366004843c819326445808af70bb22bfa051d00d201240841788f2c811f073c93483a11936148464c408d8a4207748e190c5011d01be255815480b30784046401f8e5a1dea00dc191000d005e004811509a10006001820f0001004600486570c3e1a6431a8755046a09ec2fe821920e5003e31a81d68017001c1474001803e045c0018635029600043ae844900162da45228279021e2cfc2d685cf041629b2005c0010eba045c31a8003021e04a40008449002603a4000800300b10006008814b003e1aac000800f0016287406c400f8d56276406c400b822e18d40668725066e006c00b800f103a05ea000c01f0002000c0a580c88003000c0a581a50e4a045c31a801f0d56278c0f381750016028c1a9800123ca495c61080b51bde08f40374001800241940ff40a38e9e309c0ba800b0006052c0d2801f0006) (ReplayFast.packedGroup 6 0x1d6c06f8067172a2dac294800301562d741bd87451362001c5c88b390046031426b87f9171a1e74242939316fe4ddc527406796d62d7400189b100ce02ac0038b910eb647b459c91c50efe43042af800717221404299852f16fe2e340c388d12726293a033c621000626c40038b9108ce06ac5bb40079572001c5a7818500da2e541bc8743000602fc4d8400780062dac06a831b00ce026c5278b3900da2e543a18ab9136202ec9288023024e001c3ae91d1168a0a5404981b9027a01042f1914b01ae2dfc2d783ba81ab019c06a80031361035659c806d172a2ae405d92510c06008a04dcb3900da2e5455c87cd136202ec92884490045019e0018067136101b655c8003136201b42248b5d0e96036c04d86890499026e036844916ba026c06a8b4f15722dfc28d8621000626c4869873b0045035655c874b000603544d8409b863601b42248b5d15721d2c00189b10afa0b0404d80db969e03561ba80f081371b7c06b921100c301843db406d800626c43a78ab9149e01b45ae809b16fe44b45a7824d0dca15f434380d5112e2894141879481ab1d2c713885d0ff6047428d81dd0aa2478408880db01a903c60c280bf84ea2daa04dc06d16ba1d2c310874f1572077408180f10d12026c5c6824d0ab20bbc5a7406d8e9e1884081855100da02fc301831b0202041c0ae86890e15041e42386790d09040e00189b108d242645bb4101949e2ae45bf811d270a09e45a2406d8c060c6c5278621000626c455c81dd0dc643ac2988b6b16fe11ac055806c81ab215442987912182057c0d6819c80db146c4f581d50aa9019e06a80070e7500660338a8300da1a2400c80fd8eba000c00381650e16191a036c101150e03f454280190006040c18d834306662914533869324c601b42e7810f14b504061cf801880cf0064033839f150d019e07e8a8500321d74001897b0e8e0404081831b06860ccc5228a670d26001c033885510a2221c3e286bd0b9e042c8618a59033e2a02033c74703ce455c28080668207180c00c4101800625ec07e8a8503ce0064544860306360ccc98f8a6681fb1b2400cc0eb01fa17ac00c40fd8bd629d42f7800312f62a1454389d90b9e00042ee85e7025204040c190d301fa19b4280870482031d3c07eca8514ea000493190d28033006453a40fb87c603aa07ac159031103b600380a881d304d421740c9819200aa071c03f01b3040414a40d78bba20ba066cef920ba3d149969032818f0a0c1b640bd81f603b2045c4750001020e232837080d71c9ca024067811643aa031c0011f510186039807d031d012e32788308037012c72e8081003601847ec8fe902523fd421a841b017a3aa2030c061000e3fd2030c3b900963974307843b0842020c7f1404b8096018c030812900cd012e7c5804b1fe6018c1f180c680cf3f641988212809704a47fa8fe90b9e018c1fa80031e46019c6b28ea90f5e435c2c780bc80533fa472e83e31fba012c79180291f160184070811f00d6159c2cd87711fea202c1e88445088e3f8c003880d01e9032600e9180818f39747918fdd1fd2012c1e440c5856e0e62060c2c90b7102ce1ff84f6814b133c02a409d85ea0bcc074830505c101e607e832500f102360018040803300645434041808201de0039446802f17bc00e81290006005c14a401d803a031c00e80c50c6a01dc39e801d013a1c948b1827d076a01f42a34077803a02743a7875d025217bc31a8233232a018411b8e651e56406c7ca900b0b36059c08f900107c6401200ec09d0e9e1d743ad81290bde0094001801300ee029c0528041007e0184120801d032a03bc39d846b046e056c3c38a27011a2902052c63500ee4b8c2f78013013a1d743928129004a02947c580b3003a0852059c09d0c6a00942f787250eba01dc97180a51fd2004c00183e324ae3f7405980bd87fe3f8a059ce5d1f1603842f78003088e01844d440778bde004c04e875d0252009400192cb032a3aa47fa8f8b00ee3fa2052c897019a151a04ec1290c6a1774146827f006a0bb431a80d90252179c2ee8210810b067c3dd81c880f326c44f7831d13a101de21a800080cf093c0be4065845e17ac19f9147044e296a010c03f0aa6008201ec4690079017633e868b0a81009600180070bd60cf200cc00b0eb6000c00383c314b200943ad8003000e0f0c52c800112f607943558391041e276444587f30f8a1fdc44387bd0e9201dc02e8a71030a0e4409a85cf0002000c4bd81e50d56276444587f30fce1f143fb88870f7a29143a4838111be237405d8079027201941068a6700321a3c38b83190586041a00cc001000625ec0f2888b0fee221c3a486ab07220062032c0bb04b60964450829f00ce019438e87190c5218ac13886b7020e167c32a810321e501de52c800104162e940678395150101762e7800312f602ec355820f13b22914003800100ba299c1a9820d1eca096c12c829f00ce06d202ec6ab0e4203043478018804b000c4bd800103ca1aac1c8820f13b2222c3f987c5148a001c3ad8645254a430c3128a811142067c1058a670e42030409a801312e900662e785ef13b21af2008c63303ad002e00080110d56002c57d801901ca2ab40018991004a28c403481df22fe1e443fb888b15ce01740648633000e223a02ec001002200640018991004a28c40ef800b15f6))) (q (q (ReplayFast.packedGroup 6 0xec036802d1ce601a403a404f809e18cc006841e809f06643ae875b001603543a78723004e032c4188d470812026c027843f202d012e31990d900fd002e319800b009603ec2fa404b801604bc2e180ea801706643ad874f025e18cc006804b0016436405c404b8a7a012c050400b825206643ad874f0eba04bc3918633001a009c23a800b010e0174038809b05ce063c1b7405d8c6600340cc875b0e9e04a423a800b010e1d743929225004e01740384087805e0b14025c12b0812012a02ec09b0266064c02e8dcb035d01c6094808b1f2d00ee01d80868093029405a80830182012403882b31db212bc7ac40338c5e18d42a0856d05b2036416380848007000c019409b8006026a047c003011d016e001805a80c7000c03140658006019201bc003006d029600180a481fb000c09140478006011a07cc00303e501d6001807480a3000c02840838006020a033c00300cd0056001801480f3000c03c40f780060c5a07ac00306b1030600180c080ab000c02a40f18006065205ac003016901ee001807a81db000c0e840df80064b6206dc00303f902e600180b881ab000c0fb40d18006267a063c0031311031600189a4817f000c4ea40b78006268a059c003136902c600189c6815f000c4dc40a980062712051c0031365026600189ca812b000c4bc4077800627ba035c00313e1014e21a84d4807f014c07e4039a7260394009403187d203aa013c031004e00e403b4031807e03ac09492530006310437582950062249c00b8172807f03ac01f80990252494c0018fa9012a007c06c801d00d600e4a23401787b6005a050d3930a71025609486eb188203ac04a83db002e007204ac09501d63ea401f80990252494c0018295011a015c057807a813304a4301848f111e007c31780d704f20bcc146800505b20b6c236409585ea00fe094803f052901de0948118807f000c01f8076804f03ac1f48129004d01ae0bd815b062d010602f804100d6091c4c6406b816e39aa024c04104622632020c1471e6900d671c80351caa43fc1188e44806b031c73d403380820a52013c1eb0825007e02982e905ca007c3e686c702524e4c01382bb010a02a40028035188243c49fa4027803e1f3433e80d70be6126c9c985dd00d6014c17482e50892055c09480970132013c02483e90972028c8068fc51e7e414c77a9049004e209c2cd809501fe028401986fd0ad5028e04d90168093012404d90210602400a04dc3d70269026633e806b003e0ba43e681290b4a17a404280a9223243c427e406b80a60ba4172801f0f9a1b1c09485a50a1a17749c9853d0a7219f404280a9000a00d488c90f101a1014e3a785870335007e094828d01b202640b8801f0d8e0fb42f7875b00d6192c17282a900a5026600f87df08ae010200fc5ef01b21b1c094831b0cda173c00980030bba19cc01a82e500420104048882b000e007c33a82ff0d76449404c40958b36184a047caab056a263a042c1290519020600192d9019101fe001919a80cb26244d785211365018e04a82fd0f850176072802480b31aa42724025804a018c03f802516c60004009801900b21d5c9e58129183e0ca4723833900c9016600c801300fe00945b1805d183e0ca40008c5d10e61fdc3c88e4700320ce402c8bf280bb00943ac805c80ff2d8c03f801900d2000c4fa407f804a018e60d80250eaa017603f8062804b00047d480eb004a000c4fa8081189a01fc9c98b6300320004034819b0c6a037431785cf0bce035c0428bf32116017424f4081804a045c03fc0030332020a012c75b0e9e1d7460f80250fb901ae364835280bf0204076402596c60cac62f4021852a01ac4474017800604a414a8041000604a4146827f01ae001414a80170bba003c01a863507da0094071809b21b61534010816f03ed009631a87bf004a17bc03f918b212a017c0e1407f86a6264c31d403582520c6c33980250c6a0b9400185dd006a1d7414a828d05d2035413f80d70cfa1974391812d0cda173c05180b1011e02cc243807f083a20a2058c0c51f2d028e18d8673004a18d417280030bba00d43ae8295051a0ba406a827f01ae19f432e8723002e04b433685ef0b9e02c405f80c5201a40847338f2d02ce091c80183ff014502fe339883e8163209c77480db0cea023c05f80b30161036e796900d1cce038412389ae81ab09fc06b867d0a790316316813b104e079c06240358ac600d2062c0c50d7502ee03e8073028617c40bc405da3024bcc04840499e7e340c816402f907e00bc07a40458f6e08cc098401f8d121a0c003878f0d1619f4273805d000619b40d080db01aa2154428885310ba221c422887b0ff64a9c935868f0e2e1a4c022801f16be1ff4225823716764704130401f834e19b417b86ff0c1e08dc00f809703160a0c02482d104e5012604b921101760b440c083f709de2d02022c045009204841fc8aba80931404001929b0dde101c11b80550091036e55b8b5b1726076c1bd818d0e2e08fc29480f681ab000c0d081a70ab611ac07b40cfa1ea0dfc1f192a4818f277c12a82491c7103168928556817f000c0f840bb8dda1bc2055c5ef019d007e391801e81371a840e040978dda031a036c00104ad019e66480f8808b025c33a401588f6005201ec7cd008900de972803d006d001e0038b910d922ae400180071722) (ReplayFast.packedGroup 5 0xfca010c337002a00a452d8ba500260fca00ac12900520a540468015040602444154015801219342ee85e7001a02bc00f8129052a023402b80dd0e1602c418d80a901660d4c3499393096603f2006c129051a007c13c8014801304a4014800d14b600243018279003e0a342ee85e7002b0084447825f0065002601480090572002c0158bb0801b0024014864d174a03ac87f9181029e09e400685cf03ce0ae412880e100b2087a006c029057203ac87f8279158203ac0568e6500520ae487f8279001a19cc07c816906f22e8c168809701ad0036004864d01d643fc13c80230e8e00a415c831b0ce6007c18180f905e60cdc08d800d158201a40b040098252192400481292302037c14a400980520ae401686c9001219cc5dd4009805a1b2401482b9005e003408a864d00461d046f68009002900be9c9802d825200a432680fd17ba112401f86030026297c2938bdf00c60c6c732874104f22e7c01a8693027a1bd499c402980522cdc068800b166200ae23480268053034409481ab1662009c233800080131d6c094864d0c9231049c9864b092218bc08285e700122e940a98352804b1b6c1c387e702c60a741b1401d954a2aac15b80c680332d7c59d82b7014500465a38b2d056e02da006c095056a295a004c5ef025200740a8800d00560f8c004875b020a192a004c5ef003a101400484e10016009c0088603006d00462f7801d02a20034014802a801b17bc00980098bce17bc094801d02a20034004802b0086033c25d85c2801301cc1f3816d06fe47941e380bb00120a140f1400d825205ec1f3808880170044005802501ce00340a4918b22f50036075802500320034015802d003e015a006c0eb0bce009400c812924a60044319800d02fe02ac761832703860882016c0eb004a0064015801f025200449c9800b0a7a00bc05e80cc804b18cc35880190022002c07583e721ba13c400f80570c6601f42f6812924a64e4c06d853d08ea01bc012401980620044005918b01f64372008c0eb025206ac01d81290032007c02b83fb0bde00441a9800b009614f4016404b8bba18cc276403b8bde04a41fd801900220d4c0b8801f0016009c1f1808d21ba02ac2678e13037a072c31d856501ae17cc203804b00761c2c29a403b809a00ea025c5ef02520fec1f1801100320d4c86e80ab019618cc1e285ed05a61bac21c403b9e8a416c0298ecc805b01bc05e8024803317bc09483fb004e00b41f190dd002206f42b28019003500b62f78633001a004c2f780c880332764077846b01e1002e0cc874f0eb6013c29e802f0096002c3ae81290c6600340138ecd20b610d4000801924a6)) (q (ReplayFast.packedGroup 4 0x2341fa400380060fd2000c0eb0252001414a807f000204a43398005051a007c2e7800306360bcc00481b902260d948e88337060e18140038047013e015c3ad807b01fa034c02080188013000400f8129052a0a340088012800f0024326800700460acc03b40118002007c00a8129000a0a34001862f0126015c447801100f500564db90fe802318bc0cd875b02521bac2c2801f05e60054008809d0ea5005606a81b3029a0c42009c2c702ea035a008c01f025218bc305800b00ae192c028805b004e1d6c02440038252000a000c1290c9204a400080930016035c39985e3288219f40dc806101c6019a000c00900260ad4094828d04de180c339801900220004092801c8027180c09480eb0c9a005400980ad0dd6462403c801a802b036405380150ce6006400e80f500424e4c0bd80fd00ca046c06181a28043005433980f5003a036400c80c50c9a001c07b80f126e602340e6401580120acc30180150ce601aa00ac60300120acc32680770e82005401080fd011e0a944288855110e04a407585cf0036094403c840501da1a4435a80250cda02fc10080ad0281008630180090566193403b80eb0b9e00e482080ed0cc2011404c40158c061934078801a801319340048029002a02a430180af0656006a00ac029002a296c5d28021257a) (ReplayFast.packedGroup 2 0x6c805f000a000c2f385dd0002003c0064001800a000c00f808d00ae17ac2ee85e70016009c072812901b6037c0038353274a03cc4db935305e607ec85386a90cd217a4042801701d2182c0008416800f0014001801f00ae002c01380e5272600f402a804101050016072808d0102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29379 : (runProg 6 (evenMask 217) (s29379,get4 s29379 0) p29379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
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
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h44 h56 h78 h81 h82 h86 h88 h90 h94 h100 h102 h104 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R (R (R Z7692 u44 44) u94 94) u108 108),(R u1 Z3 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4876,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1894,Z5648,Z1894,Z1894⟩,⟨(R u113 Z2733 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3854,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u86 Z1057 86),(R Z5021 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2112,Z5826,Z2112,Z2112⟩,⟨(R u90 Z3006 90),(R Z6894 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4220 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,(R (R Z5163 u78 78) u102 102),Z1366,Z1366⟩,⟨Z2348,Z6095,Z2348,Z2348⟩,⟨Z3201,(R (R Z7177 u82 82) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z618,Z4746,Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5297,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),Z6438,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R (R Z7479 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3680,(R Z7728 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z961,Z4899,Z961,Z961⟩,⟨Z1930,(R Z5719 u102 102),Z1930,Z1930⟩,⟨(R u120 (R u86 Z2794 86) 120),(R Z6737 u94 94),(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1153,Z5052,Z1153,Z1153⟩,⟨Z2143,Z5855,Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6971 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4440,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1401,(R Z5185 u78 78),Z1401,Z1401⟩,⟨Z2364,Z6158,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4771,Z695,Z695⟩,⟨(R Z1655 u94 94),Z5442,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2551 49),(R Z6527 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7529 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z7801 u104 104),(R u65 Z68 65)⟩,⟨Z979,Z4925,Z979,Z979⟩,⟨Z1948,Z5742,Z1948,Z1948⟩,⟨(R u120 Z2886 120),(R (R Z6774 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u79 Z328 79),Z4028,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5091 u78 78),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨Z3099,Z7012,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),Z4536,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1430,Z5242,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4807,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1737,(R Z5477 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2623 113),Z6571,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,(R (R Z7592 u44 44) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨Z1006,Z4964,Z1006,Z1006⟩,⟨(R Z2028 u104 104),(R Z5801 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6829 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z372,(R Z4088 u102 102),Z372,Z372⟩,⟨(R Z1287 u81 81),(R Z5131 u78 78),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2237 u108 108),Z6022,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7091 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4648,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1470,(R Z5277 u102 102),Z1470,Z1470⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6332 u44 44) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3317,(R (R Z7338 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z764 15),Z4848,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,Z5508,Z1817,Z1817⟩,⟨(R u100 Z2681 100),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3579,(R Z7660 u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7708 u94 94),(R u1 Z12 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4881,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1912,Z5659,Z1912,Z1912⟩,⟨(R u113 Z2744 113),Z6694,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R u86 Z1112 86),(R Z5028 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2121,Z5831,Z2121,Z2121⟩,⟨(R u90 Z3010 90),(R (R Z6906 u82 82) u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4328,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R Z5167 u78 78),Z1375,Z1375⟩,⟨Z2352,(R Z6114 u88 88),Z2352,Z2352⟩,⟨Z3224,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R Z4751 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5302,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R (R Z7505 u88 88) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,Z7746,(R u1 Z38 1)⟩,⟨(R Z966 u81 81),(R Z4906 u78 78),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1934,Z5725,Z1934,Z1934⟩,⟨(R u63 Z2821 63),(R Z6748 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z260,Z3930,Z260,Z260⟩,⟨Z1168,(R Z5061 u78 78),Z1168,Z1168⟩,⟨Z2153,Z5862,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4471,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1411,(R Z5192 u78 78),Z1411,Z1411⟩,⟨Z2368,(R (R Z6178 u82 82) u88 88),Z2368,Z2368⟩,⟨(R u127 Z3251 127),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4776,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5450,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6539,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z7819 u104 104),(R u1 Z91 1)⟩,⟨Z983,Z4931,Z983,Z983⟩,⟨Z1981,Z5749,Z1981,Z1981⟩,⟨(R u120 (R (R Z2908 u88 88) u104 104) 120),(R (R Z6795 u88 88) u94 94),(R u120 (R (R Z2908 u88 88) u104 104) 120),(R u120 (R (R Z2908 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4048,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1256 u26 26),(R Z5096 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2184 u108 108),Z5978,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3115,(R Z7019 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z545 79),Z4548,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1434 90),(R Z5249 u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6226 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4826,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z5482,Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,(R Z7633 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z158,Z3794,Z158,Z158⟩,⟨(R (R Z1019 u82 82) u88 88),Z4983,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2039,(R Z5807 u102 102),Z2039,Z2039⟩,⟨(R u113 Z2958 113),(R Z6836 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,Z4120,Z377,Z377⟩,⟨(R u90 Z1330 90),(R Z5140 u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2295,(R Z6035 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z594,Z4696,Z594,Z594⟩,⟨Z1493,(R Z5281 u102 102),Z1493,Z1493⟩,⟨(R u49 Z2510 49),(R Z6378 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7350 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),Z4853,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1860 100),Z5600,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u120 Z2686 120),(R (R Z6656 u44 44) u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3591,(R (R (R Z7668 u44 44) u104 104) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z7716 u94 94) u104 104),(R u65 Z21 65)⟩,⟨Z940,Z4888,Z940,Z940⟩,⟨(R Z1920 u102 102),(R Z5679 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2761,Z6713,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5034,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2130,Z5838,Z2130,Z2130⟩,⟨(R u63 Z3024 63),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4361,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R Z5172 u78 78),Z1388,Z1388⟩,⟨Z2356,Z6134,Z2356,Z2356⟩,⟨(R u63 Z3233 63),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4759 u78 78) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z5308,Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z6490,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R (R Z7512 u88 88) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R (R Z7754 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z971,(R (R Z4912 u78 78) u102 102),Z971,Z971⟩,⟨Z1938,Z5730,Z1938,Z1938⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6754 u82 82),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3992,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1180 u88 88),(R Z5066 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2158 u44 44),Z5871,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3086,(R Z6988 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z500,Z4496,Z500,Z500⟩,⟨(R Z1415 u26 26),Z5214,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2380,(R Z6198 u82 82),Z2380,Z2380⟩,⟨(R u127 Z3255 127),(R Z7249 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4782,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5456,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z6551 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3493,(R Z7553 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R (R (R Z7826 u44 44) u104 104) u108 108),(R u65 Z115 65)⟩,⟨Z987,Z4936,Z987,Z987⟩,⟨Z2002,(R Z5791 u102 102),Z2002,Z2002⟩,⟨Z2912,(R Z6802 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z4064,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),(R Z5101 u78 78),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨(R Z3122 u108 108),(R (R Z7029 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4592 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1440,Z5257,Z1440,Z1440⟩,⟨Z2454,(R (R Z6274 u44 44) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R Z7310 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4836,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),Z5487,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,Z6607,Z2662,Z2662⟩,⟨Z3553,(R Z7639 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3810,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1037,(R Z4993 u102 102),Z1037,Z1037⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5813 u102 102),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z2977,(R Z6866 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R Z400 u88 88),(R Z4148 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5144 u78 78),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2326,Z6063,Z2326,Z2326⟩,⟨Z3175,(R (R Z7147 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z605,Z4734,Z605,Z605⟩,⟨(R Z1497 u94 94),Z5286,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2518 49),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,(R Z7379 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z792 79),Z4858,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5607,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2693 100),(R (R Z6674 u44 44) u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3613,(R (R Z7678 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u65 Z27 65)⟩,⟨Z950,Z4893,Z950,Z950⟩,⟨Z1926,Z5704,Z1926,Z1926⟩,⟨(R u120 Z2781 120),Z6721,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,Z5043,Z1130,Z1130⟩,⟨Z2135,Z5843,Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R Z6947 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4424,Z455,Z455⟩,⟨Z1393,(R Z5178 u78 78),Z1393,Z1393⟩,⟨Z2360,(R (R Z6150 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u63 Z3238 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,(R Z4764 u78 78),Z690,Z690⟩,⟨Z1630,(R Z5434 u102 102),Z1630,Z1630⟩,⟨(R u49 Z2547 49),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,(R Z7523 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R (R Z7762 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z975,(R Z4919 u78 78),Z975,Z975⟩,⟨Z1942,Z5737,Z1942,Z1942⟩,⟨(R u127 Z2847 127),(R Z6762 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4004,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1199,(R Z5071 u78 78),Z1199,Z1199⟩,⟨Z2170,Z5915,Z2170,Z2170⟩,⟨(R Z3094 u44 44),Z6997,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z512,(R Z4520 u102 102),Z512,Z512⟩,⟨(R u90 Z1424 90),Z5220,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6211 u82 82),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3260 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4802,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R u49 Z2606 49),Z6559,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3501,(R Z7561 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R Z7843 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z992,(R Z4957 u102 102),Z992,Z992⟩,⟨Z2022,(R Z5796 u102 102),Z2022,Z2022⟩,⟨(R u113 Z2940 113),Z6819,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z363,Z4079,Z363,Z363⟩,⟨(R u90 Z1268 90),(R Z5123 u78 78),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2214 u44 44),(R (R Z6010 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7054 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z568,(R Z4619 u102 102),Z568,Z568⟩,⟨Z1453,Z5262,Z1453,Z1453⟩,⟨Z2478,Z6310,Z2478,Z2478⟩,⟨(R u127 Z3297 127),(R Z7319 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4841,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1799 100),Z5493,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6615,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3561,(R (R Z7647 u44 44) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z179,Z3842,Z179,Z179⟩,⟨(R Z1048 u22 22),Z5007,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,Z5819,Z2107,Z2107⟩,⟨Z2997,(R (R Z6877 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4176 u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1343,(R (R Z5158 u78 78) u102 102),Z1343,Z1343⟩,⟨Z2343,(R (R Z6083 u44 44) u108 108),Z2343,Z2343⟩,⟨Z3197,(R (R Z7163 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R Z614 u108 108),Z4740,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1510,Z5291,Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6402,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R (R Z7429 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4871 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,Z5627,Z1873,Z1873⟩,⟨(R u49 Z2719 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7682,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7693 u94 94),(R u1 Z4 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4877,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1896,(R Z5654 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3858,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u86 Z1058 86),(R Z5022 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2113,Z5827,Z2113,Z2113⟩,⟨(R u90 Z3007 90),(R (R Z6896 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z420 1),Z4224,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1369,(R (R Z5164 u78 78) u102 102),Z1369,Z1369⟩,⟨Z2349,(R Z6102 u82 82),Z2349,Z2349⟩,⟨Z3203,(R Z7178 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z619 15),Z4747,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5298,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6454,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7497 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R (R Z7736 u44 44) u108 108),Z35⟩,⟨Z963,Z4900,Z963,Z963⟩,⟨Z1931,(R Z5721 u102 102),Z1931,Z1931⟩,⟨(R u86 Z2797 86),(R Z6741 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1154,Z5053,Z1154,Z1154⟩,⟨Z2144,Z5856,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z6972,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4456,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1402,(R Z5186 u78 78),Z1402,Z1402⟩,⟨Z2365,Z6162,Z2365,Z2365⟩,⟨(R u127 Z3248 127),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,Z4772,Z696,Z696⟩,⟨(R (R Z1656 u88 88) u94 94),Z5443,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2568 113),Z6534,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3462,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R (R Z7803 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z980,Z4926,Z980,Z980⟩,⟨Z1950,Z5743,Z1950,Z1950⟩,⟨(R u120 Z2896 120),Z6776,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R (R Z5093 u78 78) u102 102),Z1235,Z1235⟩,⟨Z2181,(R Z5962 u82 82),Z2181,Z2181⟩,⟨Z3106,Z7014,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z539 79),Z4540,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1431 90),Z5243,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6218 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4809,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1752 100),(R Z5479 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2624 113),Z6578,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3522,(R (R (R Z7613 u44 44) u104 104) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z1016,Z4965,Z1016,Z1016⟩,⟨Z2029,(R Z5802 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z373,Z4092,Z373,Z373⟩,⟨(R u90 Z1317 90),(R Z5134 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2238 u108 108),Z6026,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4676,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1471,(R Z5278 u102 102),Z1471,Z1471⟩,⟨(R Z2504 u104 104),(R Z6354 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3318,Z7340,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z765 15),(R Z4850 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1847 100),Z5587,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2683 100),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3585,(R (R Z7662 u44 44) u108 108),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R (R (R Z7713 u44 44) u94 94) u104 104) u108 108),(R u1 Z18 1)⟩,⟨Z917,Z4882,Z917,Z917⟩,⟨Z1917,Z5661,Z1917,Z1917⟩,⟨(R u113 Z2745 113),Z6695,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z5030,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2122,Z5833,Z2122,Z2122⟩,⟨(R u90 Z3011 90),(R Z6907 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z5168 u78 78),Z1376,Z1376⟩,⟨Z2353,(R Z6115 u88 88),Z2353,Z2353⟩,⟨(R Z3225 u94 94),(R (R Z7203 u82 82) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4755 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5303,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6476 u44 44) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3418,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R (R (R Z7749 u44 44) u104 104) u108 108),(R u1 Z39 1)⟩,⟨(R Z967 u81 81),(R Z4908 u78 78),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1935,Z5726,Z1935,Z1935⟩,⟨(R u63 Z2824 63),(R (R Z6750 u82 82) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z262,Z3976,Z262,Z262⟩,⟨(R Z1176 u88 88),(R Z5062 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,Z5864,Z2154,Z2154⟩,⟨Z3071,Z6979,Z3071,Z3071⟩⟩,⟨⟨Z489,Z4472,Z489,Z489⟩,⟨Z1412,Z5209,Z1412,Z1412⟩,⟨Z2369,(R Z6182 u82 82),Z2369,Z2369⟩,⟨(R u127 Z3252 127),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4777,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5452,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),Z6547,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,(R (R Z7548 u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R (R (R Z7823 u44 44) u104 104) u108 108),(R u1 Z92 1)⟩,⟨Z984,Z4932,Z984,Z984⟩,⟨Z1990,Z5752,Z1990,Z1990⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),(R Z6796 u88 88),(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4052 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1257 u26 26),(R Z5097 u78 78),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2185 u108 108),Z5982,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3118 u108 108),(R Z7020 u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4549,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1435 90),Z5250,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6227 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7287 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4827,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1785,Z5483,Z1785,Z1785⟩,⟨(R u113 Z2636 113),Z6586,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,(R Z7634 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3795,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1021 u88 88),Z4987,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2045,(R Z5809 u102 102),Z2045,Z2045⟩,⟨Z2961,(R (R Z6843 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z378,(R Z4124 u78 78),Z378,Z378⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5141 u78 78),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2300,Z6054,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z7124 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z599,Z4720,Z599,Z599⟩,⟨(R Z1494 u94 94),(R Z5283 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2511 49),(R Z6379 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7355 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z789 79),Z4854,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5603,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u120 (R u100 Z2690 100) 120),Z6662,(R u120 (R u100 Z2690 100) 120),(R u120 (R u100 Z2690 100) 120)⟩,⟨Z3595,(R Z7669 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R (R (R Z7718 u44 44) u94 94) u108 108),(R u65 Z23 65)⟩,⟨Z941,Z4889,Z941,Z941⟩,⟨(R Z1922 u102 102),Z5683,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6714 u82 82),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5035,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2131,Z5839,Z2131,Z2131⟩,⟨(R u63 Z3025 63),Z6920,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4363,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,(R Z5173 u78 78),Z1389,Z1389⟩,⟨Z2357,Z6138,Z2357,Z2357⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4760 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1617,Z5309,Z1617,Z1617⟩,⟨(R u49 Z2544 49),(R Z6494 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,(R (R (R Z7515 u88 88) u94 94) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R (R Z7759 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z972,(R Z4913 u78 78),Z972,Z972⟩,⟨Z1939,Z5731,Z1939,Z1939⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z6757 u82 82) u104 104),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4000,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1187,(R Z5067 u78 78),Z1187,Z1187⟩,⟨Z2167,Z5883,Z2167,Z2167⟩,⟨Z3089,Z6993,Z3089,Z3089⟩⟩,⟨⟨(R u90 Z501 90),Z4500,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1421 90),Z5215,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2386,(R Z6202 u82 82),Z2386,Z2386⟩,⟨(R u127 Z3256 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4783,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5457,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6552 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7828 u104 104),(R u65 Z116 65)⟩,⟨Z988,Z4953,Z988,Z988⟩,⟨Z2015,(R Z5792 u102 102),Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z6803 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z4072,Z349,Z349⟩,⟨(R u90 Z1264 90),(R Z5115 u78 78),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2204,Z5998,Z2204,Z2204⟩,⟨(R Z3123 u108 108),Z7032,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4608 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1445,(R Z5259 u102 102),Z1445,Z1445⟩,⟨(R Z2475 u44 44),(R (R Z6275 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3294 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4837,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),Z5488,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2669 u56 56),(R (R Z6610 u44 44) u108 108),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3557,(R Z7640 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3813,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1044 u22 22),Z5001,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5816 u102 102),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R Z2989 u26 26),(R (R Z6874 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4156 u78 78) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5146 u78 78),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2338,Z6066,Z2338,Z2338⟩,⟨Z3194,(R (R (R Z7153 u44 44) u104 104) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z608,Z4736,Z608,Z608⟩,⟨Z1499,Z5287,Z1499,Z1499⟩,⟨(R u49 Z2521 49),(R Z6386 u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3352,(R (R Z7388 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z793 79),(R Z4868 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5618 u102 102),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2700,(R (R Z6675 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3614,(R (R Z7679 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,(R (R (R Z7725 u44 44) u94 94) u108 108),(R u65 Z28 65)⟩,⟨Z951,Z4894,Z951,Z951⟩,⟨Z1927,Z5707,Z1927,Z1927⟩,⟨(R u120 (R u86 Z2783 86) 120),(R (R Z6726 u44 44) u108 108),(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1132,Z5045,Z1132,Z1132⟩,⟨Z2136,Z5846,Z2136,Z2136⟩,⟨(R u127 Z3049 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4425,Z459,Z459⟩,⟨Z1394,(R Z5179 u78 78),Z1394,Z1394⟩,⟨Z2361,(R (R Z6151 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u63 Z3239 63),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z691,(R Z4766 u78 78),Z691,Z691⟩,⟨Z1631,Z5435,Z1631,Z1631⟩,⟨(R u49 Z2548 49),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,(R (R Z7524 u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3704,Z7764,(R u65 Z63 65)⟩,⟨Z976,(R Z4920 u78 78),Z976,Z976⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u127 Z2849 127),Z6767,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4008,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1203 u22 22),(R Z5072 u78 78),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2171,(R (R Z5935 u44 44) u108 108),Z2171,Z2171⟩,⟨(R Z3095 u44 44),Z6999,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4524,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1425,Z5221,Z1425,Z1425⟩,⟨(R (R Z2399 u78 78) u102 102),(R (R (R Z6213 u44 44) u82 82) u108 108),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3261 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4804 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1733 u36 36),Z5463,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2610 49),Z6563,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,(R Z7562 u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R Z7844 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z995,Z4958,Z995,Z995⟩,⟨(R Z2024 u104 104),(R Z5797 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6822 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z365,Z4080,Z365,Z365⟩,⟨(R u90 Z1271 90),(R Z5125 u78 78),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2229,(R (R Z6011 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R Z7083 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,(R Z4620 u102 102),Z579,Z579⟩,⟨Z1454,Z5264,Z1454,Z1454⟩,⟨(R Z2479 u44 44),Z6314,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7332 u94 94),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4843,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1800 100),Z5499,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u120 Z2678 120),Z6619,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3572,Z7649,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3847,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u86 Z1051 86),Z5008,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2108,Z5822,Z2108,Z2108⟩,⟨(R u90 Z2998 90),Z6881,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4184 u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1344,(R (R Z5159 u78 78) u102 102),Z1344,Z1344⟩,⟨Z2344,(R (R Z6084 u44 44) u108 108),Z2344,Z2344⟩,⟨Z3198,(R (R Z7166 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z615 u108 108),(R Z4742 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1516,Z5293,Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6410,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R (R Z7448 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4872 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1874,Z5628,Z1874,Z1874⟩,⟨(R u113 Z2727 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,(R Z7689 u94 94),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R (R (R Z7700 u44 44) u94 94) u108 108),(R u1 Z5 1)⟩,⟨(R Z887 u22 22),Z4878,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1897,Z5655,Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3859,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u86 Z1059 86),(R Z5025 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2115,Z5828,Z2115,Z2115⟩,⟨Z3008,(R (R Z6903 u82 82) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),Z4325,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z5165 u78 78),Z1370,Z1370⟩,⟨Z2350,(R Z6103 u82 82),Z2350,Z2350⟩,⟨Z3215,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),Z4749,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5299,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6466 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z7501 u88 88) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z7741 u104 104),(R u1 Z36 1)⟩,⟨(R Z964 u81 81),Z4903,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1932,(R Z5723 u102 102),Z1932,Z1932⟩,⟨Z2806,(R (R Z6743 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1155,(R Z5058 u78 78),Z1155,Z1155⟩,⟨Z2145,Z5858,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z6974,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4468,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1403,(R Z5188 u78 78),Z1403,Z1403⟩,⟨Z2366,Z6163,Z2366,Z2366⟩,⟨(R u127 Z3249 127),(R Z7234 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,Z4773,Z697,Z697⟩,⟨(R Z1657 u88 88),(R Z5445 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3733,(R (R Z7808 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z981,(R Z4928 u102 102),Z981,Z981⟩,⟨Z1977,Z5745,Z1977,Z1977⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6777,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u79 Z334 79),Z4036,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1251,(R Z5094 u78 78),Z1251,Z1251⟩,⟨Z2182,Z5970,Z2182,Z2182⟩,⟨Z3108,(R (R (R Z7017 u44 44) u104 104) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z543 79),Z4545,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1432 90),Z5245,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6219 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4811,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1753 100),(R Z5480 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2632 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7614 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z147,Z3774,Z147,Z147⟩,⟨(R (R Z1017 u82 82) u88 88),Z4980,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2032,(R Z5803 u102 102),Z2032,Z2032⟩,⟨(R u113 Z2955 113),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z374,Z4100,Z374,Z374⟩,⟨(R u90 Z1318 90),(R Z5136 u78 78),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2240 u108 108),Z6031,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),Z7114,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4680,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1490,(R Z5279 u102 102),Z1490,Z1490⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6362 u88 88),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3320,Z7341,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z766 15),Z4851,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1848 100),(R Z5589 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u120 Z2684 120),(R (R Z6654 u44 44) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3587,Z7663,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R (R Z7714 u94 94) u104 104),(R u65 Z19 65)⟩,⟨Z922,Z4883,Z922,Z922⟩,⟨(R Z1918 u102 102),Z5662,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,Z6703,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z3864,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),Z5031,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2125,Z5834,Z2125,Z2125⟩,⟨Z3012,(R Z6909 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z441 65),Z4340,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z5170 u78 78),Z1381,Z1381⟩,⟨Z2354,Z6123,Z2354,Z2354⟩,⟨(R Z3226 u94 94),(R (R (R Z7204 u82 82) u88 88) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4756 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5305,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z6477,Z2541,Z2541⟩,⟨Z3420,(R Z7508 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R Z7750 u104 104),(R u1 Z40 1)⟩,⟨(R Z969 u81 81),(R Z4909 u78 78),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1936,Z5727,Z1936,Z1936⟩,⟨(R u63 Z2826 63),(R Z6752 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3980 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1177 u88 88),(R (R Z5064 u78 78) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,Z5865,Z2155,Z2155⟩,⟨Z3075,(R (R Z6985 u94 94) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u90 Z495 90),(R Z4480 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨Z2375,(R (R Z6190 u82 82) u94 94),Z2375,Z2375⟩,⟨(R u127 Z3253 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4778,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5453,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6549 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R (R Z7550 u88 88) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3745,(R (R (R Z7824 u44 44) u104 104) u108 108),(R u1 Z102 1)⟩,⟨Z985,Z4933,Z985,Z985⟩,⟨Z1999,(R Z5789 u102 102),Z1999,Z1999⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),(R (R Z6799 u88 88) u104 104),(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4061,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R Z5098 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2186 u108 108),Z5990,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7027 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4551,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1436 90),Z5254,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6230 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7290 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4829 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z5484,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6594,Z2645,Z2645⟩,⟨Z3550,(R (R Z7636 u94 94) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3799,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4989,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2051 u36 36) u56 56),(R Z5810 u102 102),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨Z2965,(R (R (R Z6864 u44 44) u104 104) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z380,(R Z4132 u78 78),Z380,Z380⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5142 u78 78),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2316,(R Z6059 u94 94),Z2316,Z2316⟩,⟨(R u127 Z3165 127),(R Z7130 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨(R Z1495 u94 94),(R Z5284 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2514 49),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R (R Z7357 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z790 79),Z4855,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5604,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u120 Z2691 120),Z6666,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3596,(R Z7670 u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7719 u94 94),(R u65 Z24 65)⟩,⟨Z948,Z4890,Z948,Z948⟩,⟨Z1923,Z5692,Z1923,Z1923⟩,⟨(R (R Z2776 u22 22) u56 56),Z6719,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5036,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2133,Z5841,Z2133,Z2133⟩,⟨(R u63 Z3036 63),(R Z6925 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4364,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,(R Z5174 u78 78),Z1390,Z1390⟩,⟨Z2358,Z6139,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,(R Z4761 u78 78),Z688,Z688⟩,⟨Z1627,Z5312,Z1627,Z1627⟩,⟨(R u49 Z2545 49),(R Z6495 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3699,(R (R Z7760 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z973,(R Z4916 u78 78),Z973,Z973⟩,⟨Z1940,Z5732,Z1940,Z1940⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4001,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1188,(R Z5068 u78 78),Z1188,Z1188⟩,⟨Z2168,(R Z5899 u88 88),Z2168,Z2168⟩,⟨(R Z3092 u44 44),(R Z6994 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u90 Z505 90),Z4511,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1422 90),Z5216,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2395 u102 102),(R Z6203 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3257 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4800,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z7833 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z989,Z4954,Z989,Z989⟩,⟨Z2016,(R Z5794 u102 102),Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z6804 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z4076,Z353,Z353⟩,⟨(R u90 Z1265 90),(R Z5116 u78 78),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2210 u44 44),Z5999,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3124,(R (R Z7046 u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z562,(R Z4613 u102 102),Z562,Z562⟩,⟨Z1447,Z5260,Z1447,Z1447⟩,⟨(R Z2476 u44 44),(R (R Z6276 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7316 u88 88),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z758,Z4838,Z758,Z758⟩,⟨(R u100 Z1797 100),Z5490,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6611 u44 44) u108 108),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3559,Z7644,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3823,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1045 u22 22),(R Z5003 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,Z5817,Z2083,Z2083⟩,⟨(R Z2990 u26 26),(R (R Z6875 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4160 u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5147 u78 78),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2339,Z6071,Z2339,Z2339⟩,⟨Z3195,(R Z7154 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z612,Z4738,Z612,Z612⟩,⟨Z1503,Z5288,Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z6395 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R (R Z7389 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z794 79),(R Z4869 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5623 u102 102),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u49 Z2706 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,(R (R Z7680 u44 44) u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R (R (R Z7726 u44 44) u94 94) u108 108),(R u65 Z30 65)⟩,⟨Z952,Z4896,Z952,Z952⟩,⟨Z1928,(R Z5717 u102 102),Z1928,Z1928⟩,⟨(R u120 Z2790 120),Z6727,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,Z5047,Z1133,Z1133⟩,⟨Z2141,Z5849,Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z472,Z4427,Z472,Z472⟩,⟨Z1399,(R Z5181 u78 78),Z1399,Z1399⟩,⟨Z2362,(R (R Z6152 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u63 Z3241 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,(R Z4767 u78 78),Z693,Z693⟩,⟨(R (R Z1653 u88 88) u94 94),Z5436,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2549 49),(R Z6518 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z65 65)⟩,⟨Z977,Z4922,Z977,Z977⟩,⟨Z1944,Z5739,Z1944,Z1944⟩,⟨(R u127 Z2850 127),(R Z6768 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4016 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z5089 u78 78),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2172,Z5939,Z2172,Z2172⟩,⟨(R Z3096 u44 44),(R Z7009 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4528,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,Z5236,Z1427,Z1427⟩,⟨(R (R Z2400 u78 78) u102 102),(R (R (R Z6214 u44 44) u82 82) u108 108),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3263 127),(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4805,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1735 u36 36),(R Z5473 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2621 113),Z6566,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3510,(R Z7564 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R (R Z7845 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1004,Z4959,Z1004,Z1004⟩,⟨(R Z2025 u104 104),(R Z5798 u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z366,(R Z4085 u102 102),Z366,Z366⟩,⟨Z1277,(R Z5127 u78 78),Z1277,Z1277⟩,⟨Z2230,(R (R Z6012 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R (R Z7084 u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,Z4628,Z586,Z586⟩,⟨Z1455,Z5266,Z1455,Z1455⟩,⟨Z2496,(R (R Z6330 u44 44) u108 108),Z2496,Z2496⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7333,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4845,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1801 100),Z5504,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u120 (R u100 Z2679 100) 120),Z6622,(R u120 (R u100 Z2679 100) 120),(R u120 (R u100 Z2679 100) 120)⟩,⟨Z3575,(R (R Z7655 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3848,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u86 Z1052 86),Z5010,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2109,Z5823,Z2109,Z2109⟩,⟨(R u90 Z3001 90),(R Z6884 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z406,Z4196,Z406,Z406⟩,⟨Z1356,(R (R Z5160 u78 78) u102 102),Z1356,Z1356⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨Z3199,(R (R Z7174 u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z616 u108 108),Z4743,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5294,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2528 113),Z6414,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R (R (R Z7469 u44 44) u104 104) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4874 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1892,Z5630,Z1892,Z1892⟩,⟨(R u113 Z2731 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,(R (R Z7690 u94 94) u104 104),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R (R (R Z7707 u44 44) u94 94) u108 108),(R u1 Z6 1)⟩,⟨(R Z888 u26 26),Z4879,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1911,Z5656,Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z188,Z3860,Z188,Z188⟩,⟨(R Z1075 u81 81),(R Z5027 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2116,Z5830,Z2116,Z2116⟩,⟨(R u90 Z3009 90),(R Z6905 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5166 u78 78),Z1371,Z1371⟩,⟨Z2351,Z6110,Z2351,Z2351⟩,⟨Z3220,(R Z7185 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z622 15),Z4750,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5301,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z6474 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z7502 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R (R Z7743 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z965 u81 81),(R Z4904 u78 78),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1933,(R Z5724 u102 102),Z1933,Z1933⟩,⟨(R u63 Z2820 63),Z6744,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1167,(R Z5060 u78 78),Z1167,Z1167⟩,⟨Z2146,Z5859,Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z6975 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4469,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1404,(R Z5189 u78 78),Z1404,Z1404⟩,⟨Z2367,(R Z6174 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z7235 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4775 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,Z5446,Z1659,Z1659⟩,⟨(R u113 Z2570 113),Z6538,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R Z7544 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R (R (R Z7818 u44 44) u104 104) u108 108),Z88⟩,⟨Z982,Z4929,Z982,Z982⟩,⟨Z1978,Z5748,Z1978,Z1978⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z6794 u88 88),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u79 Z335 79),Z4044,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1254,(R Z5095 u78 78),Z1254,Z1254⟩,⟨(R Z2183 u108 108),(R Z5974 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3112,(R Z7018 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z544 79),Z4547,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1433 90),Z5247,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4812,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u102 102),Z5481,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3545,(R (R Z7623 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z153,Z3793,Z153,Z153⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4982 u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2034,(R Z5806 u102 102),Z2034,Z2034⟩,⟨(R u113 Z2956 113),(R Z6835 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z375,Z4108,Z375,Z375⟩,⟨(R u90 Z1324 90),(R (R Z5139 u78 78) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2241,(R Z6034 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z593,Z4692,Z593,Z593⟩,⟨Z1491,(R Z5280 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z6371 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z767 15),Z4852,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1854 100),(R Z5599 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u120 (R u100 Z2685 100) 120),(R (R Z6655 u44 44) u108 108),(R u120 (R u100 Z2685 100) 120),(R u120 (R u100 Z2685 100) 120)⟩,⟨Z3589,(R Z7667 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7715 u94 94) u104 104),(R u65 Z20 65)⟩,⟨Z935,Z4885,Z935,Z935⟩,⟨(R Z1919 u102 102),(R Z5678 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,Z6706,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z207 1),Z3866,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5032,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2128,Z5837,Z2128,Z2128⟩,⟨Z3018,(R (R Z6910 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R Z5171 u78 78),Z1382,Z1382⟩,⟨Z2355,Z6131,Z2355,Z2355⟩,⟨(R Z3227 u94 94),(R (R Z7205 u82 82) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4757 u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5306,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z6486,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,(R Z7509 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R Z7752 u104 104),(R u1 Z41 1)⟩,⟨Z970,(R Z4910 u78 78),Z970,Z970⟩,⟨Z1937,Z5728,Z1937,Z1937⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R Z6753 u82 82) u94 94),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3984,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1179 u88 88),(R Z5065 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,Z5868,Z2156,Z2156⟩,⟨Z3080,(R (R (R Z6987 u44 44) u94 94) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u90 Z499 90),Z4484,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1414,(R Z5213 u102 102),Z1414,Z1414⟩,⟨Z2377,(R Z6194 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3254 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4780,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2593 u82 82),(R (R Z6550 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3491,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R (R (R Z7825 u44 44) u104 104) u108 108),(R u1 Z104 1)⟩,⟨Z986,Z4935,Z986,Z986⟩,⟨Z2001,(R Z5790 u102 102),Z2001,Z2001⟩,⟨(R u120 (R (R Z2911 u88 88) u104 104) 120),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u120 (R (R Z2911 u88 88) u104 104) 120),(R u120 (R (R Z2911 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u79 Z344 79),Z4063,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),(R Z5100 u78 78),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2188 u108 108),Z5991,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7028 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4552,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1438,Z5256,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6255,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7308 u88 88),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4834,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),Z5486,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z6598,Z2647,Z2647⟩,⟨Z3551,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z172,Z3800,Z172,Z172⟩,⟨Z1023,Z4991,Z1023,Z1023⟩,⟨(R Z2052 u36 36),(R Z5812 u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2976,(R Z6865 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z390,(R Z4140 u78 78),Z390,Z390⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5143 u78 78),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2319,Z6062,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z603,(R Z4733 u78 78),Z603,Z603⟩,⟨(R Z1496 u94 94),Z5285,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,(R (R (R Z7378 u44 44) u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z791 79),Z4857,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5606,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u120 (R u100 Z2692 100) 120),Z6670,(R u120 (R u100 Z2692 100) 120),(R u120 (R u100 Z2692 100) 120)⟩,⟨Z3602,(R (R Z7673 u44 44) u108 108),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R (R (R Z7723 u44 44) u94 94) u108 108),(R u65 Z25 65)⟩,⟨Z949,Z4892,Z949,Z949⟩,⟨Z1925,Z5694,Z1925,Z1925⟩,⟨(R Z2778 u22 22),(R Z6720 u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5042,Z1129,Z1129⟩,⟨Z2134,Z5842,Z2134,Z2134⟩,⟨(R u63 Z3037 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4368,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R Z5177 u78 78),Z1392,Z1392⟩,⟨Z2359,Z6147,Z2359,Z2359⟩,⟨(R u63 Z3237 63),(R (R Z7212 u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,(R Z4762 u78 78),Z689,Z689⟩,⟨Z1629,Z5432,Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R Z6498 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,(R (R Z7518 u88 88) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3701,(R (R Z7761 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z974,(R Z4917 u78 78),Z974,Z974⟩,⟨Z1941,Z5734,Z1941,Z1941⟩,⟨(R u127 Z2846 127),(R Z6761 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4003,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1190,(R Z5069 u78 78),Z1190,Z1190⟩,⟨Z2169,Z5907,Z2169,Z2169⟩,⟨Z3093,(R (R Z6996 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z507 u78 78),Z4512,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1423 90),Z5218,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6210 u82 82),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3259 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4801,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6558,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R (R Z7836 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z990,Z4955,Z990,Z990⟩,⟨Z2019,(R Z5795 u102 102),Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R Z6818 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z356,Z4077,Z356,Z356⟩,⟨(R u90 Z1267 90),(R (R Z5118 u78 78) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2212 u44 44),Z6006,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3126 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z565,(R Z4615 u102 102),Z565,Z565⟩,⟨Z1452,Z5261,Z1452,Z1452⟩,⟨(R Z2477 u44 44),Z6287,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3296 127),(R Z7317 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4840 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),Z5492,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2671 u36 36),(R (R Z6612 u44 44) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3560,(R Z7645 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z178,Z3830,Z178,Z178⟩,⟨(R Z1046 u22 22),Z5004,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2104,Z5818,Z2104,Z2104⟩,⟨(R u90 Z2995 90),(R (R Z6876 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4172 u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1341,(R (R Z5157 u78 78) u102 102),Z1341,Z1341⟩,⟨Z2342,(R (R Z6082 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3196,(R (R Z7158 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R Z613 u108 108),Z4739,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1504,Z5290,Z1504,Z1504⟩,⟨(R u113 Z2525 113),(R Z6398 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R Z7423 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z810 u78 78),(R Z4870 u102 102),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1871,Z5626,Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R (R Z7681 u44 44) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3679,(R Z7727 u94 94),(R u65 Z32 65)⟩,⟨Z960,Z4897,Z960,Z960⟩,⟨Z1929,(R Z5718 u102 102),Z1929,Z1929⟩,⟨(R u120 (R u86 Z2792 86) 120),(R Z6731 u82 82),(R u120 (R u86 Z2792 86) 120),(R u120 (R u86 Z2792 86) 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1150,Z5050,Z1150,Z1150⟩,⟨Z2142,Z5853,Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z6955 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4428,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1400,(R Z5183 u78 78),Z1400,Z1400⟩,⟨Z2363,Z6155,Z2363,Z2363⟩,⟨(R u63 Z3242 63),(R Z7228 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z694,Z4769,Z694,Z694⟩,⟨(R (R Z1654 u88 88) u94 94),Z5439,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2550 49),(R Z6519 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7527 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z7799 u104 104),(R u65 Z66 65)⟩,⟨Z978,Z4924,Z978,Z978⟩,⟨Z1945,Z5741,Z1945,Z1945⟩,⟨(R u127 Z2852 127),Z6769,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4020,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5090 u78 78),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2179,Z5947,Z2179,Z2179⟩,⟨(R Z3097 u44 44),(R (R Z7011 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4532,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1428,(R Z5238 u102 102),Z1428,Z1428⟩,⟨Z2401,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2401,Z2401⟩,⟨Z3264,(R (R Z7274 u82 82) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),Z4806,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u36 36),(R Z5474 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2622 113),Z6570,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R (R Z7573 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z4962,Z1005,Z1005⟩,⟨(R Z2027 u104 104),(R Z5800 u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),Z6826,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z369,(R Z4087 u102 102),Z369,Z369⟩,⟨Z1280,(R (R Z5129 u78 78) u102 102),Z1280,Z1280⟩,⟨(R Z2236 u108 108),Z6014,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4636,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1456,Z5267,Z1456,Z1456⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6331 u44 44) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),(R Z7336 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4847,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1808,Z5505,Z1808,Z1808⟩,⟨(R u120 Z2680 120),Z6623,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3578,Z7656,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3849,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u86 Z1053 86),Z5011,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2110,Z5824,Z2110,Z2110⟩,⟨(R u90 Z3004 90),(R Z6887 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4212,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,(R (R Z5161 u78 78) u102 102),Z1364,Z1364⟩,⟨Z2347,Z6091,Z2347,Z2347⟩,⟨Z3200,(R Z7176 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R Z617 u108 108),Z4745,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R u113 Z2530 113),(R (R Z6430 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,(R Z7470 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4875 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1893,Z5643,Z1893,Z1893⟩,⟨(R u113 Z2732 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,(R Z7691 u94 94),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29379 ok29379)
