import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s18362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084333429808762830864) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 120952655151116) (lf 1384489) (lf 1384489)) (node (lf 135804250415315) (lf 9002812839971183280166) (lf 135804250415315) (lf 135804250415315)) (lf 114852675792889672658288700)) (node (node (lf 756688309946753158) (lf 927836091707932700) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1466419) (lf 1098983323579875366) (lf 1466419) (lf 1466419)) (lf 876645) (lf 3391773)) (node (node (lf 10537312403) (lf 16912842876) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 972892974609006674) (lf 12953559213) (lf 12953559213)) (lf 1117024664621465768) (lf 3227987)) (node (node (lf 121506840682645) (lf 138552290541646) (lf 121506840682645) (lf 121506840682645)) (node (lf 120960239354052) (lf 972858889278521364) (lf 120960239354052) (lf 120960239354052)) (lf 16309182643) (lf 1116999920173121560))) (node (node (node (lf 1597579) (lf 9664364560) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 909808494965243924) (lf 7046897705) (lf 7046897705)) (node (lf 1549304248486510616) (lf 7748515314347014651954) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 2105591)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (node (lf 16376103090) (lf 118760074313784) (lf 16376103090) (lf 16376103090)) (lf 1925283) (lf 3227943)) (node (node (lf 14429905047) (lf 8855274924974350483510) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 1099005865245966440) (lf 1581121) (lf 1581121)) (lf 13429788193594314408036) (lf 3277149)) (node (node (lf 1564833) (lf 981902372551442516) (lf 1564833) (lf 1564833)) (node (lf 62127843434513) (lf 9003001981259928535060) (lf 62127843434513) (lf 62127843434513)) (lf 8121147447) (lf 13087637588))) (node (node (node (lf 13221666949) (lf 1135001674298916888) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 108858027065380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990912328639266970) (lf 1098986069003108408) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249050873)) (node (node (lf 5435957263) (lf 8855301938875533361192) (lf 5435957263) (lf 5435957263)) (node (lf 31339772715033) (lf 107764958199876) (lf 31339772715033) (lf 31339772715033)) (lf 15638241477) (lf 3440955)) (node (node (lf 88520954912905) (lf 9298239977124063477814) (lf 88520954912905) (lf 88520954912905)) (node (lf 1459221260487139394) (lf 9002812823478508863496) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040714415) (lf 3482023)) (node (node (lf 10805780625) (lf 891787499385962504) (lf 10805780625) (lf 10805780625)) (node (lf 102158438020456222141603906) (lf 120952453529636) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 113643749955258445950812216) (lf 16644595832))) (node (node (node (lf 22541129293831) (lf 119856968712216) (lf 22541129293831) (lf 22541129293831)) (node (lf 1071961176664260774) (lf 860280998456541222) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2072797) (lf 7969876248729490063420) (lf 2072797) (lf 2072797)) (lf 3260681)) (node (node (lf 10134659219) (lf 864793394579767354) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 945866978798223434) (lf 138001260109995) (lf 138001260109995)) (lf 9076870068535266164902) (lf 3260743)) (node (node (lf 12550643867) (lf 136352327729216) (lf 12550643867) (lf 12550643867)) (node (lf 1035941177349128326) (lf 118753161838604) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153054011731804368) (lf 3359103)) (node (node (lf 10773348921001831055364) (lf 105014500835340) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734814781461) (lf 107759387836452) (lf 46734814781461) (lf 46734814781461)) (lf 16980599027) (lf 6715317483540607893520)))) (node (node (node (node (lf 155659) (lf 7084369458605781860368) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 7248535564) (lf 3825541159) (lf 3825541159)) (node (lf 1108004270019068102) (lf 7969876236634862157862) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 139104664395965)) (node (node (lf 2885787659) (lf 1135001674567352348) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 936842187357421610) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 106994141370981130044981282) (lf 3359007)) (node (node (lf 702645114753925252) (lf 136350985551956) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16980091053) (lf 115455969452114) (lf 16980091053) (lf 16980091053)) (lf 8255283307) (lf 3408215)) (node (node (lf 990895282853224602) (lf 16643981396) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14765654212) (lf 7748515297854340235284) (lf 14765654212) (lf 14765654212)) (lf 13724936103172250681444) (lf 963877533110681628))) (node (node (node (lf 872488965) (lf 6715317487938654404632) (lf 872488965) (lf 872488965)) (node (lf 15570641062) (lf 990873288258060308) (lf 15570641062) (lf 15570641062)) (node (lf 16711884953) (lf 9002920932959310135346) (lf 16711884953) (lf 16711884953)) (lf 2056431)) (node (node (lf 5301985295) (lf 8043744272225569259548) (lf 5301985295) (lf 5301985295)) (node (lf 65424767508531) (lf 882808887433527356) (lf 65424767508531) (lf 65424767508531)) (lf 1876069) (lf 3457327)) (node (node (lf 31337759285257) (lf 8043645207327418089526) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624304800) (lf 882780298318807048) (lf 106115624304800) (lf 106115624304800)) (lf 1639378441399517284) (lf 3514795)) (node (node (lf 1564823) (lf 127556167467103) (lf 1564823) (lf 1564823)) (node (lf 1513271052884099088) (lf 882796790993436708) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16712130743) (lf 13087719478))) (node (node (node (lf 4764803079) (lf 8043600154838469885976) (lf 4764803079) (lf 4764803079)) (node (lf 12617883818) (lf 115461539381284) (lf 12617883818) (lf 12617883818)) (node (lf 1810525) (lf 972888576092618808) (lf 1810525) (lf 1810525)) (lf 2105593)) (node (node (lf 5435957257) (lf 837765199745728558) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023593) (lf 909835989198389318) (lf 66524816023593) (lf 66524816023593)) (lf 7047274567) (lf 3440961)) (node (node (lf 7969714099905612644488) (lf 9150449853951027707962) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11953940565910645915652) (lf 1044909887320424456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 70926084186217) (lf 3375481)) (node (node (lf 1319057) (lf 972852292678778888) (lf 1319057) (lf 1319057)) (node (lf 981902380672499858) (lf 882808885621522468) (lf 981902380672499858) (lf 981902380672499858)) (lf 141303956283625) (lf 1135024766928781398))) (node (node (node (lf 9740061028098481635332) (lf 7896134288639582126104) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154452497) (lf 882810541465698342) (lf 3154452497) (lf 3154452497)) (node (lf 778331) (lf 7969903274725300846660) (lf 778331) (lf 778331)) (lf 3244301)) (node (node (lf 12013723795) (lf 12886310976) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 1044946171204460618) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13282160193960349040680) (lf 3195211)) (node (node (lf 8043618171440365453450) (lf 9298086860234290741312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519692063694914) (lf 909808493555646484) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7852679219) (lf 3473791)) (node (node (lf 88859811120682653817520134) (lf 12818251788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133264076821) (lf 1044946171204288548) (lf 51133264076821) (lf 51133264076821)) (lf 16846315739) (lf 6420223621556246741008)))) (node (node (node (node (lf 1204357) (lf 9297978747454954586128) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 860278798225293332) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108003719927611542) (lf 972870983906426922) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609606779068)) (node (node (lf 13624270987) (lf 9150404801462079504412) (lf 13624270987) (lf 13624270987)) (node (lf 16308986035) (lf 1044940128856637490) (lf 16308986035) (lf 16308986035)) (lf 1876163) (lf 3178789)) (node (node (lf 5838921751) (lf 1135043457082949752) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 1098997064119607384) (lf 532543) (lf 532543)) (lf 7181262891) (lf 3227993)) (node (node (lf 778273) (lf 136354072559706) (lf 778273) (lf 778273)) (node (lf 114912858300615) (lf 9002902902068126203924) (lf 114912858300615) (lf 114912858300615)) (lf 16712114419) (lf 107214062059566))) (node (node (node (lf 1409392645) (lf 8855139800492854706200) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 1098983322371915796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961242) (lf 9003001997752602951730) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1958079)) (node (node (lf 13892722831) (lf 11544100904) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 909834889686761540) (lf 100617327796375) (lf 100617327796375)) (lf 7047258149) (lf 3359031)) (node (node (lf 48932092846089) (lf 131953610063926) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 74770549080072) (lf 581699) (lf 581699)) (lf 16175194347) (lf 3309929)) (node (node (lf 2214830097) (lf 860268901815189512) (lf 2214830097) (lf 2214830097)) (node (lf 14027448465) (lf 1044928579017981988) (lf 14027448465) (lf 14027448465)) (lf 16577650871) (lf 13087801408))) (node (node (node (lf 11208302727) (lf 9150422813661565763608) (lf 11208302727) (lf 11208302727)) (node (lf 1540269) (lf 120959097602084) (lf 1540269) (lf 1540269)) (node (lf 68725718556701) (lf 1098993765584617528) (lf 68725718556701) (lf 68725718556701)) (lf 2105537)) (node (node (lf 114358941237384) (lf 1080959579624177710) (lf 114358941237384) (lf 114358941237384)) (node (lf 11511308769138242289688) (lf 972886377539240006) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16577798375) (lf 3178821)) (node (node (lf 972865490711117960) (lf 7896134307331279798330) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12027736550504854511682) (lf 3758391308) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7584194641) (lf 3539321)) (node (node (lf 352291) (lf 105012488142856) (lf 352291) (lf 352291)) (node (lf 51133264076883) (lf 972880879511109668) (lf 51133264076883) (lf 51133264076883)) (lf 1153058410315284696) (lf 6862873421732043227152))) (node (node (node (lf 84122371432581) (lf 8043744270026546003992) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583686673) (lf 909818390569893926) (lf 7583686673) (lf 7583686673)) (node (lf 14832836769) (lf 972885278900027460) (lf 14832836769) (lf 14832836769)) (lf 3293461)) (node (node (lf 7748434236364146507923) (lf 981890283426496576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 945870277333106768) (lf 68723570860061) (lf 68723570860061)) (lf 136904835915945) (lf 3457359)) (node (node (lf 51131384569869) (lf 8043744292016778559552) (lf 51131384569869) (lf 51131384569869)) (node (lf 14698537163) (lf 1098959680723779604) (lf 14698537163) (lf 14698537163)) (lf 16577896691) (lf 107213927612432)) (node (node (lf 100616656707719) (lf 107758515421196) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045637) (lf 1044953867785797668) (lf 64327672045637) (lf 64327672045637)) (lf 2072701) (lf 783720902826508304)))) (node (node (node (node (lf 1204359) (lf 8855301925681393827856) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 882810540257738772) (lf 31338833158153) (lf 31338833158153)) (node (lf 66526426882073) (lf 1098976173398360114) (lf 66526426882073) (lf 66526426882073)) (lf 1007711)) (node (node (lf 1206973497100812292) (lf 7600923335263932383260) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16443220147) (lf 103360468844600) (lf 16443220147) (lf 16443220147)) (lf 1892547) (lf 3309861)) (node (node (lf 14429659287) (lf 131953073193006) (lf 14429659287) (lf 14429659287)) (node (lf 1581247) (lf 120953527591004) (lf 1581247) (lf 1581247)) (lf 16846250155) (lf 3490139)) (node (node (lf 86441664369572614215221262) (lf 963883575726997582) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1071971074416656582) (lf 8117513229723985657876) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16980549861) (lf 107215270019136))) (node (node (node (lf 4630683653) (lf 864785696656195608) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 12818251812) (lf 129204361732267) (lf 129204361732267)) (node (lf 138003407855819) (lf 936856480001851448) (lf 138003407855819) (lf 138003407855819)) (lf 8658067521)) (node (node (lf 7600842263877932630150) (lf 7084333443002902364200) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1107989974220062870) (lf 972885278027612228) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7852564549) (lf 3277113)) (node (node (lf 84628054252200188107210760) (lf 1080963973643927606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630403) (lf 1044909887320260616) (lf 1630403) (lf 1630403)) (lf 16040943823) (lf 3260781)) (node (node (lf 4362346513) (lf 860278797419986952) (lf 4362346513) (lf 4362346513)) (node (lf 16174948497) (lf 107756703383588) (lf 16174948497) (lf 16174948497)) (lf 66528306077753) (lf 14362894422))) (node (node (node (lf 11208417415) (lf 8855301930079440338968) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 12818677796) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810651) (lf 1098997064119550008) (lf 1810651) (lf 1810651)) (lf 3252619)) (node (node (lf 1204243) (lf 12215222326) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 108864469827654) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040911015) (lf 3293509)) (node (node (lf 3959644171) (lf 12885590080) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821735768159698950) (lf 1044926379994693644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1153054011731804368) (lf 3391869)) (node (node (lf 1466531) (lf 105013292728332) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 1098981670956531748) (lf 51132995625029) (lf 51132995625029)) (lf 8389615731) (lf 8855121781696298680336))) (node (node (node (lf 6198790635083801870468) (lf 819749700650844188) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583834129) (lf 990896932522786854) (lf 7583834129) (lf 7583834129)) (node (lf 120960776274080) (lf 9002984000946279481426) (lf 120960776274080) (lf 120960776274080)) (lf 3424537)) (node (node (lf 10182728842672787832836) (lf 1409108) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107373) (lf 1044949469739343952) (lf 12685107373) (lf 12685107373)) (lf 136905372803241) (lf 3260753)) (node (node (lf 85837127663781805736280076) (lf 117661569302606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027415749) (lf 7748434233061047418900) (lf 14027415749) (lf 14027415749)) (lf 16577880275) (lf 878307490654584856)) (node (node (lf 8486322024707362447522) (lf 111057050353676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102762974726248130400632852) (lf 120953527566372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329366077) (lf 94567664353296))))) (node (node (node (node (node (lf 90117) (lf 95667175669776) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 127556167467020) (lf 2751782949) (lf 2751782949)) (node (lf 119311441748119) (lf 936839987327336486) (lf 119311441748119) (lf 119311441748119)) (lf 114852675792889672121417788)) (node (node (lf 756688309946753156) (lf 94568469659676) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 32439284424723) (lf 1098969576328912934) (lf 32439284424723) (lf 32439284424723)) (lf 876647) (lf 3440925)) (node (node (lf 10537345173) (lf 113261241073742) (lf 10537345173) (lf 10537345173)) (node (lf 12953559197) (lf 990907373118521426) (lf 12953559197) (lf 12953559197)) (lf 1117024664621449384) (lf 3277139)) (node (node (lf 121508719730837) (lf 14362001492) (lf 121508719730837) (lf 121508719730837)) (node (lf 13960298692) (lf 1098959680723943444) (lf 13960298692) (lf 13960298692)) (lf 9224480056519836713138) (lf 94568940011548))) (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 936830092729516052) (lf 7046766601) (lf 7046766601)) (node (lf 16711885015) (lf 7969876243231931924530) (lf 16711885015) (lf 16711885015)) (lf 2105583)) (node (node (lf 1140973579) (lf 138548935098396) (lf 1140973579) (lf 1140973579)) (node (lf 16376021140) (lf 127556167467064) (lf 16376021140) (lf 16376021140)) (lf 1990851) (lf 3309863)) (node (node (lf 7896026202252887867526) (lf 9150422830154240180278) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575929) (lf 1099005860212703327) (lf 4362575929) (lf 4362575929)) (lf 13429788193594314408036) (lf 3293533)) (node (node (lf 1269911) (lf 9150566962934502342742) (lf 1269911) (lf 1269911)) (node (lf 184725470322766) (lf 9003056024455457079316) (lf 184725470322766) (lf 184725470322766)) (lf 7986667575) (lf 138550009159804))) (node (node (node (lf 107762072748165) (lf 95667712540696) (lf 107762072748165) (lf 107762072748165)) (node (lf 8633913990596238000266) (lf 111063492804644) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1126020867820241050) (lf 936857579513495608) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17249050865)) (node (node (lf 1140957193) (lf 113260972589096) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136297) (lf 107759388057668) (lf 66524279136297) (lf 66524279136297)) (lf 16443547845) (lf 3506491)) (node (node (lf 119307280490633) (lf 105565599039546) (lf 119307280490633) (lf 119307280490633)) (node (lf 1459212463387459588) (lf 882780298319167496) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8855513644349823500462) (lf 3277173)) (node (node (lf 12953329817) (lf 909801897895477256) (lf 12953329817) (lf 12953329817)) (node (lf 102157552558725185994768402) (lf 127550328602660) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 113643749955258445145505848) (lf 16913031292))) (node (node (node (lf 22541666230281) (lf 131951596797976) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 860285396503117862) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810589) (lf 9002893916859104002108) (lf 1810589) (lf 1810589)) (lf 3293449)) (node (node (lf 10403094675) (lf 12483657786) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 972888576562495562) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1908841) (lf 3293511)) (node (node (lf 14698127515) (lf 138551351017536) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575395639430) (lf 127550328602636) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140753663492304) (lf 3383707)) (node (node (lf 1315106069256880132) (lf 91265840758796) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327135158293) (lf 972886377069330468) (lf 64327135158293) (lf 64327135158293)) (lf 16980599019) (lf 7084252365015470014480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100065222246416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 134148203995148) (lf 2751782921) (lf 2751782921)) (node (lf 972895731106496662) (lf 8560199068592405823526) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153060609606975708)) (node (node (lf 5033271307) (lf 95667980976156) (lf 5033271307) (lf 5033271307)) (node (lf 12550856883) (lf 1044940128319766570) (lf 12550856883) (lf 12550856883)) (lf 1892581) (lf 3440927)) (node (node (lf 1237015) (lf 138550008840276) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 990910671653404760) (lf 16980091037) (lf 16980091037)) (lf 7315742795) (lf 3539287)) (node (node (lf 990895282651873428) (lf 119861129461846) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1695823) (lf 7969876226739257507860) (lf 1695823) (lf 1695823)) (lf 13724918087124272316500) (lf 1116999920441557020))) (node (node (node (lf 1409359877) (lf 6862891440528599253016) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580040) (lf 1044916484390510612) (lf 127554691580040) (lf 127554691580040)) (node (lf 136354006220952) (lf 9002947954557074407474) (lf 136354006220952) (lf 136354006220952)) (lf 2056383)) (node (node (lf 9731956875) (lf 8855419025868775440412) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 990895278490615868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315726437) (lf 3211569)) (node (node (lf 48929945329673) (lf 8855301946572114755638) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151776) (lf 1098953083653816328) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1639378441600868452) (lf 3162467)) (node (node (lf 1564815) (lf 12818677855) (lf 1564815) (lf 1564815)) (node (lf 1712335) (lf 909818389160312868) (lf 1712335) (lf 1712335)) (lf 16577880279) (lf 107214598209590))) (node (node (node (lf 4765048839) (lf 8855256894083166552088) (lf 4765048839) (lf 4765048839)) (node (lf 1417386) (lf 115455096930340) (lf 1417386) (lf 1417386)) (node (lf 68725718605909) (lf 1044946171204288568) (lf 68725718605909) (lf 68725718605909)) (lf 17249018049)) (node (node (lf 114908697059465) (lf 864786797510000686) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524816023577) (lf 909835982755938374) (lf 66524816023577) (lf 66524816023577)) (lf 7047274535) (lf 3506497)) (node (node (lf 972865490711134356) (lf 119859250413626) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15369543813) (lf 7969876220142187741192) (lf 15369543813) (lf 15369543813)) (lf 62129722695761) (lf 3408249)) (node (node (lf 1581217) (lf 990866691188293640) (lf 1581217) (lf 1581217)) (node (lf 1089988771729391762) (lf 909830483788398628) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 136905641238745) (lf 1135043458626453624))) (node (node (node (lf 9740061028098951421956) (lf 9298086838244058185752) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7583686697) (lf 882796792805621798) (lf 7583686697) (lf 7583686697)) (node (lf 778327) (lf 7969939303522319876164) (lf 778327) (lf 778327)) (lf 3293453)) (node (node (lf 12013756563) (lf 927847087897952320) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 111063493083210) (lf 1548349) (lf 1548349)) (lf 13282196222757368004648) (lf 3244363)) (node (node (lf 1286173) (lf 1080969471202066496) (lf 1286173) (lf 1286173)) (node (lf 12175256455500754599946) (lf 972858889278357524) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986896979) (lf 3506559)) (node (node (lf 100617059377319) (lf 6375800844) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327403610181) (lf 1044949469739221028) (lf 64327403610181) (lf 64327403610181)) (lf 16846315707) (lf 7084306408210998558736)))) (node (node (node (node (lf 1335429) (lf 102264245534736) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 747678908379611156) (lf 3825541157) (lf 3825541157)) (node (lf 1777753) (lf 1044928579018096682) (lf 1777753) (lf 1777753)) (lf 1139548161054572732)) (node (node (lf 11476885643) (lf 102265050841116) (lf 11476885643) (lf 11476885643)) (node (lf 16308920467) (lf 1098976173398417458) (lf 16308920467) (lf 16308920467)) (lf 1876131) (lf 3195173)) (node (node (lf 10268893331) (lf 105564793733166) (lf 10268893331) (lf 10268893331)) (node (lf 516155) (lf 1044956072647655516) (lf 516155) (lf 516155)) (lf 16040943819) (lf 3277145)) (node (node (lf 221207) (lf 138553095848026) (lf 221207) (lf 221207)) (node (lf 131405666967751) (lf 9002920916466635718676) (lf 131405666967751) (lf 131405666967751)) (lf 16980549875) (lf 100067102187574))) (node (node (node (lf 2483134469) (lf 9150287705672744402968) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 105014500835364) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733439179) (lf 9003056040948131495986) (lf 121510733439179) (lf 121510733439179)) (lf 1153058960071049406)) (node (node (lf 11745222795) (lf 94569274966056) (lf 11745222795) (lf 11745222795)) (node (lf 855784546461073558) (lf 909834883244310596) (lf 855784546461073558) (lf 855784546461073558)) (lf 7852630117) (lf 3424567)) (node (node (lf 84626873552489231146975240) (lf 136351656640566) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 614467) (lf 846751500763168776) (lf 614467) (lf 614467)) (lf 16175194343) (lf 3178861)) (node (node (lf 4362346525) (lf 666607518017028104) (lf 4362346525) (lf 4362346525)) (node (lf 132505178595473) (lf 972875381952888868) (lf 132505178595473) (lf 132505178595473)) (lf 2039929) (lf 1116999922857476160))) (node (node (node (lf 13355786375) (lf 9297996766251510611992) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 120952655151140) (lf 1433647) (lf 1433647)) (node (lf 1567320846287716436) (lf 990910671452045368) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3162371)) (node (node (lf 114359947894926) (lf 1116988376643207214) (lf 114359947894926) (lf 114359947894926)) (node (lf 1531963) (lf 990900776048754758) (lf 1531963) (lf 1531963)) (lf 15638257863) (lf 3195205)) (node (node (lf 1269787) (lf 1135009369000935482) (lf 1269787) (lf 1269787)) (node (lf 12027664488512300269574) (lf 103358119837708) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7584161873) (lf 3187075)) (node (node (lf 417827) (lf 74774039224328) (lf 417827) (lf 417827)) (node (lf 48933972369477) (lf 990895278289027108) (lf 48933972369477) (lf 48933972369477)) (lf 1121531563521933528) (lf 7084234350616960499728))) (node (node (node (lf 92918464454789) (lf 9150666008041444212760) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362412049) (lf 936853736994242598) (lf 4362412049) (lf 4362412049)) (node (lf 17248755921) (lf 9002983993249698086980) (lf 17248755921) (lf 17248755921)) (lf 3326229)) (node (node (lf 1220629) (lf 1080969475228827712) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 972891875097378896) (lf 68723839311901) (lf 68723839311901)) (lf 136905372803301) (lf 3178833)) (node (node (lf 85835946946058649289785356) (lf 9150666030031676768320) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15772278987) (lf 9002758786880050085908) (lf 15772278987) (lf 15772278987)) (lf 16846332147) (lf 13087408144)) (node (node (lf 127005875314855) (lf 108864469516300) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995510293) (lf 118754504278052) (lf 51132995510293) (lf 51132995510293)) (lf 68727732084845) (lf 837764098355052560)))) (node (node (node (node (lf 1335431) (lf 9150449830861283524624) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 882786897200971796) (lf 57728185999397) (lf 57728185999397)) (node (lf 66526426865689) (lf 7231970451485188653106) (lf 66526426865689) (lf 66526426865689)) (lf 974943)) (node (node (lf 1206980094371930122) (lf 864776895999770652) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 16443138197) (lf 107764957872184) (lf 16443138197) (lf 16443138197)) (lf 1892515) (lf 3326245)) (node (node (lf 12282159251) (lf 136351119769646) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 1098999263142862940) (lf 1564859) (lf 1564859)) (lf 15772246187) (lf 3539291)) (node (node (lf 1319067) (lf 1080977167783460942) (lf 1319067) (lf 1319067)) (node (lf 1071971074416656526) (lf 9002956945263654748180) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1135043461982863588) (lf 1409187))) (node (node (node (lf 4630814725) (lf 11543969816) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498123) (lf 107764957872164) (lf 129204227498123) (lf 129204227498123)) (node (lf 120410684874907) (lf 945863679390810168) (lf 120410684874907) (lf 120410684874907)) (lf 8658034801)) (node (node (lf 1187857) (lf 95668786282536) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 990899676537126980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852564517) (lf 3309881)) (node (node (lf 84628054252200188107194376) (lf 1116992771199762486) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1663171) (lf 74774038741000) (lf 1663171) (lf 1663171)) (lf 16040943791) (lf 3309933)) (node (node (lf 10805813401) (lf 105012487716872) (lf 10805813401) (lf 10805813401)) (node (lf 16174948497) (lf 108856349229092) (lf 16174948497) (lf 16174948497)) (lf 66528305946681) (lf 14631067738))) (node (node (node (lf 13355901063) (lf 9298023787849274884120) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 7248535588) (lf 131403384971431) (lf 131403384971431)) (node (lf 16980353243) (lf 127550597431352) (lf 16980353243) (lf 16980353243)) (lf 3285391)) (node (node (lf 3422724115) (lf 100067101540406) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 108858899685446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577781959) (lf 3342661)) (node (node (lf 6107389979) (lf 117660629778496) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 1098976173398310924) (lf 127008023109831) (lf 127008023109831)) (lf 140753663541480) (lf 3416479)) (node (node (lf 1315073083908046852) (lf 81370235961356) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 64327672045651) (lf 909834881834975268) (lf 64327672045651) (lf 64327672045651)) (lf 8389615707) (lf 9150269686876188377104))) (node (node (node (lf 684626317392527492) (lf 837764099160358940) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1369129474180055056) (lf 990883183862710310) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 140752254075040) (lf 9003002015344788996178) (lf 140752254075040) (lf 140752254075040)) (lf 3490073)) (node (node (lf 10182981044251920580612) (lf 14362706006) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685107357) (lf 114362027966544) (lf 12685107357) (lf 12685107357)) (lf 1117024664621465828) (lf 3293521)) (node (node (lf 103914386186389) (lf 119860592590926) (lf 103914386186389) (lf 103914386186389)) (node (lf 14832771275) (lf 9002812830075578630164) (lf 14832771275) (lf 14832771275)) (lf 16577880243) (lf 13087473688)) (node (node (lf 8486285992611741450374) (lf 114355585286156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48934106587207) (lf 127550597431332) (lf 48934106587207) (lf 48934106587207)) (lf 68727329235005) (lf 1080958478233501712))))) (node (node (node (node (node (lf 155653) (lf 8855220860888101011472) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 127550328922124) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311441649815) (lf 972868784883171366) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245757)) (node (node (lf 1138699) (lf 981879287236476956) (lf 1138699) (lf 1138699)) (node (lf 63225878470707) (lf 882810541734133802) (lf 63225878470707) (lf 63225878470707)) (lf 942183) (lf 3490077)) (node (node (lf 10268876933) (lf 981897980007891022) (lf 10268876933) (lf 10268876933)) (node (lf 16980123837) (lf 1044950575089516626) (lf 16980123837) (lf 16980123837)) (lf 1925227) (lf 3391829)) (node (node (lf 846764701413228692) (lf 14630469716) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14765654218) (lf 7231970434992514236436) (lf 14765654218) (lf 14765654218)) (lf 2007157) (lf 107213927710748))) (node (node (node (lf 7158066364012550996100) (lf 136349106503696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 945837291984273428) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564384921) (lf 9002893911361545863218) (lf 14564384921) (lf 14564384921)) (lf 2105535)) (node (node (lf 1140973575) (lf 7896134290838605381660) (lf 1140973575) (lf 1140973575)) (node (lf 16376103060) (lf 7248535608) (lf 16376103060) (lf 16376103060)) (lf 1990819) (lf 3162411)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (node (lf 8657575993) (lf 134148204101727) (lf 8657575993) (lf 8657575993)) (lf 1639371844329750628) (lf 3342685)) (node (node (lf 1269903) (lf 9298140915524447191126) (lf 1269903) (lf 1269903)) (node (lf 184723389923344) (lf 1098959680724369428) (lf 184723389923344) (lf 184723389923344)) (lf 16712130803) (lf 138551552737404))) (node (node (node (lf 1105927) (lf 6863008534118911098904) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 111057050353700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1126020867820175514) (lf 972886377069330488) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105597)) (node (node (lf 44531361882121) (lf 11274977320) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 1098986074036666436) (lf 66524279136281) (lf 66524279136281)) (lf 134155989721284) (lf 3350935)) (node (node (lf 119307817394313) (lf 7600923351756606799930) (lf 119307817394313) (lf 119307817394313)) (node (lf 1459221259480481796) (lf 936823494652919816) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1974385) (lf 3309941)) (node (node (lf 1319065) (lf 936823495659749384) (lf 1319065) (lf 1319065)) (node (lf 102158438020456222074355730) (lf 7248216100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 136905775554793) (lf 117660831105108))) (node (node (node (lf 79790579942186610048679940) (lf 136349643374616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664227982) (lf 105014500982822) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353181) (lf 9002956967253887303740) (lf 16980353181) (lf 16980353181)) (lf 3326217)) (node (node (lf 12013707411) (lf 102266124795962) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 990902975072010314) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13282196226605860044900) (lf 3342663)) (node (node (lf 12550627467) (lf 927847081992372288) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 7248216076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1990771) (lf 3408255)) (node (node (lf 1368103) (lf 105014769303564) (lf 1368103) (lf 1368103)) (node (lf 51133264076869) (lf 945866977925742628) (lf 51133264076869) (lf 51133264076869)) (lf 16980599003) (lf 85771570872336)))) (node (node (node (node (lf 1106053) (lf 819734302656217104) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 105013292859412) (lf 7046766631) (lf 7046766631)) (node (lf 1108004270019068054) (lf 1044926380263669798) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153060609606975676)) (node (node (lf 5033517067) (lf 8043564128240474112028) (lf 5033517067) (lf 5033517067)) (node (lf 12282388627) (lf 93465736896554) (lf 12282388627) (lf 12282388627)) (lf 1925349) (lf 3490079)) (node (node (lf 3691192343) (lf 1117024660526923888) (lf 3691192343) (lf 3691192343)) (node (lf 9298023808194401632412) (lf 1044953867785855064) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7315742763) (lf 3178841)) (node (node (lf 990895282853224596) (lf 131955757547606) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 44535523139655) (lf 8117450179329202356244) (lf 44535523139655) (lf 44535523139655)) (lf 13724936101522781798484) (lf 13087604776))) (node (node (node (lf 2483101701) (lf 7084252369413516525592) (lf 2483101701) (lf 2483101701)) (node (lf 15570641032) (lf 105013293449236) (lf 15570641032) (lf 15570641032)) (node (lf 1794139) (lf 9002956961756329164850) (lf 1794139) (lf 1794139)) (lf 2023663)) (node (node (lf 9731956871) (lf 783720904437121064) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1044940129527726140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7852597349) (lf 3244337)) (node (node (lf 48932092846101) (lf 9298023804341949300790) (lf 48932092846101) (lf 48932092846101)) (node (lf 140750441922720) (lf 9002677715489687502856) (lf 140750441922720) (lf 140750441922720)) (lf 1957999) (lf 3178857)) (node (node (lf 855771900466610318) (lf 105012487356424) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16174948559) (lf 1044926379994693668) (lf 16174948559) (lf 16174948559)) (lf 16577880247) (lf 1116999922186387510))) (node (node (node (lf 9597689991) (lf 7084387477402337886232) (lf 9597689991) (lf 9597689991)) (node (lf 12617883818) (lf 118760074313764) (lf 12617883818) (lf 12617883818)) (node (lf 51133398294557) (lf 972891874627551288) (lf 51133398294557) (lf 51133398294557)) (lf 2105585)) (node (node (lf 114909770817673) (lf 11678351406) (lf 114909770817673) (lf 114909770817673)) (node (lf 11511056563710617518104) (lf 936857580520210502) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 6912794663) (lf 3522881)) (node (node (lf 972861642219094152) (lf 131953878499386) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125357547602052) (lf 1098959680723648524) (lf 125357547602052) (lf 125357547602052)) (lf 7584194665) (lf 3449251)) (node (node (lf 303139) (lf 1044940126038065160) (lf 303139) (lf 303139)) (node (lf 1089990970752647314) (lf 936852081955274788) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141303956185305) (lf 5756068777307456864272))) (node (node (node (lf 92918464454791) (lf 1080947480969510936) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362461201) (lf 891817740720455718) (lf 4362461201) (lf 4362461201)) (node (lf 778319) (lf 9002956971651933814852) (lf 778319) (lf 778319)) (lf 3326221)) (node (node (lf 14161240211) (lf 105564659679296) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 111057922941002) (lf 35738222026781) (lf 35738222026781)) (lf 13282196226605860028456) (lf 3260747)) (node (node (lf 33537050976269) (lf 1116998268757901376) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328513094792527882) (lf 1044916484390027284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986896947) (lf 3539327)) (node (node (lf 96218610196615) (lf 103360468844556) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933972254741) (lf 114356457701412) (lf 48933972254741) (lf 48933972254741)) (lf 16846250203) (lf 92368640737296)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 81370236256276) (lf 2751766537) (lf 2751766537)) (node (lf 66526426882133) (lf 93465736577066) (lf 66526426882133) (lf 66526426882133)) (lf 1153060609204125884)) (node (node (lf 13624369291) (lf 837755298235498524) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1098983324385181746) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1925351) (lf 3227941)) (node (node (lf 10268893319) (lf 8855301942174068244526) (lf 10268893319) (lf 10268893319)) (node (lf 516151) (lf 1044956066809110620) (lf 516151) (lf 516151)) (lf 16040943787) (lf 3342681)) (node (node (lf 778267) (lf 136355548954736) (lf 778267) (lf 778267)) (node (lf 131405532717255) (lf 9002947938064399990804) (lf 131405532717255) (lf 131405532717255)) (lf 16980582645) (lf 107214598930486))) (node (node (node (lf 4630618117) (lf 9297861658262689251352) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 105014769303588) (lf 102816082665643) (lf 102816082665643)) (node (lf 138003542139091) (lf 1098976173398786098) (lf 138003542139091) (lf 138003542139091)) (lf 8658067577)) (node (node (lf 11745222791) (lf 1080958479844114472) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161190) (lf 936856481008582724) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7315693637) (lf 3522871)) (node (node (lf 84628054144109948558278664) (lf 927841584434233398) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 680003) (lf 882780298319003656) (lf 680003) (lf 680003)) (lf 16175194319) (lf 3195245)) (node (node (lf 2214797329) (lf 105012487553032) (lf 2214797329) (lf 2214797329)) (node (lf 1974481) (lf 1098976173398310948) (lf 1974481) (lf 1974481)) (lf 66528440295481) (lf 13826023502))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (node (lf 3154468903) (lf 127556167467044) (lf 3154468903) (lf 3154468903)) (node (lf 1567303803656110108) (lf 1044953867785797688) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3187075)) (node (node (lf 936836693155233928) (lf 1135002775152721966) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33539064487979) (lf 1044943978019749958) (lf 33539064487979) (lf 33539064487979)) (lf 15638257831) (lf 3227973)) (node (node (lf 3959660571) (lf 8043744288718243676218) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106338197510) (lf 118753161674764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507192074449) (lf 3219847)) (node (node (lf 1368227) (lf 1098983321566609416) (lf 1368227) (lf 1368227)) (node (lf 64327403610195) (lf 1044938474622779428) (lf 64327403610195) (lf 64327403610195)) (lf 1153058410315186392) (lf 83572547584016))) (node (node (node (lf 92919001325701) (lf 9298239960631389061144) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583834153) (lf 945860936248999974) (lf 7583834153) (lf 7583834153)) (node (lf 14564335777) (lf 1044942872938086468) (lf 14564335777) (lf 14564335777)) (lf 3375385)) (node (node (lf 15944596496389) (lf 1116998272247857216) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953559227) (lf 990906273606893648) (lf 12953559227) (lf 12953559227)) (lf 132506789388457) (lf 3211601)) (node (node (lf 85837127537679366701088780) (lf 9298276011418640646208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14698504331) (lf 9002776801278559600660) (lf 14698504331) (lf 14698504331)) (lf 16443662547) (lf 878287699444989976)) (node (node (lf 100617059360903) (lf 108858027065356) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045589) (lf 1098997064119549988) (lf 64327672045589) (lf 64327672045589)) (lf 70926889558125) (lf 864785696119324688)))) (node (node (node (node (lf 1597575) (lf 9298023783451228373008) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 891817739512496148) (lf 57727112224777) (lf 57727112224777)) (node (lf 1549304248486510676) (lf 7748479285549995622450) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 115457138689183988937637950)) (node (node (lf 1206980094170578948) (lf 113260167282716) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16443220117) (lf 107758515421240) (lf 16443220117) (lf 16443220117)) (lf 1990891) (lf 3162407)) (node (node (lf 14429642899) (lf 138550143057966) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 127556167499880) (lf 1564855) (lf 1564855)) (lf 1126030764498567338) (lf 3178845)) (node (node (lf 1319063) (lf 8043744299713359953998) (lf 1319063) (lf 1319063)) (node (lf 1071971074416623758) (lf 8117540251321749930004) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2023543) (lf 1597612))) (node (node (node (lf 10000343173) (lf 1080958478770372632) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 107758515421220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 138003407790235) (lf 972885277557686328) (lf 138003407790235) (lf 138003407790235)) (lf 8658034753)) (node (node (lf 1140973581) (lf 8855220874082240544808) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558553) (lf 1044942878508122180) (lf 35737953558553) (lf 35737953558553)) (lf 6778560549) (lf 3359035)) (node (node (lf 84122774184073) (lf 8043744286519220420662) (lf 84122774184073) (lf 84122774184073)) (node (lf 1728707) (lf 747672308692598792) (lf 1728707) (lf 1728707)) (lf 16040911055) (lf 3342701)) (node (node (lf 12953329821) (lf 882810539452432392) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 114354578456612) (lf 1728595) (lf 1728595)) (lf 70926621024313) (lf 14631329882))) (node (node (node (lf 13356032135) (lf 113259898847256) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 134153237332004) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853149) (lf 7305793462074738245692) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 5570207763) (lf 1116992774689718326) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 1098987168514957382) (lf 103916399648939) (lf 103916399648939)) (lf 16577781927) (lf 3162439)) (node (node (lf 10537361555) (lf 119859653066816) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575865442498) (lf 107756703383564) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 132507124957392) (lf 3506557)) (node (node (lf 1315106069458231330) (lf 12818087948) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 51132995624981) (lf 972885277557686308) (lf 51132995624981) (lf 51132995624981)) (lf 8389615675) (lf 9297843639466133225488))) (node (node (node (lf 756683911430455428) (lf 864785696924631068) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369155862459121680) (lf 1044940128051331110) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 140752254009504) (lf 9003002018643323879512) (lf 140752254009504) (lf 140752254009504)) (lf 3522841)) (node (node (lf 10182981046450943836164) (lf 16107536496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 114356457824336) (lf 16980091067) (lf 16980091067)) (lf 1080992019110461608) (lf 3342673)) (node (node (lf 121506572230805) (lf 131955220676686) (lf 121506572230805) (lf 121506572230805)) (node (lf 14832722117) (lf 882786895388934164) (lf 14832722117) (lf 14832722117)) (lf 16846315731) (lf 963859940656201752)) (node (node (lf 8486322021408760414342) (lf 115455096930316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 103367511432038939215151126) (lf 1099005860212703268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68726792364093) (lf 1116987275252531216))))) (node (node (node (node (node (lf 90119) (lf 6863008529720864587792) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 12818677772) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804116164807) (lf 1044926379994841126) (lf 135804116164807) (lf 135804116164807)) (lf 141304224719037)) (node (node (lf 1006739467) (lf 1080958479038808092) (lf 1006739467) (lf 1006739467)) (node (lf 11289920813158002606098) (lf 891817740988891178) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 942187) (lf 3522845)) (node (node (lf 10537312389) (lf 131952938975316) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 1044950569250971730) (lf 12684992669) (lf 12684992669)) (lf 7449976939) (lf 3359063)) (node (node (lf 990879889489084564) (lf 16107044948) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14765605060) (lf 7748479269057321205780) (lf 14765605060) (lf 14765605060)) (lf 68727597867093) (lf 13087506460))) (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (node (lf 11342758024) (lf 972858889748545556) (lf 11342758024) (lf 11342758024)) (node (lf 136903762043033) (lf 9002902918560800620594) (lf 136903762043033) (lf 136903762043033)) (lf 2056439)) (node (node (lf 5301739535) (lf 1134992876326518812) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 882810542942093372) (lf 1499191) (lf 1499191)) (lf 8929278100447367282850) (lf 3309867)) (node (node (lf 31337759301641) (lf 864791189650931766) (lf 31337759301641) (lf 31337759301641)) (node (lf 96718788228421268288241696) (lf 74770548883464) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1639378441600868458) (lf 3318163)) (node (node (lf 1237135) (lf 105014501302310) (lf 1237135) (lf 1237135)) (node (lf 1513271052884099088) (lf 91263223513124) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16712130775) (lf 878307492667850806))) (node (node (node (lf 2617319431) (lf 100065759117336) (lf 2617319431) (lf 2617319431)) (node (lf 12617883818) (lf 114355585286180) (lf 12617883818) (lf 12617883818)) (node (lf 1126020317460381850) (lf 1098987168514752568) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17249018097)) (node (node (lf 5435957261) (lf 131952670539816) (lf 5435957261) (lf 5435957261)) (node (lf 35737953443865) (lf 1098986069003329604) (lf 35737953443865) (lf 35737953443865)) (lf 1892455) (lf 3375425)) (node (node (lf 720660063086346376) (lf 864793388674187322) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953940565910645915652) (lf 972852292208754696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7584211053) (lf 3252619)) (node (node (lf 12953329809) (lf 945830694914506760) (lf 12953329809) (lf 12953329809)) (node (lf 1089990970954113218) (lf 134148203675684) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 136905775456473) (lf 1117010368419266646))) (node (node (node (lf 9740061023700435124228) (lf 927825091759816728) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362461225) (lf 860290894061338662) (lf 4362461225) (lf 4362461225)) (node (lf 16980353181) (lf 7969885260326791331908) (lf 16980353181) (lf 16980353181)) (lf 3178765)) (node (node (lf 14161191059) (lf 1135009372222488634) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 1044946177043005514) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 108807751488355205487820840) (lf 3162443)) (node (node (lf 14698373275) (lf 7896134310629814681664) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 972885277557686284) (lf 1663051) (lf 1663051)) (lf 7852679251) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 97862910623756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672078421) (lf 972888576092618788) (lf 64327672078421) (lf 64327672078421)) (lf 16980598971) (lf 774711504548462608)))) (node (node (node (node (lf 1138821) (lf 9150404794865009737744) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 81370236092436) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108004270018969750) (lf 9002812842170206535722) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9445872513900345000124)) (node (node (lf 11476787339) (lf 8855256896282189807644) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 882810542271004722) (lf 16308953267) (lf 16308953267)) (lf 1990885) (lf 3522847)) (node (node (lf 5838675991) (lf 1135039059036438640) (lf 5838675991) (lf 5838675991)) (node (lf 1564735) (lf 118754504335448) (lf 1564735) (lf 1564735)) (lf 8255266859) (lf 3211609)) (node (node (lf 270359) (lf 131956025983066) (lf 270359) (lf 270359)) (node (lf 100949364644900102929465358) (lf 9002893894868871446548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104933028083) (lf 95669055676462))) (node (node (node (lf 4630585349) (lf 7600761203478323494936) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 81371108990996) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 9002983983354093436978) (lf 51133398278219) (lf 51133398278219)) (lf 2023615)) (node (node (lf 11745239183) (lf 864785697729937448) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730988573316399126) (lf 891820484734795844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7047258181) (lf 3162419)) (node (node (lf 48930482233353) (lf 119858981978166) (lf 48930482233353) (lf 48930482233353)) (node (lf 565315) (lf 747672307484622856) (lf 565315) (lf 565315)) (lf 7584211023) (lf 3211625)) (node (node (lf 2214830105) (lf 74773166129160) (lf 2214830105) (lf 2214830105)) (node (lf 14027448465) (lf 91266713174052) (lf 14027448465) (lf 14027448465)) (lf 16577781975) (lf 12885450816))) (node (node (node (lf 10134560903) (lf 8855274908481676066840) (lf 10134560903) (lf 10134560903)) (node (lf 12617883818) (lf 118753631862820) (lf 12617883818) (lf 12617883818)) (node (lf 68725718605853) (lf 972892974139195448) (lf 68725718605853) (lf 68725718605853)) (lf 17248952513)) (node (node (lf 87970662170760) (lf 95669055029294) (lf 87970662170760) (lf 87970662170760)) (node (lf 11511308769138242404392) (lf 945864779774967878) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 16040927463) (lf 3547567)) (node (node (lf 972865490711134344) (lf 138550948364346) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1630279) (lf 91262015537164) (lf 1630279) (lf 1630279)) (lf 8657969261) (lf 3506553)) (node (node (lf 319523) (lf 1044909887320743944) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 945859281344233508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153058410315284712) (lf 6715299469142098378768))) (node (node (node (lf 92919001325703) (lf 1116976278525345816) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583834159) (lf 909832139229970470) (lf 7583834159) (lf 7583834159)) (node (lf 14832836817) (lf 8560262135479863541828) (lf 14832836817) (lf 14832836817)) (lf 3277077)) (node (node (lf 14161436819) (lf 963875884916981824) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 1098989367538212938) (lf 68723839311931) (lf 68723839311931)) (lf 136905372803303) (lf 3342667)) (node (node (lf 51129237020685) (lf 1135012667535818816) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 81371108507668) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7718199347) (lf 94568939913232)) (node (node (lf 127005338443943) (lf 107764957872140) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327403610133) (lf 972892974139195428) (lf 64327403610133) (lf 64327403610133)) (lf 16846119099) (lf 8855193839290336739344)))) (node (node (node (node (lf 1138823) (lf 864770298930003984) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 846758100181942292) (lf 7046766629) (lf 7046766629)) (node (lf 48934106603545) (lf 972875381952938034) (lf 48934106603545) (lf 48934106603545)) (lf 1056863)) (node (node (lf 13624500363) (lf 105563585773596) (lf 13624500363) (lf 13624500363)) (node (lf 12685041813) (lf 1098976173398679602) (lf 12685041813) (lf 12685041813)) (lf 1990887) (lf 3260709)) (node (node (lf 12282175639) (lf 11677630510) (lf 12282175639) (lf 12282175639)) (node (lf 516143) (lf 120959097733212) (lf 516143) (lf 516143)) (lf 16846250187) (lf 3391835)) (node (node (lf 778263) (lf 138554572243056) (lf 778263) (lf 778263)) (node (lf 113813078204559) (lf 7969939277134040809492) (lf 113813078204559) (lf 113813078204559)) (lf 16712114405) (lf 105564660326464))) (node (node (node (lf 2483200005) (lf 819749700382408728) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664843) (lf 105015306240036) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510733439131) (lf 891820483057057848) (lf 121510733439131) (lf 121510733439131)) (lf 8658067569)) (node (node (lf 13892968591) (lf 1135001675372658728) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220161174) (lf 945863680263340100) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7315693605) (lf 3178809)) (node (node (lf 84628054252200188107210772) (lf 7896134305132256542774) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1614019) (lf 972852292208590856) (lf 1614019) (lf 1614019)) (lf 16175194287) (lf 3244397)) (node (node (lf 4362346521) (lf 74773166325768) (lf 4362346521) (lf 4362346521)) (node (lf 1712273) (lf 103358120001572) (lf 1712273) (lf 1712273)) (lf 66528306077785) (lf 1597524))) (node (node (node (lf 13355835527) (lf 8043645190834743672856) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 127550328922148) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1567320846287716380) (lf 118754504278072) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3219847)) (node (node (lf 114359947894920) (lf 864791195556511798) (lf 114359947894920) (lf 114359947894920)) (node (lf 67624059232299) (lf 1044943972181205062) (lf 67624059232299) (lf 67624059232299)) (lf 16040911047) (lf 3260741)) (node (node (lf 6107144219) (lf 113262583201856) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504384708614) (lf 127550328438796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 141303419314385) (lf 3375485)) (node (node (lf 1400995) (lf 1098953083654496264) (lf 1400995) (lf 1400995)) (node (lf 48933972369429) (lf 103361341259812) (lf 48933972369429) (lf 48933972369429)) (lf 1153058410180968664) (lf 684626313834856464))) (node (node (node (lf 92919001391241) (lf 783720903631814684) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583637521) (lf 972882534013272102) (lf 7583637521) (lf 7583637521)) (node (lf 140752254075088) (lf 8117540285406610391122) (lf 140752254075088) (lf 140752254075088)) (lf 3408153)) (node (node (lf 46731190542357) (lf 1135012670757371968) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557187757) (lf 1044949475577888848) (lf 106115557187757) (lf 106115557187757)) (lf 136904835899561) (lf 3244369)) (node (node (lf 85837127663781805736280084) (lf 13825114190) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478159274122) (lf 7231925398996240449556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16443662515) (lf 878301993096364056)) (node (node (lf 6715398561535624495238) (lf 111063492804620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135043605) (lf 1044956066809085988) (lf 64327135043605) (lf 64327135043605)) (lf 68727329366109) (lf 11543904272)))) (node (node (node (node (lf 1204363) (lf 113259361976336) (lf 1204363) (lf 1204363)) (node (lf 3825541129) (lf 891794096455729172) (lf 3825541129) (lf 3825541129)) (node (lf 1549287205854937112) (lf 9002857882564526833714) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 2105595)) (node (node (lf 1206980094371930116) (lf 119857237147676) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12617924756) (lf 108864469516344) (lf 12617924756) (lf 12617924756)) (lf 1925315) (lf 3211559)) (node (node (lf 12282159239) (lf 7084387493895012302902) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 127550597431391) (lf 1564847) (lf 1564847)) (lf 68727060930667) (lf 3244381)) (node (node (lf 1319055) (lf 9298122896727891165262) (lf 1319055) (lf 1319055)) (node (lf 1712209) (lf 9002983966861419020308) (lf 1712209) (lf 1712209)) (lf 8121147479) (lf 11544059988))) (node (node (node (lf 13221568645) (lf 1116987275789402136) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 108864469516324) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1126020867820241098) (lf 107759387836472) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8657969217)) (node (node (lf 1140973577) (lf 105564391079976) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023607) (lf 1044942872669577284) (lf 66524816023607) (lf 66524816023607)) (lf 16443580645) (lf 3391803)) (node (node (lf 119307280507017) (lf 9150666024534118629430) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 7231871349203642138632) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 3285391)) (node (node (lf 1319069) (lf 882780300131205128) (lf 1319069) (lf 1319069)) (node (lf 50033618231379) (lf 118753161838628) (lf 50033618231379) (lf 50033618231379)) (lf 66527500640313) (lf 16107724912))) (node (node (node (lf 1122313) (lf 10201235480) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 134148203995172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980353243) (lf 7748515319844572790844) (lf 16980353243) (lf 16980353243)) (lf 3211529)) (node (node (lf 5570453523) (lf 1135007173199233078) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 936859779543466058) (lf 138001394393259) (lf 138001394393259)) (lf 15503777959) (lf 3227975)) (node (node (lf 10537361547) (lf 131954281152576) (lf 10537361547) (lf 10537361547)) (node (lf 963883583311200390) (lf 114354578456588) (lf 963883583311200390) (lf 963883583311200390)) (lf 140753663541456) (lf 3539325)) (node (node (lf 10773348921001831055364) (lf 6375637004) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327135158341) (lf 1044942872669356068) (lf 64327135158341) (lf 64327135158341)) (lf 8255135803) (lf 774704907478597648))) (node (node (node (lf 756688309476966532) (lf 11544002588) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369155863667081232) (lf 105014501408806) (lf 1369155863667081232) (lf 1369155863667081232)) (lf 140751985574048) (lf 3375389)) (node (node (lf 10268876947) (lf 16644407416) (lf 10268876947) (lf 10268876947)) (node (lf 139100906021037) (lf 1098992666073096272) (lf 139100906021037) (lf 139100906021037)) (lf 1117020816129425576) (lf 3162451)) (node (node (lf 103914654638229) (lf 136353267253326) (lf 103914654638229) (lf 103914654638229)) (node (lf 14832771269) (lf 945837291111645204) (lf 14832771269) (lf 14832771269)) (lf 16846315699) (lf 963877532842246168)) (node (node (lf 8486322024707295297670) (lf 118753631862796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311441748167) (lf 134148204101668) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658419804) (lf 1135001673762045968))))))
set_option maxRecDepth 524288 in
private def p18362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x336e66d83d507de0fac5c44cdb99b60f8c1ef8b8a99b72e5c1fb8c6a87970cf41e54cd9863e02bc2b1468783660bb40aa81768bbf1b3c343415b82b6177c1df843099af07040a3434d807e0d3266ac4d509fd31ce2998531094d31b65c78c7307ae31b2669c6210c4e182a1e5c581079533460af8184879703bc1e54ccf8676146c25342e586360b92666c19b0346051a663c0e70799331626c8cc380a207f226cc4dd09b218ca143c1d3050d33060dd814699730cf407383ca996b179c1724ca9867a0f2a331c7270cc5325619c84d306c107e60ea84d503f10b9e18d82e6990b146c04b824284cb0c7c13241bd863206f419444eb895e13aa62cc7e90fd609bc3f7453f84c214ee29f853b094d0d0e1978342846707440448232865b19441964b27818e03245934c578232103262ac035069105260cd81a30291314e18d85730aee0b8a1a4c4b506911b6639386d88ce31c9c33846738d8a19ca397c4df0e5d313e3288c4d83960caa624c0af01a5311631c8326982f071c1954c11865e12d41a24c05896600b42eb4ba98966325239bc1c90e6d1abe3288ba881af1d4c35740d181ae067c068480184d609d44004ba9839611fa0a8c21504162ea20a6c14d033a0542155c31505552efe29186d2970300bc1a246818eb61a025b0c119029d2d1e2f185e1094d1cde05780d483f707540fd472f83aa3212355c3190c960cb230ac3190659063605b86148317062c0cd818c83c312c40f0465f899a012c1ab465d9906019c32cc6930a471d5432f438d8a6e157a0f1c4a9071a31542608bbf187a073401d852303c5175e0e681e28a470e3462a86990cba1b642608c3d065e2efc01d872e871b0e345a38bbf043a2e043558c490952315c2858c830d2a196439b85d70a9a148a2ebc38d168e2efc10e8b810952175c62b8c830d2a196433486ab189232e462c8b610bee314c0458099018a32a22ebc38d168e30f45df821d039a2e043558c49066612a41a286d90cba1a640f045d38bae18842e94b81805a2efa355c38d168e32e462c84a90d560cbc5c046ab871a2d1c65c8c5909521aac5c0cc3d177e315c10e837d06f2314c62685f70a96320c2938aa1997e1a52355c72f0db2197434c86aa8a431484243858c8d570e345a384a90d562efa383c7070ec619d2397c4a906891aae10e8c828d4b17dc294465b8052031404c46558dba1b421c6cc57071a2efa242c49109160d821c6c6551972138c26284850a160e32242c65518922d8404b8c110a1a07342548485196a1a5232accb918b21cbc2498491177e311461e803f004a196c10b86548cb7159c2b48c4f01de305a32acbbf0caa2e0401b8cb918b2073425481e10d2e196c3a186950cb21cdc6228c3d18ae330432bc5f707ea163232ac72f0926124465c8c59177e311461e803f004a036462b81cd095212340728c170ad2331466386910d26195432b86af0d560a2416986a5182209146618aa11809330e65c8c590e5e2efc2498491188a30f401f802501ca305c0e685690952315c66386910caa039c6278cc307b6314c395833509961224285837d18912a86129803f15420964070854d028209f4665c0bb00f51a963528cc9845e092a352cbbf197231643978c45187a315c2498491007e00940728c1701b207342b484a9198e1a4432a86af05120b4c14382a70e561a940738c4f066a123424582431822143424484cb180a2d840ff808904a608c2663c42f16c1331610b8bbe885f07342174cc38d2a1a5c32c865b0e6e1d0c2c685f71983314c1bf837d189a31242a58cbb8a161492622cbbf00760cbc0e68cb918b212a4622803d170232ec6574c45977e00ec0e6872f197231642548493092200946228cbb8db2197434c8cba988b0cbc657834917020f7c0738c4e8e5f1cbc5df803316c11cbe3978c45177d32fe3a38736988b014460281cf0952081c0f0472f977e315c0288c05040e12a434986570e5e014c62284c9197b15342744cb98952130c5df8c3d065e00ec65c86990cba1b641a24cb9977e130c61e803b095232e265dc21703c132e610b8c82996f16c409082b68dcf1b9c3a986d0996b196439b8cb2890b2efc217c03303c50e3662b84c118aa12a42458085066610bc626854b071a1494646836c871b008400b838b071a0d84622442f98ae142c19984c318b212a424780850042007c1bf8c530bee121439986550dce0dbc216842f079a313a659c54d0a4932c637387530d21077e01a81d1097a077a09ec141027a06b2657c4b900720fdc1a44cad8976078a655c5b102421032337c73f0cdd32a61bf8c4c994f1b9c3a98666994b17142e48632994704e42e18ca18cf61ca43a74c9f8a6a157a2b1c53704c9020e18a810d0b420ab42e186b10ec61d22040c083001a0202295c5c70b9a18ca293c52b0902149a2aec55d0c46158a242c50b0a51038e24284ea81c3038c07081ac993b13045fd46158a820e6a131c31f04c5184e309861f0c291b8e39386e299371d4c37346dd8caa1b7264cc6dd0ea61cb264bc7530d4932562fc8528992704640d647038cb61c0a648c6570e5d323e2948c8d8dce1d4c399469f8eaa1a7a12fc31f04bd1a763a9869c99170cdc1a64c89823e046c0124c87822a044c012432b86320caa642c05d03f9320e0e681de9903189430f816105c931fe1e983e51731) (ReplayFast.packedGroup 6 0x339434a8cbf096e1492495c973058a24aa161c2bd11b90b065338a65150218ac312831d0c5e0c6453f860d0bf224b416082c310b625d46c1c1430ba136064f081ab03420c644dc80cf0186087c3f54d7f895632ca6bec089013935ee18d831f0a0a142c122809714dd35e616a850d046535b66b68a688cd319a434a4d77808233f2156c4c900920ab26b6c4c1035206846b64d75899213aa6b9c3ff197135c60208c8a9adf130c1a64d6d991635ac02081469ad713041a64d698aea331a0fbc31d063e01440fb4d4b8832352a346c3130bba1a326b3c6b10d8d35960eb81d504c115fe32787288af715fc2bd40f1852603c42ba82a29a37009466f8d1a9ac700dc0ed4d618c9a07241dd847c9abf098c132823903de129a6aec1c5023211ec310840e9ab707241dd864d08fd0ca60e183289ab300b410c84bb1aaf01a432c8c829aab19242e84d538c9235326a8c1c5188b19146224d4f82aa0b662ee82d89a4b072c6924d4d837e11ea0e3c1c70d55352e087859f07f9352635986c09a8f12f41a34b499692088c10a8bc296932d2410b8b3099133224012828d056d3516162810d0b4207a26a1c6511a75350609084109a7f167c2e041bd860606f269ecce9022e0a5c0a54d3b838e185269cc00f002e01fa69bc44f06dd34d627a855c9a67117423e46898a8202dc1ce45038482023c06945018a02122c2814683816a07d4132413382aa0c4c0d8868302e602f406186890cf204ca341c6830cfe19e432980bf0265073e02381ce9a53150469442bb834e0aea698c5190485348669081769a5f00f403d4d2d8232103a695ccdf04c934a605b8264831b063464287549a470dc46914d278222168c3934d258ca211f2691c61f0c4611140d2839a82f31d7c0bc4d218d0a1b0a68fc6790d1134763af86009a3708dc131443182ae10c268cc1eb04c2097c3168d17834e0ae268ac4df00ba0d8a0acc09d02b2022416d4755816e1d52689cc910da5344625f8c8a9a1f025c1204d0d807a01340124d0b82c611740c44cff8d0a1b2a679ccf3068d31b63228c6c82bf055467f415d82ba057c0124cff85e233fa39ec66d0e7934262d586328af715ec3194d0799221a4a682c0350139340e2f2845b0c2134060aa8cff8bba0b6a67ec4c3191533ee326804e96c310945b0473599221cd267cc64508c21da267bc05f01a933d625e803b0682320c679c69b0db533c61da838c99df071423d4139864e19ec09c4ced99120ae2675c0770382033a674c117056d0e3e297838e99cf0ddc1c1475f8bbe1d7a662c1c901620352661c245049532b608b82b898db06fc232847c988b118423e404f837e013a09dc67902752e066728801954214a23b6c0f702ed19f609a867d0e350e3e053838e8ed712fc27f476983920edc23e47678d0219da33dc67b0d951d8e0ab85db0eb70efc21847598a6e098a3aac54104c51d4e26a8cc28e8f1c0c36b432d86320cb23a0c0111951013e231847c809b013402781ac8e53070c30a472783321caa38cc53704c1097618f825c8a7f0c7c29f46cf83aa3312352ccdb18d9020e16280828caf12cc32b43c189661a920adc46902b50db613b880086af0c446224349865e0d221a8c32f170108c601b8cac83c307340f041db839a076a0e8c1d104610cce1988350855b0cc41ab41e9862a0ab20e7c1cf03d1079e0e781e6855f0ccc1b64289862a0aba12bc31704ad07760e681dc83a7074c144432786220c9a1a2c32f06890d06197834086a70cc41a9435586620d521acc33106b10cd619a83c0878b0cd41e243c3866a0f0a1c7c46d071d1a2e367868a8d9b1b3c36646b58d9e1ad233ec6cf0cf9066639481988d0b1ca434246c58e521c6233dc7290cf51a6e362869a8cdb1b1433646658d8a1992391c7270e451bee39386fa8cd71c9c33546f18e821bc2354c7410d511d0e3ad87588e2f1d6c38b47058eb61c1235fc75b0d7d1a363b1868c8ca71d8c32946bd8ec61af2358c7630d611cfe39f87428e431cfc39047138e7e1c4a35cc73f0d711c7e3a3871e8def1d1c37b46eb8e8e1baa356c7470d5919a63a386688e1f1d5438746f58eaa1bd2244c7530911002e3a9800a8dff1d4c37f461d8ed218723b2c76d0c391d863b2861c8e571dac30e468f8ece1872346c7610c391226395848883331a340cc468b8d1e0662344c68b0331194e34481988017194c00542d986260b6216dc31305b510c6234843087fb11ac1fe436b86660daa1b7c33306dd0da6199836898ff0fb463f434d866e0d32196c1cb0659330e0ea8cc2999f075c6674cb5863632d2663c33d198d32be1978cae99cb12dc217448580a6121232fc3310cbd158e18f8562996f13046454261863e098211ec1d7047909060eb8240847f075c11f437786760dda15ac31d05690ae618e82b885770c7415d43c7867a0f1a174c31b05d10b8e18d82e283fb07540fe41ff83aa07fa121c1d704850f3e19e83ce87930cf41e441f783aa07da1b1c33906c50ace18e82b2856f0c7415b429583b20a52122c1d704890d9619c836486c30ce41b0435d86720d721afc33906bd0f3619e83cc86530c641944c8583ae32123a6c31d196d19e63a6867899c700e41a346b38e9a1aca670c5370ab5137626e84d50b9d0976319825d0359337e05a80b300490d1e197834699bb0c742d48117056d)) (q (ReplayFast.packedGroup 6 0x7fc02281f90402320c34c86630db2019c1a880c313dd287618e808d063e13540ff800d196d0b5606c808d063a0c7c26a81ff008a00340fc8201044a26d465b8a3b097219bc1a286db0cca27cc03340d9863a023418f84d503fe003465b8a1d011a2a6c562829b151e0a74553832304a20c6c18c80d911c20b545424a1d943a12f418e808d063e07e4112866f0402276250ec31d011a0c7c0fc82250cde13540ff8045040226d44f980670cca1b6c1a884b514b119be01d802f1369198649282c512c10a7e2e584fa81b70c7418f81f9044a08041e08a3f136a283452e802f025212fc39f86610cde036c07d83f307da0f845288a4d1492172c0ac8575053d036e06d80dd146e05645244a11950a162455849f3818627724f4c02f068e2efc03349d985a2320a315c2c50596235a2fac9d90bea27ca11fc06700d601240948a1c847b2a7c4f480490c55036618d831d063e08fc06c823c93c322b413688ae89cf324427349b9807a050c03d49a7821e34fc4b9cca1026d1cfe02480688caf00dc09482191aad18ae06180668c1315d465c45f5809217ce09480688b1b022404c458b992213a22c4c31b063e160628d80970489078601681e0805700b40158a0c853f0a7c304859a8ad31f3c15f87d287830c7418f82cf89be01740ff40d9892a005c0ff408d94fe27846bc8a33096e036453c808d1422339434a8cbf0a520f042fe8a67053a2a0206cc0d914e628cc1678a6906fa29fc53789e1096e35e40198ce501160cce34886990d2a326c3358cbf055e02641d08524859f28cc142c4bd007615a206cc0d914660dfc1bd8a6914fe278453784bd007635e4672808b0d321a543358cbf013209e429240f981160a12072ccf30bad038e2648332811b03940468a8107ea0fdc53c8a6901c60dfc53940e381ca023454083f714d229fc6bc83f514f225cc34c866b0b0229f434a8cbf146612ec2a58524811b03941678a33006e038c0468a7907e629a4261834d0bea1a6433885f301f1023604684a9098629a44b986990db228cc01b83448a230ffc1b1c05306c50236532858b12e61a4c6488691193603940798a3306360c7c2c48a6907c229d42ba8159053e1824315859b14fa16cc10d8d7514da0ffc1e38ca9085a10cc00f801914de0d8c24a824514c20234288836e8b1325cc34c866b0b11162e4b986990cd6039453b83ed14d2130c2c4c9e1069a26e41be837f14de29cc045865a8257022c04e40e381ca03cc5328129137235bc53483f307c229e453a80e302b20a7a071c0d905960b1c07282cf146625cc30486910d26163406b8c9114fa162c25880e281cb0b3c519803701b20c744b986990d2e19c439f80fb025603945408a65057a0b2c49d85970b11162e06c829914ca298c15e828681cb0364072858b059629922c4c657137204ac519803712e61a6436c834d0b11195e5198037059e195c4b9412b825628ca4b9ca33006e04ac2eb46578d3219c407d812914c917d64dc8a33042a358a2b4c5d705a31a6436c8344850b1a64335809c81b3299451980d914fa086c318862506320a14168855b11810b462a68a7e850b08a406cca3301b204ae25b8a7e81b303640958a33006e175c34a8cbf14fe35e4294412b8ad22a0451980d9006e175c34c8671059e17c409580fd0bea0c6c18e8319128e249c178828514ce0a64531412b8ad22a0451980d9006e175c34b86b90d3219c4167865714ee04ac16880f88caf03642b48a810c5629a425f8a33006e175c34b86b90d3219ac18d831f0b96166c645849d001e09144f082d11afa2982315c4bf07da0f8453b8a750b9615d42cd458d897e06a431881ab0c5e04940958a770b96166c2ba8a7507c229a42158c8b06fe0df4208800d07363252095c12b07da26e46b58a6885a312fc06c8a3301ee29942c68a7707ae0fb453a8a690aea166c2d982d1043235ac4dc458d81b212fc2e5859b0aea29d41f08a69069a16322fac569150228cc06c80370bae1a64338869101ae0b3c18c80fb01fa27840b68a6705322994531812d050e29dc16285cb12d917ce0b789e08ad328cc06c80370bae1a5c39f80e50ad229e432b8a7e8ad328cc06c80370bae1a6436c866b195e160453440e58ad20394531458186fe0df44f08a7314de35ac045865b13710b3e06e80db14ea298c0acc31b063a03be07785810529039618d831d0aca159c14a80ef14e903664f08a1101ca18ac1838a7f1af228cc14e8a8109760a5c5318a6505d6269c187803319ca2e0434886990d2e1a542fa85f70be6035c33586b9197e29e42928cc90b1a084c2a3855114e6056401e80d882b316ec2378a7681b315a416882cf024a0aa4084876101b21afc0e98d0102b118ae5088a7f1466039414e8a81097618ac5c089e08c570a74540831b063217c42fb830d030629e22c6ca65044e36022c4c34714d10b060208cb681cb25cc531831b063a039414a858114ea1594519829b150212ec5328a670c56189418c8a7f0c1a17e449682c10d2e1cfc2c4858d058a0f7c6b6885a858329fc5198a81097630140ee82c113712e066bc8b81146535e62868d7b14c125ce5198a7f096e299410981dd0d22325c53f8a6714660c6c18f831913c209440198d79119623845308d851af609c44b94d85946612dc6728d7b0d321a543358cbf013e0bc429449739466) (ReplayFast.packedGroup 6 0x29de2128d5c94eb0bc46a74a73837e34ca537c1bf1a150cbe0e28b6084630cbc62a41cd839a08c251bc3ab146d1436257835081cb12f41f980e483a32d24109822116710226044850d03a129b625c834693b312bc01d89d894d312fc2e58cd494cf133c268863280170734005869103b529962d082aa94c7058c2214a61837e11e252ec1a3033a061a52cc51306ed295626b836094a3015c0d641f183e20ae2526c27911d129260db81368eff075419c84df168d1df63be877f094d290e0d981b9036e1f3251fc71f0e0128ee29c84a6946f11641b88a359a4611f40cd819f088a18a41cd4a338c4618a43054a2d8c961ca250ec1c90776034a50cc3b90abd28461aa8a0d8dc61a62503c00d1915276610d8c8283c308740f0476580762762187c4b1042e0c3a396c72d09c9177e2ef876489d7344c2754a038d3610ba4fbc5b911e927ce0088c8a93df347c09a49e59aee0e1a217c4b1085d27763738348879f12741e749d5812e146c1bb49d1856e0ae414781f3094d273620f870f8e1e1b4a4dec05100fd26ee029835e936b19142328d4c93630bcc178884c935b0ed467d492783aa08a239dc2fd196913a668984e88e6b19243b4472b8096079a362cce50667022c28583328d6b1a6c672469f8b6e107221fc5e5087d19be6838c828cb7031404f46578496094417c82448c5f022c04c4625811618921aac4c900920d52312c50b055d073e26581ce8b13162464145f58b3218322f9c5b11a811766045850b191e0aba2ebc2031905162634f86928adb10cc663456b8076351a294c327063a1702263c6530d8d12264008c82886312f401d85d6882312f4072c03b01c90f0634c86d9066312f401d8344863b1b343a8431b891a12742cd42d589a61442168c69d03cd08f616282cb124d05661f08346819f0774046caa10a4900ae11e80cf005612c404683c102b20b5464182d10d2a32fc6bf850d0a162a1c2c48ac885ab00ac10b80ce85a300ac2648159047a033c2588c830d26324465e4159940e02341e08ad902b208f4067802b096218940d0821719061a64349866b19220b4457d837906fe2bac58b808b0132027405d80c302de27445168051137211ea168c4c9061d056611e80cf005612c404682d105aa26f40fb820102b10c3e2a984e885ab00ac06784b1043a05666418695197e0562168c23d019e00ac25882d1019e00ac25885d6847b023401580cf09620b540fb8201047a077216ac0cf005a00cc4d6423d819e00cc0158695197e08f45034159819e00ac2588ac1196614342858a108057033c0158159086200cc5014159811a0c7418f85f300a207fc26380cf00562c7425b81cd05aa0f0456a833103ee08040ee869109121a5465f85290bb214942a3854f092e125455189a903520c6c187862f06322a440ac829508222c1400f85670ad60914590876505321ad41248aad064623bc46b8111051110c6015808d063a0c7c2f9805103fe033c58e84b705aa07dc10081dd0d2a32fc292855115ee14a434c86d90cd6122c1a68abd068e280c218858906f62a2c58984511af910c6015808d063a0c7c2f9805103fe122c26380cf163a12dc0e682d507822b5419881f70402077434884890d2a32fc294856f140614941a685470a9e176418789a90ada1cac36286990cd6326c573838701160dbc2248431013917ce0158b1d0056280c06789cd005a12dc16a85f315ce022c2fa86910d321a5464d866b0db232fc1b7809d0cb614a42278af716260dfc1a28abc8beb339406745f38056033c50184b7139a00b42c48a8b0be6085464145f381121a6433580c301310b56286850b1516162457340cf811a0b5418e831f00a207fc06789dd006a28ec245834c85ab033c4da802913b908f66bf850d0a1627942c489f681b7132427440cf805618c4312831f063229544ee8a590956033c51a850d0496156c2a688d111e6149413680db0e75033e0158a550a9a033c100802b14aa02341e08a3f0b12290c28584ab099208f211fc051137108f627487350a49088e3338c9b055d036e335858c819f023401581f7136a295431881ab0c4a06844f980cf0ab6036a0fcc66b1af9036e18f83190446316206cc27104f2244a01bc8bf04da22ea015c08d063a0c7c0fc84d5044a08040ff800d008a036401b89b514722834015812900d2199436d8cb7147632bc06d403781b2023418e831f09aa07fc00681f90402089401b823f097a12ec0ed823d14323444518423d811a036418e831f03f208fc11e84b7044a00dc26a81ff008a080434c89d10cc617ca11ec31d063e07e41008225137608f432c8d62847f0c74046831f03f2089406c8037040208fc6414037806e00ac4d8423f85aa0364046831d063e13540ff800d03f2089434c86d9047e26c44ea8037068a34444de423f811a036434c8663047a0c7418f81f9005608041e0823f018617d211ec31d063e07e40158201078208f216ac0d9063a023418f81f904020b540158c8301b20b5434c86d906a2198c18e808d063e07e40158201078208f450e82d501b2023418e831f09aa07fc022865714310b5606c808d063a0c7c26a81ff001a07e41008225136200dc64186990db232bc65b89bc81b30c74046831f03f2080411280d905aa12ec50e89ef137a19bc4ec49ef85aa00b450e80d90976023418e831f09aa))) (q (q (ReplayFast.packedGroup 6 0x27c254848b0982089441d88e9027609bc466854115420edc2c48551108101ae47e80d5116a02ec3508201013e12a424586231a7608b411384e3097e130427b81e503c623a40c788ff04de18fc46681eb11b201ac3b28b4280d700b464186990cc61b64033806b0092020c61b8a7f188d035606a88b4899b13341ac48b5825e23f2457c121057122b628580ce8bab108c2ea48418eca30fa097c32d025d20fe01d8c8285a30b44348483d9076351446c483984b6089a2c4cc39107200ec2c448399806310c395c4cd0e551ff609788fc8d431a846a187fc906f06cc17983568ffb2af447e473783920edc069458d80661634334c66919051b8e3118d3a8d4f33e448746a399620dba0c9c19302ed1a86196866684f709ec45a87fb04d22342333cac1116a2a3c3fd465f86c202d412f42f585ea090a2fdc95f12620af443141398c7a04e22fcc05903f917d610f8209165d04e60db81388b7300fc03d454f88be182a0fdc05d03f5150e31e81b70bf51216193831d0b850e4e31486230bf10b1e14c84c4858716840868726813f027c47e427b84f609ac13b87f084f71f9c13888ac83c70e4c02e8360825f29343fb409f865a027a096c00f1545027e04f8abd025e0b1c096417d884a34b2096c09f05d62af40f4812d025e05f4113818f91fe23a413782bf058623320becbc5058e153c2608bb9097e2f1c10084a9044e2cc447f818f0a8207b40be8c9507d62eec526804913d1063e2a88bbd091a12a4245854303ee0e4c05d82c9177505f60f284e3058616842e1818f11d104be09681e905d604bc09dc8ff059623a2097c4c1097e08045e28bb90aa22ef40978225090a2e9c5dd84cd009605f4129813b03ce078c35186e311fe106432f417d891a122c2a183af03ed04ee209805f178a153c5e3825303ce1a8c35086d90d5a05f405d827b036e0c9c3648caf027505f65e28551177a2f1c2378bc1146617dc0be412f978a15445de854f09c6089c59881e50b7217d40f1812f11fe23a42fdcd451ace0c9a2fac54f0826020c2fd45b9844e15445de848d091616e41618a9e8b7307dc161c1eb11b104b6333822d03d20b0c14e812d058f293441d80770fed04b626182c70aa215345f58b6d17be04b45f8846f17ee0fcc48482cb11d90b1e2618aad17c22dbc2a9812d17da2fcc2378bf907e623e2161c667045a13142fa82c3058e16e42a68bfd0b762fc2161c66704520b0c2a68bfd17e216ec47a826f057a234c0f588dc858713143338229058607ac35345f5898a199c114822d0ffa0b1c2dc85510a9a2fac5fe85f503ee01dc39b45f580a207ac2fa807710720afc41b45f588de26e45fb8b6d07ea17d22dccc9d0b722ffa163c2c700ee20fa3fec22d098a00fc333822900a2049403d873703d60b0c2a8854d076e2faa39bc4c5007e014403d8667091a122c2a186a70aa215341d88bea8d4f32745ff89f70b7209bc46942c3993a2ffc4fb85b90585199e5e2854d178507a6311862d0b2e13dc2e740d583921234245873701a9063e3a487510d621b340f4818f064d17ee1db82c6846308c43fb45f988c2182a2fac7f904f223b206ac0d50162150a28fc8e904de2332164c04905610b1e47a82790ff908c613888cc83ef07dc138826f0fe907de46582790fe105f647b82790ffd027e3118a9b02fa3134314809f11e607dc1918bc3097e18345458bc683ef188c3148bd5097e18345ec890f03ee22d427b890d0b0e241a0fbcbb70c463134479862d043e0b1c1648b33107a24346c182a4813f188c6268629013e07dc25f860d120212fc2fc8aa7178d07de04f8623189a18a45e1832303ee17d447b41f797860c8c2a88beb0c46313424684a9091617f45fb837f06f62f7c5ab8be9006a07dc114823104a609c42a183af0fe908c6465825b1762022454886a683ef17ec457862f041209ac3338bad192e2a1c0448bb0813f188c62686290c5a2f545db84bf0c1a027c0fb88f709ee09bc48888d5057e0b2c46f8841030307ac656409f89822f2425f8bd90c463134247809f09ee06042a88bcd04f20edc45b409f97b217dc5e9851f0aa22f343118c4d0bf60a941bd8b53179600d4045862f0cce19b464d86db06de08c421683df198e2f3a04dc66b0c5d000e04f800301350ac601782b0958b014c64a48b78ffa161c3fc41f7916e07dc13a8c1711ed2b062fd87f504ea1f9a55ec8e904ea22c22fdc27704f222ba158c06704bb2efc1a8416182c20b920fbc8b704ee1ffa0beca9b0c52188c5eb8aad0c1a31345fd8bc5064605f427b8bff11ee060647a858711d905f654d8bd7155a2f145ff83230c463134314860d0c5a23cc47b88af0bf60a94150821f04d608245fc8b3b11962ebc0fb828b05622384178887d030205f412e4aad897e2fea54dca9b15592ac613688d0955b188c6268bd7178a2a9e19188e893ef2f1427186230c5a2ffc2e789f69547005c03d4aa180a60d82274c4e906892a7e1d785429537153447e448587261212543c48d09162a1a548c6d90d9d03f607e800901392a3e13988f2951717e44874a8784b607ec00b8240819f12dc06749a78832269a542cd651a352a0629d8d5e8d9f00d41a2465b8052196a0fbc1f70d9d29fe1f58a6c94fb00cc6414a79895e338a534c035068d1d8e226876283e30894534411f823e07c20e7c211039d) (ReplayFast.packedGroup 6 0x7a625a82b083b318c4314862303b102e6006800f0171015e02b836083b313640ff4193990e064c012413b858a04ea0dec2cb08361b220d1c305189d05864b985c2827718d40d7841b01ee161c3d2412f85220582054c779058a1e9a035c06b0152068c09784f90a6614c42dc81378f3a1e6c253412f825e188c69d81bc825f04bc46687f704d222c2054c1a3015204ec0de8137077601dc0684137827604da0dec12f1081068e11888fc832703fc0a3416583aa089a09dc63f015302a441d413983660bcc1ab831d11e902a647f80a9135a08c40978623037a04ec3b487fa826f23a409784f481530cb4097806b0c5218b43538535027204dc165862b056a232c3cc887d11d631cc18b80a9035e11b42c9828f0ede1d342c1810b034623bc1de873b1a96238447c870a826f04e41968cf90d4e14d4097806b0ffe106c17180f703b204dc31e81e90b2628cc224819305d60bb40b287f304da23220c9c1af03260c9a0f4c5330a6204bc035821f03d209b43c74137835e232c47588d7062e02a4236810d026e19d4358865314ca054c0aa82810e762382171c2e70fbd0766097862d056a1ffc20d806b0c52188c0d780f703b218f40f485930ede0a3c08581210236160c52483c90cf2116c30741e98a6614c4097806b043e31cc136879083b318a4316879918e6164c3b7828f021604842c1813711de0ef43834139865a1a9c097806b0c5214b43168139059618ac46587970f3221f447688f7062e31cc07b84510b0e18d43b781a3024223bc2cf85db07f223c41de8459088504e6314806b025e0cb435385310a6a14b4316813905ce21f443b88810f0a1e0c44488830fbe0c4431e81b7015211b4639841b0392356c1dd850303b221e408685a10d1a23d209cc62900d604bc19686a70a6214cc29a81af02720b8c0e488d11ac20eec2248503098e0bac18682e911ee242c46f863d064e03dc0f442e9835e147c07b88ed119e240c3b888db06220d5c054846d0522043436582e902a6066228fc1af110e23b446d835703d304340f442e38fea1ffc20d80f7110d04e62998531025e01ac31682b50e9207244688d611ab60eec224850302721e8c0ecc76f024210aa09cc5330a6218b40ec80f711da1dc4179876f0216069c67b813883b306bc29985310c5218b4171877103b21dbc147851e85c718d40d7862d05c5076647681d911ca24341ab47498c5a04bc15a81af00d61fd43ff8635083603dc171c5870d92269c3cc88ef05c631ca346c74f0e920664358868d02a6299443d828105d1131e29985350a621d9c07b88ed0ee2242c1798165098d1d9e29985310f2623dc3d188df02ca04344738a490ece1a1a3c9c1af0a6a1e4c0b2888703b2131a443c635035e221a263c1af11da233c48188db11ca0c441ab80a908da04340aa84c6910f161c36487a511ad1ffe47688cf04da1fe23fac7f50ffd0596298862905220592353c231025e23cc09d888711ba241c3fd841b0d4e1b2607b81b705e611441ab81938d921b2c33c868503251e4e29985310ee2161c29985310f461e4c31a87a5821a16843474795833a1032383c7071a950b8e090876e83b323b417788e482cb0764171816504811e4e3ca879318e51e8e3d187a5094d1d7e1dc80d085cf21f4136887683b314c431482e505ce07641488241004231ca382c4510ebd147e0d182e88463147c3118d3b04610ad60ea81d90569064e0c9813687f3106c6a583f90e0a1c222edc46b0ec6176c38b8760921f114453a82f102aa3482486c6cb0d0a1a1a484c4cf09f5147e097851e846304bc1184901851e1d3229ec53d147523e60aa868a91eb18d42c385c091bb0b2c19688f2825f04bc29b88fc8ed3118c3b448d58b223552097c12f11a702bc39b48d1883623e20bec17d15420cba307c6c90c1e0bac19347a183d60a3c15a45b98c4618b42dc479f867a0ce420447718f3e1e84253476f851e0ada371c45908f916e62c885ce843f1dc43b784a683a3074410f8b4889eb234c466406b8b7201ac29b86e300d6234427a88b091a316e403588e911a2234e13687f691a314dc46648b78b0e180227ac4f5116d16e631f85b8823b103c08e8408916f0ee42ae483d8bb6055c3afc60102ef1d7c0bb45b98b7201ac27a883d0ab916e603585370b72210645886e391d2099c46645b98dc616e241ec5b9077201aa2dcc7f700d614dc2dc88cd04da23a23fac8d504da23da347c9730b8116e6035868f09ea14dc24586230c5a313430a822d0452067402881ff056e0a642dc84c48fe30ed42ae47e7907a1f9c3fa82670fe11f9e3f3883d93c209cc13488ca8e530a2c3a6468f91621fdc035853704d2233233dcba3042e2dc231fc6230e510ff608883fc8b130a54151450f88b211da16bc2cb057a24fa08ec11d079908ce0f5822883ef043453241e98cf629220f1c45b0889063e0fb87fb02772ac447940d58a3e23f2058c0b10762027e0e480d280d701ac47e408381d606b2035c6a103d2188c45a8d3b0d4201ac03b80bb0402027c2968083045207940c7883b11d223fc0db831104de18fc46680d504b607ac2a688d9107a2a945b28c150b421ac4359842f0d8e1a3c34883270a1e0b5c64b823281ab12342548c5b16c629f401986910d32325c33580890c5e304c625825b1a1d020e31188b51a761a8403580770402)) (q (ReplayFast.packedGroup 6 0x1b7424784a908da11ac017856700f60fac1f883f716162c0c5148d730fe62b4a03dc4a900f5024652d80c90fdd01ee06486d4800300041d4407988d22612000c079091e12a4236846b00020114029807b06821b4436b86dd19361bfc390835310520cd409e8acf15962b4c2b6809080f70004029804500f211b423583df00f61b4436e835314820ccc567407b8662304401a89de800301e400084a903be1b441988c11068232bc01383eb141e01ec0a18a4e83bf1bfc0ef83df0669077e03c8c9b1052000424784a9012200f403d81250286077c1a087470dad077e1f583f103bd1d1e390871308d6107c09e81df96162c042b68ae2812301e42368091141e32bc36986f5108104f6234884c812301e42a8879880f300042548a5b0076159c19886d10db6326c34d86dd16121d1c03c81cd145d01e64d58493092211b4234803d01ce0094042836b15da025404b809114122a3409e81df040201e23a3c46d08d60114029835315b5159e1ef8566800302ec247846d08d61d1c1f583f707be1fac3f783a50de61bd436e86d3182200041a98a41141e292c6b98a4e8fd702ec254846d10961fac1a24747817612a436a4567868e1d1c19ac46908d6159c19a484b8076296a36ac46d074a1b541a0441188d211ac2b383db082228fc19a441188d217dc1ed8452869311a423583df0ace212c1a443338076123c25489f50862104419983f107ee2b2c569856d143d21362fb845290971d1c19a48458dfe1c32420c551074520ce38986e0905311b4234850b06d1038e236846b01c5206e2178a0a901f022c1b5480982de11523ffcc9b0e391fee2a583a28ff3154c1d147f581ce00921d4cb2508da282c3fa8551018e0ea23fac6fd0d36339452f47f380920d4a3f7c46d06621fae36a83a48f3311b43cc42878ade0a1a21bc437079a0f242d58d2c8fd3050468645d7897a175a033c02900cd1f8e21387708fbf079413247db876602bc2b187a780ba1e9a3d9c30b0c2513be27984ef094d1e9e26f83608f4b16bc20742df85be34c23cdc79b04c11e8e24a848d09fd1e860aa8d2102bd15e62be85790c65036e64c80da8f3702cc121479986621b541d141fd89aa07f236ac6f70da91e5e2b985710c651e46080810719bd0e36323838c8f1f045c0e285a919ba052c14d8d548f0b18bc65386248ef316a40c047718b4e103a136c785117a1fbc13688c08b4306fc2318103030e26b43c1877903162974181878f0e6e16843b880750ccd1dc63b887910ccd1e4e53384fa8f2301bc0ae849b092613ec493478f837e118c0d28103030d1e163c2827904de1fa23c2c8b904e21faa174cd1504ca150417447838c9210a423d47818406084c603401b8026006c03e4779860e040c0c5477186760cdc1c340f18946129407880248edf125c27d476d8ff223b413c89068ed31e6c3ce802480af125c02b47679042261c13c89588e9f014c03e47498612184a3a1c1c50852176e324847e80cb030c2ed80648e770854383471f8602313a26bc33909ad1b3e44c894505e225a2315c4b50d9d166625e85988bd706d431541e38bca078a097c5eb025d16b62d6876e8e1716b43d041f7858a07da383c4b714f91a962d888ae83f7137c0fd44d789ae129a1d8c05314a90c5e1d883168a671a9466d83ed07a62e6a135c53304d62464133895e84d709ac13a89128d1b0d1c33ac4530cb31c7c36a463187ae0fa463d460387de0f9c1ea8b988bb719640ed45b996fa2e0c1ef8b7e8b3312d42578bfa8b2712c425b84bd18e9160e2c183f707c231422c1cc4107c630ea299c8bb117e09bc46345318b32164c639414f990e053a262c59909891456474887f05da238a18ec2c50f490a3e18e82cb0bb502a6054828e8a07248415e884e815316e416580a889eb16542e74357856a27420bbc5dd02aa05dc301431d91220af44194249846a0be4124430d90a20af4491428f8b061e0209fc0750459036606c806b0c62188c128824b05f2145412284f5003e023c0e281ad022e0d5c3468227027a04fc23f8555061a2424151848f052904b6184825081b301ac12882f90a06036438582e70a6614c4125831d004204b425341d996be030c5a2412d80d6140c06c87070a62092c1228017025a089c0ec828f0e9a19d2385cd3504a20be4383c5310aaa08b4125812d04891b2e17c82508d4f11443b6462b836e06bc3f140d980d618ac311867901b118ae311806b0cf218aa346c22d045201440ec45ff8e8617fa33cc301189916860818cc087f3168415f83f88ceb188c316876f033a10ac23f465d897a1d92266c04b099915a632e856905960b14404465d90361f6c15e880e8c7f066c23e463d837e11fa315c5030c55183e31580d981b2183a315c823102a09bc40142b9833a0ae2307c91904da257a123c307048d176e41682bf1051170e42682bf108916e605482bf0eed160e3d982bd0f5903a61dc8382810703a4041451f860e0942281c06b0496094417c831d01561cda27ac0930639136631e8326898f039c084448585de224a221c4d706c90fe631e8484877b00b432e435d90960afc42c42d785ae24aa164c4b505910d5e02c81d8823f047c644431d8a2a091218bc1c908fd0c3625f8908860b003c66142e989ae0d72173c1d704950b8e450826f111508c64c3826f122d087e48d826f1329) (ReplayFast.packedGroup 6 0x19241a0434b86960584234846b13160dce2d38d54869711841d4846906950d06322834a83c70dcc2534161874a11b4235834102c2078c1c08a371331078e1cf81e308da11ac51b899e87030e04324839f02c229cc3a18341074a104c236846b0746066c0ce819f08e2072c22284410c4e18a41e5839b056e21a44528967126e0af436443a382c20e041cf86490dc5078e32281e287030d041d4838108b211a423589a308c226842c389a487030d0404883a5073e28d403d83418752108c1d1839f0002018c1d2834109520e041e484cf08da12b2267c39b0732067c1ad847d0c9a13ea254c39f0752000403183a508460e8c1a0846909520f2422c834a89532424267853701b213fa1a0c461188a0f240cf84a909da0d041cd44ed88da1396234897a83c7116c31f81e2895b12b44bf43a388d20e8c22c898489a317a42f684a68747018c209842508460e7c692898908da0e7c4bb885f12b20b2c1d1805f0192331441043a588d611b40b0837112f205841b8846d074a108c4bf43a582c20dc41d2846d12ee12a41d4846d095b161c4c044a98c8a17943054161874a104c23480910952109403c8861073e349403183a908d20d2c4c8895d18da0b2c44f80f70c3606440cb861702c112a6211809087932c541f883f5157e35c451543a588d211ac1c0845913150e0622c83a908d20e021d1c61b0322065c30b8ca28703108c230834b930a264c2c38990868314d448442ad89a216ac253406386820ea4156806313e20d041d482ad00c612a451e434186820ab4000834d06fa0e042a5834b095229121c0c9af0e8e277a1a0c34107020ab4000834d07910e06156854b0752000423683810e8e0e8c37c8721027a0fd46458041141d0e0600083a907020fd41a687f887030ea425682ad0a9617dc09e87210e461ce43a2852086830ea4156806315760ea4156806308222adc1c083410a9611b42b383a3092e1bf4288869b137e078451e438187520ab4031854b08da0e041d28aae87030ab42a5800108da0d341d186f30dba038c4e0874714810d061d482ad00c6152c2368341069613941c084ed074b038c1d286de89db2abc1be8aca89cb152c23683a30de61be436e872101c604f41f38ad0870312b4585865b15a50d061d482ad00c6152c236846b068213b4272838108222c042db83e707461c4420e44ed88d62ae455b85b707aa1ffc20e44e586820ab42a5834b09ca0df457144e5855a152c1a583a90daa0f541be8ae0874b1bdc1d1438196162c0c1ea880e86830ea415680630a9612b4000846d068216dc1a583a30df21bec38987310d3e139427683e7099608041c0834d074a0f264e5874714a50e961d484ad055a152c1a0846d074616dc37d873109ca13b4100806306961be438984cb07020df452284a913f10e0634f83ef07ce2acc55d8a1b14d61c3c21980e70e5e24041e4434193fe0d041d482ad00c62ae40008381069a27221c0c3a9055a018c55c854b074a0d2c37c8ae30e420e041be8b0a87031fec09e434187520ab40318ab9000235c2031c4ad03be018c37986f50dba1b4c0718caf068230441a883df006a0cca156c3a9095a0ab45618063161e0e041f883f707be2c645178b09109a0ffc56d80e30dba1b444258344909b039c22c83c8870312b45618063161e0e7c1a086d10dba1bfc071833515b62c241ff809108b20e02422c3f1161521063f58ae28ff335c44d943a588da1fe2156ca09108a21045878001075211b4235834d13a603141d286f30dba1bfc156833515b62c241ff8982908b2824000834d13a60ea423680c5074a1bcc64d806115da0df46458b1900820fd4517484180020ea423686d507ce2c641be8a0915da018437486f5074a03141a689d28dab0ea423686d50d3d1c4637b8710901f2c2c581869f0fff211419a47fb87ce0fd451347f9818a0e923f5c03500c21b9c1a2433393fa0ccc4fa89af092e1faa3f7ca030ddd1fae28889fe8fd320a43ff813c8e8f152c23683a30dfa1cb634d81e0869711b441483a30dea1ba2000c001069613041cf855d0aa611b4234897d146e263a362c01902111a7e235869e8cb7132407185b70dba1cb2254c46d0a961d1c1d1434b80020ea42608a57140a00cc58f84930922123c254846d08d211ac1a586c502d6118c58a85f708ae1c7439286dd0cda1a6c04e865b00061c1c00389cf017608041a9874f15ad1b165028033163e0e7c3f4837d0d8a2ba23f4ca05163e11b42348b15070a104458387e9113a0dc444f47e9935205bc51584c701ce32e4663837508761fa4197400180022b0c4f88a3d018e11b41d287478d6a1bf2387c46b0b6e10741f783d5143615b455b46d58e221bdc3fc456788da152c20883a3156e1bcc37c86dd0e42038c09e8aaf07ea0f9c50d8d7315710e061c0837100f5077e23687fa812311a4235898a80f711b4235897880c711ac1f585b706821c3c20e406188da11a440740018752123c00081df0da21b6c03d8c9b0d3601844e989b7105200ec1a489c3138e10cc66381cd1365018636986f508da02441d280c513be018c030865c80c71b6c34d81cd0da2326c41484a9005e159c24780631ab21b5450a406380c6197236ac9fd0ada27e2199c9fd13b627d46b989fe83bf12a41a889d3136e00ec608407b8dae1c8403d89d313960fc409e407b8da2)))) (q (q (q (ReplayFast.packedGroup 6 0x103400d87a70eaa056c0ea831f00a60ce40e281c683f7165c2e941c7835a024c1cd814a832f09d413b88148037071c04083b9003609ec23b836c8037071c040857f03f6071c029807d0772006c3f382510a8a065c01f8479041a127412583050b02141424a847f0a4a2a8404582af0e65065e0e382f90fcd006e02981c700fa020400d87a3032e133c3f341978386065a00dc1c70412020426983630762014c03e80110672135c27984310c8e006c1e64209877200ac104820314710ee60e38081077209ec2bf87e6879b15e41e643b98d96071c1dc805300fa09b401f824b060a160424a8383075a2a821dcc1c708ee02020e3c1c70e3e0ee20e3c1c71161136626d85b106c5071e0e381fb04410ee613583b90aba071e0e38501158a0ec41d984d18c9a157a0e3c1c7019a1aac268826a89af136c2d38362855f326c1c582ae89a30ee40e3447989a2080c23c44d196b2085c5a741c789a2071c13544d18c8e157c1d8c5350761133e3658304888707242ed40eb81d600921b2cd290d4a110c1b2826509b6345a256c307031512a65ee8bef07c22daa24ec5930b322f842558bde88cf1a4c241858a88b7136c2d38364841b116c1068217175d116e5fd82031819088622d822108cd116e24e845b17591276104846688ff11fc10b8203181511fe5f4820d17550f2e24e83ca88f308345ab436d86da11e41348267103111e64028273122911de180832888e312bc26584e8888f0ce40ea84df088e1cba233c45b174e08345e1445d8c86158222dc2170f01036629b80d888972fd45e8829d16d5111e2d684a68883084c32e4433838634f419444318232169c213840c8663195419843178c92108c18b4117822e17e2207c4eb0a190f2e11c853e87930e443d343c787220d8212ac3f114d1022612a8088875319341d2c3b50abd0e8e3268a18873f0b5c439439b807a1fd21ccc64b18990e5e3278c4c8703119c3d94371886a0f1a1a5c5830b710a1e06f8286868313e42ae42e589e213dc25342d1892a123427d42b3851a0aca0f1c15d0309077e1c88ac4839712dc04687068137026c34c41a98b961daa0cdc595072d065e51686150c9e14020bcc69b0861059e1688c8282c3193c2ad415b83f602dc3d341398896056a03dc5a70811013e38b8708800311b4000804f09c90006236804f073e1164692895702ce01ec211839f08b2000409c8c6d02c2166c26183888273059c03d8425009e11b40bc8197027222720cbc04f08da25da0bcc04f08da217209cc16700f6108c000804f0b0a186c2368191032e185c09c897e80f7013c03d4139859604e20b3c04f08da11a44bd839f0d5e013c236816702f2066c0e2845908ee19244bb898112ae25fc0de885c83370e7c22c847882f30e7c027846d113a117453041678c8a116c23b413981ee106c347409195562aa41f98a1680f305e4300404f946e013c3268469131e013c32280910b6601e4000859b097e15442a98b1e825f072423c4091809e1924234899080f3013c234819b0c92264404880010b0a013c2bb819b0c921914328841302ce109423480790e9a04bc16582bf109104be42b82c5125101e60278645000202440cd8651082601e4326846912ba11a44c9861b0c2e16142e087510d9a064426c82eb08d204e417781a9025e314c4558885046a09bc44641a988d2252a0b3c6210c3611a40c8861708d626944b889a3039614a4235846912e2077c0b34091833606a404841df857e33a449e41cb88d211ac17582f305de22a464089548353013c322864d0c92066c0008575091e125c310839f081a32ac62b84fb033a11e422480010b0a186c30c84690c2e26144c8898f132624bc43082c508361704586874b0a9617fa0cdc0010aea013c311861f073e0dc41cc83810735013e0278469146e26120b3c46908d625c4165887082c315cc2ba8a62823b059c2f782e4809f28dc027406385e60472027c09108d20e7c031819f146e013c23f84231321013e031819f073e11fc20984250b6628dc0274063946e018a08ec4511a3a1a9a031c06308d2108c4c88423084a104c027c00108d22184027811d059625740e582990655013e23489910002161430d8191032e185c1cf868f01ee013c44f411d858a1d34497406380020e7c51b819b0c5a018c2ba840d033a11fa031c62d0f3e14e4000811d072a018c2618c8b0026135a031c535000211a41a0853d097e06a40318161131d066e51b8001073e0e6c1ce819b06b6077c0d4834103c612fc2ac84770c7a11fc0e28461073e1abc234886112ba227c4c7899301ee152c0de8a2b1322331c1a541e38676078a1a0c4690f75077e19d84c31916004c0f141a995862c3c1f683d3145e331c584419b8f2e15d42b881a9081905862a58abe80c7018c4148ae9148a152c3cc406399361b4437486f503be0cc452b4001873e05841a0850f06821164000839f02c20d041e4861f075211b423c819b088a0e8c4bb4001873e05841a083cb0c420f240318001075211b46458459001a010423c819d081e32541d28976879711b42358979079328dc1a043a5961a0fbc51543a387460fac1f383d5157610cc55b43a395720f7c1f88b0108662c2a1cbc6410ba1006e32384f90c66006c2684381834a0e5c223434b8bb6169c3ca432799fe0c9a1a0c161075211a41cf834b08ee) (ReplayFast.packedGroup 6 0x53e00a814e858f005429842c3802a0d5a08fc015023d064e00a8192856f005454242b3802a2a02157c01519110aae00a853a854f005468642a5802a14fa14cc015168d0a5e00a8c86804b0054012428f802a129a146c03b0bad0a1e2be837084ab12e412a411b82360aca000c001144509ee0008ab484ef00044e2427580022be2136c00115e909760008a88849b0004523420d800227ea0fdc00115f907de0008ade83d3000457841dd80022bfa0e3c0011599070e0008af2831b005407d8cde82ef0c54161417385e205da0b0c44f10790566190828e827306bc353413787de18c208cc5a511a9045e15e854282171914681410982321f8a00ec5a3003903ee25284930942126c173813681d30d0406c40cf83ee352453a40af860e0a92054c03f00f902761b6826c80ff0bac1284069876e0342027c64109e9008e329867f02e500860178068803b00840278138802b005419b833b003a0e1c237838280430efc1fe401588260ce419e801508160674010879f0c4211ea00ac413004200540b0807f0f71005601084130946124424f849901521df400a8d530f8e106c3e2401581521e2424f84990922128c3be802100460cdc00a833d0f8a042407b8c7f171a0f445c4407f813a1f02010c07f01520084140846b08c2118c22c87c30f6e1e1c3de8763082a055c38d87c119ba1d0c3d483b707560c5408887730f6a06c4053868a81531dec20b87b680ff1ee43db841300fe02a420d87c08153104c054877a804300842318786813b10543db40218042027405787c5019e03ec62787b0819f0cdc19e80cf01d2317c60d8b8507aa0a6c63140fb85e611843e440af813a02bc62787b105e611843e140af813a02bc3db80e9867a033c1e983eb183a2e1c14d8c6481bb19042ca860c819f0cdc19e83d707da317a057c33706720cf462f83fb18b9008604e841306720cf42f9879f081601fc054859d0c42042c0ce8021015e0aac35886c7019e118c3c58117106e11843e540cf88c2033c20980a901ba118c3ba40dd88361eda067c413067a01fc05484a30046124419b801502d6166c08481590f6d02be2098339067a02a403f85f30eee1eb420d87aa81530ce419e80ae813b1edc19e809d07a60fb4054829d05322de2054c09d07d60f4c19b833d02b20a5c616409d866e0cf404e8159052e0cdc19e8c2107aa309204ec337067a0a7414c8b7707ae3082032c4bd107d008619580a8803b033c5aa80cf067a2fbc19d8be70042019400e8337002a00d4045809d16d612a406e83430db619cc33680fb01320494665409d8f6e03cc19d80cf17ce022c0108035067a2fbc1ef8bf508960a6c5d9856f01be03a41a286d10db6035c33681d3013a0bb408b40e9896a2fca067c2850043008c00e8021002a1da419b8bdd019e03a4109878c81d30cdc61e40cf866e30f419b8bdd066e31c41008337067631a419c8c6700ca124424c850b096e033c0ee85450a9a1a44637869d09f608940c68c0918c21cac180826f0f610196248833709320cec0748c69038608040328bdd045a13ec2a288ad18e1023601684b7011a320a032c0e9066e2f7461e818d18c2045c0e18201066e03a45a5802d03b61a4406b833918ce012419e8c6b038e01945b341c782520af45c58287052e308a0e1c33701d22d2c3c6821517b903a6011801d004200543b480e90e3e1ec2074c0e90402197419c8b3717c62d5402480c303d22fca074c33706761e3413982750ee603a43df418d85d60c8c1cc87b082c31924677406984ba01a20adc6270c1905662098532822f1ec438f879c81d7192c33c40b3846a0932057c119081501fe2d3879e80e307143c1402786020e5a00dc01b00fe22c200dc027076203ac3d381c700360c7c39784d900fe01c43198557031a1ca405740718e5e13641d880b30a3201c2075c07f0036009c1d88d2919b22b140b087f704e623a2038c3b1016602bc6b2807081671c640ad826280e3056c397812100e2090c17082b680ff009c03f83b10f4e02cc1d6855e81671934013407f8036009c057807f00a634a466c8719158a0d8403e82350916125c008803d19c2190c1b2859b0b1102be68a8d29137501fe029807f00fa00f404083b1063e191c2188579015e067c07540af884e359419c85630eb2137c11c84ef03f6129a03fc7db071901c60298339001e34e4038874e804f006c0138ac51a521d4c26983630a0201fc04084270f1d01fe0138ac509a60d8c18b8500804f006c0138081015e0ba4029820d0e5e04843d3875500fe00fc3a6872902b20ebc0c640278036014c19c80b31a5202dc3aa81d51a2a137c397811709b201c4674807d007e009c33381598472111c1638250804f014c19c801b016634a40ea80b71a2a1cbc26c875500e201f401f803d004e003c674828d0e520a9c1c58125038e0c7c19081c3086611dc1948c9307fe090c64283030532141424e8169085a09dc16686b70d761ae464d86d90d2e0da46418bdb17ca05645b44277869622ca059c01b038e014c1b087a714aa12541068261016602bc110847705ea0ca2110c8c7117e09e43f640eb8232109c0a54071863e07040388c93012603ac674420d9a52295413241c784421e9c0e380b10101082631984390799071e1108d15084a071a0cbc197104609cc4af41c784423454397812109b2)) (q (ReplayFast.packedGroup 6 0x2d040618bb5042a198c1d38419184d0e9e37d866b16b6084c5a080c30f4e0e2c1d78c2b186a15441d343af884e30945ad82131682030c5da8379075d109e1098b4108962ed202ec05d078d10660248066882b2d6c1d78bb48427084c6b584151849084e5da82131831105632e8bb4875f0ebc614438f813e050c04043638e0e072c349848309cd0c2e07d864109e213dc20a418983121194185818a85a30eac4ea418985a231b44da84750c8a119418581890c220eac1b143898cb20d1a1c0c229074103e601980f914f90b4623289e50701098e10083a103a1082e131818e82af055c3ad418d80ea0632069c077074102c65ae865d16a1027e1db80b1013e034c6b580ab05a2110c32485c704160e22168c38d05a235ac04f80ab01620e221b3c367071d01f61d0807700f90f1e26983c6880b155c2aa840488170f642b542b58b960ad202ac2cf00aa07fa1cfc315062224921bbc8a10fca09e444b433d8bba06da17fc54d04f9070620987a50831064e3058cd3073d059619183770c1503fe08980fe81db12dc400870680ef0edc0e08c4900ee350c07640ad85fe0e1a03bcceb015a02ac0d3807702ca064a076c38d04d50256076809508760cf20a8c151166a080c59f43e383d634a2049ca431059005e1228093011e005a1b8c19f034e0dc40a543a381f60e8a1cbc64908150bd607d82f486c702541cb42ad8c5a0ab215ac4bf06c506de18a82b480c706dc03142cd83d61a920fac68303ea18b416640a980a202a215bcb9d18fa0f8c63b417f83da109a0bdc1ed056d01360bf817b00990ba611b8434816f0b3c02bc75500ad02d617480b5016e0d7a02bc0570f4e122c32f444b842a197221ac18d04bd109e12d82b6880b15e42024117822e1f52110c4630315065e0cb822080af1d543d382a500ae097a19dc1e50055033619d80cd084e0b4c178833a80ab01541ce4405998e10d4202844a8277215444b896102762492229c963123a09bc4cb444b8af232e2066c0cd12c50f4631083d0888f003436243d18c4e18b41e8443d81861e1221bc4370351105614c860c8817169c2ea42c5858a247a200c35f08b617521fcc8d90a2a23fc1fc88e887070e0c1da864d193e102c125426792760af44b642098802082201bc267006e1fb219cc339082a216c176885288731a841c1c3b50c9a01ac2af41fd83fa041a105c3cb0705041e10581070be9076659381d88777003c645429581060a5215dc62d05750bce17983bb12de0bc44a342f387760bcc1768952873f28cc1cf44378c0a299a219c4590e690bfe125825105fe160217bc31705ee16021e5c513079510b6258866e883323ec41d841911fd0e8619683a0881b0c2417042698b5209a21d0c0810742234c1354389881a0e22213c2f312850eee44a88a705de226a1d1c2ab04c90e861c6808083c703ec0f140159aca005217ac48d05e90ace07d82b2854b03ec152438f87420e3a15ac46b1a4d018e31c8062855f03b421b427385e21e82134c2b5055d099e133826904e6244a1c6c3bb0aba1d7c6b583bb1ac219341c683a3143a02ac1c1845914b10b7612582dd04a10b3615a82cc847708ec12541ad8c5e1cf465d40ff81fe052a066c2ed129d024e04982448197033406581ac87a30f44319420b820e2cc41058ba6820f080c10a821316790406080810700490ab631382ac820b041407f8024802f005c0d6441b8916125c2cd4297940e3252070c297004a03840a5435d80b60d740d641938382064c66b4415867220d21d4c41510ca0ea442344158cc20af41658932822f205441281171015103622c8ce688170e0c1c4845913a9101e3268cf0880b101c31943fd8af60a8a0c9c1050325047e2d8811e855b147415643fb876e110a1dec4dd0b9e16a40ff4017802e0ef21f7c5791951013e2d4804e87af1f4415e880687ab205c3eb82bd10190f4668485af051d0a861508974879f25ac43682bd12710f2e28b8632877f0cdc15143bd803e048a1dcc19f034e0dc40a340dd81f60a6406e41318262218a1cfc4e105310b8606e8627009d0a8649682c510b5069607d81a5033e0b840c240c981920ac2148c29105410d76202835e857f0a6430541ab9016209415f881481fb03f434c41a184c2063a069c1a10356034a07ec0310ce219ac07e41db8d32076a0acc159112d0b5e16b835d073d0ec6035826509a2063a111c3b10902088a1d9c4b709762e921d8c0c7006619a41d74223818e022c11183ae81b3036426843af806618ba1d6c83308390ea615f88548737142c0e543998a161a8a133c803102a099c3f64397887a0dde28b8376871b0ecc64f437181fe04140c6436d862a04344f7436987ca107a1b2c64508c211ea1abc45106ad0d8e2cd83630ae215cc2aa85570c650d8e3b7859a86af18d445b432783660bb4193868680130024002809886971c842294343842a0ef2046c21501190d0626a84fc867b0f3c1bb433b9146121444b4339936220ac177882c866f165c2c8828e865708a404043298b0a0a8a191c5e50a9d03a61da80e90751016e02d8a50862f025c28d8240860b06ec66681848137030c016809b0e750c0e26a81d5097e172465287970a320a3a00ac0151a550bd600a83ca85cf00541cd42e5802a0b92156c0150559078e00a81e282bb00540ae42e1802a1e42166c01519d9) (ReplayFast.packedGroup 6 0x1402027c5e3024e33e423081a30c8a013c0e7819d024210ac23d41cf8586199a0e5c0fb08c219141da81c919a60afc23e84d5057107261c9845c837b19141c983a48253011c15b800307b62e5a093ccf908c21304261861303461fc418487fc8047049c0948022815702ac14a414b8156052a063c0ab018d06ce0558404835f02ac15a4073815601ca01bc0ab006d020e0558082835b02ac1e5418d81560d72070c0ab01c1016e055805a830302ac1e6417b815614aa0b3c0ab0f250586055879682af02ac6494147815615ea09dc0ab194904de01e89bc826302ac12d8302825f1e6c1d1411f801e007c00a411b801e007c17441078156053403a80e081f306cc18885dd121e114419386870552177a07bc2890a5a02843ef401582f60052076c18103d618b411382650236063206bc06f028d03560f6843481a3034411e885e81a3099c43740999ae2123c6b94093813217ac04940c980de01d401240ab863e0c64015400988360022023c047026e0fd41ee8c78811b1354152406d8b2a01b2040c4b51975005e190801680ef027c040407384120fba02fcc95080100de3038436805700dc1c6802b04a20352015c037071a03541838037002e0e3406a802b0612258a015c037071a005c44b80d5019201cc015801700be108c4ad405f8bba104c01b8077002e2154034843312b2017c0464073819200dc1c6801700ee03ec135873700d202ac03989590856047c09d40c9806e0e3400b895f0c6e01dc42a8897035e0bac0648961076e04bc4ac84590b0e03dc0b0895c81930fec01b402b85f2250a00bc037071a035428f8037071a032422980770056005c10f82e3037a08c2064c037071a04b406a406d8612041a00bc037002e027c034402b908609bc4314017872e192401b838d04d608b40368229077a00dc1c6826b00e601b406a81c901f601dc064849503e60794015825104960be400b40c9866e07fc11d8268818b04b44b14037806e03a43074099835e06c40d987d2811b03244ae4085820a34ba033c32b0455011e09b82b68043011c01784b50a1a084426586d108e20ac4010840f0d3a15240da831d039d000e033800316e1019e5b88215042e079a004c3911541000e1098b7100060de45c9837f17422e945a680d107660232001c00903ae2cb45ca8003174a15440424003972a00240eb8b2d01322d3406280d7146213042e6806717220a5c1ca84d31706000c5b883b30b1a2dd41fe8cce81332e545c980090982019c5c8829707162e0c0018b7104462d32033cb8300ce000e00481d7165a13040018201041e0262033c00903ae019c59640d7972a00240eb8b2d0982000c28084fb0402134c5c8806780922e945a680c500ce148c349870716e1034600481d7165a13040018201040a02661a08b7280132d345d28ba316e2085c5d18009172a152c5b884b10e0e119c0e5400984062dc45d280090e0e1a4464d8ba30962055a004c009165a08040698098811b022c383808d073102660048b2d16e22e8c100820701522dca046c50b01f2113c0764085973e017c0018b83029a04c2004cb4d17462e942a684ab018600a402f8003035a2e4c1bc80d11045000e0b38b2d169a030c0148ba50a8a2dc410a83b30e761a4434c869501ae19ac356827d04a602342c680090132121c2828b75010a091412082d305ba074c00142138cba2e3a101c3791725059e10181d717462dc42588213169a2e3c21786911936095c0b38ba484af075c2ae4213840619745b8420383ae19ea0f3cb2d1746075e0eb8d6b171d075e5b884411705059e1bc8b9302af142c04580f901da0dbc1bf844f1741053e20983f88197027c065833b0701052e07d82a7029d041e18582e08193043c0d7844d02ae03dc33e40559a2a1a2402a40c787a21022056c19f034e052a04bc26309aa041a044c0490685021e25f829e809b0e0c280402d897600b410c8c828007000c5da803316b5000e0438c01009a30cc2658bb5040e000c615842d061d01360438c0104262d040238bb5040a000c615804d184a12f4064404d85820a8a001c0031869001e01e8143098d000e5da80871802095c612828d0d2a32fc34c86d90cd61a4434e8c97040633d401d80c718660d8c1bd8b5b1862022420583e507e6303c6168c2f16f6075c04b804d0a4e03b4241800302e2307c0b38099000e079c129826f05ee0c5c05683b71039059e0438c01176a080c061827116821cac16a8c2680070a3434c866b007612f410180031a0a09c40038166809b2a542fe8451183e000c0618b41007a050c173804d098d0d8e12b8c25018e30cc5da808718020a3434a8cbf097a30a465d86990cd61a4464d869d04062d6c20a809b0c4a09c45a0838b0e562b146134257810e30045da820306f20dfc5ad8c35185230c40edc707096e142c04580f90d2203b464d8d36818f021c6008bb50406031c6128379186a2d6c614854d0735031e0438c01176a080c32e408783b630cc043854d1869021e61a8257010e30a42858bb503b630cc10b81cb16b5021e04383791856031c5ad4257976a076c619821709621d94612408783b630cc61a81e5176a2a5c5498c1916b6153410b84b1006610bc2c6836303961a6434a85bd0b6a141c284866b0d5a187404c82ff0d52021c12b41db976a2d6c0198213168208540ed8b5b0426))) (q (q (ReplayFast.packedGroup 6 0xc1bf8a00800700cc04a89db141200b4035800307ea1fa41bc89f8812b00cc04a89fd141200b4035800306fe10445004095812a00b40198a0900d6000c1bf837914021fa44fc4095805a00cc504806b000611a44ef8095135e0dfc1bc8a0113f20f9c2fb882913fe1bb4003872102d6115a04ac033005a01ac1608a0514120de44fc88290e5a1bba016c03313e2000c016803314020fc404a803b13bd025600184b90066282450083890279022e4ee8828805b01ac019800306f628244f889f90a1620a43778c9b0d361b443998caf13b60484019800307be0fac4fe89ff13be00cc5048003175227b40c189eb000e00b44d7406b841a00ce001803303f6026c136824d00d600041fa816f01fa0732035c06b038617dc05d827b011607a404a8099038d01ae1f3806a812b022c0f485f7017609ec04a81c307ce02c41608274812b11b4160809f04ea025413b409b806607ec126809b050a09ea04dc37d009207da045c08b04f601cc0fb841106fa09b2039c46d00e60932045c035069100ce019807788da0eac4bb406b813604f2025cce51479012623680728067022c001846d0066012c03580e500922aea035c04b0116000c035837f00ee0dec559407788da28f4039c6250d6a1bba035c4b307d60dec420405188da11ac266404b88de012c0198003011612cc55d8077006a0d2458180511396001c55d80030a3e01ac039838680a300d43f5834515ca1b4402d86dd012e2b4a025c03301160dfc236804994a633943488c9b0c4a04a2019c003011612cc23685f707e20f6c1fa804900662adc1bc85d915c101261f383f10bee12cc2368ab906f2176457140338116000c2fb8449096611b4019804900960de4028404b88da0de46b8848f1ae617645654049955e016c1c340338bee12cc0258a1b147a17dc019809f137e1cec5068048813f11a4003816b08ae026e04d8ce4809311b42358049042a0d64241804680970de4236804b00a31764510404b88da01041608d71091e124c65c840300961764522404b88da00cc2ec8ae9009629c402889c3012b28440f04051800e050c028823f02ba032a045c00308da11a404a8ac3013e296c1bf8b1907ea28bc1bc82c115da2c7c04587ef06d502c623585b7075a038a04fc09515860de457680b109822c7c52d842f013e1a42058c08b012a2b0c236846906d61bb43908d71145e034c1bf8b18813f326c0304095806a0254587800307d611ac53686d70e2610742dd8aa4812b000c25c809f15b602c4584805b15da04bc05c405b87fe0e441af809508ea016a058c00309720f7c05c833515da1c0c1bd86d704aa2c6204fc0b1163e000c236846908d611bc58c825507e21b4436b86dd0e42025c1a9845513a601140b7809f137228ba058c035000602c4097c3f108de2c62094c37915c9049e1008064824315ac4ef40e587d62112069c469101102ee234825507e219d205cc0610dce29a2058ca6d01531954071407387be01dc1f58b031616039c239807281371a6c392408188460dca03bc3f107ee28a2001c003164901764148c8d0101000e52f800300ee2b1c02e8add0662025a02eca0b00ee2b1c00184b703ba19743f58205043a2bbc541805d1645025e236846b0fe501de505800303ba0de404d8aee8007275c001809f1646153406982010176282c01984b719061a54356827f05fe094c00b400393ae282c0ee846d012e2c8c6b58ac700060dec577862502f21bba001cd6b158e282c2358b1b0cba080403b812500062c441f289cd0c55000e1c780e50005025e50581dd012e2b1c1bf837916362bbc0ed8201040e02a454140978782206a025c4c908da11ac103804b190628341ac408d8a3205ea044c0b1011a030c0448bb917760b245e240898cba30fc61b84b7011102365a1865d1661013e081814903760c1c0c2403f825a00fa023c4b7091100fe322803f076a011c07d82c70abd00fe01f804f024e0d32027c047024e191430284390b2a059c116403f824e1184322803f0c22178c2f383bb048500fe23086450c2200fc67c81a30c52068201fc4610c8a18440938cf901f6068c14c84d5009e00fc1168666809f33f4023c4610e92049c67c80fb0346191409483b50756322c309860b057e003c2f082df024202e40468cf9034611843a48129076a049c32280fb057e184c3058c8b001e0b7c09080470756064c05c81ef0ccd011e23087490312025c0278127025235c430986450c16322c00782df06f210fc00882fd02d2011c23a8cf90756063402b80b8825311843a4812719f2068c322847d033e182c094877f076104a609484611466191423e819f024e0e741dd8164825311841c2412180d6082a04bc12708c219141918a3313e60602023c129008e180c001404f88c2013c6a883b5034633e43a4876c809f1184322804f012e1d240938cf90346199c30585e10bc6184c17e80fb057e28cc0c781ef025d025e1da81c8809f06f432284610e92049c67c80fb0346013c15f84f10ccd013e271804f08c21d2467c81890346024c093864502ce179c04b819d029e11ea04bc127009e11843a48cf9034613ec269864502ce179c2718189012607041fc404f88c21d2409381cb0c8a182c66980fb057e013c6b5812109e2025c462412188c21d2409381cb0c8a182c66980fb057e013c26a8d6b044e) (ReplayFast.packedGroup 6 0x36201ac1eb0055008e07d82aa800300040114033800203e2018c00106d900be0008726805300040bb4021800204ca00dc00103310026000861c800f00043b04005897e0584147400381f60212000c01b000e0dec0008077000d0006000802f00120fcc1f08b0b160600cc569800300622c52001c00100120fcc0178b0b07c22c0c0198ad3000a00d401080030dba1b4460840038006025c02889cb03e229ea004c02f001200040018a29144e0f645128033143e00c451580290e3a1b7404b8051136607c450940338036016c0034031800212bc002803501520d12014c00300120004514802f144e001c19f8469035e17c422b8029012200dc50782010cb900be004800107da0f94514401b80361164018800680530024002816d02e228a2010c009000228bc1f98b188013001c236846907560084004801b80020cfc1c34009800e0eac019801b01e6001c001829d0072042c537811d005200bc01d807100120cba01dc447078e0e5c20d8360805f03cc001829d0072042c537801b023a00a4019802f14ee111a014c0030b0a186423681950322185c2358999114a267c01489508073001c236846905a2093c482402f806600e4001829d189e006c236810b023a00ec3a6802f10ce25941798935057a2a62017c01b00060a7408e810b006600e462780f30b0a186423681950322185c01f802f113225a43678704807f000c2c2861908da06540c88617105e21ac19c8704805f000c14e810b08da260400185850c320654031802e8077000c2c2861908da06542358999114a259c4348063133d00e607d846d08d211ac53b810506ea2672019c37b000d00a6178870480370a6c001400780020a141264001800e006c50d8005005200040198aba80030004236846907560082014c4630002001c01c401b8002001c0148449003600e60df818702c600c62368469075625ea014c00700020dfc014402d818e01ec18d4029803605ac0028a2900620de45728061194e04aa00dc00508da0de41bf801b005200b4017816f163210f4572402d86fe0de42368a29145e2884017807708a2283c25b85d88037000c00d8d6f1365006e1bf80031ade00cc4e54001800e001413d8001003600b4136803382de00be2368469113a28dc44f402d86fa07dc03981fa8037118c0b58005000200c40c584ad05f6093400281fb070a3394642869903f20972003c003000e35dc13d4007800a000c6bb801b005a001c51e402d88da11a4010c45912f5001e00180071aee0e4455980491585006e0028003000e35dc2368021070e006c1c883c902a2230a010c005158611b41c3839101d20edc4be881f0a9a030c55f81df137d001e00180071aee2aba003c007004200bc372869b005a2b0a017c46d08d6014404b835314d626fc0228225007a01f2016c007009500860038ac3157e038c372869b095628f453e821b1539001e6bb8002800b000c01689db000a35dc4f840058116001c1f28a0107a627f400289f5005a276c00180390dde1a6c10689eb13be27640328a05040212fc26981b309f90016003802d13b6000c00286df0dd600841f283d3140200cc4fe4021800a1b743688120800b001401689db00a2025c07189e3135e28141128136800b001c0028a0107ca049423583690e261b5c0904005800e11a42358021140a12bc017870d0e26326c37f86d7007227f41e98347000a0f0a01cc02d13b6000c019c5750ada00e2017c021140a0494003846b084216fc4f54021804227d40928007005a276c106800308d612fc269802f0e2a107c21083d30b6627f40d984fa805f00844fa84d3000612fc19f802f070613f2017c69b024e277a010c125005a276c236846b004226bc01e802f0e1a1b7402880e306a6278c5028045044a01f2017c02d13b6049401089af13d6050401e8007069e000c07d841308d6107c21083d30b7e27f450286090aea039c15784bf1a5a055c2b6814b011e0ab2010c02f012e1b94332873f13be08644f5400793fe282425a8003005a276c1068007035e281401089af02860e84100854d0066036c0714033841a27fc01089af1412000c01689db000e06bc502854d00ba27e41bd8a0108da27d4199805307220f644dc838d133500864ff8003005a083400381af140a28242c2850d00421b444f186dd1936025c41489f5079227e2003c5f1000e277c234803b0ad600cc36b834b1401001e5048003067e00fc00384bf098900fe106800308d211ac2b285750aee27f44f383d901be28041e2837b0e02026c4fc40078be2282419f8003000e28142e5804d13be03ec100803b00ca011c34885050dba0a3c26a84d313c601444fa4007841a001c4fe83d908de2802003c5f1141212d401689db000611a46b48d7308be27d450080e30dc21b7439086d108ae0d440b58007135d00e64fc8829141100b61068003005a280404a806b140a06bc2f88a09007200fc4f8403988d20fcc01c84b50d1901ae0168a01013227d404f89f107e601aa04fc20d000611b46b789af06f20d5450489f90dbe026e3758828813302540168a010006022c1ee83f313fa27c42ba83ff0e8233f204ac9ff005a28041f4808b80ee0832016c20d005a0dfc4f8402d805a08341f6846f13fd01ae0548a78805b00b44f88039006708341bd89f901162822016c37f0419000e019806b005a)) (q (ReplayFast.packedGroup 6 0x1c4928003007e18ec00282491286002401983770362055401583710492250c0e280ff001607bc0f6800d023e032401e400d838a18b4296854112ae0d940be80a712c60cf44ad400b823603241134009865a00ac3fe80050492003c001803f0c7600040038925073e20543b385a1084a0ddc4ad8111025a250c0aa81b112c603342ee858708a20d5c03c875d017a006a002c32d0ffa04b41968001032e00ac3fe82491286001c492801f021a20540da8003075200fc1cf82010f5e003c4b1800905d60c1c1bb80cf000a008414180c10146029c05280f512ae002c1d58bbc80130cb412887fc800b0bc42ee8155021a18ec0248029045e14bc3aa895680070cb43fe819700220ddc0008007124a000c00f810d102a06d40068943005600240f7839f00da258c06685dd006e0284053800512ae02042a083ab00a900461968197005600240f687fd01f60c1c0d28247000a08dc08080ae8007000c196819700221ff2001c32d000200344a18007124a20543fe802b001e0ddc0d881550026000c02b87550212255c4ad80a70a5e10344b186370679000e19681970ffa004c09f800d005600240f681ef000e08e411b825902fe03ec11683370006174c1df8145052602aa009c32d0ffa065c01584f700750036196802b04921ff2004c32d032e08a40078001065a00ac69489570a5e205405387fd05ea001c492839f032e03ec27882e509ee0cdc01d81190062020400f802d0ece104c4a1895b036a258c00e85a30c6e17744ae8009036e11642f486f102a60d9c2224007865a1ff40cb802b01f607ac17a800d0ef2001c033400d865a1ff4015819703d6046c00985a1044e0c1c0068d2f0441004e009832d032e03b40154013865a0ddc00080131286055418988150362003c01f863b032e00ac1f189570a5e029c3fe801f059a256c087859f005e17740624013865a1ff4015819703d608d41458022801f0004196895e80030c84007800106ed001e38582e4800300041908047008a09e400a899703721ff400380350bba18e4009824b045e057c13986bd01e61d5c1948600802b0c8409687fc80270bbc176899703122282000c3210ffa005c00082491025000619087fd000204b441340018642003c1bb815505da000400f87fd049608bc0af86c30d0a04e43b3400f8642147c3fe40018642065c3fe801701f600441bb8015001e08e40008075027e010c41c8227029a135402085cd0072051c1df4011860e004a007c0170642065c3fe800f025a209c07d82491026005411b81050022009200ac32104961ff2008c0ed064203ec117823902be1af436388370356004400a822903de09641df8337010605142e9401589e20b9414983be802308b427b8010801f006403780151072003a01ac4510ecd001e14082ed02aa0b4c19082790372177416c86c10d861af435f86b30d8e1d5c41b8007007e0d5c3b340078c720c843fe8197002e0c4407d8007006a17ea003c2810ef224c40778431131a168c088800701ee006a023c3210ffa0be4190801701661ff2022c94304f2253200fc85510c609e43ea4011803e00441dc8ccd022603c415940418982014201ec0e10002053201dc42902320dc415940379992012201ac2331a321c2c11c82e48027040c0dd8013060a01d40f1403381f6013c0818307037601bc0568cd1020d00c617c8290805b123c24b830901b9008e12f82bb04c1003600681f48027045406b400f801a0352002c5910b2e0aca000c03d00d200f401b8061000209441808197006a089a000c061001a00dc01e803b01d6016c0078239002600dc006803d00c200ec075805b0492000400280410111004e05a8013001a192402f808106b60cda007c24b006d0016100805c800300340308037007603ac009800f0202041404980f3009a00040118279079e04b401682bd111e00144a0402d9062001443a4023864a03ac04983d500461f3c3ec87cd025a1f7422880330a8e05ca011c0eb01260af43f0812d102200162288cc904e5000601b803b01d6205401b803b01d624940798011007a00dc0068013001e04140808061007603ac020876701d6016c0268063032e089c0238001082613dc0758855082e256c08c80810046014c022804b000a00b2000c4f701d6024c42a889702aa01fc0008065006202f45944001817e030c0004065821a04d433b868102aa00c405080bd056605d42c883f11655018e1168196809b03ac4a1850304f20f5a01dc061001a004c0078101020a00dc01e80f300c608b402686570e3e092c0968249012608bc03282d702b215a4068827905421144139803a80cb00dc01e800d001e0104009810500c2018c116825105d61c7c11381e50402022464a83ab03b2045a031c32d032d0186020838280bb07f40e8405b813a08b411384d503fd00de01b8059865a234c0154037887200f411680371169014e0cd86410b2a0c240ad403f904a265413c8960800b12fc26a81d5007e012c2e4800502761dc4143838680a3135401f404589aa011425f803709f601640d381d503d60acc091804b0b1e15d4016404d892a123401f404b859e04c405b403f89fe00dc27d403b807e00ea024c15500361b0c16d4047862a0c44189891e808b021c01b81a8800b17140d68004807f170c16582c480770c344a44039811a0b9201bc3b509f2) (ReplayFast.packedGroup 1 0xb200040748439004e0004203802a800303ec000800f065a00ac0cb87fd102a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18362 : (runProg 6 (evenMask 217) (s18362,get4 s18362 0) p18362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h82 h88 h90 h92 h100 h102 h106 h112 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s18362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4802,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,(R Z6087 u70 70),Z970,Z970⟩,⟨Z2218,Z7331,Z2218,Z2218⟩,Z3200⟩,⟨⟨(R Z192 u100 100),(R Z5080 u22 22),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1235,Z6290,Z1235,Z1235⟩,(R u49 Z2510 49),Z3452⟩,⟨⟨(R u90 Z491 90),(R (R (R Z5381 u22 22) u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1537 90),Z6655,(R u90 Z1537 90),(R u90 Z1537 90)⟩,(R Z2698 u100 100),Z3701⟩,⟨⟨Z710,(R (R Z5767 u36 36) u100 100),Z710,Z710⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z7113 u92 92),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R u113 Z2958 113),Z4116⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z988 24),Z6139,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2267 u36 36) u48 48),Z7591,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,(R u127 Z3249 127)⟩,⟨⟨Z300,(R (R Z5154 u36 36) u100 100),Z300,Z300⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z6474 u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,(R u113 Z2536 113),Z3501⟩,⟨⟨(R u79 Z557 79),Z5595,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,Z6706,Z1606,Z1606⟩,(R Z2774 u38 38),Z3746⟩,⟨⟨(R u79 Z745 79),(R Z5838 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2040,Z7169,Z2040,Z2040⟩,(R u63 Z3025 63),(R (R Z4288 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4951 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R Z6199 u82 82),Z1072,Z1072⟩,⟨(R Z2343 u111 111),(R Z7651 u92 92),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u24 Z363 24),Z5265,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1402,(R Z6562 u118 118),Z1402,Z1402⟩,(R u113 Z2570 113),Z3593⟩,⟨⟨Z602,Z5651,Z602,Z602⟩,⟨(R (R Z1733 u36 36) u38 38),Z6817,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u127 Z2852 127),Z3830⟩,⟨⟨(R u79 Z789 79),Z5995,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2104,(R (R Z7234 u82 82) u92 92),Z2104,Z2104⟩,Z3094,(R (R Z4584 u36 36) u100 100)⟩⟩,⟨⟨⟨Z147,(R (R Z5016 u36 36) u100 100),Z147,Z147⟩,⟨(R Z1177 u88 88),Z6234,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7692,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3355⟩,⟨⟨(R u65 Z434 65),(R Z5352 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,Z6607,Z1491,Z1491⟩,Z2645,Z3647⟩,⟨⟨(R u79 Z647 79),(R (R Z5715 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1814 u100 100),(R (R Z6977 u70 70) u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2910 u88 88),Z3880⟩,⟨⟨(R Z888 u26 26),(R Z6038 u70 70),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2145,(R (R Z7255 u82 82) u118 118),Z2145,Z2145⟩,(R u127 Z3151 127),Z4755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z975 24),(R (R Z6095 u70 70) u118 118),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2236 u111 111),Z7357,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3222⟩,⟨⟨(R u1 Z200 1),(R Z5087 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),Z6323,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2524 49),Z3460⟩,⟨⟨(R Z507 u106 106),(R (R Z5401 u22 22) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1544 90),(R Z6667 u118 118),(R u90 Z1544 90),(R u90 Z1544 90)⟩,(R u49 Z2705 49),Z3718⟩,⟨⟨(R Z721 u70 70),(R (R (R Z5772 u36 36) u100 100) u106 106),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z7131,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,(R Z2987 u26 26),Z4168⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4908,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z6155,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u112 Z2287 112),Z7611,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z320 15),Z5178,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1345,Z6495,Z1345,Z1345⟩,Z2541,Z3540⟩,⟨⟨Z579,Z5603,Z579,Z579⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6721 u70 70),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R (R Z2778 u22 22) u38 38),Z3763⟩,⟨⟨(R u79 Z752 79),Z5943,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z7178 u82 82),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u127 Z3051 127),(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4986,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6210 u82 82),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2348,(R Z7662 u92 92),Z2348,Z2348⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u24 Z372 24),(R Z5315 u22 22),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1412,Z6570,Z1412,Z1412⟩,(R u49 Z2597 49),Z3616⟩,⟨⟨Z613,Z5661,Z613,Z613⟩,⟨(R Z1737 u38 38),(R Z6826 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2870,Z3858⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z6011,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z2131 u106 106),(R Z7238 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3108,Z4692⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5030,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1188 24),Z6254,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7743,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3375⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5363 u22 22) u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,Z6619,Z1499,Z1499⟩,(R Z2670 u36 36),Z3663⟩,⟨⟨Z669,Z5731,Z669,Z669⟩,⟨(R Z1892 u38 38),(R Z7045 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u49 Z2921 49),Z3884⟩,⟨⟨Z941,(R (R Z6054 u70 70) u92 92),Z941,Z941⟩,⟨Z2149,(R Z7269 u82 82),Z2149,Z2149⟩,(R u127 Z3162 127),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z6106,Z980,Z980⟩,⟨(R Z2241 u111 111),(R Z7429 u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z233 65),Z5125,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),Z6438,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2528 113),Z3488⟩,⟨⟨(R u15 Z531 15),(R Z5417 u22 22),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6687,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2719 49),Z3727⟩,⟨⟨(R u15 Z730 15),(R (R Z5781 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2004,Z7144,Z2004,Z2004⟩,(R u90 Z2995 90),(R Z4256 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4918,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),Z6166,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2318,Z7629,Z2318,Z2318⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5198 u22 22) u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,Z6538,Z1381,Z1381⟩,(R u49 Z2545 49),Z3572⟩,⟨⟨Z585,(R (R Z5614 u36 36) u100 100),Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6752 u82 82) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2834 127),Z3799⟩,⟨⟨(R u15 Z760 15),Z5958,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u112 Z2065 112),(R Z7199 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u127 Z3063 127),(R (R Z4516 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5000,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R Z6218 u82 82),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2367,(R Z7677 u92 92),Z2367,Z2367⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z5324 u22 22),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1420 u26 26),Z6583,(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u113 Z2622 113),Z3632⟩,⟨⟨(R Z617 u92 92),Z5681,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1786 u36 36),(R (R (R Z6905 u70 70) u82 82) u92 92),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u24 Z2875 24),Z3864⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6022 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2137,(R Z7243 u82 82),Z2137,Z2137⟩,(R Z3120 u92 92),Z4739⟩⟩,⟨⟨⟨Z178,Z5042,Z178,Z178⟩,⟨(R u24 Z1192 24),Z6263,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u112 Z2493 112),(R Z7761 u118 118),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3418⟩,⟨⟨Z455,(R Z5368 u22 22),Z455,Z455⟩,⟨Z1510,Z6631,Z1510,Z1510⟩,Z2682,Z3684⟩,⟨⟨Z691,Z5738,Z691,Z691⟩,⟨(R u102 Z1899 102),(R Z7052 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2940 113),(R Z3988 u22 22)⟩,⟨⟨Z951,(R Z6063 u70 70),Z951,Z951⟩,⟨Z2153,(R Z7284 u82 82),Z2153,Z2153⟩,Z3177,(R Z4784 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,Z6130,Z984,Z984⟩,⟨Z2252,(R Z7577 u92 92),Z2252,Z2252⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5140,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1321 90),(R Z6451 u92 92),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2532 113),Z3495⟩,⟨⟨(R u79 Z545 79),(R (R Z5470 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6695 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2744 113),Z3739⟩,⟨⟨(R u15 Z741 15),(R Z5817 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2024 u111 111),Z7159,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u90 Z3009 90),(R Z4272 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4941 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,(R (R Z6186 u82 82) u92 92),Z1053,Z1053⟩,⟨Z2338,(R Z7645 u92 92),Z2338,Z2338⟩,(R u63 Z3268 63)⟩,⟨⟨Z349,Z5211,Z349,Z349⟩,⟨(R Z1392 u92 92),Z6551,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2549 49),Z3585⟩,⟨⟨Z590,(R Z5635 u106 106),Z590,Z590⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6761 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2846 127),Z3814⟩,⟨⟨(R u15 Z766 15),Z5966,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2072 102),(R (R Z7228 u82 82) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3086,(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5009,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z6226 u82 82) u118 118),Z1167,Z1167⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z7681 u92 92),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3322⟩,⟨⟨Z406,(R (R (R Z5342 u22 22) u36 36) u100 100),Z406,Z406⟩,⟨Z1470,(R Z6594 u118 118),Z1470,Z1470⟩,(R u113 Z2633 113),Z3639⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1791,(R Z6929 u70 70),Z1791,Z1791⟩,(R Z2906 u118 118),Z3874⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6030 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2141,(R Z7247 u82 82),Z2141,Z2141⟩,(R u63 Z3125 63),Z4748⟩⟩,⟨⟨⟨Z188,(R Z5075 u22 22),Z188,Z188⟩,⟨(R u24 Z1202 24),Z6278,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7836,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3434⟩,⟨⟨(R Z480 u26 26),(R (R (R (R Z5375 u22 22) u36 36) u100 100) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1531 90),Z6643,(R u90 Z1531 90),(R u90 Z1531 90)⟩,Z2691,Z3692⟩,⟨⟨Z695,(R (R Z5762 u36 36) u100 100),Z695,Z695⟩,⟨(R u102 Z1951 102),Z7101,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u113 Z2952 113),Z4080⟩,⟨⟨Z965,(R Z6071 u70 70),Z965,Z965⟩,⟨Z2159,(R (R Z7288 u82 82) u118 118),Z2159,Z2159⟩,Z3195,(R (R Z4792 u22 22) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4803 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z971 24),(R Z6090 u70 70),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2219,(R Z7336 u92 92),Z2219,Z2219⟩,Z3201⟩,⟨⟨(R Z193 u100 100),(R (R Z5081 u22 22) u106 106),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1247,Z6291,Z1247,Z1247⟩,(R u49 Z2514 49),Z3454⟩,⟨⟨(R u90 Z497 90),(R (R Z5390 u22 22) u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1538 90),Z6659,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R Z2699 u100 100),Z3703⟩,⟨⟨Z716,(R (R (R Z5768 u36 36) u100 100) u106 106),Z716,Z716⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z7117 u92 92),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,Z2961,(R Z4126 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4865 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z989 24),Z6143,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u112 Z2274 112),Z7592,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z302 15),(R (R Z5156 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z6482 u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,(R u113 Z2537 113),Z3505⟩,⟨⟨Z562,Z5596,Z562,Z562⟩,⟨(R u24 Z1617 24),Z6707,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R Z2775 u22 22),Z3747⟩,⟨⟨(R u79 Z747 79),Z5855,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z7171,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,(R u63 Z3037 63),(R Z4310 u22 22)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4956 u36 36) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1074,(R Z6202 u82 82),Z1074,Z1074⟩,⟨(R Z2344 u111 111),(R Z7653 u92 92),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u24 Z365 24),(R (R Z5269 u36 36) u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1403,(R Z6563 u118 118),Z1403,Z1403⟩,(R u113 Z2575 113),Z3595⟩,⟨⟨Z606,(R (R Z5653 u36 36) u100 100),Z606,Z606⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6819 u92 92),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2855,Z3847⟩,⟨⟨(R u79 Z790 79),Z5999,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2105,(R (R Z7235 u82 82) u92 92),Z2105,Z2105⟩,Z3096,(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5018 u36 36) u100 100),Z158,Z158⟩,⟨(R Z1179 u88 88),Z6242,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7696,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3357⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5353 u22 22) u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1495,Z6611,Z1495,Z1495⟩,Z2647,Z3649⟩,⟨⟨(R u79 Z648 79),(R (R Z5716 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1815 u100 100),(R (R Z6979 u70 70) u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2911 u88 88) u118 118),Z3881⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6039 u70 70),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2146,(R Z7260 u82 82),Z2146,Z2146⟩,(R u127 Z3152 127),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4828 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z976 24),(R Z6099 u70 70),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2237 u111 111),Z7374,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u1 Z201 1),(R (R Z5092 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1262 90),Z6338,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2525 113),Z3463⟩,⟨⟨Z512,(R (R Z5402 u22 22) u106 106),Z512,Z512⟩,⟨(R u90 Z1545 90),Z6675,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u49 Z2706 49),Z3724⟩,⟨⟨(R Z722 u70 70),(R (R Z5774 u36 36) u100 100),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1977,Z7132,Z1977,Z1977⟩,(R Z2989 u26 26),Z4184⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4909,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z6159,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R Z2292 u100 100) u106 106),Z7617,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z328 79),Z5184,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,Z6519,Z1364,Z1364⟩,(R u49 Z2542 49),Z3546⟩,⟨⟨Z580,Z5605,Z580,Z580⟩,⟨(R Z1656 u88 88),(R Z6730 u70 70),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R (R Z2779 u22 22) u38 38),Z3765⟩,⟨⟨(R u79 Z754 79),(R Z5947 u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R Z7180 u82 82),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,(R u127 Z3056 127),(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4988,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R Z6211 u82 82),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2354,(R Z7664 u92 92),Z2354,Z2354⟩,(R u127 Z3297 127)⟩,⟨⟨Z386,(R Z5316 u22 22),Z386,Z386⟩,⟨Z1413,Z6571,Z1413,Z1413⟩,(R u49 Z2598 49),Z3618⟩,⟨⟨(R Z614 u92 92),(R (R Z5667 u36 36) u100 100),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u102 Z1757 102),Z6843,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2871,Z3859⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z6015,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2133 u106 106),(R Z7240 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3111,Z4732⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5035,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1189 24),Z6255,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7754,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3378⟩,⟨⟨(R u65 Z449 65),(R Z5365 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R Z6622 u118 118),Z1500,Z1500⟩,(R Z2671 u36 36),Z3665⟩,⟨⟨Z671,(R Z5735 u106 106),Z671,Z671⟩,⟨(R Z1893 u38 38),(R Z7048 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u49 Z2926 49),Z3885⟩,⟨⟨Z948,(R (R Z6055 u70 70) u92 92),Z948,Z948⟩,⟨Z2150,(R Z7275 u82 82),Z2150,Z2150⟩,(R u127 Z3163 127),Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4839 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z981 24),Z6107,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2242,(R Z7431 u92 92),Z2242,Z2242⟩,(R Z3228 u118 118)⟩,⟨⟨(R u65 Z237 65),(R (R Z5128 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1271 90),Z6445,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2529 113),Z3489⟩,⟨⟨(R u79 Z539 79),(R (R Z5454 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6690,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2738 113),Z3729⟩,⟨⟨(R u15 Z731 15),(R (R Z5782 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2009,Z7151,Z2009,Z2009⟩,(R u90 Z2998 90),(R Z4262 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4919,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1048 u22 22),(R Z6170 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2326,Z7631,Z2326,Z2326⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5201 u22 22) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1388 u92 92),Z6539,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2546 49),Z3575⟩,⟨⟨Z586,(R (R Z5615 u36 36) u100 100),Z586,Z586⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6753 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2837 127),Z3810⟩,⟨⟨(R u15 Z761 15),Z5959,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2066,(R Z7222 u82 82),Z2066,Z2066⟩,Z3071,Z4548⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5001,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R Z6219 u82 82),Z1129,Z1129⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7678 u92 92),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3317⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z5325 u22 22),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1447,Z6587,Z1447,Z1447⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨Z618,(R Z5692 u106 106),Z618,Z618⟩,⟨(R Z1787 u36 36),(R (R Z6906 u70 70) u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u24 Z2878 24),Z3866⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6023 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2138,(R Z7244 u82 82),Z2138,Z2138⟩,(R Z3121 u92 92),Z4740⟩⟩,⟨⟨⟨Z179,Z5054,Z179,Z179⟩,⟨(R u24 Z1199 24),Z6266,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u112 Z2497 112),Z7762,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3420⟩,⟨⟨Z459,(R Z5370 u22 22),Z459,Z459⟩,⟨Z1516,Z6635,Z1516,Z1516⟩,Z2684,Z3689⟩,⟨⟨Z692,Z5750,Z692,Z692⟩,⟨(R u102 Z1900 102),Z7067,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u113 Z2943 113),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z952,(R Z6066 u70 70),Z952,Z952⟩,⟨Z2154,(R (R Z7285 u82 82) u118 118),Z2154,Z2154⟩,Z3182,(R Z4787 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,Z6131,Z985,Z985⟩,⟨Z2258,Z7578,Z2258,Z2258⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5141 u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1324 90),(R Z6454 u92 92),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2533 113),Z3496⟩,⟨⟨(R u79 Z550 79),(R (R Z5471 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6699,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2745 113),Z3741⟩,⟨⟨(R u79 Z742 79),(R Z5820 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2027 u111 111),Z7162,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z3012 u106 106),(R (R (R Z4274 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4942 u22 22) u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1059,(R Z6194 u82 82),Z1059,Z1059⟩,⟨Z2339,(R Z7646 u92 92),Z2339,Z2339⟩,(R u63 Z3269 63)⟩,⟨⟨Z353,(R (R Z5212 u36 36) u100 100),Z353,Z353⟩,⟨Z1393,Z6555,Z1393,Z1393⟩,(R u49 Z2550 49),Z3586⟩,⟨⟨Z591,(R Z5636 u106 106),Z591,Z591⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6762 u82 82) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2847 127),Z3816⟩,⟨⟨(R u79 Z785 79),(R Z5982 u92 92),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u112 Z2076 112),(R (R Z7229 u82 82) u92 92),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3087,(R (R Z4570 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5011,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,(R (R Z6227 u82 82) u118 118),Z1168,Z1168⟩,⟨(R u112 Z2377 112),(R (R Z7685 u92 92) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3324⟩,⟨⟨(R u1 Z414 1),(R (R Z5345 u22 22) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R Z6595 u118 118),Z1471,Z1471⟩,(R u113 Z2634 113),Z3641⟩,⟨⟨(R u15 Z634 15),(R (R Z5711 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,(R Z6970 u70 70),Z1808,Z1808⟩,(R (R Z2907 u88 88) u118 118),Z3875⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z6031 u70 70),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2142,(R Z7249 u82 82),Z2142,Z2142⟩,(R u63 Z3127 63),Z4749⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5076 u22 22),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z6279,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z7839,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3437⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5376 u22 22) u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1532 90),(R Z6646 u118 118),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R Z2694 u100 100),Z3694⟩,⟨⟨Z703,(R (R Z5763 u36 36) u100 100),Z703,Z703⟩,⟨(R u102 Z1952 102),Z7106,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u113 Z2953 113),(R (R Z4084 u36 36) u100 100)⟩,⟨⟨Z966,(R Z6075 u70 70),Z966,Z966⟩,⟨Z2191,(R (R Z7290 u82 82) u118 118),Z2191,Z2191⟩,Z3196,(R Z4796 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,(R Z6091 u70 70),Z973,Z973⟩,⟨Z2224,(R Z7338 u92 92),Z2224,Z2224⟩,Z3210⟩,⟨⟨Z194,(R Z5083 u22 22),Z194,Z194⟩,⟨Z1248,Z6310,Z1248,Z1248⟩,(R u49 Z2515 49),Z3456⟩,⟨⟨(R u90 Z499 90),(R Z5392 u22 22),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1539 90),Z6662,(R u90 Z1539 90),(R u90 Z1539 90)⟩,Z2700,Z3708⟩,⟨⟨(R Z718 u70 70),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z7118,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,Z2965,(R Z4128 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4866 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1006,Z6147,Z1006,Z1006⟩,⟨(R u112 Z2275 112),Z7596,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z305 15),Z5166,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R Z6487 u92 92) u118 118),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,(R u113 Z2538 113),Z3517⟩,⟨⟨Z565,(R (R Z5598 u36 36) u100 100),Z565,Z565⟩,⟨(R u24 Z1624 24),(R Z6711 u118 118),(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R (R Z2776 u22 22) u38 38),Z3749⟩,⟨⟨(R u79 Z748 79),Z5856,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z7172 u118 118),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,(R u127 Z3045 127),(R Z4312 u22 22)⟩⟩,⟨⟨⟨Z88,Z4979,Z88,Z88⟩,⟨Z1075,(R Z6203 u82 82),Z1075,Z1075⟩,⟨(R Z2345 u111 111),(R Z7655 u92 92),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z366,(R (R (R Z5270 u36 36) u100 100) u106 106),Z366,Z366⟩,⟨Z1404,Z6566,Z1404,Z1404⟩,(R (R Z2593 u82 82) u118 118),Z3613⟩,⟨⟨Z609,Z5655,Z609,Z609⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6822 u92 92),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2859,Z3848⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z6003,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2109,(R (R (R Z7236 u82 82) u92 92) u118 118),Z2109,Z2109⟩,Z3099,(R Z4652 u106 106)⟩⟩,⟨⟨⟨Z162,(R (R Z5019 u36 36) u100 100),Z162,Z162⟩,⟨(R Z1180 u88 88),(R Z6246 u92 92),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 Z2390 112),Z7722,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3359⟩,⟨⟨(R u65 Z440 65),(R (R Z5356 u22 22) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1496,Z6615,Z1496,Z1496⟩,(R Z2668 u36 36),Z3651⟩,⟨⟨(R u79 Z658 79),(R Z5725 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R (R (R Z6980 u70 70) u92 92) u118 118),Z1817,Z1817⟩,Z2912,Z3882⟩,⟨⟨Z917,(R Z6042 u70 70),Z917,Z917⟩,⟨Z2147,(R Z7266 u82 82),Z2147,Z2147⟩,(R u127 Z3153 127),(R (R Z4758 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4831 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z977 24),(R Z6102 u82 82),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2238 u111 111),(R Z7395 u118 118),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u1 Z213 1),Z5097,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1264 90),(R Z6343 u118 118),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2526 113),Z3465⟩,⟨⟨(R u15 Z518 15),(R Z5415 u22 22),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1550,Z6679,Z1550,Z1550⟩,(R u49 Z2707 49),Z3725⟩,⟨⟨(R Z723 u70 70),(R (R Z5776 u36 36) u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1978,Z7133,Z1978,Z1978⟩,(R Z2990 u26 26),(R (R Z4216 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4910,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z6162 u118 118),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2295,Z7622,Z2295,Z2295⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z331 79),(R Z5193 u22 22),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,Z6522,Z1366,Z1366⟩,(R u49 Z2543 49),Z3547⟩,⟨⟨Z581,Z5607,Z581,Z581⟩,⟨(R (R Z1657 u88 88) u92 92),Z6747,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,Z2806,Z3793⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5954 u70 70),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u102 Z2059 102),(R Z7185 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z3057 127),Z4464⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4991,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z6214 u82 82),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2355,(R Z7668 u92 92),Z2355,Z2355⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z397,(R (R (R Z5317 u22 22) u36 36) u100 100),Z397,Z397⟩,⟨(R Z1415 u26 26),Z6575,(R Z1415 u26 26),(R Z1415 u26 26)⟩,(R u49 Z2610 49),Z3619⟩,⟨⟨(R Z615 u92 92),(R (R Z5669 u36 36) u100 100),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6900 u70 70),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u24 Z2872 24),Z3861⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6018,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2134 u106 106),(R Z7241 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3114,Z4733⟩⟩,⟨⟨⟨Z173,(R Z5039 u106 106),Z173,Z173⟩,⟨(R u24 Z1190 24),Z6258,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7758,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3380⟩,⟨⟨(R u65 Z450 65),(R (R Z5366 u22 22) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R Z6623 u118 118),Z1503,Z1503⟩,(R Z2673 u36 36),Z3666⟩,⟨⟨Z688,(R Z5736 u106 106),Z688,Z688⟩,⟨(R Z1894 u38 38),(R Z7050 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2927 49),Z3886⟩,⟨⟨Z949,(R Z6059 u70 70),Z949,Z949⟩,⟨Z2151,(R (R Z7276 u82 82) u118 118),Z2151,Z2151⟩,(R u127 Z3164 127),(R (R Z4774 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4849 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z982 24),(R Z6123 u92 92),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2245,(R (R Z7432 u92 92) u118 118),Z2245,Z2245⟩,(R Z3229 u118 118)⟩,⟨⟨(R u65 Z238 65),(R Z5131 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,Z6446,Z1287,Z1287⟩,(R u113 Z2530 113),Z3491⟩,⟨⟨(R u79 Z543 79),Z5461,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6691,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2739 113),Z3732⟩,⟨⟨(R u15 Z734 15),(R (R Z5786 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2015,Z7157,Z2015,Z2015⟩,(R u90 Z3004 90),(R Z4264 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4920,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R Z6174 u82 82),Z1051,Z1051⟩,⟨Z2327,(R Z7632 u118 118),Z2327,Z2327⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z343 79),(R Z5205 u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1389 u92 92),Z6543,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u49 Z2547 49),Z3579⟩,⟨⟨Z587,(R Z5625 u106 106),Z587,Z587⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6754 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2840 127),Z3811⟩,⟨⟨(R u15 Z763 15),(R Z5962 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u112 (R u102 Z2070 102) 112),(R Z7226 u82 82),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,Z3080,(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5002 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1130 24),(R Z6222 u82 82),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z7679 u92 92),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3318⟩,⟨⟨(R Z404 u88 88),(R Z5326 u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1452,Z6590,Z1452,Z1452⟩,(R u113 Z2624 113),Z3635⟩,⟨⟨(R u15 Z621 15),Z5693,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u36 36),(R (R Z6912 u70 70) u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2891,Z3868⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6026,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2139,(R Z7245 u82 82),Z2139,Z2139⟩,(R Z3122 u92 92),(R (R Z4741 u36 36) u100 100)⟩⟩,⟨⟨⟨Z181,Z5055,Z181,Z181⟩,⟨(R u24 Z1200 24),Z6270,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u112 Z2498 112),(R Z7766 u118 118),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3432⟩,⟨⟨Z470,(R Z5371 u22 22),Z470,Z470⟩,⟨(R u90 Z1527 90),Z6639,(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2686,Z3690⟩,⟨⟨Z693,Z5752,Z693,Z693⟩,⟨(R u102 Z1906 102),Z7081,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2946 113),Z4052⟩,⟨⟨Z960,(R Z6067 u70 70),Z960,Z960⟩,⟨Z2155,(R Z7286 u82 82),Z2155,Z2155⟩,Z3188,(R Z4788 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z6134,Z986,Z986⟩,⟨(R (R Z2263 u36 36) u48 48),Z7582,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5149 u36 36) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1333 90),(R Z6455 u92 92),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u113 Z2534 113),Z3498⟩,⟨⟨(R u79 Z551 79),(R (R Z5472 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6702 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2750 u118 118),Z3742⟩,⟨⟨(R u79 Z743 79),Z5823,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2028 u111 111),Z7163,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3018,(R (R (R Z4276 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4949 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z6195 u82 82),Z1070,Z1070⟩,⟨Z2341,(R Z7647 u92 92),Z2341,Z2341⟩,(R u63 Z3271 63)⟩,⟨⟨(R u24 Z356 24),Z5219,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1400,Z6558,Z1400,Z1400⟩,(R u49 Z2551 49),Z3589⟩,⟨⟨Z593,Z5638,Z593,Z593⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6767 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2849 127),Z3817⟩,⟨⟨(R u79 Z787 79),Z5990,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,(R (R Z7231 u82 82) u92 92),Z2083,Z2083⟩,Z3089,(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5013 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1174,(R Z6230 u82 82),Z1174,Z1174⟩,⟨(R u112 Z2378 112),Z7688,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3326⟩,⟨⟨(R u1 Z415 1),(R Z5350 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,Z6599,Z1478,Z1478⟩,(R u113 Z2635 113),Z3642⟩,⟨⟨(R u79 Z645 79),(R (R Z5712 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1812 u100 100),(R (R Z6972 u70 70) u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R (R Z2908 u88 88) u118 118),Z3878⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z6034 u70 70) u82 82),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2143,(R Z7252 u82 82),Z2143,Z2143⟩,(R u63 Z3128 63),Z4750⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5077 u22 22),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z6282,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z7845,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3439⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5379 u22 22) u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1533 90),(R Z6647 u118 118),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R Z2696 u100 100),Z3696⟩,⟨⟨Z704,(R (R Z5765 u36 36) u100 100),Z704,Z704⟩,⟨(R u102 Z1955 102),(R Z7108 u92 92),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u113 Z2955 113),Z4098⟩,⟨⟨Z967,(R Z6079 u70 70),Z967,Z967⟩,⟨Z2212,(R Z7291 u82 82),Z2212,Z2212⟩,Z3197,(R Z4797 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4826,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z974,(R (R Z6094 u70 70) u118 118),Z974,Z974⟩,⟨Z2229,(R Z7340 u92 92),Z2229,Z2229⟩,Z3216⟩,⟨⟨(R u1 Z195 1),(R Z5085 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1259 u26 26),Z6314,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2518 49),Z3458⟩,⟨⟨(R u90 Z502 90),(R (R Z5400 u22 22) u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1543 90),Z6663,(R u90 Z1543 90),(R u90 Z1543 90)⟩,(R u49 Z2701 49),Z3716⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z7122,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,Z2977,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4867 u36 36) u100 100),Z35,Z35⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z6151,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2278,Z7604,Z2278,Z2278⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z309 15),(R Z5177 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z6494,Z1341,Z1341⟩,(R u113 Z2540 113),Z3524⟩,⟨⟨Z573,(R Z5601 u106 106),Z573,Z573⟩,⟨Z1629,(R (R Z6719 u70 70) u92 92),Z1629,Z1629⟩,(R (R Z2777 u22 22) u38 38),Z3756⟩,⟨⟨(R u79 Z751 79),Z5891,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7176 u82 82) u92 92),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3050 127),Z4428⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4981 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6207 u82 82),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R Z2347 u111 111),(R Z7659 u92 92),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u24 Z369 24),(R (R Z5274 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1411,Z6567,Z1411,Z1411⟩,Z2594,Z3614⟩,⟨⟨(R Z612 u92 92),(R Z5656 u106 106),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1736 u36 36),(R Z6824 u92 92),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u24 Z2863 24),Z3854⟩,⟨⟨(R u79 Z792 79),Z6007,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2130 u106 106),(R (R Z7237 u82 82) u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3105,Z4688⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5029 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1187 24),Z6250,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u102 Z2394 102),Z7736,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3372⟩,⟨⟨(R u65 Z441 65),(R Z5362 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1497,Z6618,Z1497,Z1497⟩,Z2669,Z3661⟩,⟨⟨(R u79 Z660 79),Z5726,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,(R Z6996 u70 70),Z1871,Z1871⟩,(R u49 Z2920 49),Z3883⟩,⟨⟨Z940,(R Z6051 u70 70),Z940,Z940⟩,⟨Z2148,(R Z7267 u82 82),Z2148,Z2148⟩,(R u127 Z3154 127),(R Z4768 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4836,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R Z6103 u82 82),Z978,Z978⟩,⟨(R Z2240 u111 111),Z7422,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3226⟩,⟨⟨(R u65 Z232 65),Z5124,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1265 90),Z6410,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2527 113),Z3467⟩,⟨⟨(R u15 Z519 15),(R Z5416 u22 22),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1553,(R Z6683 u118 118),Z1553,Z1553⟩,(R u49 Z2718 49),Z3726⟩,⟨⟨(R u15 Z727 15),(R (R Z5780 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2001,Z7136,Z2001,Z2001⟩,Z2992,(R Z4254 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4913,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z6163 u118 118),Z1023,Z1023⟩,⟨Z2300,Z7626,Z2300,Z2300⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z334 79),(R Z5197 u22 22),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1367,Z6535,Z1367,Z1367⟩,(R u49 Z2544 49),Z3553⟩,⟨⟨Z583,(R (R Z5612 u36 36) u100 100),Z583,Z583⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6748 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2814 63),Z3794⟩,⟨⟨(R u15 Z759 15),(R Z5955 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z2060 102),(R (R Z7186 u82 82) u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u127 Z3061 127),(R (R Z4515 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4999,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),(R Z6215 u82 82),(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2358,(R Z7673 u92 92),Z2358,Z2358⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5320 u22 22) u106 106),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1416 u26 26),Z6579,(R Z1416 u26 26),(R Z1416 u26 26)⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R Z616 u92 92),(R (R Z5671 u36 36) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1765,(R (R Z6901 u70 70) u82 82),Z1765,Z1765⟩,(R u24 Z2874 24),Z3863⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6019,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,(R Z7242 u82 82),Z2135,Z2135⟩,(R Z3119 u92 92),Z4738⟩⟩,⟨⟨⟨Z175,(R Z5040 u106 106),Z175,Z175⟩,⟨(R u24 Z1191 24),Z6262,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u112 Z2491 112),Z7760,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3417⟩,⟨⟨(R u65 Z452 65),(R Z5367 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,Z6627,Z1504,Z1504⟩,Z2678,Z3670⟩,⟨⟨Z689,(R Z5737 u106 106),Z689,Z689⟩,⟨(R Z1896 u38 38),(R (R Z7051 u82 82) u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2932 49),(R Z3986 u22 22)⟩,⟨⟨Z950,(R Z6062 u70 70),Z950,Z950⟩,⟨Z2152,(R Z7278 u82 82),Z2152,Z2152⟩,(R u127 Z3166 127),Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4852 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z983 24),Z6127,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2246,(R Z7573 u92 92),Z2246,Z2246⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z239 65),(R (R Z5138 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1320 90),Z6447,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2531 113),Z3493⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6694 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2743 113),Z3735⟩,⟨⟨(R u15 Z737 15),(R (R Z5787 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2016,Z7158,Z2016,Z2016⟩,(R u90 Z3006 90),(R Z4270 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4939 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1052,(R Z6182 u82 82),Z1052,Z1052⟩,⟨Z2328,(R Z7643 u92 92),Z2328,Z2328⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z346 79),(R Z5207 u22 22),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1390 u92 92),Z6547,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u49 Z2548 49),Z3581⟩,⟨⟨Z588,Z5626,Z588,Z588⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6759 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2841 127),Z3813⟩,⟨⟨(R u15 Z764 15),(R Z5963 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R (R Z7227 u82 82) u92 92),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,Z3085,(R (R (R Z4564 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5007,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R Z6223 u82 82),Z1155,Z1155⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z7680 u92 92) u118 118),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3320⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5341 u22 22),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1456,Z6591,Z1456,Z1456⟩,(R u113 Z2632 113),Z3637⟩,⟨⟨(R u15 Z622 15),(R (R Z5709 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1789 u36 36),(R (R Z6914 u70 70) u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2902,Z3873⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6027,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2140,(R (R Z7246 u82 82) u118 118),Z2140,Z2140⟩,(R Z3123 u92 92),(R Z4744 u106 106)⟩⟩,⟨⟨⟨Z184,(R Z5073 u22 22),Z184,Z184⟩,⟨(R u24 Z1201 24),Z6274,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z7833,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,Z3433⟩,⟨⟨Z472,(R Z5372 u22 22),Z472,Z472⟩,⟨Z1528,Z6642,Z1528,Z1528⟩,Z2688,Z3691⟩,⟨⟨Z694,(R (R (R Z5761 u36 36) u100 100) u106 106),Z694,Z694⟩,⟨Z1923,Z7097,Z1923,Z1923⟩,(R u113 Z2947 113),Z4072⟩,⟨⟨Z964,(R Z6070 u70 70),Z964,Z964⟩,⟨Z2156,(R Z7287 u82 82),Z2156,Z2156⟩,Z3194,(R (R (R Z4789 u22 22) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4860 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z987 24),Z6135,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2264 u36 36) u48 48),Z7587,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5152 u36 36) u100 100),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z6458 u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,(R u113 Z2535 113),Z3500⟩,⟨⟨(R u79 Z555 79),Z5587,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6703 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2755,Z3745⟩,⟨⟨(R u79 Z744 79),Z5827,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2030,Z7166,Z2030,Z2030⟩,(R u63 Z3024 63),(R (R Z4286 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4950 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1071,(R Z6198 u82 82),Z1071,Z1071⟩,⟨(R Z2342 u111 111),(R (R Z7650 u92 92) u118 118),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u24 Z359 24),(R (R Z5258 u36 36) u100 100),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1401,Z6559,Z1401,Z1401⟩,(R u113 Z2569 113),Z3591⟩,⟨⟨Z600,Z5650,Z600,Z600⟩,⟨Z1712,Z6769,Z1712,Z1712⟩,(R u127 Z2850 127),Z3823⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5991,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2084,(R (R Z7233 u82 82) u92 92),Z2084,Z2084⟩,Z3091,(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5014 u36 36) u100 100) u106 106),Z141,Z141⟩,⟨(R Z1176 u88 88),(R Z6231 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2382 102),Z7691,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3352⟩,⟨⟨(R u1 Z426 1),(R Z5351 u22 22),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,Z6603,Z1482,Z1482⟩,(R u113 Z2636 113),Z3645⟩,⟨⟨(R u79 Z646 79),(R (R Z5714 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1813 u100 100),(R (R Z6975 u70 70) u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2909 u88 88) u118 118),Z3879⟩,⟨⟨(R Z887 u22 22),(R (R Z6035 u70 70) u82 82),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2144,(R Z7254 u82 82),Z2144,Z2144⟩,(R u63 Z3140 63),(R Z4752 u22 22)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R (R Z5078 u22 22) u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z6286 u118 118),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,(R u112 (R Z2505 u111 111) 112),Z3451⟩,⟨⟨(R u90 Z488 90),(R (R (R Z5380 u22 22) u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1535,Z6651,Z1535,Z1535⟩,(R Z2697 u100 100),Z3697⟩,⟨⟨Z709,(R (R Z5766 u36 36) u100 100),Z709,Z709⟩,⟨(R u102 Z1961 102),(R Z7112 u92 92),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u113 Z2956 113),Z4100⟩,⟨⟨Z969,(R Z6083 u70 70),Z969,Z969⟩,⟨Z2217,(R (R Z7292 u82 82) u118 118),Z2217,Z2217⟩,Z3198,(R Z4798 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18362 ok18362)
