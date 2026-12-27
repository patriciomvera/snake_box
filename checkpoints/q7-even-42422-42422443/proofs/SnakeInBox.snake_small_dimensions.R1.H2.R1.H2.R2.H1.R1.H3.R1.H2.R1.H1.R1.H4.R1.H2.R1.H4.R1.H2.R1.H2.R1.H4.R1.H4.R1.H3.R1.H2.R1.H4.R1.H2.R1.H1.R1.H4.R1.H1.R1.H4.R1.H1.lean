import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s37195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 909407) (lf 1044957722250641476) (lf 57349)) (node (lf 86322065875085) (lf 810737553593761820) (lf 7453232293481722200100) (lf 86322065875085)) (node (lf 102816351084699) (lf 8043600154838469885976) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 1008911876090331200) (lf 778331) (lf 778331))) (node (node (lf 40133852209159) (lf 3473689) (lf 8559955857719852957704) (lf 40133852209159)) (node (lf 1351717) (lf 878307492667850806) (lf 8560199068592405823526) (lf 1351717)) (node (lf 56630687899719) (lf 8043591149838238384156) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577798375) (lf 9150593980134220103758) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892968591) (lf 3490125) (lf 1098953083654471688) (lf 13892968591)) (node (lf 16040452267) (lf 138546787221539) (lf 107759388033092) (lf 16040452267)) (node (lf 59929625469003) (lf 7600959373956556062766) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 945832893937762316) (lf 16040714415) (lf 16040714415))) (node (node (lf 3691175955) (lf 3416479) (lf 9002920912068589207564) (lf 3691175955)) (node (lf 828761849185206420) (lf 864770298393133072) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104422856248672326) (lf 9150666023434607001652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880279) (lf 1099000915631702052) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335431) (lf 9445859000902036996286) (lf 945866978798223434) (lf 1335431)) (node (lf 516119) (lf 1008895937198424092) (lf 8560090981101837107236) (lf 516119)) (node (lf 483357) (lf 8043645190834743672856) (lf 483357) (lf 483357)) (node (lf 843877) (lf 963880277192048712) (lf 843877) (lf 843877))) (node (node (lf 900803498022609028) (lf 3326251) (lf 6789149491433807593480) (lf 900803498022609028)) (node (lf 819750800901554310) (lf 1008908582051905594) (lf 8560181056392919564330) (lf 819750800901554310)) (node (lf 1646665) (lf 7600923335263932383260) (lf 1646665) (lf 1646665)) (node (lf 8121032805) (lf 122606687084582) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187977) (lf 3359067) (lf 6272631652368769122316) (lf 1187977)) (node (lf 32439284441139) (lf 1135026965952036954) (lf 111057922916426) (lf 32439284441139)) (node (lf 13893198023) (lf 9298239972726016966702) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 801722103908155412) (lf 7852679219) (lf 7852679219))) (node (node (lf 18143619751945) (lf 878300893047848976) (lf 7453223277486374420500) (lf 18143619751945)) (node (lf 135802102669463) (lf 1116971880478769168) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711868617) (lf 927841584031563830) (lf 16711868617) (lf 16711868617)) (node (lf 16712130805) (lf 122606687453222) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 4630683653) (lf 17249018097) (lf 127550328922204) (lf 4630683653)) (node (lf 1564815) (lf 107214061273134) (lf 9002902910864219226148) (lf 1564815)) (node (lf 516151) (lf 1008889885857775640) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 9150566955237920948296) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3522871) (lf 801715506637062152) (lf 7453250302387237781643)) (node (lf 1333122668064718884) (lf 1008911876090257472) (lf 909824988512075826) (lf 1333122668064718884)) (node (lf 13490512009) (lf 1008892084881031196) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 828737104602660872) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161207443) (lf 3162467) (lf 6567806579146423091212) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 8264825971336519286800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131956429406408) (lf 7896071253637961613364) (lf 131956429406408) (lf 131956429406408)) (node (lf 9224480056519836713138) (lf 122605479493652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094446217) (lf 1134996725959720976) (lf 765693307761541140) (lf 101715094446217)) (node (lf 3825655833) (lf 7084252369413516525592) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 7379562422871689527354) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255332411) (lf 1004403883919212594) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 6789032397843495747592) (lf 4764803079)) (node (lf 15100813469) (lf 900827139937992756) (lf 6789167522324991524902) (lf 15100813469)) (node (lf 680003) (lf 9150566928849641881624) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1008926169741606988) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3342661) (lf 882780301003620360) (lf 1171471)) (node (lf 7315218469) (lf 1080973869248479267) (lf 1044936275599786040) (lf 7315218469)) (node (lf 50033081278475) (lf 9298167905236374257692) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 105012488142856) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 3539313) (lf 8560117989505461846028) (lf 10537312403)) (node (lf 64325255864341) (lf 7084360451406527102992) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309248211) (lf 1080962874132234292) (lf 16309248211) (lf 16309248211)) (node (lf 136905641205941) (lf 1004411579561197604) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14698127515) (lf 107212584878104) (lf 7453376399873705295892) (lf 14698127515)) (node (lf 106115288719513) (lf 8855220865286147522584) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725987057755) (lf 9150593969139103825978) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 1044940129259290680) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 90119) (lf 2105583) (lf 1099000917779185732) (lf 90119)) (node (lf 87971467575444) (lf 837759151358033948) (lf 9002758795676143108132) (lf 87971467575444)) (node (lf 855786745484361882) (lf 9297978751853001097240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827035) (lf 8265069192104676802624) (lf 1827035) (lf 1827035))) (node (node (lf 4899020805) (lf 3391773) (lf 6272631650169745866760) (lf 4899020805)) (node (lf 125906229436549) (lf 963877534855512118) (lf 9002956955159259398182) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 9297969746852769595420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 8855419057754612645974) (lf 16040911015) (lf 16040911015))) (node (node (lf 1224988445433233416) (lf 3490127) (lf 6051198665889813790732) (lf 1224988445433233416)) (node (lf 131403384971407) (lf 1008919579315667022) (lf 7748542346939895201862) (lf 131403384971407)) (node (lf 51132458639373) (lf 927837185985052718) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 1044940126306500620) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10268893319) (lf 3441023) (lf 1044912086343974924) (lf 10268893319)) (node (lf 1098979476296204436) (lf 9150449830861283524624) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14430134471) (lf 8264979114614571089974) (lf 14430134471) (lf 14430134471)) (node (lf 16577650871) (lf 1004403883113906214) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597579) (lf 8658067553) (lf 1044957722653294666) (lf 1597579)) (node (lf 1319067) (lf 1116982328255512604) (lf 828752497564123172) (lf 1319067)) (node (lf 4362510365) (lf 9298023787849274884120) (lf 4362510365) (lf 4362510365)) (node (lf 843843) (lf 1117002666804346952) (lf 843843) (lf 843843))) (node (node (lf 2885804043) (lf 3457327) (lf 8560036922513145774088) (lf 2885804043)) (node (lf 8486322024707295297670) (lf 1116994973108994106) (lf 93465736871978) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 9298023790048298139676) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 127558314950719) (lf 8121032777) (lf 8121032777))) (node (node (lf 1812111379) (lf 3244381) (lf 7305649320498383061004) (lf 1812111379)) (node (lf 63225878437907) (lf 1117024662070427760) (lf 1044950569250947154) (lf 63225878437907)) (node (lf 13893165199) (lf 8855256909476329340980) (lf 13893165199) (lf 13893165199)) (node (lf 8255332403) (lf 1004410478975811604) (lf 8255332403) (lf 8255332403))) (node (node (lf 10330320810210796666888) (lf 878304191582781456) (lf 738671709997269012) (lf 10330320810210796666888)) (node (lf 9076653869361651925158) (lf 8855401004873196158992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040033) (lf 1135007169977614390) (lf 2040033) (lf 2040033)) (node (lf 17249018101) (lf 1004403883382341674) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 11074084997) (lf 17248821441) (lf 134155384815708) (lf 11074084997)) (node (lf 2214830097) (lf 1080959579020197934) (lf 909817291930681380) (lf 2214830097)) (node (lf 1564855) (lf 7896134288639582126104) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 9150666034429723279432) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3350935) (lf 7231952413996934955016) (lf 42333143965709)) (node (lf 3959808043) (lf 1116999922857476160) (lf 1044932977333436466) (lf 3959808043)) (node (lf 13490495625) (lf 7896134290838605381660) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 1004410478170505224) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 7453250294686092181516) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 6641530507245635469328) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069697294480) (lf 9150449850652492824628) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936103172250681396) (lf 1004393987374891044) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10805780617) (lf 878287699444989976) (lf 8560090972305744085012) (lf 10805780617)) (node (lf 35737953542169) (lf 7895909108658213191704) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357961242) (lf 9298023806540972556346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 122607492628530) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10134560903) (lf 3440913) (lf 630578720796672008) (lf 10134560903)) (node (lf 12953329809) (lf 963869287243235380) (lf 801732000385220646) (lf 12953329809)) (node (lf 1728707) (lf 9298167903037351002136) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1080987063388209228) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301739535) (lf 3260743) (lf 891787499184635912) (lf 5301739535)) (node (lf 303117) (lf 1135017070347386952) (lf 9003056044246666379320) (lf 303117)) (node (lf 99740291179273090748661770) (lf 810743595539005486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 666609717040283660) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537345173) (lf 3309941) (lf 7453367388276404027404) (lf 10537345173)) (node (lf 64324987297813) (lf 8264952072126085890064) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728661) (lf 8265069185507607035956) (lf 1728661) (lf 1728661)) (node (lf 16980549813) (lf 945846088077295652) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698111115) (lf 963877532842246168) (lf 909808495837659156) (lf 14698111115)) (node (lf 136902151184565) (lf 7084360455804573614104) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718605853) (lf 9298276008120105762874) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 122607895412792) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056431) (lf 108858027245638) (lf 77978150488493595035746308)) (node (lf 270363) (lf 900827138327379996) (lf 7453250307880231714852) (lf 270363)) (node (lf 9224227823600260169882) (lf 8264979098121896673304) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010313249) (lf 9298140903429819285568) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 4899151881) (lf 3490079) (lf 7305649318299359805448) (lf 4899151881)) (node (lf 1026919682161262724) (lf 1116999922186387510) (lf 1098969576329019430) (lf 1026919682161262724)) (node (lf 118211393167559) (lf 9150404801462079504412) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 9298167939321234718810) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956877) (lf 3227987) (lf 6789068428839538032652) (lf 9731956877)) (node (lf 16174669969) (lf 981902379597906006) (lf 8560235114981610897478) (lf 16174669969)) (node (lf 12249124504285601153036) (lf 1135002771931103278) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194345) (lf 1098955282677751820) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429642899) (lf 109964249595939) (lf 9003056020057410568204) (lf 14429642899)) (node (lf 93696104730989123407855654) (lf 7896107262643771342864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 8265006136212335362102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 1004413778718703654) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 872488965) (lf 8658034753) (lf 1099000918181838922) (lf 872488965)) (node (lf 1826977) (lf 810743601377476654) (lf 7305793448880598712356) (lf 1826977)) (node (lf 8389140509) (lf 8043681219631762702360) (lf 8389140509) (lf 8389140509)) (node (lf 942115) (lf 8855365006862502707272) (lf 942115) (lf 942115))) (node (node (lf 10403029131) (lf 3277107) (lf 7231889363602151653384) (lf 10403029131)) (node (lf 3825524745) (lf 900827140743299136) (lf 9002839868166017318962) (lf 3825524745)) (node (lf 13490512069) (lf 8043681221830785957916) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063176) (lf 1004384089891045384) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3422773267) (lf 3318163) (lf 8560027917512914272268) (lf 3422773267)) (node (lf 102816619602099) (lf 5756068777307456864272) (lf 127550597431388) (lf 102816619602099)) (node (lf 13893181585) (lf 837768491838160948) (lf 13893181585) (lf 13893181585)) (node (lf 16846332147) (lf 1004413777510744084) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428900450345582600) (lf 89619861962768) (lf 8560036929110215540756) (lf 10330428900450345582600)) (node (lf 1515577) (lf 9150593946049359642640) (lf 1515577) (lf 1515577)) (node (lf 2039961) (lf 8265105215404137693238) (lf 2039961) (lf 2039961)) (node (lf 17249018089) (lf 945849386612178986) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 1099005860212703327) (lf 13221601413)) (node (lf 4362346521) (lf 1135002774548742190) (lf 945846088949710884) (lf 4362346521)) (node (lf 12953526433) (lf 9150512885654113337368) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 981897974504865868) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720907) (lf 3506497) (lf 828737104401334280) (lf 86321394720907)) (node (lf 102816082649227) (lf 109962102145096) (lf 7453367412465659838520) (lf 102816082649227)) (node (lf 15638012041) (lf 8043744272225569259548) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 1004413776705437704) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182728842672787832836) (lf 3244397) (lf 9002776796880513089548) (lf 10182728842672787832836)) (node (lf 29140480991253) (lf 8264843985735028801552) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618214931) (lf 8265042163909842763828) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 1004400584444756004) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 878300893584719896) (lf 8560117993903508357140) (lf 1269787)) (node (lf 66524279119897) (lf 9150287705672744402968) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855771) (lf 9150485882748046737466) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 1099000916571226162) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355835527) (lf 3522835) (lf 6051198663690790535176) (lf 13355835527)) (node (lf 303139) (lf 1008913530995081268) (lf 8560118003799113007142) (lf 303139)) (node (lf 11953832472922519257092) (lf 7379481341585722294300) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15369543845) (lf 1135039055815114828) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 3457353) (lf 909801897694150664) (lf 9731956875)) (node (lf 1351139264657915916) (lf 119859854393420) (lf 891820484533469252) (lf 1351139264657915916)) (node (lf 1053962173398212802) (lf 8855256906177794457646) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 1004393985764278284) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312389) (lf 3424633) (lf 9002893890470824935436) (lf 10537312389)) (node (lf 134702591025331) (lf 7084369458605781860368) (lf 134702591025331) (lf 134702591025331)) (node (lf 2007237) (lf 9150548929844295155764) (lf 2007237) (lf 2007237)) (node (lf 8121147507) (lf 122606553104420) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946378261) (lf 1080947480969371672) (lf 1044916484659019796) (lf 1946378261)) (node (lf 1116998273120780468) (lf 8264952076524132401176) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718491165) (lf 8043681241621995257920) (lf 68725718491165) (lf 68725718491165)) (node (lf 17181942010) (lf 909834883244310596) (lf 17181942010) (lf 17181942010))))) (node (node (node (node (lf 1335429) (lf 2023647) (lf 108858899685446) (lf 1335429)) (node (lf 778273) (lf 927848736091652124) (lf 765702103854563364) (lf 778273)) (node (lf 8389140539) (lf 7379562404179991855128) (lf 8389140539) (lf 8389140539)) (node (lf 12987084341976450695200) (lf 9150666030031676768320) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 7379382255801213173892) (lf 3457321) (lf 738665112927502344) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 878307492936286266) (lf 7305793452179133595690) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 9150422815860589019164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032807) (lf 9298240000213807661152) (lf 8121032807) (lf 8121032807))) (node (node (lf 9731940489) (lf 3424599) (lf 8559955859918876213260) (lf 9731940489)) (node (lf 16107552912) (lf 1135024766928781398) (lf 9003056051943247773766) (lf 16107552912)) (node (lf 43435743043599) (lf 8855446057362144362542) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105585) (lf 747678908379611156) (lf 2105585) (lf 2105585))) (node (node (lf 7896026202252887867526) (lf 878287698908119056) (lf 6567779561946705330196) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 9298059812248247402512) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761433) (lf 7896107283534492270646) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515448) (lf 122606687322150) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1409392645) (lf 17249050873) (lf 1044957723190165586) (lf 1409392645)) (node (lf 1826971) (lf 837765199141748782) (lf 882795694166409252) (lf 1826971)) (node (lf 1024029) (lf 9298059816646293913624) (lf 1024029) (lf 1024029)) (node (lf 1990885) (lf 8265105225299742343240) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3359031) (lf 8560054936911655288840) (lf 13624270987)) (node (lf 7046897701) (lf 927848738507571264) (lf 882803390747803698) (lf 7046897701)) (node (lf 1646791) (lf 9298059818845317169180) (lf 1646791) (lf 1646791)) (node (lf 1117024664621465800) (lf 747672311309844488) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10403094675) (lf 3473761) (lf 6789149493632830849036) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 7084234350616960499728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16175079625) (lf 9297996781644673400884) (lf 16175079625) (lf 16175079625)) (node (lf 16577880243) (lf 122605479362580) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893321) (lf 981891930814890000) (lf 6789167512429386874900) (lf 10268893321)) (node (lf 66524279136309) (lf 6420169582758764707864) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867253129368) (lf 9150593966940080570422) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9445854497302812360888) (lf 93465736896554) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 5460866824533992112136) (lf 7231862348606289805445)) (node (lf 6510092321) (lf 837768497676632116) (lf 1098968476817260580) (lf 6510092321)) (node (lf 1597507) (lf 9150548914451132366872) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 981902372551442508) (lf 7047258149) (lf 7047258149))) (node (node (lf 79174300680324) (lf 3195205) (lf 7305793433487435923464) (lf 79174300680324)) (node (lf 1053944578863022218) (lf 981894683016511560) (lf 8560181064089500958776) (lf 1053944578863022218)) (node (lf 43435877294091) (lf 8265123215508996046876) (lf 43435877294091) (lf 43435877294091)) (node (lf 8389533805) (lf 74773166784520) (lf 8389533805) (lf 8389533805))) (node (node (lf 10182836931263069331460) (lf 3441009) (lf 9002812825677532119052) (lf 10182836931263069331460)) (node (lf 3825639445) (lf 7084333429808762830864) (lf 3825639445) (lf 3825639445)) (node (lf 12470404365078690807826) (lf 927840484519936052) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028069) (lf 882795693293994020) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107389979) (lf 878304192119652376) (lf 882786896999645204) (lf 6107389979)) (node (lf 8120639513) (lf 7600842268271616311320) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967331868826) (lf 1135009369000869946) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9298289549712696230074) (lf 1004411580903374904) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1122313) (lf 3326229) (lf 6789068426640514777096) (lf 1122313)) (node (lf 1351843) (lf 1135006073083625524) (lf 8560172046994641551398) (lf 1351843)) (node (lf 13490495621) (lf 6862999529118679597084) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 8855401038958056620110) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3260747) (lf 8560235080896750436360) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 123158389325900) (lf 8560199085085080240196) (lf 11142328850567594852366)) (node (lf 8634058124478159274122) (lf 864786791067549742) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 882782499154460684) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 3539321) (lf 891789699281633292) (lf 1237015)) (node (lf 101716973625493) (lf 7379535378184181071888) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154513055892) (lf 9298140896832749518900) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130803) (lf 105014367191076) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129237020685) (lf 1134996726496591896) (lf 6567788577942053109796) (lf 51129237020685)) (node (lf 1116998273120764056) (lf 7084369463003828371480) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 12839492372788972978204) (lf 9298059838636526469184) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056879) (lf 107758515617860) (lf 1056879) (lf 1056879)))))) (node (node (node (node (node (lf 90117) (lf 115457138689183988937637950) (lf 107759388057668) (lf 90117)) (node (lf 88521223348365) (lf 878300893853155356) (lf 747687704271306788) (lf 88521223348365)) (node (lf 138001260109995) (lf 8264961083723387158552) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 1080969471202000960) (lf 778327) (lf 778327))) (node (node (lf 4899020807) (lf 3490073) (lf 666607518889443336) (lf 4899020807)) (node (lf 434213) (lf 900827140072210486) (lf 909818391442309158) (lf 434213)) (node (lf 47833655336967) (lf 8264952078723155656732) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257863) (lf 9150666037728258162766) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842263877932630150) (lf 3359055) (lf 1044909887589253128) (lf 7600842263877932630150)) (node (lf 11745419407) (lf 138551552344140) (lf 1044942872938086468) (lf 11745419407)) (node (lf 51132458688525) (lf 7896107279136445759534) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 1004418175020449804) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838659603) (lf 3506557) (lf 945832893736435724) (lf 5838659603)) (node (lf 1098979476296319140) (lf 7600923328666862616592) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104422856248672278) (lf 9298239976024551850036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 860280998456541222) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597575) (lf 2105473) (lf 1004418179181199434) (lf 1597575)) (node (lf 778263) (lf 1008913529384468508) (lf 9002812838871671652388) (lf 778263)) (node (lf 1024059) (lf 8265006119719660945432) (lf 1024059) (lf 1024059)) (node (lf 942181) (lf 981894675969966152) (lf 942181) (lf 942181))) (node (node (lf 1138699) (lf 3391789) (lf 7231871349203642138632) (lf 1138699)) (node (lf 1035927981531652258) (lf 1008913531397734458) (lf 891806191956049962) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 8265006121918684200988) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 122608834625599) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1319057) (lf 3391835) (lf 6567779557548658819084) (lf 1319057)) (node (lf 32439284424723) (lf 1080987068958376032) (lf 1044946171472969802) (lf 32439284424723)) (node (lf 16040714443) (lf 7084369478396991160372) (lf 16040714443) (lf 16040714443)) (node (lf 7986896979) (lf 1004400583371014164) (lf 7986896979) (lf 7986896979))) (node (node (lf 31338296188949) (lf 819744752043212816) (lf 7748371182666264117268) (lf 31338296188949)) (node (lf 100617327796375) (lf 1134986279256686608) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430052505) (lf 1008906378532192310) (lf 14430052505) (lf 14430052505)) (node (lf 16712130793) (lf 1098969576328912934) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 4630814725) (lf 17249018049) (lf 127558314950748) (lf 4630814725)) (node (lf 8191210140627507527822) (lf 927848737299611694) (lf 7748542328248197529636) (lf 8191210140627507527822)) (node (lf 516143) (lf 1080947480969445400) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 8855446071655795523656) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3359035) (lf 8560090965708674318344) (lf 1155085)) (node (lf 1333122668064718856) (lf 1008913531800387648) (lf 8560235103986494619698) (lf 1333122668064718856)) (node (lf 1646789) (lf 1080949679992700956) (lf 1646789) (lf 1646789)) (node (lf 7449960523) (lf 1004403881100640264) (lf 7449960523) (lf 7449960523))) (node (node (lf 12013756563) (lf 3195235) (lf 6789167508031340363788) (lf 12013756563)) (node (lf 1482805) (lf 8855121781696298680336) (lf 1482805) (lf 1482805)) (node (lf 123159128375440) (lf 8043645206227906461748) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007157) (lf 1098983322371915796) (lf 2007157) (lf 2007157))) (node (node (lf 10268876937) (lf 1135014318145765392) (lf 9002776801278559600660) (lf 10268876937)) (node (lf 8120639543) (lf 7379400274593406222360) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 864793388137316410) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266907) (lf 1004411580500721714) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 4764917767) (lf 3178765) (lf 7231754255613330292744) (lf 4764917767)) (node (lf 10805780625) (lf 98961147322420) (lf 8560054953404329705510) (lf 10805780625)) (node (lf 1614019) (lf 9298140881439586730008) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1080983764853276748) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140973579) (lf 3162439) (lf 9002893888271801679880) (lf 1140973579)) (node (lf 352269) (lf 1080973869248479299) (lf 101162318266424) (lf 352269)) (node (lf 58829174300683) (lf 9150666010240467468316) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211051) (lf 74774039224328) (lf 7584211051) (lf 7584211051))) (node (node (lf 12147925139) (lf 3424627) (lf 828739304498331660) (lf 12147925139)) (node (lf 3557072917) (lf 7379508356586416799760) (lf 3557072917) (lf 3557072917)) (node (lf 8929206034056095482002) (lf 1116991671688069172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114357) (lf 909832139095752740) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627475) (lf 927848735823216664) (lf 9002902902068126203924) (lf 12550627475)) (node (lf 136902151184567) (lf 9150368770466037219352) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555816989) (lf 9298167921729048674362) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389566573) (lf 1044936275599810616) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 155655) (lf 2105567) (lf 1004413780866187334) (lf 155655)) (node (lf 87971467575436) (lf 878304192388087836) (lf 6789167521225479897124) (lf 87971467575436)) (node (lf 1126004372998078634) (lf 7084387477402337886232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827031) (lf 9150512907644345892928) (lf 1827031) (lf 1827031))) (node (node (lf 1677860873) (lf 3359007) (lf 6567779555349635563528) (lf 1677860873)) (node (lf 98967120789636) (lf 981891933365026870) (lf 1044926379995136038) (lf 98967120789636)) (node (lf 98531217785703672605851654) (lf 7379517370382741323804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 9150666042126304673878) (lf 16577781959) (lf 16577781959))) (node (node (lf 1224996691971784716) (lf 3539279) (lf 6124985642184786214924) (lf 1224996691971784716)) (node (lf 8781505959233624260750) (lf 1080977173353726030) (lf 909835982554611782) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 963865983540887598) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723052) (lf 1044957718492545036) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12282175639) (lf 3473791) (lf 76973062455308) (lf 12282175639)) (node (lf 1499191) (lf 9298023783451228373008) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 8855274924974350483510) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 882796792805621798) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1597587) (lf 8658067521) (lf 111057922941002) (lf 1597587)) (node (lf 1319063) (lf 1116999920441557020) (lf 8560118002699601379364) (lf 1319063)) (node (lf 8389140533) (lf 900803493458673688) (lf 8389140533) (lf 8389140533)) (node (lf 843811) (lf 1135017065582264392) (lf 843811) (lf 843811))) (node (node (lf 5033385995) (lf 3506479) (lf 747672312182259720) (lf 5033385995)) (node (lf 3825524773) (lf 1116999922454822970) (lf 1098971775352143914) (lf 3825524773)) (node (lf 1477237857281687620) (lf 900805692481929244) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 108807751488355205487820872) (lf 630578720997998600) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3422724115) (lf 3277149) (lf 7453223273088327909388) (lf 3422724115)) (node (lf 92487031319406406334308386) (lf 1135039058432458864) (lf 115455969427538) (lf 92487031319406406334308386)) (node (lf 8781650092016033906830) (lf 9150404814656219037748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 891794096455729172) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330428900450345598996) (lf 864780748316999696) (lf 9002749779680795328532) (lf 10330428900450345598996)) (node (lf 9076653869361651925142) (lf 9298122862643030704144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843353) (lf 8043708257722201391158) (lf 1843353) (lf 1843353)) (node (lf 16712114409) (lf 882798991828877354) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 13221568645) (lf 9482761497348356702400) (lf 127556167499880) (lf 13221568645)) (node (lf 4362346525) (lf 1080971124630487086) (lf 9002920925262728740900) (lf 4362346525)) (node (lf 1564847) (lf 8043708241229526974488) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 9298239987019668127816) (lf 1925283) (lf 1925283))) (node (node (lf 5167521805) (lf 3375425) (lf 7305739390291907379208) (lf 5167521805)) (node (lf 3154468875) (lf 1135012670153392192) (lf 9003056040948131495986) (lf 3154468875)) (node (lf 1908937) (lf 8043708243428550230044) (lf 1908937) (lf 1908937)) (node (lf 16040943787) (lf 891817738707189768) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 3178857) (lf 765688908641288204) (lf 1220629)) (node (lf 3557187621) (lf 7084252365015470014480) (lf 3557187621) (lf 3557187621)) (node (lf 131956429357200) (lf 9298023803242437673012) (lf 131956429357200) (lf 131956429357200)) (node (lf 13724918087124272316468) (lf 860280998322323492) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12416458905) (lf 783715955561054232) (lf 801722104780570644) (lf 12416458905)) (node (lf 66524816023605) (lf 8043483061248158040088) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357895706) (lf 900822185156345914) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 1044957721042681906) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 8559919828922833928200) (lf 11208302727)) (node (lf 15100813457) (lf 963877534721294388) (lf 7231952430489609371686) (lf 15100813457)) (node (lf 1613893) (lf 9150666008041444212760) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1117015860944044108) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301723147) (lf 3293511) (lf 8560181037701221892104) (lf 5301723147)) (node (lf 892965) (lf 113262784528460) (lf 1098979471933669432) (lf 892965)) (node (lf 99740291233316286277107722) (lf 8264952088618760306734) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960527) (lf 1004384090159480844) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268876933) (lf 3342709) (lf 882782498953134092) (lf 10268876933)) (node (lf 93091568007182266614972436) (lf 8855247882485865283600) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443400389) (lf 8855364995867386429492) (lf 16443400389) (lf 16443400389)) (node (lf 16443547829) (lf 1004418176631062564) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698373275) (lf 981891931351760920) (lf 945837292856688660) (lf 14698373275)) (node (lf 136901614280857) (lf 7379508360984463310872) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725987057741) (lf 900825483691229248) (lf 68725987057741) (lf 68725987057741)) (node (lf 140754468946164) (lf 1098979471933562936) (lf 140754468946164) (lf 140754468946164))))) (node (node (node (node (lf 1106053) (lf 2056415) (lf 122608834805830) (lf 1106053)) (node (lf 270359) (lf 85767007526940) (lf 7748398213060121411620) (lf 270359)) (node (lf 4362559541) (lf 8855274908481676066840) (lf 4362559541) (lf 4362559541)) (node (lf 1585337444088922204) (lf 8855446067257749012544) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 79791760533807327459983364) (lf 3522847) (lf 7453223270889304653832) (lf 79791760533807327459983364)) (node (lf 1026919682161262724) (lf 1135007172595253302) (lf 801734199408476202) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 7084387479601361141788) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 9298239996915272777818) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 3277139) (lf 7231790286609372577804) (lf 9731956877)) (node (lf 16174817425) (lf 1008923977362178134) (lf 1044943972181180486) (lf 16174817425)) (node (lf 12249124504285601103884) (lf 8265069182209072152622) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1974511) (lf 1099000914021089292) (lf 1974511) (lf 1974511))) (node (node (lf 12282159239) (lf 113262784528419) (lf 1098955282677858316) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 8265042144118633463824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843415) (lf 8855301946572114755638) (lf 1843415) (lf 1843415)) (node (lf 66528306077753) (lf 945847187588923430) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409359877) (lf 8657969249) (lf 115455097012306) (lf 1409359877)) (node (lf 1269911) (lf 878300895061114926) (lf 7453367401470543560740) (lf 1269911)) (node (lf 434205) (lf 8265042148516679974936) (lf 434205) (lf 434205)) (node (lf 106994141370981130044981282) (lf 9150512912042392404040) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3309875) (lf 7305676339897124077576) (lf 11476770955)) (node (lf 7046897703) (lf 105564055633984) (lf 7453367409167124955186) (lf 7046897703)) (node (lf 13490512069) (lf 8265042150715703230492) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621465828) (lf 860277697908342792) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570453523) (lf 3375457) (lf 738667311950757900) (lf 5570453523)) (node (lf 100617462112403) (lf 6641512492847125954576) (lf 134148204101724) (lf 100617462112403)) (node (lf 16175079631) (lf 8264979113515059462196) (lf 16175079631) (lf 16175079631)) (node (lf 16443662547) (lf 945837291984273428) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 107212048007184) (lf 747678909252026388) (lf 84122774184073)) (node (lf 35737953558581) (lf 9298167898639304491024) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950537) (lf 8265123229802647207990) (lf 16711950537) (lf 16711950537)) (node (lf 141303956185273) (lf 1004418177033715754) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 1099005867393450088) (lf 11074183301)) (node (lf 6509830169) (lf 1135014320159031342) (lf 9002956954059747770404) (lf 6509830169)) (node (lf 17248559289) (lf 9298086838244058185752) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 1008919572671742028) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720901) (lf 3522881) (lf 8560117987306438590472) (lf 86321394720901)) (node (lf 837765199679471754) (lf 109964249628744) (lf 882806688208945208) (lf 837765199679471754)) (node (lf 1663051) (lf 8265105201110486532124) (lf 1663051) (lf 1663051)) (node (lf 1126030764498567338) (lf 945830694914506760) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10182836931263069331474) (lf 3285391) (lf 7231925394598193938444) (lf 10182836931263069331474)) (node (lf 64324987412517) (lf 9150287701274697891856) (lf 64324987412517) (lf 64324987412517)) (node (lf 63227757748243) (lf 8855337974269622157364) (lf 63227757748243) (lf 63227757748243)) (node (lf 136905641320629) (lf 860288694903832612) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3959660571) (lf 819744752580083736) (lf 828743702544842772) (lf 3959660571)) (node (lf 4362543129) (lf 9297861658262689251352) (lf 4362543129) (lf 4362543129)) (node (lf 138003407790235) (lf 9298059835337991585850) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 882806688410271800) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 6124985639985762959368) (lf 11208417415)) (node (lf 319523) (lf 1080971125033140276) (lf 828753598149492774) (lf 319523)) (node (lf 97926681079912863791333380) (lf 783712102170083356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867796758692) (lf 1135043453861691468) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9731956871) (lf 3490121) (lf 8560199052099731406856) (lf 9731956871)) (node (lf 1433647) (lf 123151745384483) (lf 891820485607211076) (lf 1433647)) (node (lf 981897982089117834) (lf 8264979110216524578862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 1004396184787566604) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147990677) (lf 3449251) (lf 7453376395475658784780) (lf 12147990677)) (node (lf 99517816152213) (lf 819734302119346192) (lf 99517816152213) (lf 99517816152213)) (node (lf 1613973) (lf 9298122882434240004148) (lf 1613973) (lf 1613973)) (node (lf 8121147479) (lf 1044940127917113380) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069845) (lf 1080971123154092056) (lf 9003056024455457079316) (lf 51129237069845)) (node (lf 9150449853405433594008) (lf 8855247886883911794712) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12839492374438441861196) (lf 8265042170506912530496) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980590836) (lf 1004413780731969604) (lf 16980590836) (lf 16980590836))))) (node (node (node (node (lf 1597573) (lf 2023615) (lf 122608834936902) (lf 1597573)) (node (lf 221207) (lf 963877533110681628) (lf 6789203550022498926628) (lf 221207)) (node (lf 483381) (lf 864774696439644184) (lf 483381) (lf 483381)) (node (lf 1585337444088922144) (lf 9298239982621621616704) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 900799099506311300) (lf 3506473) (lf 9002749773083725561864) (lf 900799099506311300)) (node (lf 6912663591) (lf 900827140340645946) (lf 8560172049193664806954) (lf 6912663591)) (node (lf 8486430125394151096454) (lf 9297996768450533867548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274569) (lf 9298276029010826690656) (lf 7047274569) (lf 7047274569))) (node (node (lf 9731940489) (lf 3473751) (lf 666609717912698892) (lf 9731940489)) (node (lf 131954281660560) (lf 1008926176385433690) (lf 8560235117180634153034) (lf 131954281660560)) (node (lf 12322848423038629232654) (lf 9150593962542034059310) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1990771) (lf 1004393986301149204) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 783715955024183312) (lf 6789140490831622602772) (lf 1253401)) (node (lf 135802102669491) (lf 963849490866470928) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101255881) (lf 8855337975369133785142) (lf 15101255881) (lf 15101255881)) (node (lf 13872496543863466164280) (lf 1044926379995160614) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2483134469) (lf 17249050865) (lf 115455969452114) (lf 2483134469)) (node (lf 1237135) (lf 878304193596047406) (lf 891802892347424804) (lf 1237135)) (node (lf 11658900736126495391772) (lf 927825091357147160) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 1876163) (lf 8855401035659521736776) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3424567) (lf 765686710691774472) (lf 11476885643)) (node (lf 7046733833) (lf 981891934036115520) (lf 8560181060790966075442) (lf 7046733833)) (node (lf 15638012103) (lf 927827290380402716) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621449416) (lf 1004393985495842824) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 12013707411) (lf 3490145) (lf 8560036924712169029644) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 7379382255796850196496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101141137) (lf 7379562419573154644020) (lf 15101141137) (lf 15101141137)) (node (lf 16846315731) (lf 1044916484390510612) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416393367) (lf 1008913528579162128) (lf 7231889370199221420052) (lf 12416393367)) (node (lf 4362543159) (lf 6641530511643681980440) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 9150666024534118629430) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 122606955888682) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 3293443) (lf 6051162634893771505672) (lf 1105927)) (node (lf 10805813401) (lf 878304193998700596) (lf 1044925280752042020) (lf 10805813401)) (node (lf 565315) (lf 9298122867041077215256) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1008923970718318668) (lf 7852630117) (lf 7852630117))) (node (node (lf 85771571798154) (lf 3227973) (lf 7453367386077380771848) (lf 85771571798154)) (node (lf 8633913991695749628042) (lf 1008916274136809507) (lf 909828285973217336) (lf 8633913991695749628042)) (node (lf 58829979623499) (lf 9298140883638609985564) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194637) (lf 122604674056200) (lf 7584194637) (lf 7584194637))) (node (node (lf 86321931657363) (lf 3457393) (lf 7231952416195958210572) (lf 86321931657363)) (node (lf 7852204085) (lf 783705505100316688) (lf 7852204085) (lf 7852204085)) (node (lf 12470512451469747699730) (lf 963869282075770932) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980582645) (lf 1004410480049553444) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361555) (lf 878307490654584856) (lf 8560172037099036901396) (lf 10537361555)) (node (lf 106115288719541) (lf 7895990173451506008088) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967331803290) (lf 8855364999165921312826) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072701) (lf 1004413779926663224) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1140924423) (lf 3375385) (lf 7231790284410349322248) (lf 1140924423)) (node (lf 1368227) (lf 1135014320561684532) (lf 882796793678037030) (lf 1368227)) (node (lf 1026930679425286276) (lf 7084360458003596869660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 9298122896727891165262) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706443) (lf 3293515) (lf 945830695786921992) (lf 13892706443)) (node (lf 11142328850567594819598) (lf 131952334995532) (lf 909834884116725828) (lf 11142328850567594819598)) (node (lf 51132458688581) (lf 8265006131814288850990) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 1004410478438940684) (lf 16040943791) (lf 16040943791))) (node (node (lf 1677910035) (lf 3187075) (lf 909804096717406220) (lf 1677910035)) (node (lf 134702591025317) (lf 8264979093723850162192) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 8855446060660679245876) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 90167202013220) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241361941) (lf 1135014318682636312) (lf 6789149506826970382372) (lf 6241361941)) (node (lf 1531963) (lf 7379517368183718068248) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441746460) (lf 927847081589702720) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1056863) (lf 122608700588100) (lf 1056863) (lf 1056863)))))) (node (node (node (node (node (lf 155653) (lf 2105595) (lf 122608700719172) (lf 155653)) (node (lf 720662262378037388) (lf 819744752848519196) (lf 8560036937906308562980) (lf 720662262378037388)) (node (lf 138001260109979) (lf 8855256894083166552088) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 1116998268757835840) (lf 778319) (lf 778319))) (node (node (lf 1140924421) (lf 3522841) (lf 9002677715489687502856) (lf 1140924421)) (node (lf 303109) (lf 107214598144054) (lf 9002920926362240368678) (lf 303109)) (node (lf 47834057990151) (lf 8855247889082935050268) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 9298239990318203011150) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3440975) (lf 9003056017858387312648) (lf 1187857)) (node (lf 16040452263) (lf 963883583041880142) (lf 9003056050843736145988) (lf 16040452263)) (node (lf 59928551710733) (lf 8855337970971087274030) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 76972190040076) (lf 1974385) (lf 1974385))) (node (node (lf 5838921751) (lf 3359103) (lf 8560235083095773691916) (lf 5838921751)) (node (lf 1098979476296319124) (lf 7896071233846752313360) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104422856248573974) (lf 9298276004821570879540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 1004396186532397094) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204363) (lf 8658067577) (lf 111057050501194) (lf 1204363)) (node (lf 778255) (lf 1080953531236483100) (lf 7453313358275015016484) (lf 778255)) (node (lf 8389091357) (lf 8855301930079440338968) (lf 8389091357) (lf 8389091357)) (node (lf 876647) (lf 1008916274136842312) (lf 876647) (lf 876647))) (node (node (lf 2885787659) (lf 3359023) (lf 7305658325498614562824) (lf 2885787659)) (node (lf 1035923583015338118) (lf 1080966176089964602) (lf 909820590465564714) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 8855301932278463594524) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098345) (lf 122609103093823) (lf 8121098345) (lf 8121098345))) (node (node (lf 1204243) (lf 3490139) (lf 6789140486433576091660) (lf 1204243)) (node (lf 63225878470707) (lf 1117015865977405536) (lf 9003056054142271029322) (lf 63225878470707)) (node (lf 13893197967) (lf 819754093328646196) (lf 13893197967) (lf 13893197967)) (node (lf 7986896947) (lf 828743701672427540) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 878301992559493136) (lf 738671708923527188) (lf 31337759285257)) (node (lf 135801968418983) (lf 7896134284241535614992) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711868569) (lf 1080963973643862070) (lf 16711868569) (lf 16711868569)) (node (lf 136905775456441) (lf 1099000915765919782) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 9463472261) (lf 17248952545) (lf 7248535644) (lf 9463472261)) (node (lf 1318945) (lf 963877534318641198) (lf 909817290856939556) (lf 1318945)) (node (lf 1581247) (lf 1116976278525280280) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 9150593976835685220424) (lf 1892515) (lf 1892515))) (node (node (lf 1140957189) (lf 3522875) (lf 801715507710803976) (lf 1140957189)) (node (lf 1333122668064702472) (lf 1080971125838446656) (lf 1044932977064902706) (lf 1333122668064702472)) (node (lf 15638012101) (lf 1116978477548535836) (lf 15638012101) (lf 15638012101)) (node (lf 8255266891) (lf 882810539452432392) (lf 8255266891) (lf 8255266891))) (node (node (lf 14161240211) (lf 3260771) (lf 7231889365801174908940) (lf 14161240211)) (node (lf 3825639475) (lf 9150269686876188377104) (lf 3825639475) (lf 3825639475)) (node (lf 131955221397648) (lf 8265006135112823734324) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727597867061) (lf 1099000914557960212) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416393365) (lf 702645107102547992) (lf 7231925398996240449556) (lf 12416393365)) (node (lf 66524279136281) (lf 702645109854011416) (lf 66524279136281) (lf 66524279136281)) (node (lf 50033349713947) (lf 8265006138411358617658) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 1004413779524010034) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4765048839) (lf 3326221) (lf 7305541231908302716936) (lf 4765048839)) (node (lf 12953329817) (lf 107214463926324) (lf 765703203366191142) (lf 12953329817)) (node (lf 1630403) (lf 8855446045267516456984) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1117012562409111628) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140973575) (lf 3211591) (lf 7453376393276635529224) (lf 1140973575)) (node (lf 892971) (lf 1080973874818842696) (lf 1098979471933538360) (lf 892971)) (node (lf 99740291233317385855918146) (lf 9298239962830412316700) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211047) (lf 122604674187272) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321931657349) (lf 3178869) (lf 9002839847275296391180) (lf 86321931657349)) (node (lf 7852171301) (lf 810727102864588816) (lf 7852171301) (lf 7852171301)) (node (lf 1728709) (lf 1135006070465986612) (lf 1728709) (lf 1728709)) (node (lf 16980549861) (lf 909817291058266148) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 963853888912646168) (lf 909808494763917332) (lf 14698111123)) (node (lf 136901614297241) (lf 9297942723055982067736) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605901) (lf 9150666026733141884986) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389566557) (lf 1044957721445335096) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 155659) (lf 2105535) (lf 945864779774967878) (lf 155659)) (node (lf 86321998758028) (lf 864780749122306076) (lf 7231889378995314442276) (lf 86321998758028)) (node (lf 1126004372998078618) (lf 7379535382582227583000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827023) (lf 9298086860234290741312) (lf 1827023) (lf 1827023))) (node (node (lf 40133852274697) (lf 3440927) (lf 6789140484234552836104) (lf 40133852274697)) (node (lf 125356406513826) (lf 1008913531129298998) (lf 1044926380263669798) (lf 125356406513826)) (node (lf 98531217821732469624815622) (lf 819740899189112860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 8855446081551400173658) (lf 16577781927) (lf 16577781927))) (node (node (lf 1224996691971784712) (lf 3162451) (lf 6272559594774731063308) (lf 1224996691971784712)) (node (lf 12953444497) (lf 1117005970372755534) (lf 8560199086184591867974) (lf 12953444497)) (node (lf 59929625468941) (lf 1008901980485681198) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723048) (lf 76973062479884) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14429659287) (lf 3506559) (lf 1098955282677727244) (lf 14429659287)) (node (lf 31339772796967) (lf 900799095412162576) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430036119) (lf 7379562420672666271798) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 1004410480183771174) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 8658034801) (lf 122609103372362) (lf 7158066364012550996100)) (node (lf 1319055) (lf 1134996726765027356) (lf 828752498637864996) (lf 1319055)) (node (lf 532509) (lf 7600959361861928157208) (lf 532509) (lf 532509)) (node (lf 942187) (lf 7896134315027861192776) (lf 942187) (lf 942187))) (node (node (lf 5033517067) (lf 3522863) (lf 9002758780282980319240) (lf 5033517067)) (node (lf 2617548809) (lf 1135009371618508858) (lf 1044928579286925354) (lf 2617548809)) (node (lf 1477237857281687560) (lf 7600959364060951412764) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136905372803303) (lf 1004379691844468744) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570207763) (lf 3293533) (lf 7748371178268217606156) (lf 5570207763)) (node (lf 92487031301390908245950482) (lf 1135039060579942512) (lf 1044950569519480914) (lf 92487031301390908245950482)) (node (lf 15101190345) (lf 7084387492795500675124) (lf 15101190345) (lf 15101190345)) (node (lf 111830139851395719213236274) (lf 1004411578487455764) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10330428896601853558792) (lf 864770297789153296) (lf 6567788569145960087572) (lf 10330428896601853558792)) (node (lf 9076653869361651826838) (lf 8265123208911926280208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040009) (lf 8265069186607118663734) (lf 2040009) (lf 2040009)) (node (lf 136905641238713) (lf 1004410480452206634) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 127550597431391) (lf 10000375941)) (node (lf 6509830173) (lf 1116988376039227438) (lf 945846087875969060) (lf 6509830173)) (node (lf 1581121) (lf 8265069170114444247064) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 9298276015816687157320) (lf 1990851) (lf 1990851))) (node (node (lf 5167620109) (lf 3440961) (lf 7453313342881852227592) (lf 5167620109)) (node (lf 7181033515) (lf 1135014321366990912) (lf 1098976173398786098) (lf 7181033515)) (node (lf 1646729) (lf 8265069172313467502620) (lf 1646729) (lf 1646729)) (node (lf 16846250187) (lf 1004411577682149384) (lf 16846250187) (lf 16846250187))) (node (node (lf 29139004497941) (lf 3211625) (lf 8560054939110678544396) (lf 29139004497941)) (node (lf 3557187605) (lf 7379400270195359711248) (lf 3557187605) (lf 3557187605)) (node (lf 1728595) (lf 900818886621462580) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 1004396186398179364) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12416393353) (lf 878297595049787416) (lf 9002812830075578630164) (lf 12416393353)) (node (lf 3825639449) (lf 8264843990133075312664) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 8265042167208377647162) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 105015306715186) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355786375) (lf 3490065) (lf 630578721870413832) (lf 13355786375)) (node (lf 15101075617) (lf 981883685752750132) (lf 7305739406784581795878) (lf 15101075617)) (node (lf 55530505183301) (lf 9298239960631389061144) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443547845) (lf 1135030259721961548) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723143) (lf 3375433) (lf 891787500258377736) (lf 5301723143)) (node (lf 7315169293) (lf 117660831105100) (lf 7453376426261984362564) (lf 7315169293)) (node (lf 99740291233317385788735498) (lf 9150395804158429397038) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 1004392886252634124) (lf 7449960495) (lf 7449960495))) (node (node (lf 12147957909) (lf 3252619) (lf 8560172032700990390284) (lf 12147957909)) (node (lf 101716973740197) (lf 9150395787665754980368) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161584277) (lf 9150512901047276126260) (lf 14161584277) (lf 14161584277)) (node (lf 9298276040563618513076) (lf 105014367060004) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8043618171440365453450) (lf 1008913529116033048) (lf 1044916484390486036) (lf 8043618171440365453450)) (node (lf 136902151184537) (lf 810731500911099928) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555702301) (lf 7600959383852160712768) (lf 53332555702301) (lf 53332555702301)) (node (lf 140754468946164) (lf 891820484734795844) (lf 140754468946164) (lf 140754468946164))))) (node (node (node (node (lf 1138821) (lf 2056383) (lf 1044943972181205062) (lf 1138821)) (node (lf 270351) (lf 89620667269148) (lf 765702102780821540) (lf 270351)) (node (lf 532539) (lf 9150422813661565763608) (lf 532539) (lf 532539)) (node (lf 1585320401457348640) (lf 9150593972437638709312) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 110511187370119) (lf 3375401) (lf 738665111853760520) (lf 110511187370119)) (node (lf 1368103) (lf 1135014320695902262) (lf 9002812842170206535722) (lf 1368103)) (node (lf 127008023109831) (lf 7379535384781250838556) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 9298276025712291807322) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731956873) (lf 3342675) (lf 7305577262904345001996) (lf 9731956873)) (node (lf 12886327440) (lf 1080981571400237142) (lf 108858899660870) (lf 12886327440)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 738671709124853780) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429642887) (lf 878285499884830736) (lf 6125057704176870785044) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 8855337954478412857360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761481) (lf 9150449851752004452406) (lf 1761481) (lf 1761481)) (node (lf 13872528070710259515496) (lf 1004418176765280294) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 2483101701) (lf 8657969217) (lf 122609640112210) (lf 2483101701)) (node (lf 1269903) (lf 819750800632234030) (lf 882795693092667428) (lf 1269903)) (node (lf 1024053) (lf 8855337958876459368472) (lf 1024053) (lf 1024053)) (node (lf 1892581) (lf 9298086864632337252424) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3326259) (lf 7453250292487068925960) (lf 13624254603)) (node (lf 7046750217) (lf 107215269232704) (lf 882803389674061874) (lf 7046750217)) (node (lf 128106595147973) (lf 8855337961075482624028) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 738665112055087112) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 82814444134824463330082835) (lf 3408225) (lf 9002749775282748817420) (lf 82814444134824463330082835)) (node (lf 133602945179827) (lf 6715299469142098378768) (lf 1099005860212736104) (lf 133602945179827)) (node (lf 15101190289) (lf 8855274923874838855732) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 1004418175557320724) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893333) (lf 927848735286345744) (lf 9002758786880050085908) (lf 10268893333)) (node (lf 3825655861) (lf 9150666003643397701648) (lf 3825655861) (lf 3825655861)) (node (lf 16711950489) (lf 8855419040162426601526) (lf 16711950489) (lf 16711950489)) (node (lf 17249018041) (lf 122606955757610) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 13221666949) (lf 3227907) (lf 134148204101727) (lf 13221666949)) (node (lf 4362346513) (lf 819754099167117364) (lf 1044925280483508260) (lf 4362346513)) (node (lf 17248559265) (lf 8043744270026546003992) (lf 17248559265) (lf 17248559265)) (node (lf 7852597349) (lf 1117005965339246668) (lf 7852597349) (lf 7852597349))) (node (node (lf 702640716170477700) (lf 3547567) (lf 828737105475076104) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 927851487487967304) (lf 8560172056890246201400) (lf 1053944579064422562)) (node (lf 50033081294923) (lf 8855401011470265925660) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742797) (lf 1004418174752014344) (lf 7315742797) (lf 7315742797))) (node (node (lf 10182836929063844724740) (lf 3375473) (lf 801717705660317708) (lf 10182836929063844724740)) (node (lf 64324987412501) (lf 9297861653864642740240) (lf 64324987412501) (lf 64324987412501)) (node (lf 63228026183699) (lf 9150485879449511854132) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549875) (lf 1004403882979688484) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107144219) (lf 878301993096364056) (lf 9002839851673342902292) (lf 6107144219)) (node (lf 8120705081) (lf 7379481339386699038744) (lf 8120705081) (lf 8120705081)) (node (lf 1126021967331868874) (lf 1080966172667117626) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250171) (lf 1004410481391730744) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 6272559592575707807752) (lf 13355901063)) (node (lf 352291) (lf 1116991671687872547) (lf 9002839861568947552294) (lf 352291)) (node (lf 11953940559313576148996) (lf 8264925057125391384604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8043744299713359953998) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3162443) (lf 909801898767892488) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 123156241842252) (lf 9002902928456405270596) (lf 11142112669538808283150)) (node (lf 1053955576127045770) (lf 8855274920576303972398) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 1004400582834143244) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147925125) (lf 3473785) (lf 891789698207891468) (lf 12147925125)) (node (lf 134702322573477) (lf 8264961079325340647440) (lf 134702322573477) (lf 134702322573477)) (node (lf 2007189) (lf 8265123228703135580212) (lf 2007189) (lf 2007189)) (node (lf 8121147447) (lf 1044925280483532836) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521677) (lf 1116982327987077144) (lf 1098959680724369428) (lf 51129505521677)) (node (lf 1116994424628740248) (lf 9150395792063801491480) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12839366271999406604316) (lf 8855337980866691924032) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17181942004) (lf 945863680263340100) (lf 17181942004) (lf 17181942004))))) (node (node (node (node (lf 1138823) (lf 1958111) (lf 1098987168514957382) (lf 1138823)) (node (lf 221199) (lf 981870486713819164) (lf 7305712384087305895972) (lf 221199)) (node (lf 3959857181) (lf 7600923333064909127704) (lf 3959857181) (lf 3959857181)) (node (lf 2105569) (lf 9298276011418640646208) (lf 2105569) (lf 2105569))) (node (node (lf 900803497552822404) (lf 3522857) (lf 6272640657369000624136) (lf 900803497552822404)) (node (lf 100617059360903) (lf 102265520750650) (lf 882798992701292586) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7379562406379015110684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 9298276037806919712880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715085) (lf 3490135) (lf 9002677717688710758412) (lf 10805715085)) (node (lf 16107700368) (lf 1080983770423492698) (lf 945866979670638666) (lf 16107700368)) (node (lf 12322920488879339945998) (lf 9298167915131978907694) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255348851) (lf 860280997248581652) (lf 8255348851) (lf 8255348851))) (node (node (lf 13745439023113) (lf 878297594512916496) (lf 7231862348601457147924) (lf 13745439023113)) (node (lf 101717107859607) (lf 1008885487811264528) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950551) (lf 9150485880549023481910) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259417144) (lf 105014501408806) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 4630618117) (lf 17249050849) (lf 122609640243282) (lf 4630618117)) (node (lf 1564823) (lf 864786796906020910) (lf 8560181053094384680996) (lf 1564823)) (node (lf 532543) (lf 963853888912982040) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 8265123239698251857992) (lf 1876131) (lf 1876131))) (node (node (lf 13624369291) (lf 3473719) (lf 9002776794681489833992) (lf 13624369291)) (node (lf 7046897673) (lf 1008911876090232867) (lf 9002902918560800620594) (lf 7046897673)) (node (lf 13490512009) (lf 963856087936237596) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 860280996443275272) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 3514795) (lf 747674511205515276) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 684626313297985552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174882961) (lf 864790089602433076) (lf 16174882961) (lf 16174882961)) (node (lf 16846315699) (lf 1044957719029415956) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954912905) (lf 1080971122617221136) (lf 765693306687799316) (lf 88520954912905)) (node (lf 35737953558553) (lf 6715317487938654404632) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 9298239977124063477814) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 1098971775352168490) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 6124949611188743929864) (lf 1006706695)) (node (lf 10805813393) (lf 864790095440904244) (lf 9003056033251550101540) (lf 10805813393)) (node (lf 581699) (lf 8265123213309972791320) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1080981565829988428) (lf 7315693637) (lf 7315693637))) (node (node (lf 85771370446980) (lf 3260741) (lf 882780299929878536) (lf 85771370446980)) (node (lf 352293) (lf 1008916274136809539) (lf 909828287046959160) (lf 352293)) (node (lf 50032947060747) (lf 8855446047466539712540) (lf 50032947060747) (lf 50032947060747)) (node (lf 8389501005) (lf 1044909887320743944) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268876947) (lf 3482023) (lf 7453313345080875483148) (lf 10268876947)) (node (lf 31339638464533) (lf 6715425569931664982032) (lf 31339638464533) (lf 31339638464533)) (node (lf 12470512453668770955282) (lf 981883680853688372) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028021) (lf 891817740586237988) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537361547) (lf 900827138058944536) (lf 882786898073387028) (lf 10537361547)) (node (lf 101717107974297) (lf 8043564126041450856472) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956382669815962) (lf 9298140900131284402234) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558109) (lf 1004418177973239864) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 40133315338247) (lf 3408153) (lf 7453151213295266594824) (lf 40133315338247)) (node (lf 1400995) (lf 837769597188259894) (lf 9002893904764476096550) (lf 1400995)) (node (lf 1630279) (lf 7379508363183486566428) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 8265123242996786741326) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3342667) (lf 1044909887320719368) (lf 11745222791)) (node (lf 11745452199) (lf 131954482479180) (lf 9002920942854914785348) (lf 11745452199)) (node (lf 59928551710789) (lf 9150449847353957941294) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 1004411577950584844) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 3219847) (lf 8560199054298754662412) (lf 3691192343)) (node (lf 134702591025301) (lf 9297996761853464100880) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 9150593965840568942644) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130775) (lf 122606553235492) (lf 16712130775) (lf 16712130775))) (node (node (lf 6241361933) (lf 783715955829489692) (lf 7231871364596804927524) (lf 6241361933)) (node (lf 3959840811) (lf 819738700165857304) (lf 3959840811) (lf 3959840811)) (node (lf 1826911) (lf 963875879145537600) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 1044942878508122180) (lf 1007727) (lf 1007727)))))) (node (node (node (node (node (lf 548869) (lf 2105591) (lf 1098986069003329604) (lf 548869)) (node (lf 720662262378037388) (lf 878301993364799516) (lf 747687705345048612) (lf 720662262378037388)) (node (lf 138001260044443) (lf 9150404799263056248856) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 1135012667535753280) (lf 1843423) (lf 1843423))) (node (node (lf 1677795333) (lf 3375389) (lf 6125057697579801018376) (lf 1677795333)) (node (lf 827429) (lf 927848737836482614) (lf 8560235097389424853030) (lf 827429)) (node (lf 98531217821735768226848834) (lf 9150395794262824747036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 8265123247394833252438) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035172900632860393480) (lf 3457359) (lf 1098953083654602760) (lf 10035172900632860393480)) (node (lf 131403384971431) (lf 981897981551394894) (lf 1098986069003436100) (lf 131403384971431)) (node (lf 59929625468997) (lf 9150485876150976970798) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 122604942491660) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10268893331) (lf 3383707) (lf 945832894810177548) (lf 10268893331)) (node (lf 1098977826827436180) (lf 8265006115321614434320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038389123694614) (lf 837769591349788726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 1004400584578973734) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 8658067569) (lf 122609103241290) (lf 1335435)) (node (lf 86441664369572614215221262) (lf 1080971123422527516) (lf 7748461263454904713252) (lf 86441664369572614215221262)) (node (lf 532533) (lf 9150449835259330035736) (lf 532533) (lf 532533)) (node (lf 942183) (lf 1080973869248512072) (lf 942183) (lf 942183))) (node (node (lf 5033271307) (lf 3440943) (lf 747672311108517896) (lf 5033271307)) (node (lf 1035927981061849222) (lf 1080971125435793466) (lf 9002920928561263624234) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 9150449837458353291292) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 14966030399) (lf 7584161865) (lf 7584161865))) (node (node (lf 1543675923) (lf 3178845) (lf 7231862344203410636812) (lf 1543675923)) (node (lf 63225610002451) (lf 1135030264486920288) (lf 1098989367538319434) (lf 63225610002451)) (node (lf 16040714439) (lf 8264961099116549947444) (lf 16040714439) (lf 16040714439)) (node (lf 8255332435) (lf 882786897200971796) (lf 8255332435) (lf 8255332435))) (node (node (lf 84626873552489231146975240) (lf 837759150552727568) (lf 8560027921910960783380) (lf 84626873552489231146975240)) (node (lf 7010591510958326464662) (lf 8265105194513416765456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843401) (lf 1116992771199696950) (lf 1843401) (lf 1843401)) (node (lf 16712130745) (lf 860285396771553322) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 10000343173) (lf 17248952513) (lf 14966161500) (lf 10000343173)) (node (lf 2214830105) (lf 1008913530592428078) (lf 8560199067492894195748) (lf 2214830105)) (node (lf 1564859) (lf 1134990677303197720) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 9298167929425630068808) (lf 1990891) (lf 1990891))) (node (node (lf 1946296333) (lf 3326269) (lf 9002812823478508863496) (lf 1946296333)) (node (lf 1400875) (lf 1116998271643877440) (lf 97863783383090) (lf 1400875)) (node (lf 13490495625) (lf 1134992876326453276) (lf 13490495625) (lf 13490495625)) (node (lf 7181262891) (lf 882780300131205128) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161436819) (lf 3309923) (lf 7305676342096147333132) (lf 14161436819)) (node (lf 31339638579237) (lf 9297843639466133225488) (lf 31339638579237) (lf 31339638579237)) (node (lf 131956429406352) (lf 8855301945472603127860) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724936103172250681444) (lf 747687704472633380) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715631349897) (lf 734172511369134104) (lf 7305712375291212873748) (lf 101715631349897)) (node (lf 4362543157) (lf 7600761203478323494936) (lf 4362543157) (lf 4362543157)) (node (lf 67626072694811) (lf 9150449853951027707962) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599027) (lf 1004418177570586674) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 7453115184498247565320) (lf 9597689991)) (node (lf 15100813465) (lf 927848737702264884) (lf 8560090982201348735014) (lf 15100813465)) (node (lf 1663171) (lf 9150593950447406153752) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1135026961187029068) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154255887) (lf 3227975) (lf 7748524298456525225992) (lf 3154255887)) (node (lf 7315218445) (lf 1117002671837872200) (lf 1044936275868319800) (lf 7315218445)) (node (lf 99739700883462732043010058) (lf 9298275991627431346204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 1098953083654496264) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516339658901) (lf 3277173) (lf 7305793435686459179020) (lf 99516339658901)) (node (lf 7852171285) (lf 7600869285471334072336) (lf 7852171285) (lf 7852171285)) (node (lf 2007251) (lf 8043708256622689763380) (lf 2007251) (lf 2007251)) (node (lf 139104664461493) (lf 1004413778584485924) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12550627467) (lf 963859940656201752) (lf 8560199058696801173524) (lf 12550627467)) (node (lf 106115288703129) (lf 6715425574329711493144) (lf 106115288703129) (lf 106115288703129)) (node (lf 51133398229021) (lf 9298239979323086733370) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389501021) (lf 101162318291000) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 286739) (lf 2056439) (lf 1004418178912763974) (lf 286739)) (node (lf 87971467526284) (lf 878307490923020316) (lf 7305676355290286866468) (lf 87971467526284)) (node (lf 1126004372998013082) (lf 837753098675372056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 8855401031261475225664) (lf 1843297) (lf 1843297))) (node (node (lf 4899086345) (lf 3473695) (lf 7231862342004387381256) (lf 4899086345)) (node (lf 125355399856260) (lf 1080971125167358006) (lf 9003056034351061729318) (lf 125355399856260)) (node (lf 98531217821735768159698950) (lf 8264961085922410414108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 9150593986731289870426) (lf 15503777959) (lf 15503777959))) (node (node (lf 1224996691971768328) (lf 3195219) (lf 6567707499954620760076) (lf 1224996691971768328)) (node (lf 16174817455) (lf 1135020368882270286) (lf 9002920943954426413126) (lf 16174817455)) (node (lf 12249052438445024641036) (lf 1116988373153185838) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657395039200706664) (lf 122604942622732) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12282159251) (lf 3539327) (lf 1044912086612508684) (lf 12282159251)) (node (lf 93694038668630720082395158) (lf 7600959357463881646096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 864791189114060854) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 1004411579695415334) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1089541) (lf 8658034785) (lf 1098989367538212938) (lf 1089541)) (node (lf 1564833) (lf 1135014318951071772) (lf 9002839860469435924516) (lf 1564833)) (node (lf 1024065) (lf 7896107267041817853976) (lf 1024065) (lf 1024065)) (node (lf 876579) (lf 8043708267617806041160) (lf 876579) (lf 876579))) (node (node (lf 9597722763) (lf 3162419) (lf 6789167505832317108232) (lf 9597722763)) (node (lf 7046750245) (lf 1135014320964337722) (lf 1098971775352274986) (lf 7046750245)) (node (lf 1477237857281671176) (lf 7896107269240841109532) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136905372803301) (lf 666607518017028104) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5570224147) (lf 3342685) (lf 738667310877016076) (lf 5570224147)) (node (lf 92487031319405306755432466) (lf 1135043458626453624) (lf 1098993765584830546) (lf 92487031319405306755432466)) (node (lf 16174932169) (lf 7379535397975390371892) (lf 16174932169) (lf 16174932169)) (node (lf 16577896691) (lf 909808494965243924) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428900450345598984) (lf 900827137522073616) (lf 7231871355800711905300) (lf 10330428900450345598984)) (node (lf 9076653868811560468630) (lf 8855446040869469945872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1646745) (lf 8855364996966898057270) (lf 1646745) (lf 1646745)) (node (lf 16712114361) (lf 1004411579963850794) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 127558314983528) (lf 11074117765)) (node (lf 2214797329) (lf 1116999921649516590) (lf 8560235096289913225252) (lf 2214797329)) (node (lf 11806492703664705568800) (lf 8855364980474223640600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 963883575726948428) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000833945388945089052676) (lf 3473729) (lf 7748461248061741924360) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 109956263641123) (lf 7305793459875714990136) (lf 90068884532267569981440010)) (node (lf 15638012041) (lf 9298086840443081441308) (lf 15638012041) (lf 15638012041)) (node (lf 16846250155) (lf 909832137216704520) (lf 16846250155) (lf 16846250155))) (node (node (lf 83417800140907063963435012) (lf 3178861) (lf 765688909715030028) (lf 83417800140907063963435012)) (node (lf 7852171315) (lf 702640711807500304) (lf 7852171315) (lf 7852171315)) (node (lf 63228026216531) (lf 8043681235024925491252) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250566708) (lf 860285396368900132) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 6789122479188201341064) (lf 810737553325326360) (lf 828743701471100948) (lf 6789122479188201341064)) (node (lf 8120639541) (lf 8855139800492854706200) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 8855337977568157040698) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 122607492759602) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 9002641686692668473352) (lf 11208351879)) (node (lf 8265006124671490523280) (lf 981891933230809140) (lf 828753597075750950) (lf 8265006124671490523280)) (node (lf 11953940561512800755778) (lf 9298275989428408090648) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547813) (lf 1117024657037197388) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301985295) (lf 3424585) (lf 9002902895471056437256) (lf 5301985295)) (node (lf 892941) (lf 119852807847971) (lf 7748524331441874059332) (lf 892941)) (node (lf 129207314800843) (lf 8264961095818015064110) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 860278797688422412) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516339626117) (lf 3375481) (lf 882782500026875916) (lf 99516339626117)) (node (lf 101716973740181) (lf 9297969740255699828752) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443400341) (lf 8855401024664405458996) (lf 16443400341) (lf 16443400341)) (node (lf 2023543) (lf 90166329573412) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1080947480969109528) (lf 81371108966420) (lf 1286173)) (node (lf 864792845495992472) (lf 7600869289869380583448) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 68725987057693) (lf 7896107289032050409536) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946164) (lf 1004411581708681284) (lf 140754468946164) (lf 140754468946164))))) (node (node (node (node (lf 1204357) (lf 2023663) (lf 1044957722384859206) (lf 1204357)) (node (lf 516129) (lf 107212853313564) (lf 8560054952304818077732) (lf 516129)) (node (lf 4362559517) (lf 9297996766251510611992) (lf 4362559517) (lf 4362559517)) (node (lf 12987084341976450695200) (lf 9298167925027583557696) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 684626317392527492) (lf 3424553) (lf 8560027915313891016712) (lf 684626317392527492)) (node (lf 3691372583) (lf 864793393975787578) (lf 828755797172748330) (lf 3691372583)) (node (lf 8486466157489772093634) (lf 837755297698627612) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584161895) (lf 9150666047623862812768) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187983) (lf 3359063) (lf 7453151215494289850380) (lf 1187983)) (node (lf 16107700398) (lf 1117010368419266646) (lf 1044943972449714246) (lf 16107700398)) (node (lf 61028197556295) (lf 8265123225404600696878) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974505) (lf 1004392886789505044) (lf 1974505) (lf 1974505))) (node (node (lf 14429905047) (lf 734172510832263184) (lf 6272631656766815633428) (lf 14429905047)) (node (lf 101717107957927) (lf 9150485859658302554128) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040023) (lf 900819986133090358) (lf 2040023) (lf 2040023)) (node (lf 113643749955258445950943288) (lf 91265841201190) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4630585349) (lf 8657838145) (lf 1044950569250971730) (lf 4630585349)) (node (lf 1564827) (lf 878301994572759086) (lf 8560172045895129923620) (lf 1564827)) (node (lf 8389042205) (lf 9150485864056349065240) (lf 8389042205) (lf 8389042205)) (node (lf 1925349) (lf 8043744296414825070664) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3391797) (lf 765686709618032648) (lf 11476787339)) (node (lf 3825508361) (lf 927847087293972544) (lf 8560172053591711318066) (lf 3825508361)) (node (lf 110514274869385) (lf 9150485866255372320796) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 1004392885984198664) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10134659219) (lf 3440993) (lf 6272640659568023879692) (lf 10134659219)) (node (lf 133603213615283) (lf 6862873421732043227152) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174932113) (lf 9150422829054728552500) (lf 16174932113) (lf 16174932113)) (node (lf 16577880275) (lf 81370236551188) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462601) (lf 963877532305375248) (lf 6567806583544469602324) (lf 101715094462601)) (node (lf 31339772813337) (lf 9298275985030361579536) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711753881) (lf 8855446061760190873654) (lf 16711753881) (lf 16711753881)) (node (lf 16712016057) (lf 1044957720505810986) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 134155384815724) (lf 13221798021)) (node (lf 6509830161) (lf 878301994975412276) (lf 90167201988644) (lf 6509830161)) (node (lf 1153027620231119008) (lf 8855401009271242670104) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 1135020364117164108) (lf 7047258181) (lf 7047258181))) (node (node (lf 702640716170477700) (lf 3178821) (lf 9002839845076273135624) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 963880284506996808) (lf 882806689282687032) (lf 1053937981793255562)) (node (lf 58829174317131) (lf 9298122869240100470812) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930637) (lf 105012488011784) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182836931262867980292) (lf 3408241) (lf 801717706734059532) (lf 10182836931262867980292)) (node (lf 3825639461) (lf 6641611572038928285712) (lf 3825639461) (lf 3825639461)) (node (lf 12470512453668972421186) (lf 9298059832039456702516) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104664576181) (lf 882810541331480612) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959644171) (lf 837759151089598488) (lf 7453367392674450538516) (lf 3959644171)) (node (lf 66524816023577) (lf 783709903146827800) (lf 66524816023577) (lf 66524816023577)) (node (lf 999919527894007962) (lf 1116994970222952506) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846119099) (lf 891813887665029176) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13356032135) (lf 3293461) (lf 6567707497755597504520) (lf 13356032135)) (node (lf 417827) (lf 1116991671687995444) (lf 7305793449980110340134) (lf 417827)) (node (lf 11953940561512599404548) (lf 9297942725255005323292) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 8265105228598277226574) (lf 7986815079) (lf 7986815079))) (node (node (lf 13892722831) (lf 3244363) (lf 945830694713180168) (lf 13892722831)) (node (lf 11142328850567594852390) (lf 123151745384515) (lf 909834883042984004) (lf 11142328850567594852390)) (node (lf 1053962173196812426) (lf 7379562416274619760686) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 1004403881369075724) (lf 16175194287) (lf 16175194287))) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 8560181039900245147660) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 7084387473004291375120) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443285653) (lf 9150566944242804670516) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 1044957720103157796) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329101) (lf 1116999920173121560) (lf 6272640672762163413028) (lf 1946329101)) (node (lf 1116998273120780440) (lf 9297969744653746339864) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12839492374438441861148) (lf 9150485886046581620800) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056887) (lf 1004418178778546244) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1204359) (lf 1958079) (lf 1099000917913403462) (lf 1204359)) (node (lf 188431) (lf 981891931620196380) (lf 801730899799851044) (lf 188431)) (node (lf 8389091381) (lf 7896071238244798824472) (lf 8389091381) (lf 8389091381)) (node (lf 1843361) (lf 927851479636213832) (lf 1843361) (lf 1843361))) (node (node (lf 900803498022609030) (lf 3162411) (lf 6567788562548890320904) (lf 900803498022609030)) (node (lf 127005875364007) (lf 981891933633462330) (lf 9002893906963499352106) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 864776895462899740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 122605479125012) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187981) (lf 3539287) (lf 6125057699778824273932) (lf 1187981)) (node (lf 1466419) (lf 1117012567442522202) (lf 1044946171204436042) (lf 1466419)) (node (lf 12322920488879339913230) (lf 9150666020136072118318) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 1004396185324437524) (lf 7852679251) (lf 7852679251))) (node (node (lf 31337759301653) (lf 810737552788455440) (lf 7305649324896429572116) (lf 31337759301653)) (node (lf 135802102669479) (lf 1080943082922934288) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255833) (lf 9298059833138968330294) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710125199416) (lf 91266713640998) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 2483200005) (lf 17249050817) (lf 1099000918718709842) (lf 2483200005)) (node (lf 1826967) (lf 900827139535339566) (lf 891802893421166628) (lf 1826967)) (node (lf 516155) (lf 981868287690899480) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 8855419050058031251528) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3506487) (lf 6789203534629336137736) (lf 13624500363)) (node (lf 1333096278577676296) (lf 1008911880586788928) (lf 909824987438334002) (lf 1333096278577676296)) (node (lf 15638012103) (lf 981870486714155036) (lf 15638012103) (lf 15638012103)) (node (lf 7315742795) (lf 1004400582565707784) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013723795) (lf 3539297) (lf 9002758782482003574796) (lf 12013723795)) (node (lf 8929061900174174208146) (lf 8043465042451602014224) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16175079569) (lf 7600923348458071916596) (lf 16175079569) (lf 16175079569)) (node (lf 16309182643) (lf 81371108990996) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805780629) (lf 1116999919636250640) (lf 8560054943508725055508) (lf 10805780629)) (node (lf 66524816023607) (lf 6862891440528599253016) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978131) (lf 9298276005921082507318) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615675) (lf 1099000916034355242) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 6272523563778688778248) (lf 2617319431)) (node (lf 12953329821) (lf 878307492533633076) (lf 1098968476817391652) (lf 12953329821)) (node (lf 614467) (lf 8855419023669752184856) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1135024762163740748) (lf 7315693605) (lf 7315693605))) (node (node (lf 85771571798148) (lf 3293509) (lf 8560172030501967134728) (lf 85771571798148)) (node (lf 2885984269) (lf 1008916280780783688) (lf 8560235107285029503032) (lf 2885984269)) (node (lf 58829979639883) (lf 9150593952646429409308) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 1044957718224109576) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516339626131) (lf 3506545) (lf 828739303424589836) (lf 99516339626131)) (node (lf 64325255864357) (lf 6862999522521609830416) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698602707) (lf 1008905279020564532) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 891802892548751396) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550643867) (lf 89620398833688) (lf 9002893894868871446548) (lf 12550643867)) (node (lf 136901614297269) (lf 8264925054926368129048) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555817037) (lf 8855446063959214129210) (lf 53332555817037) (lf 53332555817037)) (node (lf 70926889492573) (lf 122607895281720) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1677795335) (lf 3424537) (lf 666607517815701512) (lf 1677795335)) (node (lf 1466531) (lf 878304194132918326) (lf 8560181054193896308774) (lf 1466531)) (node (lf 47834058006599) (lf 810733699934355484) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040927463) (lf 8855446074954330406990) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706439) (lf 3391821) (lf 74774039199752) (lf 13892706439)) (node (lf 11745452175) (lf 136352529055820) (lf 1044942872669552708) (lf 11745452175)) (node (lf 42336231399437) (lf 900815588086579246) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1004413776973873164) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838675991) (lf 3391869) (lf 909804097791148044) (lf 5838675991)) (node (lf 134702322458773) (lf 7379562399781945344016) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 9298167918430513791028) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 1098968476817285156) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127537679366701088780) (lf 878297595318222876) (lf 7305658340891777351716) (lf 85837127537679366701088780)) (node (lf 94905178124557991190806554) (lf 7600878297068635340824) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794719) (lf 981890277923455040) (lf 794719) (lf 794719)) (node (lf 974959) (lf 1044942872669577284) (lf 974959) (lf 974959)))))))
set_option maxRecDepth 524288 in
private def p37195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13d623384f489ef119c27b4457888a115a2eec6090bb9176630485d88baf18242eb45db8c12176a99fc467267d5176232945ca8af0f94a2b541184fa50429f2c66f27c9500e13c9402a72711249c9547f80a24d5aa3ec6670ed951ee095832d27da055aa3cc93710ff25cc43f42a58d1e0a92a3bc04108e951d60ab9473a7fe11d2a38c6410ed9225e4b98896a8df22fc48ec93d123922ee4b988baa8db077c102429185420a8c0098635052151ae3a5946988ea519e46f8968a8cb0bfc05b82d6a8c7032c9a7546190ee25a2a2fc68d0d0a1ee2a2ec0770d1e127a07ec0fd01f200b223ac45b08e9516e00d863b051d5166321802327a1515e224877f03160eaaa29c5ff106e185aa0ed45307a65072a2ac7cb0fdd514e60c83c11b19514631a828ea89f09e4342935b00260a9aa26c263039d512e3e6840a8c3717fc30d54498d0a1adaa23c6f30de2193aa22c44903160e9aa21c93712e325cc4b8544187b20f0c1ea8bf8a87f41ac0fb9080a87b50f40fd81fd20b150f683f81f720d150ee34286b2a87301ac0238096a30313f42859180a7fb19c49fe5437900e203c3f5542f88b601040aa93ff08e950b6a17942ca86b30dc0458b96a8670134050440d888e1032a18c2290466073a450c8c9114150be1e983c11b2950b660383bb184d50aea11825b04660822a14c01b0046025aa13c06b054d5096346868910410cb613b832ca847096c0e754218f9a10329dbc83b276d507e41f8456a83b2fec1dd8c18a837011c0e1809ca83309ec34282a2a6d311141328456914b4da4452541781ce0bea207c447081d505622387cd081d504e0ef820aa8231b4405f82d8852709e433783750525503e37f86fb0c9d50365c680c7195545ee5e880c7168945a68b4917b22d613f48c5517ba2d245ec27d916ea81712a432b8474a2f714048b4d17f22f6141c8b4540980a605da731ce631ce2178473454078a0613fc9805405807a11daa00c279280111de32e847691bf24c446f54038ce2015c1484877926221da145c04f051550060278292a7ff238443cc8c910f14ff602b828ea7f7141c284906ca7f318fc32087d8a68b1a3c9a253f7902a2044407829f075e08ec18553f5888a21241368456a7e720fc3f853f18dd2110c07382f8a7df1ba436c870a8c3317fc4198618a7cb09e41bf93e4a7db22bc43953eb81be20e441047b388ca1834305849e8f4b1e943d98820a7d30c2c05c810109e922be4bd88aea7cf1b6436d8e6ca7cb014c14853e3828e158a1c9c44107254f8601b84730126218643088d8a77710f49dd53df806e11ca152c27b00ee0c1415253dd816a13ca9edc1e103ba13ca9ecc60b032200b40ed8242a7af261c45253d58bfe18640ff89351113260444453b98eea4ee29e9d3691205037e3e487c70c9d036e06d801501bd4f4613d82a4a79f02d427a534584f64d129e6c7cb0fe14f2e0ea85caa7931ba438653c78dd20a5c17d53c5816a13da9e1c8d1127724f449d53c18cd64efe027828ea77b11041dd93bb84b2113a9dcc441052e1ba417d821f07291f5622387d5276f1bc441053b58c12111c3eb8820841f1d6c3f7420d841a08a410753b386aa4ec6095815692fb0f4c1e08d8e90c325f443053af8236133c04d53ad808a046c06b53ab823e03629d4c8d708e94e9e3e68820a74b20ec3f553a3922e261c43d53a1909e235a237c45b08dd4e7e3f0874ca72f01149cb539d83de055a9cdc45b08ed4e6606a82010406090a4a8c96d12a14e5e08c80d8a72b18f431b82d6913f1f8c3a641bd837a227a42cc85912ce1d329c9c789032e0eaa9c8c121013506ce05881b291eb23d40dec97b11ad06ce00e8015015e046c04c81bd0366090a9c7c661008211da9c6c12d02ad4e2e12682270c2e222c4c38932a713118438f812d0ab921d64a98874a70f014423d538582fe1dcc0d793838f3a4e06441893d12ed4dfe268809ea6fb11040be8775072a1e7445c898712dd4dee3e585d8a6f319ac14640a18166035204fc0a10026027a9bbc7a30f6220829bac4670da202fc27a536188c64d8209cc0b305fa0b5a09bc139026e090a9b9c60d0e0214aa9b8c2e524291fd617292168fe71fcc40287f4a6df0b94906536d83160f740e748eb926223aa9b5c8030e1a26149b4c98712a94d9e4bd88f4a6cb0dfc471c66f26a1213e42788e2a6c725ec44f5361898611ea489c85912254d7e33c848a929b19c4147485390a625329abc66926ad22c642c88b091cb214c472535d84f20de4145535b8cd60a3a9acc66b0ce24c0a9abc463098a11ea9aac7170d694d4e13c828a91f7118c258847a90bb217447d428f84f20a3a9a8c27905254d3e12985ff011618649a6c10f10d724e40cac95d10d506460c8819500594d2e0c9818f0059061e0c4818700594d263e581e10bb14d1e073810ca68b01dc153534386de04ec19e43b9878e0f3c1da8d9487670ecc9a183d107722fe29a1c3b31b2a0edc61343b387960ecc1e48c06a68308ac119820aa67f07740f084f6a67b202c404846508ce14aa99dd33b25ba142c968533b8a0a13fc96b5339846a082a958d2b106b60d141ab9222a66f04ec016864d067d4ac6958834f06ca486a958d22f06964ac2238c3c9079627da01dc45b08e100d699b803b006200d4884403ba66e41c401d9058a66f00cc01c803f20b5) (ReplayFast.packedGroup 6 0x1b6c2108d372932355429694411ada219c37380e912065352a4cc2490d4e023c384886f2931543e08593d510da1b9c4af8d6d0e125436296950b8d4e3552a84c439190d541e07386e927a94d3e5b68c871ac603246be85ed269e360438c871327c20924222830f19da039c0858867032a4f5c49c93b30c2e36143fc82f912fe0b1c16482971a6e34ac3e69415081608a411c941f073620829a7d34f27c310b46a4534f849203242f6948312720654085821f12b624dc45d93e110664d3c36d843917ea1c2c3848d8504ca1ffc15a82bd283e0e541f08d2aaa0b23bc256550381ce042aa80c93912b6065449993d701ce1ba49e4897f056a0432a7fc2c727e153f628e84d309aa35dca7dc7cb299123c64788938a9f305940ad802ca9ef24642c254a38a7614d46aa94a31ad953d6046810ca9e7528438554f184ae0234a77c61b28f206baa6ac7cd0a3a134c26a94d51aed53b643f8868a9d721ac30d54e98476073aa73c7c509aa172aa72d49f035d538e077851ea9c316ac5fa54df8fae1772a6ec777030a1612a6dc18b075552be37394aea9b318e419e54d7809a035aa6ac1eb0bb5534e0ec85caa9a3062c1d654cf8d0a4f42a66c1cd013d532e0bf81aea99307842ed54c7811e0432a62c68f0939530e3de85caa983096c0b482068e1f07ac3eb85da8e131c3c3fc8708a97f1ba4a5ec2c905f152ee43688d0a973042c074852f1ad952de46894b59276186aa59c04926a152c649d88aaa95f03a428e548781d2521aa56c195021952ae4ad870ca95302d406e54a790661b9c30b893912b6529636d870aa9471b9c23f851ea88314b4a20810a92c3234c4b054a1a926186aa4fc88311a1527623f84aca9374fa404d5499821e03246b154978dce1c32a4ac617292724ec4af54918242027aa47c6a72791523637782faa9170434437870ca913244c46e496392c624d2a43c86b021951060748d6ca85b24ec30b541791be223aa05c9431265501e0f08d76a80b217c49953ef8116031c087534d84ae032c9a68616a7d3019c034824290b7216c44753e1a69a520a9efc227128d4f56085870b10df21bc4b053cb803a025a9dec66128d54ee6074810ca76f01249a953b3905217bc30b48c5918a24fa9d4c66127514e660269398a71717fc9c553af849a4f529cfc45b27c14df623393e8a6bf0f0c9dc5337904e4fba4c7c3c526f9263632d939e931709fc99b49898a0a501a4c3c50b2809261601b940a93031f249db497f8886505a4bdd441285911de22d847692e7116c9ef496d8c024f2a4b3c45d26bd257641b93bc927b01049d94931808a4eba492c839041d04e613e8138889f10f422742f988860be2167c275059d13b622f84ec91ab09549a3448788ba121a246c45d09190e56220839485f7110c17d42f588860bd2274c45f09d10e462208390871f11041c742f788860bda197c277065d0cae13b832a88e7116c239455b88c2156a244c45d0911122e22e848a891f1174247455788c2155a2acc4610ab1172e30085ca8a3b181428e488b91aa222a09ac8d50269234e46a88d2918b235446248c191aa2302456c8d51159227646a889c910b2354442486f91aa21ba113c93d044d240649e8900921324f448448f3927a2492436c93d10d9232649e88f2910724f4441401191920042463c8c9118d21964648864916b232445a485b9262216a496c9311259256e4ae895a920f257448348f192ba23c2454c95d115122664ae88988e5b25cc396491992e62462477c97311dd258e4c0897e9247260449148ff930223fa45bc981116d228e4c088a29287261c4a1485f930e217a490c9871241245e4c389169207261c48148c3930e230a45cc9871171254e4a989669257254c495492992da24a247bc96d11ed224e4bd8892909b25ec426490d92f62432401c98b100525264c78802928f263440149459312200a4a1c98510051cb64b1872c8c6725143194941928618ca449c9410c6522464a48632911f251c31942279122089a446c88f044d222e449822690e32234113485f9116089a09ac8710269004642f801090b7216c008485790ae004242ac855002121464288010909b213400843ff887e0ffa2e4c6010b91160630185808b07180c2c145878c06161a2c2c6030b09146e302851a8a3f181428f44e788be139a275c45f09d5139622f84e48abb11842ae46178bfe185a309c5ff0c2518562ff8614a8cb09f4a32545384b2514aa25c44728954dee304937aa83f1114a0f542784f6509aa10c447284152161f39368851709e4145548384ae18629ddc83727754f6e23393daa7bb119c9ee53e38e7e4f8a9e2c46727894e3e22d938ea6f309e49bc53cf88ce4f3a9c3c463270d52060289360a6bb014c9ae430b88960c2a146c279051914ae306852a85a709f416942d784fa0b5a16ac27d05a911ee231847a8bab18242ea44f988ce13e2279c46709e513c623384f0a68709fc9a143a988920ea21d6c44907590ebe22483ae8823111c208440b888e102a204c44708110a9e13d82a6854709ec15142a984f60aa216cc27d05b10ce613f8338867b09fc19e456388d2158a150c27b05411276232849c8b23182c2c843a788920e9a1d5c44907550d0613f8340867709fc19d433f84fe0cfa16dc27d05b5127e232849e8937119424d449788ca125a24cc4650931)) (q (ReplayFast.packedGroup 6 0x11242259418ab8318fc00e82a8ab7f0264adec01d01ad56ee2909374890f19e424355b980da1272adbc04b098e11eaadac11b013156ce0fb8156ab63048404c55af828e1cfc1a04f9d809611ea7c1c66f051d3bbe77795ad1f060b947ce55ad888e112cad155ab85aa0b4cad4c637002a0a3a777ceef05de3e72ad3c44b088a047c18a55a58e6a0ceaad1c0b305a55686253867900c21232abec0432af9567e341849cab3b1cac099855aab370cec19c8639002e4d429abc04b26ad51bea378584ab3321acac155978b620fba471c04911c55656224844b00d60a82ac9c43f0f7e250aac8cc7d1aae109469747398e7a1ce2a88c7730f2953f60779510930753f44c1496392c61fa2ac7c17f105e5636129958b835621fc49b861aab1307ac3eb85d8a97752ec22755878f0e0ebaac2c25719d9560e12b861aab031ddc0c28394aaff05fc3b985829007256c401557d8cca11d2abdc5e11cc955e649b893912e2256c3ce87ff0e0d55de9a5802d06660eaaabac6e70e15557e1e2955eaae70f140be95718eea0e52ab7d3e71d321b74734556d8d4a4b9aab5c6a5131d55a63b9956112ee24ec48e861b0426160aa4bc6a5292d559e0cb8590aacb17845e9556384a606baab0c7730f31557e0be9550aabb076c102555ba2d2262497b850b264105060a28141048555662f585ed0bbe336aaabc6db18d95556aaa85eb0bde2f12aaacc470bda2f4aaa9c4cf0d71554641794ef84a653baaa7c44703be090aaa6c1df081d552e0468b6caa930dcca2054d38f8a534a35dc1df28411ae635c86350d754ece9d9954790d6042a643c49d0a5505ae4198257190d05760ae816b005954aea95810aaa8b095caa1d4eb0219550602280d4a80b17fc0bf94050c3554fe04681aeaa7b09349d9553b835e54e644188beaa6f54dc66f85f11cd554de2f785eb1989241e4838938aa6b04ec19c55338ac615e2a98c46908ce175aa97c1df041154b600f8176aa1b54340d75519904e092436c80c727a953dea7b8904aa1f53b40d3550d90fe21c2a51c05f0cf6216aa16c8150fe1505641594e5089d4fa602393e90059258e4b18616a80f21fc9a7c8cd089d3616345849c9b0315dc3f94d7d8cde0a326bbd353051a00549ca4d71923224da6b6c7c905b1358e163840e9a93256c3844d3790d6540a491c923126934ae127808b021933b6074810a990f1b9c07493d494ef245c499861a94eb29d4695853f1afa0c441898d4904b229d4695853f1afa358c2168c87085e361420a8d3703be5054163883b106e14dc6b68ced0dde03bc17c88ab14ee50b26aac66b0d6d34ae53a811f1a5635249a7826b085a1054a8c8c869a5729d49a78d630a6a35b429d8d5504d6181c6c08445061a045c676844301de1a9c36d870912be255448493d72946544c9e395091ae235dc69582c9032e34dc0f58242a69f358c6c08d7d106629d49a78245049a09646438d49023e0c34a038ced0dd21b6ca85c70b12be53f649d8612a94b1ba49e39499914a1c2a9a7cd631b0235f44198a75269e321c12e811f280e185c49c895b0db61c2c38486e71ada14c4a8553e183b60774016534fa7c220cc53a8269269e321c08f830d19da1ba436d870b12be24ec30b94078bbe501a9a7c8330bda185c49c895b061a33b437494a496db05f40d74a7596da29d49a787190e2614e42998d631aaa35b407494fd04aa3524a4c8867011e032c08454fd81d2032c0858867293235242178d850fe21f3420a8d36a933240c9eb830f19da1bbca84949905f553860f0820aa69f29d45b6934f049e53829a7cd631b0229d45b6934f01d235b42968d5501961b6c437534f94ea4d3c6c0950f104e36143fc8d6316da032c36d810b10ce21b4481895f0e1253f4a868d6caa1f358c6c08a7516da032c36d950f01d235b42968d5510df1a9c047870910de043aa87cb6d1b02358c06586db2a1e29d21d1c24307460c2aa95c195111954a6353808f291552e6a76810c94eb4d3c5b68d7d04ae29d438c8d63019629dca948ced061e352441b8617269a24e4047819529723552a94c25701ce042c433819527ae24e430b87f910520be46c282c7059234dc5fac1df282929de2f585df1b0a4f346bb4a7596da35f412b934f1b0220cc18c8d630a8e152c36d860d0e020404a948a750bd6177c6c28d7703c24d243e5854d0abe176c6b880b501b20134104825b17ea05fc30d8937127224644ad85830ffe1c2a53ac4a10a2a1b6c065883304ae29dc53a9483269a24dc49a8939123223fc0ca895b0a22144c085870b0e12134c01b8657043e038c3ff86e30dca14ac23e84911ae2161c23a88d726ce224c2a784ecaa530c6408087011ac636049a795290bbe35dc0f0820b04be0c72a94c6db16da032ca41893511fe14442699527897214aaa92c1db02c20822a3cc61b28f206c2a91c8f508e95486403880f0fe1547ea2a856f0411547641e951b8f9a1fc2a8cd4131a6d545e2d5809eaa2b1e04410551389aa5446377851c8e731ce441055098dde0be2a6ac25f282551060299350a80f501c105534f96da321c6b1934f28821c6438985390a6635546b694d519da0c3c9f054d584920324074810b10ce240c9eb86ef12fe0be4a4cc51f0a3a11fc26a8d711aee0a5c1648d2b1a6e1e249da54419b0254246c2934f16da321c6b180c90492) (q (ReplayFast.packedGroup 6 0xec43dc85b90942410c23788d7121a59642ae4fcba8861e720f9cfcb03e6410c2de963d20513f2e8298661273623744a988d7115e23843058609207211a49f18fcb2cea15a479e56758e4221e43308355127a04ac3a68425065d07ce8298661273623744a988e110f2235c457845b00063aa430586092cea40e423493e31f9609dc39090430ad23cf41aa893d02561d2c12381f3065a5a0c2f7874cad07181c30585fd0c1218347438e7d030a55fc0769681923221c2b3ad0432cea414ab3fc3d9270959d6330939b0e3e23744a996750fca1d32b3ac6612736235c486871f0aba04b4001855711ba0d6c3f2892b12a619842f9958f0e8d3dde3c685b8800758f4814904f0d7e59e480084fd208659fc81c85bd00063ddc829871f0aba003400284eb11ea11da7bbd6752d023dda001c4fd0d7e244448988f711ba13ac0018476aceb59d49f28f3cad030bac8275675acf24004821967f207258f4814904f09fa0104096967508ed59fe821904f2c7a40a4b3c900109fa182c304846927c63f2c2b48f3d008204ac23b88e110f205440aa81f906860d541a88f0b20a6596c7bb567d8c6e0b62b3dc06d0f6559e62b290390ae2414cb1e9029209e204c405860920861fac28085bd0fc2399ab3bc6bf0a0216f427256718c161834b38567591c221e40fd815090b3216446e56739abe31fc2f18d5cace301b425b8498acdf13fc9cd566d85d23ddab35c60b0c12183427984f1004a59a63238562abe357c44705667a09e59941738fb6accb182430680bf0da213e2b31c735067d59863f5850d0fc2331ab16c039025a1184b168986acbf15fc2be85190a2e4f7a47dc0570ce223eab15d62b09fa40a2076c0eb01da2132b2ec9710f39596e3379400acb316f4b2bd3dd2051595630586092c41594e30586090c1a125c24c863f003a13e2b28c5e3187d593e9f287eaac9b14249cd564b875e0fd2b24c15528c351843a65565aaca592462e85ef18c559262f185e918d1591e11882392c8b05cc10456439026202c3f856419026202c3f7563fac5640a2b1ec6090c1a4f749ba8f0b1f6e58ee173904eaa1303bca8456398c16182472c85e11cbd58de3b487eaac6b58842bc56338c0e18342a1563180920a4a260c4c12c3d58be02180411eee4d7479e562da7fe0542b15c6090c1a4f74785850b209d52aea55844eac53524c38654aba956233ab13c499092e5896009863508f5588e0908096827b04f42b1562188d24f8a77ecefd28ba3bc2b0fc06d093158763b9817f10620f5c22788cd10fe24644b881af0b0a129c3ce561b8fae07ac20747298e521efc1975619a886185aa62c077298955965e5956517994e9e41d93a6ac2f04ac390835502aa4fb69f6832eac2b0fec16c56138f6e1ada7b6c0a70a063db2b08c2df2175583eb07835306aa41c2b07d07706d2422ab06c62d0ab9582e32382d8ac13243443956078ab6002c24655c7ab8e155ab02c7cb0ba9580e16b96018c7e4f42affc6d109ed072e0e581bb048557d605386bf2be957f633c84a700c2122aafdc367113e07dc4b48877271957e61cb82a6abef1f343f655f58a0a13a2af9c9152be321e40aa55ef8a1611ca3b3c7670fd957b63c49566abd718dc31a8521093657a600e84f4abcf0cbc49e84250e9957964b7879cabc7047c06d55e182661cac2ae55df844e251aaeec8d312f137766ee8de30bc6326aaedc449088a0fba45ac32f116a2242aecc8310f3225e4469844eabaf20c422755d58a0e11daae9c017004a4eaaae8c1ef01b9570e4268872ab8314842a255bf834a12a4a1755a7802e009406c5595803a0362a28c1ef01b5506602295bea6c3005c01280d6a097180c2ad489f8e3e227a7fec06d1dad3f363c9874a9f4f005c012811f01ad3de645d88689edb16f42754f638ce24efa777c06b1d9d0c9e7779419064d3d5e32382da90c3218423a43279dde3d5c19348eb91d6223a7aec8d708e93d5e224844b0542004c224844b28a20a8a7a7c013051d3d2e223844908963c2616a95c105a50c9e9b083271e12196432b8f569e133ff43328f72864f4d841938eee9dc304ec1a04ed782363b3e02381c3099a0262765d38103553b16406881b1d7b1d8c3dc4eb38f2629d24b9c6470ed91b06223844908963acc1504327888e112422583270d8225cc759c01f0682190415149738892112c15046c18892112c7a78fcd05421b0431f84470896007416d82e11f4d1b06224844b05450c9e1938f732096569c1768f08864f0c9c36089732b2a3b124b9c9732b2a3b824b9c9730086570caca8eb31d96213c25188d708e6141c76b4eb3ab86112422582a10546565402d801d0c7e3b2c76784f50946361e28a896692e7134c40a8447103e112422589730c7e1b4c154801d05a525ce223844b05c20b54aca8ebc8d830c9caca8eb2864f570c223844908960aec15082a31eae3d747bc805b003a18fc33a803709520b6c7a583271ec613d428a8967109e235c7b68972864f1b0422d8277088e112427e80ad08e6235c449884d06520c9c6c34f6d8a0e3db2ae7c5472b9b169c2a255cb8da202fc16d53619dde4d8422584490c6a0a8aae4c6c11125571631f84f4a96b52d445f53619dde57149b055c7922623a2113c60501de089a428c8e510a15716224844b00260a82ae1c44908961a3c03b82a8a833) (ReplayFast.packedGroup 6 0x251c48e8c4b0b02160c25180630915312e303860b0c1a39dc2f18cc89603182c306867b0cf23c6ca2e8f2c910b1c8481c47dd998a178c735457f996e178c722457d8a06182c304860d0aca3cd42de84c30afa3cb472c8e5108fe388a2bec60b0c1a589a007c5731dbe1f7c0018813101615a4007845b0cae00f4284857d0afe408c818871f2736235c3e188930fd640b43f08b008f87182c306867b0cf23e44a2e900a8aff000c32b85690fba15fc3e147dd8a1200f47b688f527351f0e2b48ed503861bae26694908afb15a42be90230d7e40f22bfc2bb057a3dac9ae8fdc8afb000c772857d1da20aec15e8f6726ba3f6a2bec7df1dca40c47528edf001e142401e80030cae4e6c46e895311ae2434427862d0c0e182c03c81c30fba1f0c260900b0946312c3758ccb0afa15fc44285e11f821d1a442c6070bfa389462085ad1cd61e4c3c881ad110a2522665c62d0c4a581a625c4c12016332c7c884cd0386202c303860b103216e480087b88983182c30684c08fbb070c03c8509007a195c9cd88dd1256254c470886511ae243430386090c1a155c2ae800d024a060c3ee8e7d1896094c0d484cd10f621fc7178917126e128c30d87f70b093b963ef86bf20ae18b43ef8edf001e142401e80030cae4e6c46b890d0b7a15742ab812526ce029c27388dd1256254c47088651dca402480b90398fca1d1a80fc01505b1405e3c99017038a0aec76150178f26181c3048e612b1e30fa804c0a70fbb181c3058079008e070c7e087470e961f741a1817703de033c2fa8ff781d25512772c62d0fbe3b7c0078509007a000c32b939b11ae24342de855d024a23744a980c3046208e4772804703863fdc3a58343202d3fde0e186070c163f063c68f0a9dcb1f7c76f800f0a12000c2de86bf0c123f0477284a91c453f063ef8edf001e18b4284803d0006195c9cd88d7121a16f42ab855d0306029c46e892b12a6238443284a11f8251ac3a387dd0b5e16b430386091d1e31842f783cd29de022c0674fc18d7e000c3c98fc1038a3fa27e0c0030f261e3431685bd0aba04941db8fc11ea23d5475b836f056a0fd41cb8f489f8318247e0940903de17e43a28d5c9f830dcc1bc8fc0801f15a40018ff320123fdc32a871f2052407c2de845f1eda23e442e8913111e003c2ae50298c16183433d86791fdf3e34a2e8feea03f1afc8025017841605da800c04703823f96035809c9e7b182c3068fa528ba407a09ec60b0c1204f276fcedf0ad240d276fd0270fbe000c8248edf0ae63fec27f86552736236442988dd12a61c7c79e878d0b5a1d2c8008edb05763dc40298fe4a0033fec303860d20021c140908548a0033aa435584a3202601b4a0d4fe586860a0c9a98f709e7b1f7c813800320923b7c2b9871f1ff613fc32a939b11ba254c303860b1e7a1e4c7ef81c50b7213343ef90270006412476f85731ff613fc32a939b11ba254c38f8f3d0f263f7c76d82bb26ba3dc279ec0030caa1d2c1a18f3d1db60aec7b88fb780a64d4a79ec6070c16070c785c4cd0b713b7e01e85731ff53aa6305860d0cf619e46d5cf9928ba404a6b3c05b0c161834a2e84991f3212f402f8eda8fbf15d41778f408c6316b42a443b78b7a57821bbc8530d5507ce39a813b06ee0cfa001c1f300063c2c1db8f3d27ca59b21dbc3b72cf240040018f0b007a07cc821963d0ace40e409687df2736235c9b3890d0aba18c43168fb71eda58aa3efd679200219748274631800658ec78543b780063c2c0f985672072410c2de96672051000e0f986090c1a159c81c9043000659641db400383e615d479e80030c0e182c0cd8631094216e43d78fe5034a3b7c391c0452b690ede0f985751e7a000c303860b033618c425085b90f5e3f940d28edf0ec658fc11f88190c121834036806b202e0eb423f8dab076e359a318c1f32086159c81c8951205216f44a890292cf240040f985751e7a0104821963d0076235c4869367000658fc0bf8567207204b422d8ea90c0e17f4304855d0c5a18c4391965701da13ac05587df202e161425c891f1c7a094c44549518c1218349ee47df83e6159c81c9679200215d479e8041208658f401d88d7121a04b42ae863108b62384b1f9657090a004439386230c5a000c75485fd0156413c46d895111ba24ac82985f50be6091c3ef965ea0a7094c829965eacaf410cb1e86090c1a3942b1fc6090c1a58fcb2b56838f2a59c64b88944ac7f07cc821963d0ace40e430586090b7a3962b1ed679200213ecb1f562f8236025ab15d6652051414e41988290dbd332e032867d0915215638f9461271907ce42a900103e658ac827485583e6215450e8f0a90ab413c286904283e707cc8008855143b181c30684c3023e150a42ac1f320022154b3890171e16182c11882390c12183426485650ae6410c81c8f3d040e07e450e90290b7a332c668847f1961287626486090c1a13c431b8f9c90ab07cc80088552052410c7858231047215cc79e820703f2182c30684c3197632f4b298cab08fe405a42acf0b1dbe00c40f9900120a6000c11882390c12117c0539043098615942b990391e7a081c38f85bd025a07e450e8cb10aba0204489885688df215447b95f483e707cc237962f1fc911be82981f300823cf42b490390e3e00f478580050cc2000c0cd880b0c0e182c40c86090c1a)))) (q (q (ReplayFast.packedGroup 6 0x15fa34dc6790cf604c615e8e9e81db1a4c76686790cf603b42b88f3c81db0d9c075c6790cf619d434980ed01d640a434d8f8f1d763ac40988ecd8ae6332a75dc1cd0992012c7f24131806619e433d80eb205215940cf867b0cf204c479e862109823aa234dc60b0c1a12cc24b44c183f61f9442a413181d615c481440eb9d76010433c867b01da0ec475186770c42189c314862b0cea182c2fe860d0d363cf43d7813108ea235c470890d10f23b34a2e87b30982016c7588edf1f0e59541b8819f025a15742ad942f02ae21340ea817f0b0a068477580eb2d013b3675d80410c4203b433c867b0d363cf43d7813108ea235c45783b10cee189c33a8f8f1d9a509c7588edf1f861cd41b8833d003e0a9a76fc04108ea235c48688af025650bc196819d072a22fc2b3891d033e16142ad4ecd87160e5c7e1812b065904c633c867b01da12a40988eb08d373aec020869a9d47182c3068ea328ba3a8234dc6210c4e1a6a75dc6790cf618843138693071a332c2be857500863cf434dc69b0d3251aa752c38d0af920667c7872380d657e211fc03f02a9068e7e1945d1f0d067e305860d1f2a517480740ed8cf619e474f80ed057a3ac2076c67b0cf23a7c31086271016181c30588190d263a945808ebb1d9a03b479e87b90f2616e425084c928d640a2076cecd047e19e47528b010cf63a7c2b890292caa19e4260900f1d7604b475186770c42189c314862b0bfa1c8c2508475285e235c47081a3033e243443c855d0ab6055c2c281d5123e222c0768eeb06ea3b7a775c6070c1a35a42f18ea88e473aec096867b0cf213047c7806b0c0e182c2dc875b0ec63aa4775815703f21c8c74a4eeb8c42189c4398875121a23742ae939b0bbe17946bf4ecd847e595433c84c1201e3a945808ebb025a19ec74f86210336055443a887711ba25a47668f3d0ae240a434d84749d9b18843138fcc9d773aec01f857c9d4b070c7524ebb8d260e3402093fd205108fe33d86791d3e19d411f881907563bac5808ebb1f1e3bcc01994271d993bce33d86791d3e3bac5808ebb1f1e08fc40c83ab0cea509c7758b010cf219ec74f8ebb1f8604ac75881a50cf219ec31086272b7e055481488770ae225a47e68f3c9d7719ec31086750c161834a2e849709823e1c75d84a1096604ac0d2942f20513bae33d86791dcb3a7c349814b071a3b7e15c857c9d63182c3068ecd28ba3aea752c5750d26052c1c6857d0cf619e474f86210c4e202c303860b10323cf43dc87930b7215cc2509029008651aa74fc60b0c1a3f64a2e8f889d2b182c3068efc9c5f007406e457d8c1618342be4e1181660b5a6eec60b0c1a587a6dfc575199507060e081192871332e6658f4099b7182430680b509f1332e1c682eb1e2d332608f8546910b3bccb328efe8b8709d432995c8871b204c40588852c9e22141c6805326ca170c82b87e72091170e3f287e3208d0e364428053001e000c405881926ca4d743dc85c31e0e411c8248fdf0f260e349df863702720b947da438d9fbe08fc40c83ad1f3236fc1c68fc902760dcca6c95488b87202c40c805326ca4d743dc80031992332c66d8ddd1c223a5481f85c31c5d3a562de80031d2a25448184e958f2638be1ad817314e938467ee89510b7a3f6a6eec13d02e618e4a204cdb84624d7440584570c12384421381731af1332e118935d1016115c3048ccb19b610b47084ccb84624d74405845700a6332c7f482e511b23ea2665c6071996178c2168e16999732a41ea8ce69993181c11882390c123c4c77b820b0f263a6c74a85e319cd312e81685bd2079221600788131016181c11882390c1218347758f411e7222147a287eb0fc24f7479885011cce39b42f18209198d236608f80a0910b003c77586c3809e3e0a308c17301b515de2ef8e94801f184400796651e3e0b9c2bb46118aee1b0c00786112cca1f7e1738f4c8c2315dc00785730006194cb32861105ce3ed47d6845b0ad23ecc4c388dd12a61f7c38f86c48fbf59949f28fbe8e8f3ebca2e8f848d8b1f843a34611800615d4b3282e71f7e1e4c9ae8fa88aef000c7a086110cae19542bb90048c23000c0078f410d863df42b4903d2cca3eec36286110186182430684f10d7a18dc3ef9005007a3d74230827511261cacaa48fce8fbf59948238fbb1026202c3038231047218249f2940320ae1fac1b9840f04163f3c1fe87e51bb915de2bb90568c23182c306867b0cf218423c7c02502ed1b1625096532036128c2b990048d87003cb32862f85da0b7c7dd437786ee2362308d01b28ba3e822e1d03f0f263f722bec67b0cf215567a4945d1ec1137e12c8837089e4f0ca2941318c0e182c26681cd0b71018e42685551125003e001860b0c1a1f7c0078f391e6215f40318f2d28ba130478d82b51d61018e7a28f391e52195401e964d11ae4d9c28180a7018608c411c820700c613ac36286c30c5e18b42738b01109e117c3058609094614640fa8131091a38dc03084cd1d6104c632a803d2c9a235c2428131109907d62a685788263060c32a803d2c9a237449589531d3e182c2fe86091e6a11a49f18f23026207d43b9903883eb160c48f8919111625140fa86110be9018e5808655007a593446e895311ae213c22f8e9f0c1617f430485bd0b863cd423493e31e4609dc39088850f1e1e4444986c309be) (q (ReplayFast.packedGroup 6 0x115a40cc187039d1f0e41795608f67234c9dd4747807e0da442a47338e420cb2391c82f04a629dcabf467786d20d547a8462d894651da0cfc60b0c12067a315c6070c16182465e8cd10bbe334a2e0c5e1188d0d26486855a847f0dc419e419f8bda178c72c40ab8c161824399856281531cd43b6400f801e02a4337857102623b2415e86771fa902a6007819f015202ac50e8f5a8157003c05582bb047e2874764423f8ae218ac7ea40a9815215c41748efa833f0ae4054c5711eb5003e05486930cae128c11f85c1033e0ae41a48eed001e00e40fb812d06b251d21a4c2bd0152128c32b8693071a0104096847511ae23844578879069218b44719631068656cc77a462d9d5a0d64ad94349825a1cac1a4942f07820cb20cfc6930e4615d466580410152128c32b847511c221e42e0823f0156067c31682e905d63c3a316c12d00821a6c776862d2b651c8e2e0823f0152128c32b86931dee003c01c812d08ea238443c87231eaa19bc0fb815706860a32391c23f05d23bda2e0c23f0ace3c0c2e087231fb91cfeab08727922e25ba391c5670d360ba47b5469b8cde19de1bd828c8b831a4c00780390152128c32b847511c221e415c82bd1ed63b54471963106863f1c0fb93b0847f159c11f85c10d860ae47b545c1847e02ac2b385c10d860aec7b545c19fba18ac76a457d808a170211fc6930afa15d466580410152128c32b847511c221e446b890d025a02ac361823f0cee067e1b8819e8cef18b40ab82bb03f63dc2316c34d06c63d420cfc81304721cd41cb833d0676007c0cf423f8c561b0c2ba8ccb025a3adc316819b06c608fa316c62b0f5e3b6c4a88ed1076e3afc1cb837107e918ae02281cd0b8301acb17457d815615f415c82bd0d86155475b457d81561b0c7aa82bb1d861556022806b0232026c2d78096868f02cc17e82d281571a4c0558ccb001e3bc41c68f490ad23e5432c82710152117402e85551f4a1c7c2b98f8d09460d1c23a88d711261a6c7d045558d2636fc055cf99015217047c684a30d260d1c32b847511ae24349b3857d1f2a155475086090c1a02ac7c8966527ba3e147d082e71de102ae30385fd0c1218342de84fb0ab239842ae8e511c4618b439385af0b5a13ac61f8e650156094c417965e8c5316f4b068f6c8b83052c11882390ae23e6450e8ef1040e07e47cc8fa51026202cb308fa08afb15f42b28f8c8afb15f425086930cae0d1c23a88dd12a6238446b88af0c16182423493e31f0e159cb3a8fa48afb02a434985651f1a195c1a384a30aca3e34305860908d24f8c7c385550c0e159c7d283550e4250bca35819b1eed15563058609025a04ac7ca96211f0d13063b18d50868f0104021838d1e91067e15082fd081d04c633781a2815302a432a8f3d0cae15c433b40a98b823ac4349862b0aaa0e34019860b0c1a02a40988f3d0aca067c1a3945d033a3e621a3d013033b0d9c26041318ae202a6054819f0ace0d1a054c6770b823ac4349862b0aaa0e342be8629015204c40ce8f3c826318ac2aa866f0cee116c2e08eb1130a1834305873f28ba238443c84a90d260e3401986071f3204c4391819b0f6518a63158555068e0dd43158d7d0aa90d1e305873f08ca19dc2e08eb109521a4c3158555071a00cc3038f3d068e18a40cd874728d61e343d9c4b90b711d1e31585550d260d9c1c646298cee170475884a90d2618ac2aa838d0afa18a239fc67708b61704758898511ba254c47088d70d2618ac2aa838d0e7e1d1a314c367285d067622d898511ae243445784a906aa56fca17819d0c511d1e79e88af0cee052c30586090af211a49f1967501511cfe7c7867708b61704758898511c221e446b84a90d2618ac2aa838d006601743378567033e04c48098723034a3a7c1bd9351002a1cfc0cd83f5072e02a239fc90d0c12183413b872b076e224c80586bd09f11c8e2be942f02a20d0c0fc94011d2904c62e08eb10f5e04c22aac60b0c1a155234dc6bd0d7e336c7c846778c1618347f7462b8b820aec75846298e560cb42ad95810eee51ba2bec12d025615f40cf873f0151170626681212c6515f63058609024a04b42b1819e868f182c304871f0e42067c9f180a88347012414740ed915e09dc449832f0d7a5852075c0450232026a02ec6930cea19ec33c805d1d6259ec7c780eb001e332c74a80ed0152068c0e08e9e81db1a4c33a867b0cf20174758967b01d6332c772967b103103ae33d867900ba3ac407583430cea3e3c1a3857d2966238c31c8f3d06c20d5474f80ed01510d1e1a8835d01521c8c74f41a381d61a4c1a383491d4903b67c78397067a007cafc405d81d619e433d869300ba3cf4076838d06ca15f2076c6790cf6017479e869b01d60d0c33a836906aa15f405480ed00264d4a076c7b32bf23e3a054c60b0c1a068a02ec6790cf603b481484a9006e3a8c33b86210c4e18a4315860b0bfa18342ba8b010ace11d4754819f11ae04b4486855b0aba16f42e087c32cca3aec0d0819d0b0a247c445805d109a02a43a34ebb9d7619ec33c8567033e3aa4313869b0aea2c0409680ed205212a401b862108ea235c486855d11c221e43d7860702a2178c34c8c669d7719ec33c8567033e3aa4313869b0aea2c0409680ed205212a401b862108ea235c486855d11c221e43d78607033616bc0a881ef0d32) (ReplayFast.packedGroup 6 0x5b0605d96c091e323c425645778aee5b3ab68c5e31bfd5b3ea9b8e9a8aef54dc73995370aed0e3e0be838ead9b106464a56cb89fe4772b64c73506795b1e41788311c255b166fa8e4907ae30d2b61c259049a094c5e048c5918a0ffa6a7cd571aa217846a756c18d960b6a9f1d3e31a8d366634384968e0718d43814a5fa64613ec98149db82fe05f46cc447193b611c453a83d713a1276e52f8ac907a2276ab5fcc23048e328a381c6370e055af62f885e91cc15aee36484f4ad731a8c87e96b7a626129497f56b5903e2074b59c0b1015e090ab58c05101a95abe0098015020556d63b9847f2b6a1612b56c54d0b055aae36582d6ad5302ec12156a7a92656fab52c20101b95a8e11983aa9c5f004c71756a1802a0b5ab4fc5eb0c2d5a7600e849a9fbb17fc7ee89e8ad3717ac2f08d5cad333eec3cd56978d960b52765c77302fe3b2c3ce56958db21b6c6b25693809e02829d7c5ed275d2a064ed83c515015a3eb479580ad230a5cac0568faa72558ab46c47f0c36241ca71568b8c82191c3815689879229d2b43c3ab0752064c9e8568588163e54206540583ce0b5a438d40510e15a060268176acf7077c198840c99b709ec13f83a88dfb1bf466d53a3849e4e8ab3cc33708193bc600d802901b915862b08ef0aceb06147f2479f8f3e5852b37c6a32bcb0efc7ea523da47a129491b479f8ee6245caf2479b8f3e1fdc3cd566d8ee61e72986d0e5261a12a4976566190525982b33c103048559862f586129fdf20bc7f7565f816e0b5a775c17d1dd553de077818508fe1ddca7b5043a08616e2b2eceb724f159660be9657905253bab29c5650b21593e35484aea087157caf641d383a6410a9d1c08d27455936417861aac7f007c0814ebf86624e4a75dc197075d1d9e75d8ebf094e1d9ab1ec1850b0558ee045955ea33f202440b83e90f7144161f187b89d773aec8cf963b24b91d9e3b391049f831a8c7e0563b86aa0da491054f7a9ee147ab19c7f71fc94e8e0bf9615274606bab18c17d078a4e047ea562f829615e27dfc82d1f7d58ae0be94eeac2b05fcafc560f86625082b06c233075d581e0be8ef2abf720bca5a55f988fe57263b98584a96b094ca5a55c39066186aadfc8330c25467e75d91a69d7f3afc8cf55bd91760e52adac21f0a3d52d6a5a9572ab1f10cc65252318952129c918556780864e6aaa5c137033155263ba83c50f391dae3b58672aa2720dca775381a70206baa82c83329dd4cee99d916322b613f48ae52e58fce1f8c97254e7a20643cc282906aa9b3157c2dc48198c7a18ec40c54b38cfa123aa4ec4fd08ed52160cb83aca62f440c98184a5262d51e612b861b28df21ac083546b91720e52a1cd323231e13fc9815427a2d22624991941ba5f2141c98f503d8f6e40f2a05c7b70d711d9e140960f210a0d4486341b1902220243b341ad8362084c0d6540591763bca9f7cc2b1bd60f5c71453e3984a0f4470c53c787b230929d8c073054d4ea692d9099095248e29d3c6b924830fb404f521d98ae11fc627519fa482467c1aa921ca70748e489984ff24914df64178fcaa6cb1b6470353498db21b6c71552bd83d6104291acfcf249248e427d9256a46701dc9e8501b80e6406a8e3c77527063dda882d60f213543beaee879ca0af43bc88284a321c5414e03a858d0939413e129877502fa20bc30d893710fe22ec4b88ef303560d543cc50438eea05f49ef503d8f5e19ca81cc82f2053094c30d5023802656f280dc39d054d405e466900f91765602805d505120923b623f949d0b0a245c47650098aca57b2478c8f10c353f064168fc0a00309647e54fef849a3f2a7f4c7771fcb11fc2c24fe1826e05da7efc4a709524bca318c5a90c613f763e2940a9fb705042b14fd982da0e227e5cfcb0c353f563ba879c9f9f3f3c91a850124653f3e27e850724893f363ba965c9f87510c30d4fc18eea3efe383879d1f7725c44ac4307860e1c0a7d9cfb3246614148934fb38a1613f48954faf816603627d6d5c302ad3ea6983932709fe464a7d2c72102560cba7d0c7e521fd1cce09587329f33007416b4f9581760b5a7c8c45b27513e3e12994789f1b094ca024f8984924fba7c3c6551f991b1632d86c4913f0d9c44f4f858cb657ea7bbc24f2a953d46225937c9d5b050c75649e9849a27a2668c25719a13d3601e966e8c5b195c3164f49888e4e9a79ec03d2c99089e22182269e6b03bca894f3183b2539a148c27905213cb622193c69def199477b4e9f8f123a7a794c26129c1261e22d8986930b116c4c24f1f80924d6a78dc14b07193c4e41f94849dfb18249a44ef7808611ca77ac0512951134633387ab09a25122779c77507253bc60f085d89dd702441e095629dcb205c4088741288d3b7e321863b0d613b5603a84989da308cc11582069d9b1a1c24d4ec980e2090a761c25d01e6090a75fcebf06a60d448f14ebfa38e0da495e4ebb9d764b2c1b491c89d770d4c1a891f29d6f12a4252927e9d630c9c15782ab1fc13ab611c82371d531ce419f4ea58c1a03dc1214ea384a206aa750c27b08ca1a3c06f4e9f8ace559a4f4c5e30c2d279e4f389e90c9d3a56125825504a22cc21dbc4fb0b7a0edc2fc8dbf9252244266dc6f90c9d3346073954729052c0636c88270e1529de05982d8923f202440887ea91c7177ca41485584be))) (q (ReplayFast.packedGroup 6 0x42c2918d7b5246248f2bdccbeb01162d8abdbc68f09355ed684b908f09464242bd9c091011e2ccabd8c63f0c6e1adabd7c08b17851cee8f791dd09f647a239bc73b0e6e20823c0c78110421cec2c857ad848e092459e47319856022c5c6472f8e621cbc41044118f9a1042a63c255298d5236077948caf571bbc14b897eaf53234449d9582af4f1a8c56487ff0f395e963bd87790c9d5e8e227821f119a21fca9f57a190860fa442a54bb84aa52eabcfc6d925cd5e761f586b887cb0f94a68579b84aa022ca5dd4bb021957260bf95c8af3352849e4553f849e54faa4fd49f2db154160489504af2f20fc1f49420af2b20ccac1579390721faa891c4bd2eed232e4169583126e24e44b8895b0f2a171e3ff870c844f1bbc2218601119a23444658919044e250c2e38582a21344241aa9122af234e3cba885f8af1f198449e872128c15e3624b8d9929f31a2c410416581de22920adc16502b6112c07e824303ba53e2bc5c27b06155e26a08830aaf0f1a8cb4c8ac8aef31a8c37497792a212296374870b114a0bea564c82d15915e16164976882b31bbca7e815905f556d6373882d0d461c344ac895f123256d2bc1d4bb02155e060c581ceab6b2424ada577f8d461e72bbed77d1a7610bc6ab577d884e10d46fc577b82d20822bbccfbb0e195dde036809aa1df43bc22757758d9a13c2bb9c3e710a95dc63ad87f2adeb20b4b7a576f8ed21fcaa5bc259106e52dabb6c8310d5f0964a5b46ad8d5e1ab406f576b83160fe2bb4d50929fa056648488aa801f003c001415382b200140a953a7a74e0c72383c4d50dce209c36b85e50f7a1c1c4af88f31212172cbb3c21d0a395d9641988291c351d1e35387088cc7198c3a3489f8cb6227a7c2c0391f090c1e3658306ae2f1994b8b56d7905e5b5a5a5c24f16955b1e41696c6aec71f2c2ed5607878a581aa71c6ef29c515863e78560a90b1e24a4252338d1e48ca031c46100c522d613b88b4a94b110ca5243a388960e8abb0c7010dea0c5abafd7612ebe3812bb0c3bb07aa369abafc3c31b1d5bfeb7f95c29b1b5d7c1e183d51b195d7e6ce83bb1bed3b362938eccaeb35d7cbac8e04aebf0f541ec8c1aaebb0bb4905575b85660ae4901526fa4de4b841579228aeb30f4c622467f8cfe19a435a5703a4b65c0c8c7512185de0b941759120ac2f0ff4b0b5757836e090abaac06b2e255d4e9cd85f32ea324a446d574f817a173c0f6574da23e0b8c8fb574b85d20b74b9882af2299449e89382dd05d24512a34c661008251a43a7572387aa319aa1fd7052e3946c6a1e91b103fa0aecb9251b1a87e5cb40fb91a7055a46c2a85c8332a15429e853972305760ab494546898d120a8aa4ac833292a1c2a906d20d2db10c1e3448306ae6f19fc33586b4ae0b5c1cb82973724c55d26174914eae8f41ac159905cae8b418417390aeae875d0488182b321555d0615e82b125195cfe86a973da4e60ad4973573bae7a48b4b9d9098ae7b5cf4b9d82ab21555cf686a82ad24e55cee15b82b1240d5ce6916916305be4a5ab82c2ed2e095cde1739724ae0f5cdcb835705855a5c12b9bc2e705da4222b8ed71d251a496c1569102ae3b5c7484c82af21555c7615d971cae6b4184254915aae674194251906aa63312a42529318addb1aa43538c6aac3b0944b0e479f8d4620b43cf520d92c25bb2893d20d05c6449ab98c2e905ba44dab97c2dd20bd429e8539095055e43f2b96d131055a44eab95c269283d5ca6b94905b05c64222b94d72705be5c3ab93d05d055e41aab92d131056a447ab91d255056a480ab8cd71907ed5c86330942eae3f491c15a9200ae3b481c15a925aae370e24b8cc397070d5c469029711212e421c159908cae235c4415c82ab21515c46b8890d2a40b5c6415e82b1056e4812b8cd71923f60ad4915571985760ab493857178cba195c92d57158cb2197c3329302ae271a249e85711855e4282930d27305c249829cfc061273d47f691b91fd056a423ab87d0b9055e4272b86c71f0e991d5e1ea8dea8363204440487ed03621d5ca23570ba45649c415690d2aad70a5cab557098d521a9c7375263a4c60ad415d91f6a4c7485c1569262ae0f417c170905aae0b0b8489b570385be4ab2b08d06d2c224262b7cd23905ba4a72b60d6f9193a10846e056bfad825afab80c81110121fc2b7fc8332c515be621684151929594eb2985b8ad8720ccb7c56bfad865afab7ec4211b855bee00c802701b95be636d94f2adef0b24a8456f5ab861a8cb144ac98d461c32540ca8115915b6641a844e95035b641eb8a80ade71dd41c855bfab7e5bc6a498708a96f52dc9dd5177894a45da17bc395117a0bdab77c83329e550863ae87b8a80b512ca029420addb20d438556c1ad8609441258bcc95932b244fb555b905e3f0c3e1481f903e207436582db2d8202dc12154c183c253028b4c5f1173926268b4955b1312143428492faa70305fc9c09560add705cc10648ed811a1a8c3b9817f11d95ba63ab8386adaf20c4b6b48bd915222f2b73c811101258da5a5c251048e2d2ab72c2590c355b8e41787731f955b860b39422ad470cc4b51840ca9670194a5956df808a0262b6ec25726f940064189000adb7107c64a56d995020efc4ea56d7904a385a564cac9077a2a42b6ac50922f95b4e20e8dc0ad9f4b9c8b0850b25a9) (q (ReplayFast.packedGroup 6 0x511202ec77500b923c635488f0a47317342bc5237ad66599a4b9c63712e51d66b8a97172472194c91b47518ea21d6432740f9889603e405e8242b04b1df43c483f4b04720fcafb582185ae0b4c367840cb03f469c1a69220865f010423941f18e420cba094c1f10252055ac0ec3c31a455e6635388332f31593612b964ca763062c9d85473a8e6054a75dc7891d75606613297808aa70184230884f109a154cad055c7ab8e5682c0bc5211da9487e285921f0a1a4ad2c0ac5212f6d604605f86d105ad603e05c852509e5603638b86b8b01757ac290847b3007004c00a97a9ab8a126abc5c01d002a4e4290fc4c30a321434176921eaeff213cafe51cd86c60d2c8e643e58efe0f92baac7732efd3f061e28fc0a6d3210c9b456a9816a4eaaae8d5d1127954563059514acf31ce41a0560186064f4209cc25d0411043e17e9601027104260848215021d171e41688cd119e25c44ad85c70f39222e220817d111558a6119840c8b97185c49185caab670ac415a879caa971f44b3c550f8f9a4fca7ccc2a3054218fc7cc54f7ade2520aa35c843300550be0f094fb04125f94105540785a602dcb5453c787b65212195c72107fa0caa824c3cd0116093c0a6950f1f11411e41996292f2940d61e683d914e92ace55a8ab3005927864f089df0059409e81396891889409e1e583d717d9404e12894069ff720ac4188e729f97298453a8a672c2a29aa7e4c8172eaa0eb27dad54b04853dc689982dd229d3ce617791249e0f10bc20a8dd89db7197432b866126693a9e1ea93c69bbb31ac1e98e189b571b6c36e8e9c9acf18fc31b86b2959f191431e86b292a318d424e479184fa5e2a3a5c77f07551ca619983a68b8719a434184b50d6d146602b867108f5145e128825516810e3641797a883a7062c224882103a65342196c18b08921e24a42882103a70ebc1ee80a5880a3ab2032c6ef29ed017641786a907860a5c7ea8fcb12de084ca35400f80a64d6a001d8151ff63ce4001800f3022377476d400fb02a3fecc068f711e720e34020800300ba195c22d8475014a235c032800f2092602c0e990272cca3ed42e1904680cb60547fd86090c1a019405184f3204e074e27e9046814b60547fd8f390006195cc068f71071a010423988d7014a3b6cad99027065a3c1c08d85171f6a02b40e94517b01a3dc40248f1b046208e410480a0865b60547fd8f390006195cc068f71071a010423988d72b66409c02e845b014e019400790493016411c35f8893099a2b3a032d8151ff660347b88f39071a010481a845b04e621346b380652025074ec0a8ffb301a3dc479c838d008240d4001805d0cae116c13a86c7109a224c6b3980b20264124032800e814b60547fd8f390006195cc068f71071a010423988d7206a116c6d581d3204e59944a88fb51e0e09d4052884c83a760547fd8f390006195cc068f71071a010423981d3056a003a0e9c8e110f260547fd980d1ee23ce41c68f1b2092074c49e980e83a7412479c980d1ee20e346d598151e36074c1aa980e83a74124c0588dd12a6235c457884f301a3dc479c838d206a000c02e98151ff6195c78d8ea70c0e182c2fe942f0e961d340cd82470f1a1e442dc8579097259548098fc90916145c28c8729065a074c1974f39b01a3dc49bc8f39204e56ceb3289511f6a3c1c17390469e7360547fd9817068660347b886070c16606478380a709fe56cc79c837f20921984c058f4d11ba254c3a5878d0996606e0b685b8ab670d0c22d9035303641249c788e110f256cac0dd035068660347b883751f9209dc0fb815710e621346d58f1f1db56066c0693c11ee1605ec068f710cd660547fd803d277e3c1ac0ad80d27fa3dc2c09c6070c1a33226eec4a1094637748094dab8c16183402f80611b556046250860b0c1a12a4252800303d2404ac07cfc92caa15e2c06c2eb208d40d6096812b2069602e390871f206b3f24b2a9034b0130c3c2a253c3af2a4f0cb6c580783c20984104552b81ce54aac02c3e908ad07a6341849683cb07a40f257d9808a5f62c01c3e310a960061ed93f4afff07ac3eb840ca6d30fb49b455ddabba1e5a0f2c1e5005953fe9eb94fea38f0f148e357fd847616422eec2350bb9537e0f594de8f9f1f3c3e9864eaff7157c73057f98cc23cf2a44c66129115fde17e9232afeb0aec7b757f38abe3942bf8c03d2fa223d423957ef8c0a180405686c709d95fb63878a76af8b5f4cbe297d6afd7159476957e98ae63cdabf3c0b5272d5f9605a97e3809a0362bf0c0b501b13e46243884f1f2138de30086030bfe38dc2d38e86afa3181430097d0afbf3c042b48ee8afbb0bcc18c548988ea5224bed5609ac124e32bedc71f0c02180c2ab4dbf8c02180c38f97d71b7e155abebc6010bfe5f5abecc0b500595f5630086030e3e5f5423b57d78fc217cabead4890aad5f4e30286010d7e1392243c6050c06121abe8c0a709cd5f3ea4497c8af9b07e4be48dbf0be95f2e0fc85f4af931804301812d0ab15f1e27397c5a6ce249abe1c061091135c69e08f1089d71afc2754871ab8635c42c2415981de0562093c129024e04ac43857c1809201ac04d57bf852e3f54160889d12f15ef6224877f104159fe127808b2cfd57fe05f95feaf6f01dcbdb57bb8efa1ee2bdac019004e036294cc573040d48f694c929b094e) (ReplayFast.packedGroup 6 0x216c4c9847f11da2cb4872808d137a43644df50e588c6119423489f713e6436635196b90b7a4c42596c46508d243a42de90e691db26e458e89eb11da2c7a4c9c64d0c761924231864308ca11a44f38b17136e2c54588808d0d4660e4b5c485b8c9a18ec324864308ce120c23f89e7162e26dc58a84dd811a1a8c879448388c61194233930c8903119423385330a72120429f8999135e26d4c188593137226cc24189b6890314e4299864d0056008c31d80290c92190c00d846508ce12044e489dd13c6164cc1889e713d62784241c47f09aa17949854481820a14cc011845908c6006c232846708d202642c98b2d14322c144c98ad5306205cc0468aeb160e179487890f721d241fc86e84dd09b615442a7848109060104236885a965b119c5968a1130622b6456984d50bca022c8784b2d88c61194233808d165a11fc48d90d921ca43a427d8afe965b164c2338a1b30622c4457684d50bca43c248dc08d01d2093c0bf95f9295a246a581cef10046118c00d846508ce11a44fd8b2f145e60c40b98b210af21d0c2d3859315d22c64b0a8b2d0a6614fc58789c301322c0c23f808d09aa4392b0ac773105a1a8c3ca897712ea24744ad9615161e60dc9e48a529de307bc21c8ef1160561de07480e730ed618e233846930c53bc623184671de22622562c2972ae5287e5628439143d612e1ed938b86620e12578c46508d22a1caf68b04959b093430b893f0bfe1194234938b111605fc5668a90943f287c231846915e260ec4e44af1943e118c2348af1307628aa578caf110fe24dc81c4af1943e118c232846915e257b41ec983b04a6118c2348a1b02fe58bc0d54af187b2094c23184690af2052c0b981ab02fa281a0f8c7752c0e07c43cc4ac593f62b145978253143e118c2348579029640e449b887f07b206aa562c46508d205fc0be8ac4943f287c59789fb0e86612c4bb83d915e1612e49d903895e320bc23284690f321f0c3ba8ac4943f2bc450f55df88ca11a451b95ed148954c623284690ee61dd4c254a1f8052192450f842f31221a4c55c837b06ea0b5cc468409081608a44028456943f20a430785ff08ca119c23485ef143e272451594df2a6217541298a0b03a208cc11a880f0f76204421f852b0b22286450d817f0ee6577c4ff842f0d25577e37795deb12300a4324842f0d260b5c9544af1b12260c4578589180521924217869305ae516c954588f83be60a2578c5e10bd62bc2c46c4393117108c50558898d262732c43c3131375621655c82650d26293cc428a9107c2507ac42c3b52d21334666889b6b107119423398818a82152cc3fc0f70a554dae352936ab0fb20aca5d4a9f8f7e1ef454f587b887a110c3498a46b0f31b9c3749877961260dc52349e990661b9c4f48946b0eb05b41f3838093d324ec4f458738a6e26ec0648af8b0e31a4c55c9369149d61be1f0844d0d265164a22586d8622026ac29c239104161063bf83a89e9b4d9c46b8f4cb07f077c20457fd802223f42765629964e179458d546f84ae51bc30a55478d2628fa1d3c33107520e9c407962894831ba43738a41306e2baaa53c6e90dce2c34941d837149d45fe2f585df165e611458f4acdabda2c5a562ca952bda2c62561c0c72a052aee2208443146d2ae6c36811f307d2ad6bfe852a9567095c0854ab184ae2a66aa38616941f4c5425193008d2761043498a99061a2b3421c8a0e953361041868693141e60dc55c984115322ad4c228abb09aa179c231846508ce61b497b930b023614ec87884a515612a663498a0f306e2ae4c208ac3049a2ad42f68a990a7a529c5624a99b06e610418885408d2761041889841061a2acc5668ac5306e2ae412e846708d2516c54c94df03be2aec55a86930db2190c23384d50e0e40b492482b905fa614c08f973895332b342118a9895676104186846729f62aecc1b8ab906222b14a2d8ab3156a0bf436d84d524924a9408f82df22fd2ace23394fb1576048455a86db09aa4a0c92482ad21e91a4ea2d8ac5159a1b64090869330622aea349cac50056008c014801b2e3a1a4c559586d88c6119c4c48ab4a91720b407486e70d4a522ac35c39f054d61a612b9494b0cf619c9b489c8b0cf51ac9b489d4b0cb0c3c2a3586393d6537c4ec572d88ce11a454d94df15b15c96b9282bb2e596186232846902fa05fcc2fca8d2bda2c4ac2ecaed111657b4542585b8452115ac2cd45b08c61194539985515c9615ec2b8b2510662ca2c2bc82d105e2c8ac2ac2832461614e22583032036090ac28d71d0fce429ac27c30f0c61613612f941eb0836104c1f584b940e57b450d584990da0432c23c3e927e95cbeb97905aacff20b4352967eb08b119c2349604b0871b9cb775841b06e0c3cae74a1f943e17a42f78b1a943f288c2f08a1eb07f2ad4014801b01b260f62318467131160ee0b98578b07316f487c4ab38e0e2acac1bc70108ca119c080852ab06b08cc1158208b067119423393718dea14aa954d2a926e2495a954c2dd05d64aa2c18c1e12a6160be97f90dd25e3129c978582d8052006c29f80d8a6e704049b9582b84b6059c104568786621d2aa2fc77f0752517cb43582984be0822c13c6d729294e0e12d954e9f673ecc9c151cdb04e0d948e65827b04e46ac1a79198b04f0d341b39222ae2b1a2c3c495b8a017402ca71566787c2))))) (q (q (q (ReplayFast.packedGroup 6 0x29ec597864d0c761db41e785991632118c23485ab0b5e2c9c57486a90f6623b451748f395061a8c54748ed82d215e2401c6e90dde29cc29b8a668ee3193431d86490c86119423487730eea279caf689d48dc340d44fb83cf13a11ade06b864d005600a4324842f0d262ae416b8435084610e452d8a0303be553412f8409100a204c19e88550732553c34ec20b0052006c08880d88b8b5164b8844198c76190c35b40d7883216ac20c85c501ae16bc57440d78b8a2cbc20c859916321dcc06b882f02da18ec32184a10d521adc3b88a2f049a1ecc1d883d507861a4c55c8a9514a609940c598190d3a1b8458787bf8dde5a323d9c24d2dc51dc6354859916321dcc41787710f7e1e7455c87b312f11dc61d883d507861a4c55c8a9528b25dcc40394d08d3b1aa425080230036270c04d96dd26da0f0c54a45c581ae171434e46e1b06e14dc7e498828b8b60c420c859902da1b8458b8b1f0bc217142d78ae68b8b20a42e28ab928a624cc49c890312b61dc459484df0942096c011801b07620eec5489781013614dc586847f29c661b452747718d4e529c38645c589421134bb988470b8a5a9c59446e1b06220a42ff84190b3218ec32186e109421aa435b877107620f541e1869315725164bb98807108e534455d8a8f146e2a2454593c90dd21dcc3de88028ee307bc2cc816d03360d0c3df8ab90ee20f7412c90012dc61dd4544477184b211a496f91d1025a054c80096e310e61dc41a447bf8942008c231801b08ca0f9c96a92d9094a4e4486946e1b062106441485ff0b321efc370821704b21a4c55c9773108e16bc56b8ad9147e2b943b987bd0dd24daa3dfc3b107aa0f0c3498ab928b25dcc40394d10b5e2a0a370c4190b321b842d78ad68dc360c420c882902da16bc56c85e10c2e24dc4b887c30e86516c217838907ce2ae234ec0d7083210e434e85af14211a7651595310b32286c414816d0c76190c25086a90d6e1b8455c869d12b225c4a88879d0e860f0c503984b31151b86354825907aa5b8a34ec4a10046006c3498ab913fe51641f393c9144e0c4c04d8695a8b65c422e2cae730e2523c594443d8d52544206bc43d083216645898b2702da16bc56f8a23164a209431d86430d6e035c59185c51376048413198790d52136c9b68a8d07863efc36b8af88b8b61e412498772a51035e56f86a9144600a400d84650b8a1a544dd808f21d611fc584987301ae41aa34ac2630a6e4db45848a8d00ca0c4452345c595be1aa4011801b08ca073404d8537161211fc96c83d506262ae221ecb25083205b42318469306215e42d7874315be1aa45938825163618043de843d1646096ca978aa309b61e5457c897711e62c6cb148f31161260cc11a982a887b136cc3d98790d465a0a20cca1f083210f459185c5085e2c9a2e2caf913da00a4324801b0d262ae4189945b285226ec06c82d70196022cb9744dd908e215221ec7050879136e23284690ee61dd4c2f4481921223cc26a9767298510f650f84191de2288c0b9843d164661e45938b25104a61ec4f6846308d260c42bc859516361d0c58988ed0f7a1dcc4a2894912e222b43cc83b107ae0f143498ab9151a291cc148855046608d4403933d075a2c2414a948c887b2c8c5928adf30f22c9c4f6846508d22be436b8fc10b7257b454644199de22c0c24084190a763b7c2c9843d1456284451386a3144e118c2338a170dae297c998443d8a763b7c13585c508b2118c232846708d260c40b98579087a54bc3a18a9f09ba1b84573899115ae2b6456985e50dae1cec998931526024cac99086950d3a18b42a784db282d1b8647689470dae118c370930326021a8c2f28b1e8dc311943df86e0928f2bfc5768a410d461dccb4147bf88ce179427d8b1f0d464c8a370d33109464c5226ed83108c611945728b1d15fa179436e8a0f266110662d38ef11606120401184630036119c76f80990dc210644e48a111332289c351808d21fa437c87984fb142d10663708023003602642c98ef11606120476f85c508c61194234983102e61efc4768579087a13743a18419128e093c4de89af13725ae42f289b2928f118c23289dd13e627ac35196b92d06179452046e18b262c0c77884810b8a118c23489f7145626fc0b9824f083215e22e2c827104a2ca220cd8310b8a11942338947046a1064370852b1616278c4da8b0515aa2c3437486a3011a290c9c283d70d251066c1887bf087a23b42e2874308322a6c26e9683154e26f435189ae954f039c55398370d26278c582961d15a92a9e52586a3147d2a6e4df8b0d01ce4a0a20cd8310f7e251c0e8843d11da106410680c309ba27dc5738b17137e05fc046885f020f219c08344dd8046006c04c8edf0c9a18ec324864308ce1dcc4f389b7162a2b5c4c984dc928f0984014801b01b2081a21ec43d087e110c3498ab9311e28ea476c6030c022c423dfc7bb0f7e1ef454f967b30c62b644dc8b1d163e2a2c42dc6a3238d1066c1885c50046006c04c8edf04c2190c4a189550412074411a81df27be216cc1b933d08322ae442a83db06f60aa4c28441988322a6c5558ac9154d216e4f1817f16091716011801b01323b7c302885b13ba2b9c5728ad7135e2b640bf88250ee61b9c074824f0f7a23b44a393df123a2424abf85c50a3923b621e84432a8d216e231846508d2) (ReplayFast.packedGroup 6 0xaa418c443f88ca119c234880f10222ad21b5c43f08ca11a421e95ed08320edc2268a8108ca11a4af6882f08c65b9449b897106d61d0c2bc814b08e227544f9966f13b911c612c846508d257b4417958b02f205f42c888f30ede40021b5c7990f361dd447942a988ca11a421e95ed08320edc41782a915722a0435742a9887e006c01195b11dbe1194234843d2bda10641db882f0bfe035cc2284630c8620fc186945b05522aecb8883b107ea1da43d996e70af21fbc1b5814b101e1eec2c881792b1a27ac3b889f313c627a44e4443f8b2a10f620c83b702ee035c21e85b9308a2c4457685df162a118c2338989018610fcc1b853119a2291221fcaed08c6119c6648988887b10f4011801b2c4510f620c83b702ee035c2dc984516221284231846508ce14bc2658b0515da177c26a930b25ee43c498f80610cf212349d08984883305dc2c9841915da60b4c1e44198c92190c0bb80d70b5618ec326859313ce169c56b984516222c5476f86a30832008c231801b08ce026429a811b15da2c1426a931f2daa4be220cc0d70b56169c2c98ad71dbe6114588846308ce106429a8aed160a135424190f3094a4be220cc467136e264c04690f2876f05dc06b846508d2136c58995ed0b322a344f683c5076e1064c2b8b2330f210f4511843f110625dc352879c887f16644f6824708ca11a4af68a8d02fa035c23181ab0296053453887690af110f6546984516361804c3d84db0c9a00ac3d98a71067a1aec55187c506422524460960688331064551843d14461ecc1898a7108262ae221ec313082e2ae220cc13914460c4c2168ab8876f16644f6846508d257b454683c502fa611458d89bb049e0edc43d8f770b2a2b7a1dbc9bb30ee1804c3d88b910be11c477981d9063e1aec551417782ee16bc06b81770b5610fc56f83b7004618ec231801b08ca10f453893510832026cc2a443f905e10fcac18939032a0edc0bb80d70052006c06c843d0aa2153c3dfc1690419154612b80c72a06154421686928aa310cc519454f81ae05dc21e882f087e560c49c819504ae280c50b880301961a4ca8189fe8a3720bcac1893f11a61da4789816d157210549dd83bf076210b41c28a0b0662281a21fc3b701ae05dc21e89a1087e266420e842913521a4c55c8265123510fe1db80d702ee10f44d0825b10061a4c55c891b083626a221ec46308d21da40b68578876f05dc2d785ab076e2b7c1db80d7308a05dc2d58b1b087a066c3ed846308ca119c234843f0a3629c43b4816d2dce0dac5848af908fe1354984930f23c24bb42a78551008211b4b24451b8852288a21fc43d076e05dc06b8ab91e2616ac4a38a70887b1e7c0bb43b782ee035c417843f11e20edcb72893712e2146c4018a030f7e1d0c21e4803905e5b9449f88d304b20f2c22747bf88c611a4476451bb08a146c2148a6e8a3720bcb7284290f7e28ccc1b8a670a36135453247bf84b220bc40187bf14ce14dcb7a8a72876f20bc0bb82630ee6035cc2286931572246c1db879f128a29bc5018a5b1466200c7ee49458866106c505491b8c9a00ac3249405283e0f8419e48f1887e16bc530879f086628423cfc1690dc3047c106451b9266240c49b89190a3510fe41798450f663c4c0b696e715720964b7285af126e24cc48c890306d61b8421f842d1432284426a851babf211fc10f851a887f0dac41782630ee62b64583847f2cea10fc54546e186d620bc131877315d62b4c23f9675150a10fe9b6807911e10dae232846730fd05de0bb836b087e2742238ca2330f626ec0ea987710bd05de0bb843faede035a1dbc43f088628ea0bbc36b08e2006c015817714060edc53886e112890ede06b846308ce11a4c228a6f0af2169c3a18a61076e268429f8a731dbe299429a86a30bce299c26a931e876f246c53398370a6628cc1db8a7288e30dac06b87b313a211c40bf80d70f6615ec4a28a710b4e29844d9953f134214fc29a8a730f3e299a4d9ca6110f62204441891712b625dc7e5853314e620b4bd3494582fe118c234882f04a6556cac587432c5d1ece23184690ed260ea238c3b1309a11c21b5c36b0f6522de37486e7139a60dc4f147b38046006c015802913c2118c23393ab13110dae0bf83d10ee60dac55c883104a21ecc9a74139907600a400d87cd03be1fbc2ba820d027203623d9c3d110fe25c40d583670f310dae1a180d70c9a00ac1b5825f116e0824c1a81df067e613422686932a421eca45bc0d710fb15d43f947b3a8b2592a1dbc82d2ef10dae06b894506d6091c3d9436b87a205fc1a1801b005605dc31d93510fb6118c23481ab10f621f448b88b72afe15e43a189b30506118c233836b2342467421983b6936718ec00d834326a20a0c8d249478866288a4a2c14d0f6700a4231801b08ce03744c48a168d6f5c1cb08469d811653ba06bc0d70d6e29ec34e876d884e2ae234ec94500521924226869305ae1adc31d801b01ae4d4453d87b30c9a1db4233846907ea0a0c34e92132422106c55794df164216f490a469d80521924226869305ae294c222801b00560b24557894702ee097c0ef954d0812204c1cc869d0485251e23484630af125160148649089a1a4c16b86b714a618ec00d80d726a229ec59787b313f60f44233846905064894905922705922abca6f8b210b7a48a23d9c0d70d6e)) (q (ReplayFast.packedGroup 6 0x2a0c14b899108c6135c19092790caa1232190c47115060a5c06b878d0c9a00ac23384690cc2123494392810e3e13549de972d06860c8419e9266891b0a5c1f280d70f1a19e4355894b291a213c453900f0919135e06b878d08b2118c2338469250a4a24947927d09ae136433c86570d56252c2a988929103035c3db802308e2190c153846308ca220418888f1128f02444e6829713a923c6b2e8eb7094e49da440c09113e51db64a2894713b911c606b847107be0f8c23284692bda120c4408ab907ca035c3b68a6b14c205fc04895130b5229c2440c47101ae006c4608023090602743db863b07be4d44231846513ba61544e844719182035c23885ad0b8b27cc1f280230c76118c321801b08ca2b9404e86b5012223b4864447188e223042e280d711e210fca2c98372852119423495ed0906220448d8091128f023c4ca491b87ca118c23290c91236432a440c9dd15ae05fc44048f1a852119423495ed07ca193431d86490c8605e411d9833090622044f3899513c6277404788f09103094444089458122022c4d7488187ca118c23290c9219606bc440819512362b549dc89ae9237128c38b90d28d2b0244a8945c581ae16b406b877f1082230434a801b00460274a2d80d70f560c442e249078b5226ea479c3e52a2523c623f90ca91db432c25190d291ab129425492d888e3035c55c88430d2611c2445c43f10b708ac22b469f90821a5638b87b8887b16a44f643e58d2a10b421384150776216ca2d869f11161f341f289c913a259ec4ea43e590b6516c1d880d711aa295c50183e5087a2fd246ac75d1fb1222e06b89d914b629fc505875d07ca059cb8d485b8d2a1a7c1d880d710b627ec1e383bb14f62a5420a818b2d0e2aba42dc42f0d2b222c349885b09420ec4011863b0c86006ca2c86b51182027434a48c18b62035a445c6931572516400d83b10626008c42d84a10136516c3574883935e095441b861b0ee224e456a8195306e235451f485b8d3e035c24185b113b91a7e34f83b11106113442d488387a62ae242dc0d71572200e42187b384d2115a3cfc5a101ad1a7e241869e8f3320e4a10477181d2550a34fc69f0632516ca2c80230036066c04c83b10d5f1c5cb88469f87a61a4a2a8c5a901ad146e25492a089b716a456f44838b5a035a238c4570456516421fc77f075910f617e945888333ea48c092fd0a0a45c21dbc5ff08ca11a47c6985c855320b442d424184a25b620f8d7312e99075e12b964d019634da0bbc6e70dd22bc4c1b95de824f437487484a321f9035e06b9845024e2c7c30081d713ee07c44df824f02ee1a4c55c8a4f0886039c1208b250b4e164c5738b17011a05fc086886910ce21fc42f81af03aa0ec4c268a2a8483049c57f812703e226fc1208b0d02ee1a4c52781d713ee093c06b9845163e45fc79a89070c290906307824130ae049c0f889bf02ee1a4c52780e703ae27dc57f852f22fe2b9c04680cb28dd090609381d713ee07c44df824f0c3624e40ca812702ee1a4c52781d713ee07c44df824f15fe032ca8141f1824e090459281f1149e05dc3494241824e035cc228b1f08c61194233853f0a7614d42c98edf15fe2b9c5868b1709aa11fc97684832616046c284917283e307c40bb8ab883e30bcc014864905ae049c0eb89f70c1e110c06b9845163e07c45738531161a03bc15487b304810aa609381d713ee183c06b9845163e119423482a9062661345fa985707ea2aacaf681d91f1a2c5a154c1270c1e075c4fb80d7308a2c7c120ca2b03aa178c566831330ad07c609381d713ee094c18997991651075e09380d702ee2ae47898a7503ae26fc3cf84331455075e09381770d26293c07380d70b562c9412b8ab91e2629d42d78ae70b322c5cc42808f309222fa0bbc12701ae109c2168a750f6628aa093c1270b5e049c2cc8419076e05dc06b81d703e226dc12b964d12720654120976d079629ac3d9851a84831a4c55c8a4507c261345618a1a83e3075c20c83b7024e035c0f883d52ed907c6131864d00561a4c55c8f1330de246c19f41d782ee10641db81270b322b5c54487750d5201741e18a4520021a4a09cc257290e5932093c419076e05dc06b98450fb61194234843d2bda0aa426d90391266240c49085950aa2049c29b8471027240e449b8971117620bc231846508d20f143ba904f2a92581c3cc869f094e12a4390874d25de2594486959c824f40e449b8971117624fc129883b08ca11a4af6882f0bfe1f6c357817d078a52d4827958d04e6017c01985432c0e55241e2846508d257b43058459306e60cc37a843f1576038412088210ede222c3cc81270e4219543a68965115e21340eb81f08d5f2a0c04689a48aa3035c0bb8419076e1194234843d2bda0aa426d85950aa220bcaaf86af134a150cc198a8501c2032ca3c46afb08a557c54584670a6e2a1c54285df09aa43c22a8d0391266248448198450046006c03c80992abe14dc09cca8b150e2a142ef8f351e62577c53f8693027210b450344db887a165406b984508320edc2328469087a57b415484db132a1dc44ea89dd0a9f1aa41e196dc89b714dc29e84db0d5211c226dc82f0056008c014801b13d627544f189e10bbe184c49b893312e2240caf28f35311111c64ee9039126e25c441789dd15060dae3ba94b52b66557a154c36b0d26) (q (ReplayFast.packedGroup 6 0x10542168a088ef709e413e86b68edb0954b6c464d9a9225d2324cacb08462a5a011c3d50d4a008a321c27f04fa1024205823510221e4226dc4d70b8a190c324864d2f6a192c01384f50c7a006429c84da8e4f09e413d8693ae4a5c9c82d464d8c921714ae646498c96171401384f5023e18f400c853b09b5190e26b82790c7a09ec322827d0c860c4408f853b02421ad4a1f464389ae169cbda8ad11362008413c827d0032190cc36808f0d6d190e2e285448c770f4cbcd45c582021c043c844db88f6262226bc4db147a10542178a3909ae29422dac14d011606b22a8c84708ad136e26d8a390c76136c51c8551084227f22a8c5c507b628d41f48a4d0eea0f9c4e583b10aa2136c51c827904f609f42da831314922b3c41686a50f2e25bc45c960707fa498c90b90b902325d2a2dac5c507b628d41f383e9149a0ec426d8a390b6a052cbda820c8b8b136c51c827f04f2190c518838307021da452884250b89190e26d8a39083a107c4fe984d14a118ee20d8a308aa31d0c26d8a3904fe09e42a88a31070e10842e2c17313f916d64e5817d004209e413e80191336025c04581a710f622e4b0383fd0aa7422417590ba834f093c04581a68aa3136c20d8a3889b709fc13e983f13fa135c21c8a5089af09fc13e944a891b1bec1854483906252ea234c3db10a91036407880730b61032232c47f1206245c28f87ff1fc9118e2068409087b1b3c70843e5acda1c9cae4432185fa0c5a110c7a10f5220820d9c0b529ad01a676b811b036601a4033939882ef531406bd71529a102763bd869080ff012c04d402986260fda011c8352955006e06b85ad003608840bb802901ae0c8455c802307d202445304023844201fc190869328b2006c31d86430e0a1ad4a2d9204803705dc0cd945b00fe1c14011863b0c86006c21e869328b20f9424186b5013a5c421f2c43d157205dc110807f106600a41f280d707d20f8cb158a56887b0c84110c0d70b5a08821dbc251293e3a8a110c0d709b605dc0cd801b0046027431d864300fe1c1435a945b08c61194918855108d20244353811f05d241aa0bbc0d702ee230421e417782ee0c8455c936901ad05dea2d802900fe1c141f280d7004618ec321801b13a2120c35a809d064227743498ab90d4e51641f4970a8057198423a4029918201fc01580230052006c2a8817713da20cc110824d13920edc309983113d6177c4f043b78aa205dc4f68221049a08542138ab901ae01fc34989cd12664f5c7969866844305dc03f855113da22dc01580230052006cb6189e082ef01fc2138693091a094cae1893f1066135c10f821b044205f40bf81772d860eda26bc3e529de035c26b85ad1289135ea2c807904a600a432482d700fe1c1406b863b0c86047c2d686b509ae024451f44d780fe18ec00d834326a21ba4b8294f2891b154431d801b06864d4403f870501ae008c231864308ca16b456f809d0d6a6152238c2572a0d11a6c308adf07ca26ecc3b808d049e52e4a9f4467894e4b3a22cc25d041501fe22c807f08e20f9424684d70f3e11a43498ab90aa60c4c4d28467136e26744ca8185052e5a3a2a9c539310d11a63cf85530a6e0c442d7853b0b6a2a34523829708d116d61f282592776233443f88bb0b6a2a24a6589d48b6b0f94326863b0c92190c2da89e72d2227322dac3e516d9154e06b85b3064226ea26bc48d08b201fc23880d709ae154c19089068aa714dc188853f0aa60c8454645538b6a0a5c2a945b58642291a2a9c321148e11a61f280d708ca11a4584948d114e21fc45d9581162616943be859113da05e412881ae89af2ae426b8313135d135e55c86930046190c15380d708c6006c2328313134a026c4ce891b052e1edc85290a90946428a246c459004611c432182a701ae18ec4de848d0d6a135c2a98ab907da516c09097108aa7035c2da83211645135e2468ae508b226f42388a8f00fe0f9406b8023003602744f985c502fa135c55c88f304a22c8c0d7859d0a6a21ec58a8b0b122e3fa226bc63b0c861ad406b83e930b1123622c89bd08e22a3c03f83e50f3e16bc29d8b1513e62c8c3bb81852ac621ec43f88b9119a0e5414b8a4b12ba1a4a233c5b701ad1166241810500fe008c238801b013611645418a8f08c6119406b891b0f6e008c32182a728b648c4175971c88b3006c0118105013601fc2388643054e0f9422c848d21420a5c51f84670d25123600d8023020a026c32182a701ae1934015863b0f5e119c3498ab9147e0fa414b833d26a22984856908706a6427a233c10501ae220c26d44598036008c082809b00fe11c432182a701ae118c232848d0f5e1edc82b846708b243ac85282af28b64242233c0d70f6e118c86f90a3055e516c847445980fe008c2388643054e128c85482730536440c23490f90e3e119c879866101ae1e3422c86bf1126259436290fc891b01fc00d8023020a026c32183e50c76118c23290c92196128c9aa90d280ff035c2d8807e86430f94a5b407f81ae16b401184710c860a9c3b6807f0b8a0c44190894707ca118c232926d094a49aa190c0230c860a9c18883e5005219245418a3f052e516c16b926123f501fe3b6802308e2190c15380d708ca1ebc3db888115ca27745418311010e01fc51f8297064249fc15d945b23fd0c865728311147e14dc56a8ad308e2) (ReplayFast.packedGroup 6 0x1ab600d86ac9357006cbd2415b8036056a0d8c01b03611bf600d86fc9353006c77249a7803655da0aec01b02b9269600d940e9347006c9f449a18036511a4cfc01b27d5267600d93d881bf006c06f499b80364d2a0c3c01b030d064600d8190805b006c016464f8036193a4ccd1092269265e13f827b07be61024cac5cf0af1264e88f82e723ed22d6095872111692646931970f211125763548fee928f0c9c7b982b31ea5251689c82af22c108de11b98528a9f1dd42a7432b869e0caa48dc82d2ea9241e129979891e313fcbf848c184b24f0a3cfc0e9298d1dc641b96e48e530f84c0c47279086601228bc2590a2d192e05a96b08c87063c394463d906e5d922e2c4b1301503f600d82f309ae03f22a9c82f2ad10bde1e28f7683e320c4af241d987a2413a0ebc80f075d009e90f91528033006426b80270592047c13c827d22422512013c027003209fc13e85c5289609e454e86db023e251416e82e32265009e00c811f0032009c57d81210e2e1c9a013c027003209742e2864b041a082c99f8d811311006600c890680431354bb440198c7a17140eb883b004e135c010827904f609f400c81d90592106c4cf977308d2025c4d1829723ee1dc447841d9804e17140eb883b04be50bcc26863d09ae09e413d827d05ee07c420d81d92ee6190c52a41d98836135c164802104f209f400c809703b211a44e9808b0aa5076626b80e70762110c13f827b07ea29b44e78ebb0c020764127808b14d205fca8642f7804e18f4010801926d22304a35809705ee106c52a42f789ae0b2420d82f7139d18f613f827d0b8a512c31e89d7120e171413f827d2896135c13c827b0c8629f40f8c2972f6a07c231ec27f04fa1714a2580210032066cbda80970c791ace06586db27a911c64198470804f09fc13e85c52896009c50484d704f25bec89082c91289009e01385c52df609fc13e944b09ae09e413d842112361e7c0f88a97052e600453e4649907a4f3217bc4d704f609f414b808b2139075ebee84d6804f009c13f827d0b8a512c26b82c9154209fc13e85c52896135c1648a09085a246c16e8a9711822aa441782f7134e075c54e42f784fe09f42e2944b11822aa426b972b06260ec41ed8aa50d4a5efc53e402784fe09f42e2944b05ee2a84013879f152d009e13f827d0b8a512c13c80270032192406a86b32242453a324c27f04fa1714a2584d7062609a4552941f1066246c78988c107b6275c554956b14f90bde210864904fe09f42e2944b09ae251c51286e9082a246c5068f1311825cac1ed89c714520ec4502829702fa1dd417b494784fe09f42e2944b06261e7c506464984fe09f42e2944b09ae19242108a0d1442265c48d88c11452075c50a494584f209f4ba492188f231ba4419949927e1192613f827d0b8a512c3cf45c58f22171413f827d085e10e4324983f14191e462e2827f04fa2b2c20a842d0f222ab2483c4d705e60c52479c50121b91dee12d977a8b8b23cc4a284d704f209ec13e85c50db20a5c48345c58b8a23cc26b827904f609f455682970592499417591f68b8b135c47985c5062625143bd829704fe09f4c1f8a2d04f209ec21981f114f2046446088f1159e5c7417292628ef709fc13e983f071609e413d86d90ef6241e90382dd24c923ce13f827d11e660fc4a38a0508722a4a479c8f312ba2ab413f8279120e10841ed838102e628b24aec27f04f2241c21c842307b60e040b98a08928b171418989451655251e13f827b04fa102c204880f2c19251613f827d08462a94c1f843914491e8612f94e08b8b135c17985c50631190e13f827b2ccd17162e2884709ae008400c87a1120e251c04b864308d223c414b88f39526108c53e48f184f209ec13e908705ba4272321c279004e09f400c80d50c865cbc21186b28f43135c13f8279004e09ec13e8019307e102c20480d5101e08cc0f883af0ef60a5c549477b89ae10e414b8a048b8b09fc13e877b138210e421185c48ef7211c13f827d01161dec4fc894714f2241c2198791b07e28b23bdc439086a108c3bd8a01128e271a3bdc27f04fa60fc483977313ad1dc613d827d05ba0bac15692648d67282406389a68c8b20a430d4643938209e4013827d0032035451680c72e5d18f64d389d701161dea2e2c9a7307e265a26dc265283d135e2e284db09ae190c550863d082a2afa31ec4d7061a23c22e2c4d70b8a03d43c8830d0c8618f454b864908365b9c52e463d882a10bc2138aad2dce29622e2c4db09ae1714c3284d70c7a09fc13d8645106e5b9449f88d327760ec41e387a1308223ca322c63d09ae190c54b8649083629743ae87f28c7b135c2e2827904f609f4478863d0c8a26ac55b8ac704ae20bcb268939032a1dc44a295848c8b23c426b8259106e186c49f88d327760f541e387a114e918f631e86450e2e1aca4a5c6a50e191c9e13c827b04fa1c9a4a4c25701161dc24a3c27f04f261d2460c27f04f20fa446047278e4e5ca44a2c2e324c5246e48d841b0866282248dca5908422802483c90714b2108c53c4907886a106c55647a184fe09e413d83b107a60f541dd83810f425114c2089f48f43274c0b387a091e70eec52a48f189ae171426d986491831d8c1c148b781d252ea441c6e72419220693992e7055e48b23d4d14d05c244c23d0c6430f3e28342108a968f3f)))) (q (q (ReplayFast.packedGroup 6 0x4f20cfc4c30af104f60838607103a02ac6af82310472591450040ab8c0e182440e81071cc2182c30683430156588409e819f27ca596c1498227002a280466084f306a20d4a0cfc6090c1602acb108607103a041c730860d03564f7410b413d8c12182c05596210686181c40e81071cc2204c405860d0fd639b41c681ab27ba312c3f090310b7a40fa055c3430c0e182440e81071cc21834055813d071a067c9ee81aa871b500c2bc94410cd63c6a09ec80b102602ac3f58a01068608c411c966b033e0e3410394410c7204f21c6c60b0c12500431c95d30ac502ae1a18607103a041c3048e6115ee2bcc3068e530c16396c2df8231047217f4113838d0ade59ac055856b040e049400f95a70506182c3068f7d1eb63c5c7b3804108ee138446b884d090a3d8429e8498871b0d0c2fe82270c0e182440e81071cc2178c0d5c38d0356599431787df1ef906ae62582ed0355178e1a185fd044e181c304881d020e398430693dd18960bac0d5438d9e1e3bb478182e10b7a22121a9ceff0b7a3c0a1a8c1f913f1089e118823927ca596c1034217850606ae7b385bd1ed5067e3038609103a041c730819f06a215a40d585bd20620d4c7e241aba07e0d4c7e3419f9ece16f47b596550ad20d42083c1071402182440e862b033e06ac10b8677044e204c40586090fd61d0c3ad8a051cc9089e304881d020e16fc500862b033e06ac10b8677084e089c0bf88131016178c1898b4f0fd6022c1e6875b2aa2331210bc107042e2802113d6d1193d06aeb288bc4820f067c40e880b0c12041c1d881ab0b8221541e98a0a8357041c1d8819f103a613410b81ab041f409c7028c1b07a234f20d5c8131016083a083d647044e204c08389f5124a29d2083c19f0b7e207411882390c1218341c696390b821f742f08e5712ba38ac0d584270296282c10380c3020e0c4c5d1495d871a207430482270b5a28423eec38d0c1220740cf85c1044e2844b1c817f1cce1f742d68e228fbb20a404894ee8357395c129817f035621ec48b8e2b2c6627ea1c6c813101608c411c838c844f182440e819f044e281c2e082310472082440e9639105e052c4fd438d8fde15d41044227903a16fc0cf878d0fba089c11881732a5e085c78342278f1a280c1fc8f5504b2182c41786090c1a0a0c9dd8d5b1aba35645f6877302fe0e341138a168fbb067c40e86091416085c69e83f90506280c7aa42179026202cb1b419f846208e4bbd82170ff2067c2df881d0c0e18244f58cbf0b621bbc3ee8c7312ba28741878c9e943b4eec468893b2b060c445a7495d903a25741ea8c9e940708c411c937905163c6c10342179406085a50dc11914330114aca809a942f33a41888b64942355ec7394a0b9bfe17847034a03846208e4bbd49c9803a026a4aeca01102627241e78676842f067c40e85b1198a20bc50088131016085a0cfc81d0c12178c0cf842d1bfd067e304881d0bc607bc0cf89f7102627242d886771cca1dcc1e7895d0b5e388a2dfc5bf0bfa280c5058a1102e627d2508c81d141f10d42138e06941b10bc7364a0b8b7e15d4b204a038c0e207450185bf140e39b40b98a09886a357a501ca03103a181c3048a071cc5280e50185bf029620743048833140e58e42e0817313ea0f344fd4a0790264fca501c1690b7d27ee0bf958c8b83170461f45fdac8628022dfc81d046208e4c098207140627ec66188131402202c4f586e71066085e10b87ee8aa716c466242178c12207465f862b140217f43a187690eb619dc6628773079e154caad95610b7e085cb384a0584a60f44aad49fb83f627ea501c2390462604c10389fb103a181c0fd8cc094032074303860913ff27f47368e610bd233024fec9f7198e178465f49fb9996181c30684cb0a8127e6665881310163d043f582ed0ed24de478b49f78bc617bc73349f5903a181c30489ed93aa359233bc81d0c0e1824b39435186a23d1478b83531e450d4633b8fd106a23e024f5c81d0c0e18243068e511ca6178c65d481d903a182430689eb09e1207640e86070c1a33244f6481d8c12183440e84f113ee27b48168a1d13e927de280860d0c12207427884fb200a28744f649f38026565240ec81d102627ac36989ed13e627d481684fb200927d628385011fe527ce0288637270e14f47d749ed93da3c3c281902c93db14342808efe93d718dc304860d27ba13cc4f5801508f6130c4f5c9eb200a143477d49eb8a0e1424787462b833e18aa083c24f020d27a62f584de93cf0ae415b94e693c7177c30c49479d62251a4f0c82929e1216eb668c9c8eef1ddcb1e43ab87b61034b5183ab100a216a3b0c84310b61d2a04bc015003a02ec04b81c72ead1d4e3b087530c9d277622288470e6d276607d80ff02b9275e33085070fc2216423b49d5ad36357c2f28d7493a7320c2f48d7493a3031c9d949cfaed60eba4e6c0751d91272e2f58618939320fcb1b41d7acf60cc44cd81d6938f13dc36687f09387096ca1882049383097c41f81e12a3e3bf24dfc0631eb926f607f802c937707843bd49b980da01fa475c00100160552245c8eb09150cb611c832c936f02c4b5244818bca1b9c24049b5902e20243dc410781d205fc0468465020d26ce2f598268ea31b3c32746878d0e53e200dc01b0ea126c600d97d88f9f006c3e741e5803607924d7c01b27c1) (q (ReplayFast.packedGroup 6 0x5d642dc81970f12521431797b72bda157cbba9653131128862248a2115aa2c342dc8a37080e18bc1cf8b1296372bdc0488c4518825db460d4b0d8892065c3c48243080e18ba56ac44905aa274c3678ad494434dd42248b0d146e062cbc080bb13a615cc16b8a21080218fc24b816d0aea2c3c4c492b11a9928862248a20961b112458685b91443065c5109392961b11244e981970b711ea6189871702420c4408f853d0a6e041458687a9163650fc590c2a32c4a0a8258fc4a7163b4484b814b1ba24e1adc01b875907ee066ca1f97b705422c3c02d8b1990c2024a3d4c1230242047c3d44b1794ea0f54c0e47a996225d7c6c687a9224e25ec2b9822f28622b34b8847a9962e5c1c28584a90f512c5eb0884a92e052c46b9c8b1105ce5d72588d12505c2450a586c1230e321c4c1898717022e0484188811f161a2c4458acf4b16252c461fb8b11162a18fc16b81e703952c561518b13ae3a0bac177972520b52c4616a863f0d9e2c443174b0d8622048438b87190246251eb888947161a3c242038acc95bf0b54169863715bd08f631a863f04792c4616a89d30c8e06343c54b0dae22251c5864b0fa46229ec1768ab6961b1f7415146818d021e2a585c415085e326a584cf071b86108c7034b07885a10e42108dc8960b16242b14b0385aa0b4c31f969c95ff2bfc6fc84231b812bfe21784151ba52bf63978739070d2bee2138433086a32a257cca7517da55446af4af79bd652dc7124af3849e2d42001c44500061cbc2bc4aa58e5e2a9211ed6a108f508be117823d039d2bc605d82d895db43d487f84fb21c12bae416879c95d320bc4128e9895cf18ac2bc4ae5816a14aa4dbc04d136d2b7e00a847a955f111c3178677155d05060a0856295b356bc2bc4ad78fae4af2543c01d150d2b561d0862e95a7004c06c4ad19bf234ec3a28df6959f515427b4a0b9086282a566c07305412b2e12e820695935dd44c447838f0618ba563c3df0ea61ee255bcab72e6612a48bb47998efe0f7c3cc4ac39072216a533d353051a004c5334abf9f4e5a0255dc3dd29b52ae63ee82a6956f459c8b684a720c52ad61cf862e955f1f443274785aa2a1e143274aad8bde31fa555c61f0b7214f41374aa9809e3eba553c25316712a1630f859315092a9639b85789547006c4da4aa18c7e2a2a54fd16322ba14048af4a9da3e24774254908295375b2c8f44a97a226446c27e9116952b1b74aab47878d0e126a3c1c7870f06193a549c1e50bb52a4616c864706812a3e06c819913012a36366862e9517191c3c54a898c6e29da543c02503312a1612189f5033205042bc458f8f4e1ed4317407580ea163a541c0b702052a06a4285b894ff096c1024a7da8c2055a53dd3171fbe438425190ec8a3748f453d851b216529ee25184a5217129e606680cb169929ce0638c9c94e306d40df824294df5cd48b04a6d96ee108c5c5475d8eba203c3cc4a6b8166118c1694a698efe1ee2533c635054d2996346986a94c342d485b84fb2161297e94f92a709f64aaa3aec75d2f2529762cb94c494b708d4116820894b3203c40287b8949f29645278c9c94b310bc2168cb894af1654a994a55ae320fe2529c52b0a8d2946019819c949f10e46fc4a4d8b1a1262525c1c7036e2602524c1c7036e090a523c1b90392090a08ec98101b1044608e81110485197e32f91330ca644c232fc6590cbe463a522c7cf0ba90d261a48872947f1ce419e44f98ba613e216fca3f148a45e416f92a2948b0b84176914689f31b3427c4a4382da0e1216dc40705b529063e581ec83c7078c1214a3fa25248fc173920e947b485489782e724ad078e0f381e3005928ee69d84151a5d163e2c78d84904320847174a39845a53a251bc4490316090a51ac26301ea090a519c1eb2821177627787d30bba14aa518c3dd2dc10eae19883aa945f0b44b0d4a2d8cca559a515c0fd061528a617e981080e701cc0378242944f19c4adb4a25807207e49c64a23899e1c5c09093a6944310041214a1f8cc251da399c3550e65287649e93ff0055285e1008242942302ec1214a0b8efe4412503c25f28d9280e9a48e270dba392a4eec4f509e61b342ec4003800627724e6c00313991a1e0018686812f000c04b4069800601a2110c003044128060018fe081f3000c07c49fd800648da4fcc003270527d60018fb493d7000c9bb41cb8006072a4e9c003280d268e001967883a7000c0e9478180061e024cfc0031d51056e001815a9303000cb59473780061cda397c0030e5d2576001978c910b000ca4d485b80065ef2410c0031d8520760018f488e73000c39c48138006553a0a0c0030281202e00189a28747000c1d147df800626023eec00328491e9600187a48fab000c4cf467780061f5209bc003026d18be00188208487000c121462b80061cdc7ed4629aab227f2306c3d7296d182e38b979c8c130a5c0ac46078c8218e435a41bd837a11d22fec02505b1178e009952c8157004c9e840038156000a2dfc1c30af915fe9b3890d0c5115be4e985ef0bc232022b5c4cb0d711386090937e890b0f341e38c18871b1a1435a4353acd213e21a8c36f072e0fd2149c717281508e62bf8e4084630104a39422786aa5e3a10bc5ad0b5e0fda0d5c85b197104f6acb83f0820f4e3c02095f08157041c303881d0156357c409880b2c6e) (ReplayFast.packedGroup 6 0x35762dc87892ca522f645e948c8ea71bc437987531369352614a82a30fbb0c9c3ee49939daa264a668cebb246657b233bc63f0c8e1e2c33b4993a466561c24b47378c5e1cdc91c8992949b293460c83d5186d332e93582b5219107960f285d699930ba416e914a997f2bec63d842f1911326e2108c7a98f310542168c96989710140a18340984f10542168c78965b0e1ca368340964b434497082bb24512c6e5ef829718052aee1988aba9443288467f4b17a06a2c5c1e383cf184d2c5e53a83d907aa2fa24a2c94522492c56223824287730ee458b401b8032006c3f647f585d61fd2586d09905ba42ea585c2790cde1d4c1464b07802600749ca828e960718d431f96a1051d2b7e17582e521112b26b8f90928d033dc417182e9243102ae14693530c6a02aa0c8c19113361a02526c3d907a637da51dc2dd252d288614b8d9693271b343ec49478d9e0b523abcb071616324c2118ca88a7f0b948a2453d96221adc15b82b113265cea29bc7571c510c4e6af84df1a790c46367862e847b5c8c6114221a0c2423417690d4814b0ba48b14029823e08f41888717005208843bf88410a7e14f429b8121022e0c4c389812310b602949fe8947051a4d4c31a86370cde004c00a87b9093613d41d887a91895251e1ef8a5906ea251a052c84110b62934052977d0f9a28ec20d84271b810296420885b149a1adc3bf844922425c0c25382df2f6e288411980a5075d29361ef876314b108f6526811f04792936110802910820c446bb95ab0662251a11ec5370e2e00a4110877f108214f418983110242045c389812310b61b3c16a82d7103a100c586801d0932251cbbe82d7003a2c3c11e93d11625251e1ef876328bd088608f83131592251c14693530a6e14f400a863709ea08849fe80290a7e04f45264ac98442251c9fe80290a7e14f429b8adf07620fa41b6837b15ee2c0c58a961b1592102a58ac7f315fd2c0e9fe853726ea262256fc221128e00a4420853f0a7a14dc1898adf0ec616c49fe941d163629bca2a961b15fd2b7e9fe9375149b2c6c2d8941c84431c5c4a3812127fa14dc29e802910820c4408b8713024608843d48597164d08869fe82210659251e526894702421c5c189813d15af1adc56a8b10949b14fc29e8537149a251c18881210e2e0c4c35b943f05460a84590863f003a2b5427a8af71f660aec58e4ad5857a0adcb81913105ce485a4a3c02910820c4409087170e26048c4a387a715aa2c543174ad58d9e2c4c16b801d05412936014853d0a6e293409087170d6e2b5458e84a705be165cb134ad5964a2c3a526c029108214f429b83110242045c38b8713024608845878adf0ae61d8c2238389070e100c2c742219606111c510840712ba08842c797ba94432734526824283a7005c0cc40298a7e14f429b811f0622048438b83130e261c6409181d327fa00a4510828d26a635dc31a863700260054029849b27a213d43d48ad52f020ec46254ad587f22a02510c44927fa048c08b8121023e288464d936d0b722b5c3c4862f165a5edc56a95ec965b1e240cb8b2c99374d741b9939330352b5ebac8af694434ff451081970f122b5c3d497b7165b0eb41b68eba95af2c34ad54a21a7fa079e593832c8053074c9fe871906261c5c090811f0a7a14dc0f3802914420fc41b6837b165a29bc56b8c9b0f52515457f4c9babd6600c1474b2d8a6e14f429f811f0e2e0c4c0e981e7005228841d893fd165a312e4c48af696db463c83682b522792cbe17782e51656417c15a9136965b14dc29e811f02421c5c0e981e700524ff43d48599164d2cae1778b2985ca4532593c49709322c8e31a8f4e96374cec57b4a218242047c5108b199632458c172914296330bbc171929694434ff4baf8d8d0f522884a26818d1da928869fe8053051e57ac4c447a9956e146c1738a7a8053079c0e993fd06261c5c090811f0a7e14f429b802914421ea414693530c6e266600a84f48f534ff45108a6f2c364ff45108a6f12f6266458c87691f062bfc00980152f521ea258cd4d90af129be27895a909e528864bd933b15ee2c6c53790af05ce43524ccc97b27fa4f94029828f0fe62664af587a915fd26664bd933b1611079e0e993fd0e321c4c1898717022e0484188811f0a7e14f429b93752b56111c0f389990762072c05d840705ae18bc31f864713121e2c57b858b065b0cb455b49999aee4dd49fe816d0b32513476a89892ebe2bdc3d4ca6f065b0bbc53d41e783a614dc9ba93fd06261c5c090811f0a7e14f44bd802926762bdc58d8a6f05de43520e9c1230e321c4c1898717022e0484188811f0a7e14f429b81050f52112451081e7164628dc4cc97b7065a2c9c0e949998242047c08285370a7a14fc18881170e2e0c4c389871902461ea451081e7164628dc0e280350316066c35b82df163215c44cc89f922421fccb8184a7149d26661ee83b11d5a2c7c57b96c127b628ec1418999147a140c2869248963f0b7c58f86b696331adc16f80610eb2449c5878b18964711242dc81970f1218bc5918b252ca52c8e2dc83b116462c96bdb943e96472c3caf68af715ab157c56441e788922b540cd8a3703165e042b9816d1646079c0f584f313122c94bdb83ad290a2c9e407895c964b449c3ac86b705be2c3c9cf4b239d5a5114bdb8169161e5b0256acb110892))) (q (ReplayFast.packedGroup 6 0x9144ff8989061e00a4b888d772b5644841d5982313a127fe99d830f014a35dcad5912130461c3c4ff915f05de4b8a78bd73f17170bbc51d4b7d971610545be46438c8645fc2838f169457058410089cd0059190e96b92e309f64b72050c71703ae43dc26e831512f62c5c37b86432e2202845155105955228ae0278a2aa1ef1c5c0eb802909ba0c5437b90f715525c4287bd5a7061603f402787489bd309245a04c9984ae09345984c29884237a254dc439084632621dac3b515351d2687b8748981744146148423181546569b09680a3031d543b2864ea2ff4b4c28092d0a2b74b5c969850d22b53d868bf83d31ec145fe59c83d5168930767918c1c9dc30e0c7708388a2f701341c451798ec635f28bbc2e920d945ce622916b87862ff23ecc6cf0fb11a2ebdb868aa2cf04fc19e515d81962ada2a8c2650aa1453e03a852aa29b0bac53d45438052150a8a3cdff1bee0f3c69d5125a0c2458415d91249e0f1c049b981012f11332eb678a3b19963c1c28582b524e5450e81c949319b503fe07f94ce8d17521424b8ed50d160eb2894c70122852b4e24e801d15a5367689483c107b236720ebc02901b502869df8637009e00a400c80b301420b6426e81d712f544de0149136a28b150c8a1c10106152b4e0148ad3093944de423885501b544a659a917aa2432c0c2064a3b94763d16ba382bd056244ea4e8c9d107b230261e08da693a32744622440dab561c6438980190cde0dd42068aae977b0bf47cc831507560b547a282d2966b0f0c5fd49d18786300c59a8bff181227445de440dab56103418a511781162e72884cccb25a944162178415182d3e6617e8f98a1f318bc343878a812700dc04949d181d2274287bc2e505d6482a83cc037008241e287acc350d4a30da879c11f0a95432e8658c429477458483082b522711d2651d922c814b1d24052922ca1e34d9470150eb827e0d02873c40103d91d3e18e874f06293ce6045824f29151d3e08b830a8e930bac79c46238e9e188c3a450e58cd650ea86cc053051d43460598d2386025aaa5fcd6f12f292f9e5fc8d2317d20eec5f34d2387a60f046914ad595aa1ada865c6d9188d42e6b788618a167036c83050ad8d064d52854d035186e0f3c5f54317888a0c5a852c6d90e11427e37496eea123210c848509d85d643520a1c143081d4246420831ca11f04fc19f50899006036c843c84310a9413e2f5950a876b40d41e783b4a07f447c0fb9194828305042bc500fadb2113cb638e968897403c6fc843719390c5e2258315862e0c52818c2e9231d40b67158deb086232aa813cdf70d4a37d2807c42b085232e27f2cfe50939401617482eb231d3fce2d683f89fdf01142be8a2a8d034484340431780520c5a7f4cfe922d607ec8894fe983fa07dc8ec4fe5a7f21a1a7efc63528e12a6e54d8a7488170104a3a413f827e102a7e5c1fb1f953b9677292909f8307845654a9b87b23f0254bca971536141428591d6813b0a7c04e4d859b0a3f7a278c6c909e13f866af8d6117da241c6744fdf97da0f4c69e4fddad921cd458ac143027e2c5419d4fdb94ea1aa43528d529f035c247c04fd98d9213da1dac3b5180d3f463528c449f971f9c2fc4bf9879a0f1c1da8bf89f9320e43dc4d85879a0f1c60d4a8d907e3612364c6c9151906b60a681ac8e2b1b24366858e890b121438a8d3a9f8f0f5cb444ac395860fba55cc85b15713f1621c842d1a953f061e18be69f7f1aa43538e188f0711243c14f57affe57fa753c4011eae0d026eecea71bb93ed631f86370d691bf640b88110e821bf27d4caa10c5d3e9e2188dc09f1b1a9c3548ce29f0338a43528e269efb330c3528cc49eef4fe43ee4f739ce638142188cc49ce3330c73884311c053dc61b1834b239122de41588b695f32be46ad817f17d9309e48695e086ef195c1bb847480d31334034415b84b6056a4c5c373131528762138c2693ef010450e47d18bda27da19bc7d1066d2ba64168ae88bbb1be42ee423f8e6a08fa51ac44b146928c60c58a308ec30f8c3b049b9896e26e2625c73d18951f7614a87dc9ed7117cbfe4f67905a55e266dc82d292d269e66d89a6836300640d84577aaca0f642bb4f6187b22e227aec36306ca47527adc01527953d56436889a812f02dc04b49c9802a2722787cf551a9925f64be8f0e9eab38ac21b8caa8e2b0f4c5f547118e221c5411b4f539c0e17bc64f4e1dadae20a470e4f4f909a3d727a5cf4b1bfe0f3c7024f4b9bfe34f27a4cc19029a32724c5c05313153d1631f8f41803a4f42791c3d507a6314211ec23d07a60f6470a4f1b905e38723a8c7510c5d3c5e27e92da8817050c1214337866e102a787cc1b07762ff2784c8410f713c1e864850b21a93c0e28292da999b31d40778ccc9dff1d944d04ad995b20e1a77dc4171ba53bc61298c1a9ddb51540f646ad8d5a4e92772d1b306aa49a276fcedf20ce13f48364edf8a1613fc87a4ed79a0e0a5c6ce4ec999fa0a5c6ca4ec398fa34ec2188d569d6f17ac2f68ca892c720a44b147858f0a18ba758c83b0fe13aa6029837326a52c8e1518b2305413a6605e84f29ccf0344069802c9ccb16e42b495ec9cc705f4a0a4e51876252da708c24b089d37fe1e383d514e9370e3e693a49b0b1f2c3174d8187a652da6bac77f1d7922f614b88bd2ae5057e0af816f0059) (q (ReplayFast.packedGroup 6 0x28f66648a3c9f8b07f40fd9110992726bc1054a1d8866287420d8c92997f3f1465f478f802a1e3a6e4c1dd0415158e213841b086a372219dc17102c200b20a1c33d02860cea0edc20903b607842b151ff888a247c546883f23fd4526174912705ba13ec8a45217a6e60c6a90ad37306312cb6aae8b2c8bfb17f431747ef907a1fba908c4b926e532661298c989937287464d8d2ca41f20f4a2a43098612597a906ce97296e3862631c5df18c53d76bbf88d686b73d741ab835b06b246aa7aecf5d245e0d9c8cd4785900e1e12905c25716c1482625d852aa40b31ec1eb8bba9d235af474840c183ba0302640d6730bbe17b4640407f80d601fa529ca530a951a269a293730d111cfe3b9817f0e7e1612529c4b114a547fe5528562903f207c29551fb828a00b2223d61b09ed0ce62238338936300649b089b093273aec4c951f9993a179c6f84a2b840628aa8fbc3ed0d7144de41394a49d2339b42f38e90a2431ff4a4a4c9199222d4c5e88ce719be022cb2c4fbb849a186a6bacad90e1e44da20fcd75083d2a36222943715193e9e11a82290b2a05027a9cd2f1a76105c63e4eb79d6e3d4a4aed5270a8d125e11a822d0409101635187091f762baa038c449092e264c4ae8ed50932190403884049df70e641cd8405046e090a21bd591086e5b6c65c4437886e10746e941ab83563bec8908fa68c9b20b4352864d0f2d44861fd84250355431e2188cb48697431c1a5834f224247e415a92208d1348cc150868900de14aa20fccc7083e325a6bac437083a3762574cd75028126f6574882910663a7207dc0fb137947862098c948e8315a41b78740a26f58d41c349cf939e0fc2863c34b226d29fe0e28a7e8f074d1415287828e7b54d49a1873d2a9910161218405211d266e4cd83ae9fd350f47f484a923da07dc8c44f779eee4f421a5c34b06ca431c15d92caa36346c485351d18996502a77dcefb1bf125864b096d8a2f71a94384517393aa35fa8aec1e10bad3d9e35296e298971a947b346c18d820a8c5668c4b0fb945160a2974ea26f426c92e82b52411448684d834f21154416221952aa0bb03240845057852e44ea4b0c9610e11206eb458afc8f0b203c40b881b0f092c5658a833c9f8705a4a114f23a0b60af48984e0b89fe142c991415b853a062c0ad94228d9b1b349e74c1d9e46382c1ec8c1c9483080c08e432785461f743e68295064e0a8c1508acd0fba007400f8a409e2f4fec870850d20c53b8615b82bd24a93b1621084391ba534de82b931925ea129c98245fd8d9e100c2fe89a28ef3095c69b40a18ef202840b480a128561de263ccc792dfa327a70bd61b26ea1c3a6bac2350811332e8be84fd22d92bb65ce80c719811de657681d70ef12c365868e170872328a586c42f085a3382576c71703ae3c5a53cc0af0a55284618a871306151e564178fc3105e1e524ffc6dd0e99099e133978093b3276451c499f816e28420dac1b51302535a09dc13b133d15de53c940c814302842d4857691db29ec55b850d0a1660ba357c497093218fcaf445778d5e27fc38b80a1005223b425085330aee25ec7b097590d164572539c2ed246123b605089ff0a724fd452648d59b321a2c2ce897a88cf119c46a88ec93ff1c5c78b86af8e261c5c01495a70aee0c5488297108aef4fd4050451b8ed24e920c7ca7b0a360b8491840a181421abc3bf884130821c5c3dc8577087e063cb31822b08ae08ec42083150e260c2c201885a8d5f1c5c2bb8a730d5e2f9c145830f1aee27fa551caa3103929ce3578a730aee1c5c1458cca94e7028438b8a730e2e1abc2bb8b0d1dae35f45764b0d861e0a2c6bb8b189547006437886f3154529ce3ad8a59274915de38b80a1108235d438b80a11d8a15da311ca7316fd15de311871701422c342bb87798e2e2cd451d46238e2e028458686230eba1de42bb8ccb1daf381ca5b8e6c8ef31c5c5868aec8aef00a400c875310821ee43bc8a592f7615da761d2e525d61f949714aeda2421f8cb9f457781b6569c576954d1dc2268c027838501b2080c2bb4aed955245ec7d747d988061f62530c1a514c20b945764d9d8a360b9453d4b3585de5d0a311c0a12f422c3431187172e86075c1778f448c47028438b97a106861e34014973f221244843f1862312d2237c4c380db14752c363b180a096072b7c5864ae58d924f12540c5891b3115de54389808897142c86e440d815e2b921dac44b1d850c46ad6831114ed02861da914501422a044bd43b5a28a0c3c89b871713fe604405086af228a44dc59a830f0b72521438b8847076a215458195ab081a608c4c4870f22e63d142bb809105de43fa59ad137228a02845268029061e211c2dc8855290a47446ce905d1dae0f6459a4467a5aa119c86451458e2e3c5c89bc71301421abc0149137062a2aa48a240b9817213da8e8d1d101162cd4a1a51d1972e0f6459d4d379a6e59328add15b23a2142428592e2a3a3458c283915ea33b1b74836517f8ac602dcb1f5121a5d249d415a90d6a1ef40d45f683cf1889274610693e50fe502864e880a10e2e2df658c89ff9e8a0b8c17797412175274638c852f01421c5c9ba89d113fe00a487b4a6d94da10bc5be50f7a67643dc7b04aaf8d222aba87bc0cb1e8927fe4ff8717014214bc38c89d12eb127fe38b80a11e2d27469ba845710aa) (ReplayFast.packedGroup 6 0x51422283e1061a47dc14693531afa35dc31a86390026005c24e833d0fe6367421b961b15d1051609e8d7d0b8d04f609e80290b5e5e741ee89fc81a70514069413d837616c42d585af04c600a440c8317027a0c342298353062e273c4b98f950d01273e3f887cd13a61a0209ec8190ace00a42d782630b5606ec2d8813d062a03d451a8541062a287489489cf01761f4c56c4a1d86421a024e7c9cf2a4228fa40cc5af0052502c2e383e113f90d4e752854081bb287464d40d3817a173c1a940d196e630a406880d302d2037413185af270e046440c4c2984c603745b9812102d23b446144ad9889228dc09f8ad88bc7178c9374b73824216bc5b94c298ae6073a5b9c5730a3203742b8826300525e042d883890d72171c1868b212e212d6e18b824281bb047c3df80dc960f196492d865b24b9196632c86550ca6497a57ccc890bda35fa573ce6b19b6394a56cc0bb21cd1e963d286b88fa75624a0882d90fa61752557ccb50be2392a06ec0dd039a16c42d78aaf07c2500c01486b91557047c4fe45d18ba252dc5554aaf81ba15c42e3c7f3147d044e35185c681bb00a42d7979d07ba07340dd85ab0b32098c06e93fd13f9037677a805100525204089863501ba150471796b5190d2aae7df90268ba32a9c2e8920c954f1aa43528e42954314346634a9b85de44c24fec6811f322c4a4dbd201240e141488f478f848604fc7534143a2ce597c0a145e3a4aa0aac94545d18d4e391220fc517154d0e8628b85d1049e2e1a1a8c1dd267e2a847ec4163848e37a209dc7f302c616bc2d683f9108e0fd4aed841f0032132c25c87131f6e19cc1d0835102760e6c55743a18996107c0b185af0b5a0fe47db830f099a0fd4aed83a1148226dc535839d13310e8620f81630b5e16b41fc85a71f6e0c3c22887130972132c266852f0742118ea098dc913f90e867db83f507f2211caed878f0bc6040c231862f07420e7c12189fd03d615ba4fec2d30d01118e33983f9108e576c00c880f08c643f42b74463ac061a0220fc41f02c616bc7f9441f8b2a107c23195a723fd118e20f9823099613340b1830f274a251c555441f899613342d685af0b2a211c222852f02c6114418783f5083e036c4f98a9b15b2077c231839913f92b6614595a31eee266254dc56103b5107e0b185af0b5a0fd418784510e26211c2ca84450a5e14e420f87370af2000cb10862b22fe3a4239bd3b507365ffa20fc5af0b5a165439b85790c56107cc0789888e6f16bc2d683f50b2a15e420f898926ea173c56c8736883f08341d8841f15352b661d082432d5e4d4c3404aab8d0202ac5b64a9b95f22a3e5b2808b17d92a0e54d8c2919cd174628b8aa7184514fe8a2857886df108421c8dd8866f093c88241638b5e058a10bc21705c60bbc94989f72539085e10b89f70a7e45ba10bd14105ca455a0b1c4cb066e19cc266852f0a720ec400c85d1042e15a41b7817302c605d43f989a901b60c5407e8a8306164dd44c498511dad2a0e18a80db0ea30bf434042178ba2085c22484cb066e19cc2668019070e5c6c19a839b0ea22666b8e82e5132117462658337099a16b42ca852f0a720ec41ed85d102e61fcc06d830f0d022ef49ba898916b62dcc34948f3a14e1a4c286971c8ba30f6c22885d115b2036a2e8c68126ea35d219bc4cd0b2a12841bc836d062e0cdc06d804f155203640f7983f016a17443f98b0914da302c045907f11e517464f995a707b611445474337aede5bac2e883150e261c6418b836d06f216b42ca852f15560cdc17f87571c2e2b9a19bc3370ead17463898719062e0de426584cd0b5a1654297853907b60c3c22889990ba256ac5838e1715062b9a2e8d76f07b65bac2e84b6d965e32441718b6c99234ab493282b5217517461bc85ad076226242e8499994de48e43178c910f16191c31c8998992318d431f899993320a3a19bce1708120cdc7d345d196b62dcc2bc8c910c5217445978b6c8ba335242e88acc9923452c172918a96e7031c6488bc5191a58ec5764b5ba4522dcc14b8b5a934313f45644751934212e438c86910ea141fe83f90c0a47b0b9485850c1a20e141c880507fa18227dc841850720fd430686285072181479694d82e5260523ce87088f321b532fe28384fd23c92bee87090db0a0a418a553c257154d28fe57d8cbe82930064016814901a90ce619c8a3e9483036c0268a40a46f27742eb51ffa3fe15e2917c0af0205076e0ed8578a45b4624897d069057644ba913c0c719cd45ce14b95fa95b305cca978ad88adf429c349834b0ade07f46444e959d2a2f024eac9d522e539de2ff86030c0a39da905d537244e39ca2f7c5ef0bda2e8a6bccb51169e17ac5aa4c818dee5c4a4f6cc8119051fa641287e893ab27b44ea85df1af11f469058d448c531f443148cc119c2179466c5229973a2cf45d095fb16e5489ea9b8ce70bda3a6a902c5eb0be2320a87ec62f0d221f3a770d20514e926ae4d58f089d23586c20482350c552b1e77090fd057242524d7d555179905264d78148932f265c5634821904227ca4d8d02313611f463e88e909d4f02ec753409d8dfe0272912c1e108b14886419948e937b183c4de52198e2e4742184c6cb061113e605e84f8891711742454003908e000a563c77f158d271e05a89c6916b0d5445a401b9072006a664cd230bf9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a94298940b101a0f8c3d782db0542204429181710ad25e4c2ea8b1080ab00a42b7940b0ade011c026805300aa005c00a8269088a05d40b885750ad2045c1218b6d09e607b4c118989161e3c3a5b6c7d30d012c961f189fc901b05d473283f48adf486408b853b04d2111412181710aea15a40ba8453008e01341868053002e00540098269088a203434096030ca61f4c2b74aaba7923422537c3cd2ac528d651a8e0104a2310251ac2591de121ae3b4945484fb21ac084418784fa061c16c82d701fa27e2510c7170ad50d561aa8fa490370bf45de8d768f1f0734375409b802e007c04d475787ce027a2e8c2f72a72581a2c6c39f054507fe12480c903fd11e687886dd1a910d7e65680ef18e1034637080d0866b463c17192ac827f11e402c40d18fe6034409f836d27fa0cd41ed830d1646047c1af8b6d302226221afcb23005216345b695ab2ffe18a41af8b731ef91636014956f152a35d421c8da91ce645cc688435f8c520d7a19ac13f27fa03441d8811f022e048c19a85310ba21d5c3c780290b191d5e1d887570f1f26249ba8b6c8eaf00a451a45d1862a00a4425807507ee0ec41ce87bf048613e44c48a350b1b3b5c21c8f7c866b048c08f8029109601d41fb83b10a82174451a85b90f12065c75289890d92265209fc13f07b62aaa0f3c58d0b7104fe1c380d1003201d401483f710965c6c19a833107320e6c0f38315022e048c12184c30ce6269409f41e7870e0cc4b8d80291096150407b97610246090c09fc74f0c5e1b3c57840d18fe6079c08f830d07b614ec29a8029027e14641b68b230eae280c06897ff14de26247c08a2125191d5e29d85190a6a0cb42c98b26827f0c344248387005214d440d811704d604fc1a08117023e09ac03a86810f1e100c2c98c2883cf1fcc08f807507ee14ec29a80290eae14641b68b251d663aec0f34eb386425edc3d4475780ea0fdc1c383310ead3a9e57c82bb1f653a463538e9c9ce341a48c484a722e9264e91989929c873324c104e418c6e13d269bcd3717e209446a24e2f80320cea70bc6e92f0d37a636782d69b934d04a0989d29b3b1ffc9be4d9994d6077cad1495192a211ea24fc49b0b36127a6baccc70db2330a6a4c6db1c3534de129825917d1332e1cb8b149937164cb134c919da2274c768881299130e643298242990f36ac73986d91cdd2a5603a8029152a01d401490ca98532a1c6918fa905ad2fee92a84a724752df684783ae96e7462c0fb91ee8fb31ce43ec862e93b7276c617818517f52ca61b38a96964b5b0452787cd0fdd1a1e343849c963b02ec1214b118c52429a0aecf5302ba10a48f0409380be024a57dc9e71f652be676f8afa95ef510c5754a379c821a9471f49958a4602f211bc52b017b02f451b823685b71ed43d3852b0b1e02f44ca40bb817608dc36782da95d33e3465b86a519692b665888b1d05660ae4ba64acd846e101c1884ac7abe64e2255ac6db2b7d2ab6177906a952302f427a4a43958e2c9251bc5d309ed287635b912709522c724cac5d31fb1218605d813f08022a42406d8231dd91efe1828ab48ca702ec200960b211d16463c285908bb704fc50e4075823e1efc03a45d79db6175c982865b2605175e3298655260d098e883836721050576b698c9c82832654aff4115901a50b207cc2dd05d64a72079c42708663272078c0f1240a2be2078cd65155a357a049c093006e218203ac11f01f2006403a823b01e203cc0ae8115289901d6090807481a33b1465c8423192901d613185b10b5616bc07c80d1005201d4222830d08ae507c35c8805028205b49b69431159a175cc088b7c8baf1ae42ed89890c523e041afd33105de46220a0c26301f201d422b8809100e00a42d7830d0b5616640a0978129a23edca6285410a5608bec0886808283098c07c807508ae202440280290b6216bc35c941f061a11142d5859901a21504117944d286205042959811081e367421b4141a0a6605c3208fdf0bb60502117c6b91f6e27f203ac26306be28dc2d885ab0b5e166407c80d1033600a456c816d289a08bc35c83152ede212c57480751daa605c293813d0bfa290c2b385d7149d2ba601486b9065a293a2ebc9890bae3dcc73886290d463fa4998932923da4624b1692fe95b3098c1af8a370b6216ac2d780f900521ae41dc85d122c20bbc9734a1da2ce5a2c19c435f81f250c42ba816d0b6216ac2d7859901a200a435c8fb706bd0b7e35b9127094a0b7a40cc28324550d7e50e8ad922b6451c55b8d3706be3acc40c4ad99e96119c57b4a1da98a5c421afc46724620d7c69b48599ee2607a07cc12101f10d4e50e835286cb10641b28fb2828b449c58e86b705be3d744c240f9838a03e209ed4c5061644a46cc40f9827a05141bd836d005216bcbce8ad907620f9c0dd8317062a045c07c81ca8b9f198442c40f9805203442d785ab0b62098c2e8819b16e615049b980f915d257fc2e787d295d34794574850b16512dce2d580292ede28d256cc145027a0f9c1d88ad895d34ab48c791f1266a4b2401c961695b316bc2cc85b10b5603440148b270a421744014976f131228d67388b0d296e3adc87895be943b0bbc66549cf903245b48c785072311206640c93030a124cc240cc50d0a164bfa2e3d1f106ce4cd21a9d3591c16463a0a2c5af0b3204f406882630052) (ReplayFast.packedGroup 6 0x14648ef84a303464e5c31b911d0aee061c17391c28f6b0aac8ea473d8e2e554c09085b126fd1bf602297e08da7047c26697c08c23013c8fa8f43132642149e08399a3e60ad48da881b05ca470a107c0b503cf013c9d541e585d647d209dc06110a25682081c5750ae615a46318317009a5f8408197e3016602bc0588a7103ca169c26584b903ce036c0b9813b041d079e0f2804d2fc25f8c06d84b90996169c05785750ae615a409d885509ba20243e3413b82e6080c0578c6300320c5c09d873d0ce61bf42a341e5862e5f8c05880af14e20134bf0810303ca036c10189810a9615040f3937083cb0c5c30897e3016202bc538804d2fc200642b4801d03ca02cc03485750ae6164c30f8a8513020e6420486d30f6a036c0b981150ac51ed630e831700d2318c1ed9195243204547f2818e8da702cc02697e118c62c0c07c873087533afca6283a88c634c0487f84a52629184606d83172fc602c40578a7101660134bf081030ae6318c0b98611041f1d2407c820e8c2313749fa854a8207165c2d683170032013408187b70e2e18c4308801d204628ac84392168c23567c90a41038b6218448ca82032a4a080418b80690aea15cc6318019009a19cc4fa8103136a296484387b51de21b4c07d89aa8f6b0064059802d00e62db2081c61113ea15d42d887f30ad246548ae82032a4a080418b8019009a1e9c3da8103016600b43ec83ef1c864dccc2747d980e6064c4cd824306121f62081c6110b624654101952504020c5c0348c63003201344d480af01fa03ec77a8102935318444fa85730aea318c33985690b6246541019525040216a42d6831700d2006402689a9005a3bd603989988dfb1bf429549a98406006418b873d0a9615044d4852a93eb16c48ca82030402165c2d683170032013451589cd298a3b3405980af13ea0c2ca3583149de300644da8a590a561b4c4d5c9ab0c61318e06d8173051517062e085eb18c52846508831c9ddb35ec0148b689dbf07ec69cc04102ae4ffc9cd4d2d94ee2bc410245638ac634b46a584151a7134b6211842f1a593b6e17f83149daf01d41fc448b8e3e122a4f6c6610e991ce639c89ec9dab598c1ad4ec5854e19048754eb39b720eac6f04e99950e267a2c6c80f100e1f742c64e5989aa52bc9e98cda8e7b260405983990e7938de41883d521dd38be073882f011e550a70bd3fd0141375e1b6839714cd35d602584c9272119fe262867e9a931ae4a2480a094f329e491182eb259934564ae93969a2301ac07541bf83de578a0dac1bf0369070625c9814829301ac13d80450afa04640e081b7038e25740a491fb0485342e1f08550836b01d40da4bdb80924e42589cb23014129e653c915905de4b3225fc66b0d0612fcb094a79823e013c96682e51f5e4a52525d82b0dd5264e08c80d912bb292c7ad487d82421d5a40ad157044e446a3f5cd2d29a6350a3e3c95d0a950f960858ab307410cde28b844e8637133444241158b5204543f9413d8e520c5208ac1150a6621f430f85671dfa2c4c014951d0eaa1da418d85ab0a7215c409e8d7d0dd60c54c2693f30e2e0fd44a3899301f22c0c0c78730827b5dbc08a80290a720cdc3f9965b0ae21bdc299980910fa187c41e9807041254844e38acd01f23d2c09e8748866f21f4106431b841a569c19f413d8b560fe208ac87d041a04545ed87eb0a6a21f430f883d300e60d410495212e02271c08e8acd009e03e443e861f041208d4c1a95212ede20f43f887c717b614b4b809807138e14ac2c994c50a862b3409e85ab0b5211f429a811d009e26049cb81df03a21fcc3a180c316060c6cc2683b1066e29e41f2881514e929e65cf808d188520561f2841b1bad0f9670b86a3105a342c1f28bd68fd714b429a883d0ae2014448f94370fd6164ca2a80d913e620544a88ae514f132fe334838c97b7169c5ed473b8e7632fc8ec850123ad03e691a80f925520b7417584fb254930a630186011cb12f6e61485448e7f2f8c5ed8be12b6a2f6219bce3713b60cdc5f5841b18190cde6888337172a2e5c39f8b909a23341c6818d050e7f20b439f4c2990fa1b825bed75127352dce10581dd1c5d2db6050831c962b05cc7db4b13a7ba3a64103423b8476453a2f1d26f2eb6178a588c6e70dd23452587ce01019a328a53ec07507dd280612b934682df05bc02c49ed9df62c524f0cd511aae35345f58b63101b20a42f594628f4b048402497768bab00a409d454390262df22a0c5430a811196414846513c115be49c821f2959148e390812b14f913ceaa88465843e5512203c2510ee60f5caec434b849e023441883d72f4652ea0f6c0e92772119443341759066528466d41719272593202ac05504d2111403a811714021114134830d1b924d7434040f780ea00a47f08d4c8177274c20380bb0d965a1202ac047009a0c3402980150026015491980f709762c4a07bc30d01ee37a434040f788a6111401486870f0e149c3d2862f0f1227f202ac05501ee14ec298921900ea16541198053008e013400b8015002606641ed839d073205c42ba85690d26429c1a5923703fa27b207bc04d008e015490c8233061a014c00b8015002601d407b8199073a0e64c10943e81ef015403a80f70b26203207bc017002601d41f1859703310156023830d00a6004c134844500ea00a402a853501ee)) (q (ReplayFast.packedGroup 6 0x402c477891912e222b40448083095657e42c0948d2a1211b40c1829905620b3416580110f361c7c4484ac5952a463a4e8d80d023e04844e84ab580ea00a46828be11a3e274635484af81222ab2121d3d7042b0b94a8441438a8203de08f830d04d200a429a80f7028627445018243042a2ad42578e47084610e46e69413196512be03a8029095e24dc49c88bb12b62b148bd8e4a958b0c3403a8029084645ec61a8d051b9e0eac5628d9a956b01d401490a916da2ad42574b6d9c8e10d46a84ab59896392c21a8d52895f598481c8c38842b39246838e45042a3932121c0f7022e047c090826900ea1114421880307c61e9c1f48597243227f49fe9353051a004c00b86370332090c4ca898884771a6c9ae80d0842b1ba48274143842a20fc08f8121061a09a42228b6d283e543c11d868127fa390c0a1421581ee12bc10a8ab5023e04840148c1719261b7454a809104a6185449b887f1dd636f45b6946b155a1aa474e4c939926024410a812121fd379e8368c9105c642ea649c0f7095e085460b8ab5023e01d40148c6d084653546094c17956a047c09080750052305c63bcc6d08722f3a60bc09104a6185449b887f1dd6305c0668433084241b436e8dbd1b060eac6f34c1799ca1b7487f4ab58d4e2ad210ac4af01ee0c3403a80290bd617b410a89d12aaa33944838c7693a3047c1868269088a20fca87823b107e1ecc340869b0fe5085625780f7023e04841868269088a535410a883f13a208ec34042158bbe17ac01482150db6305c54a42158bbe17ac03a8029042a31b460bce9301223f042b98f16842b20cc3a3895f12aa24ec9eb95c32052085460b94bf17c92db60148b6d0d712a9e16a8680847760444e989472d2e08ec31744af81ee14d408b811f061a09a403a8029088a12bc6328bdf0d4e1b6c3a3895912aa22ec9eb8aa7301a319c8c7935f019a16e46018bcd032e204c60889d305924ab2553c0f700ea14d401484af18ca1b6c353811f02422a9c5f8828316da496c9fe828d14f614841a94b6da432200a553c3e9100512be07b811f0242024455386a70db61d1c4ac88ef095e4fec87f4aa78052048408f853501ee2a9c048810519262db440183e31c8627f2649c02907d25cacbd0956f19ba03348364b6d9dda4de41e6921904412a9e048980d05223a5c5538aac85231a9c36d910282871a6c9ae832d01a22db207bc30d0a6a047c0908075005203dc0a18e251856389c67f86e91926200c1f183e9052235dc9bc8253165e427a649c0751856389412980291c4e3e04b7f414381ee0c3429a811f024209a403a80291c86324c0488c4117ae310c62292210dd25bd44aa821502864f5c17c82c92826303a721d3fd023e0484186880307d22db46bb8c9ba6f21ea2649d80d1f022ab65569102828701d40148c4117ae310c5e286e90d4e0934b7f40f7861a14d408f81210c0e1be40a180f68df30fa41ed980d13f9181e08f8681024201d440180a5144243dc293cbbd2e21050e1868117023e04841348029088a1a040a1830d3022047cc3f80550a4d050e34088112d2e1be4b428c890286181c4fe452788a6045c1348029088a149c5b68739239a1ebcc068f8110b12db61348453022e11142938739061a48cc03a9353051a004c31a849d1d76165c1fa4a858b521502538d353061a09a4222849719221a024a5c82d1295112622487890fbd037e06f87f0948328ac2868a170b8a4c4a515c2eb27fa44c250bc2eb0cc5054ea2881528cc7198c27e850125fe4ff492a49ff823e318a331c66322fa143498f49f58e26152a331d41b0cc615cc8f346638cc64ff49234663abc64c7c0f786630ae24c92331c7e10cc6159498d49b586d2196c38f9389121a25944ff41b5862e06d24d5c4b31935107e18b8a4080d30c5c034406f80de580211dc81704750e861d0860f083d058e12681629353013406a8203062e285a46ac3b111a925b614091488e834eec807437d86fa1d023c1c27b0f05221e00c8c928b6b0f342da451d86c25c820eac0e903aa13540ff88871206248428e87fd12d91f664cf82d68adf15bcaa8424b905a209c7264249848e09241258b388f6b3f148af81f7239d18466c297590f3225f217ad3d705e90f9602584c901310ef61de882f106237ca1dece45106e37da1dbc25729d60f921ccc3bd076d0796acc8ab283c729d41e18d26812b07948d581e3012a206c8da409583ca46ac04a9085056a47cc33589a883c707948d58095210a47d48e181e3236a0ad48f993c10fb1078e04a908503c607948d583990e7a18448f9473d8cd60e32308d1f5057a18448ea439983ca46ac04a908523ea132c1cc4095899a1cf488e811b008a02548d594cd272201ac3da91b49353078c265838d243246d415891d484f304142a541e383c609e484282bb057a0ad48d591b523aa47d440d91c30c230b9c308911c9337036420689938b5615023abc04522451cf68fa809505da46aa13cc73d23e602548d580290572475426694cc83c71c5c8f941c7899a28620c3c11501b5025626680950e7a47cc090831d276e5f043ab81c723690256024873d23e6061c0d1863704f23d0c4c991c328ca206c8da8095038f0acc8ea40958052025c16c86eb012a071c0db81e293270b948fa47d985ce44720c3c04900525ddc8f189c90136027c39e91f323ea) (q (ReplayFast.packedGroup 6 0xc34010853b0a62098c077877502fa11041d8882d0f1a00a4222917b0c9a25644aa87431176090c7798d13063e181437389430f760a6467996851ace08ea14cd5930f8a347468b96e7151903be6d18dad19de1b9c66d80ef12be255448493d71e6a0be46d982c70592586c6c44263aede081c0108531023e0c34014826304a640e449c895b05320b2c17482b119ea108c69042b1a07224cc48193d707b20ac416642e99d0a108c6ed42cdaa1253f416484d31baa362c1ed84c326750b2e41782ca853340e449c895b04a620bc1d58299059745ec35281750db62aaa14cc2b119e20a646d242b1a07224dc4b8882f06d50a6681c893312064f5c49b88bb053245cc6d78f351b690a66b0d97ff058e0c7ca8496071b5d098e10380210a62047c1868a9504c60eac03a829922f6257c4aa893b12120ac45eb824317f90ac6352807505622f945ec87072a7a2f749128bb885634f5c1218bff1e6a542460082c72c350a6603a802917c2310c6278c0507860a5c304948d09aa229c62f88bb2ffe0c7cb794263952a081c41780750052098caaa86131272256c8bd8c7684c7008454a82070f1a045c08f8121061a09a4222826307b6132c11dc11f024208ec4fe42638996060cad58b19066a0af43c98de706fe441a103c0210a6214ec186826900ea00a41318207188a2f8c6288c6718d61b6c0778833294a301c1d583db283e30542118c6e852301d4608842318d1098e01085310a76047c186802905220e2c1d583db2e560ac416589bd04a60a6430b893312724f5c4ad82631a3e3a0cb7b8de484c72c441318b011ce50b2e74d84231d650ac61ed880285230084298853b061a00a414882b12ade16b474b8d1b1b723a0474d80ef226d0ac614880210a6214ec186826900521c9cb958e6b1d2e346c6dc8e8107621b6c0be829701de5234a5288a70fee56f2148c0210a76047c14882072ede0a66b75920a85230084298830d005216b4129829104c6347c6dd8e8302fa0f0414b948d114e22ac45d893b072a1fdc30b42919cde343c72a8da70c3203bca588f2c84c71b6c588949484972554121d3d711724d7a103c5ad0041060e2938ad681070f04041417b81ee050e175917681ef416c1779098810f021c59780898b8e0ad41314087965e3b92041c17d01de0a5c3048f2d08be229c45588971176242416082bf072a0e3cac094e30d2e1fdc39282772b42529447286bf1281008601080f71509019634d87ad023e0484592405580aa1eca010c0f7023e048403a980d0286008403280870306020c04486db0e120a44048820718a1022608f812100ea12bc6224083804203dcc06814300ca021c0c186e9023e048403a894b12b2225c0bd8083187656d42c98c3c8107008407b980d0286019404381830dd2252c4aa93d712b222ec9af8121023e225c0bd884900ea02245628083040e2ffc6298469086a2fba103c95527ae257c48494fd29c65424269847d058e509c9fe8b1e810703340418bc68113008436d8121023e6034032808701ee050c0c186e91296256444b817b12aa4f5c4af890900ea022408a8bc729fa3cd4a8484d317960b243878bbe8307048418680750486060c684820717b1090e03a8be31a1e081e04882908307047c090830d00ea00a466d8959112e05ec2c9873e82f702441ec906b02770ba4162408780ca1a9c01040658042021c03286a5027610cc53a413b8052021c010811f02423e0436d8065019a0c3409d916320da0f6c15a86f9164644f209dc0650052021c08f81211f02033401086db057a41b2043c02101ee0c3404386db1c3e33fc7148cdb04862552043c0650042047cc0680f7061a1c244aa93d7010e0226066918e810f387c67f918f01070b8ca8440658286212408f8117301a0c341348029088a021c7c08cab022a01945018082810f00840a180750052021c08a8cb715d22f0c36d882d22f60f644ac89712cda164c65740878042047c090980d01ee0c3403a80291406092c0438cad196e2ba46388bc306be32e455683d9294a22942118707055a4b9c6458c951962496c1ed8d772c35021e010824b0052047c08b814314062124c0680f7061a09a4032808702761b9c385895f121202243528d0681133cd4a7e8a3709a6022209dc6a51c65021e2228083a5ce463c17182e9255a496c9ae8c9080cb0ec442a4021823e04840a1980d01ee0c340148ab500ca389c7188083010e32d408a8a030042463a043c02910920c3413481ef019a10cc21c8d531c9660046cd832720ad020e1868121023e60340a18ab5005203dc0328e3101de1bbc3028e4900ea30d45718ae11c4e110c0418087056a0bec0ac88a7115622a426984d909aa24644848e3f29c6060c65a82470872392cbb1960503a21534446957f02f604ea0c1c269011307848ae89890ada081a041ce27010632d408a8a0320da00867948e3f05c60082041c433084210e47ed8dcf1c9601c63b4982280cb048408f980d028603dc03a8029010631ac7378091155a019457480cd005239bc74185931d1641a423f8f1713564192032c1430b26020c014811f0242050c73781151b5601d4635809101ee3a0c186980d156a21241348e8b00ca11fc6dd90ed08d201c2041c30d0242047cc068143156a03dc03a802913a2310c4f889ef189e1aa42c9921d18ae538c3b989051216) (ReplayFast.packedGroup 6 0x4a44eb85071a72129438d9791024a4aec2dd8b048253141c3f1946900820cbc46e895313da1c7417288e110f204a449588c703f608c42fd860d2072231421d42e9915e0d52166c1fb03ee462a165c3fb04290b06177918c856312a420542a383ee4644837829985ca454440d82b5227d098e13183430fc2148c1779152800f09dc11385230e42001c019874d21c2436c86f895305ca1afc85886330cf6206c8514291825a2b1a134c72128f5098e01c80330082418a125c1fb03ee463211dc1f7007204ac39083fd27da055a117c66102561c84af342178b9e00aa056d7af1699024e1bd8379012648643c7822f012a47c432a908306da472c9df8f63041e18d48ee8a9d23d200dc15a91b3103647041fe80ad0d8e1cec23988d726c6085c167838b05e60a8a117c09306f2446c90c91f10f1e420c1178bbd056a46ca117c37901260b8c8e04217915e0ad419591b31036470210aca89277d0596aff97ff282103de3688f5714ed03be09094cc812f01b425b93908127024c1bc82ef27fa206c04b91af22264f049df91db0c6e29dc07782b520f5025e049881b05de0dec1bc809506da025c39080f6812f024c40d837905de0db404b80f7a21e46b49e093bf239218dc53b80ef056a41da04bc37b06f202543f1865b0686025c07b874d28ce261207bc37b06f202541a18097006e275c07b93c123d903de1bc82ef22324d6c00a837905de024c40d910b06f602543f1834302ca19f425f9114812f0bbc0498379012e03dc78f93c120b103de18b83792102446408c895d277e03bcb3e40978126206c18b837b06f202543f182ef068603dc82c910b0cf60594090809682cb09dc22d865b0e9a25944b4889301da237c36a800508ed03de049881b06f60de404a87e30cb60d0c9df80b30c6e0b6407790730cf603dc35f820f20f903de13b845b01ed03be08c969303be292a049c2e506f2024c78e80ef20ea056608c8d1481ef18cc4a989ec81df0dec1bc809506da46dc39093fd23760d0c01b89d72379024e17282ef2219021e84190c5220e27dc870408385d6469a032c2eb26dd0166ade88a680ab0084261809300ca03bc010853100ea00a40ac808307c601546b08d5917da450c53a4055804214c418681590126020c1f18165023e045c077845300aa04841348029088a0a0c04380590d0203dc5388c8910b20ad47be903f0b1a0c1c1ce8b1c810f047c08b80ef08a60154010853102420c341348029088a35dc14680870e061ce2041c09301de01d41fa87af01de024c03a83f502b205940108531023e048418680290bae08546b08d5919d22fb46928b250502020a10ac30d088a09a422980ef0052008429881170bb6047c02a8121239a35dc04341598042132c0ac4165899600820acc11f024205640b282079f663a9c8024165823e0564186822e82b3047c08b80ef0126114c02a80210a621284090830d04d200a42228d771afa02ac9a9828d002a18dc38184f50e722a5c57c841906a60ad45978217019a44f2049c0ef004214c408f8121099605649a9828d002a18dc27a809326762be415e8352812703bc0ac830d015635f40108121099612840b285ad00ea00a462185d7020a43dc62291090d4a434c049927082cb03bc0ac8021099635f42eb830d01563edc14080650a6201d40148253040e05942d6823b0496521410a8e5d1cde07d43914215ab8624cc9eb82151caa3d9c727421582ea610c10a8d0e849736946d081751b4d08ee0ec8e6f1a1e020c72a416584a635846ac8ce902ea020c0b28a74840f43dc1e683c102cb282c692415980420484265811f061a2b5c303981115f64cea044c11f0d01019601080650986132c077853b023e0c341348075283e200c0448fb70d020294c08898921ed0226014956f041a022403a802914ea35ec11d8bf0811310d42198ce080cb047c077845300aa008429d830d04d201946758433083631d4a368cf280cb047c077845300aa0ec401085310a760484186802900ca39fc6b486e9050605641f18e8112961a944ac8955112e4f5c160808905f210cc1068ccc82b3008429d853100ca03bc6b482831ca6047c08b845300aa04841868269005211142ed8dad052e021cc088d771f3226da043c68126f235f4055808680cb047c08b80ef08a6015401085310a7604841868269005211140ac8295052e059412583e300ca176c69391cd0f6e35dc043416584d200a410381652f0a51b46ef424b8dde0224a84976911564f5c269890912aa336c5738b0104963cd474d94fb1d1d022614a82c705220b94a1f82631afa1a940448a7485234de43404263858e0b9419a4159a91a05649eb8955023e008429d80ef040e336c13185ad0495098e08f80ef08a60154106424b94ea10cc66f4207805239a426a8e8d244a05960148d7b08663372077c0210a6214ec18680750052081c13180ef1cfe3464632816507b622f46db4165840e098c03a80210a7600a40778c6507b239a41868d190a6239fc08f81212e56132c261956f25ce4cec86a84d3056a0562077c263040e008429d802901de0eac1ed972b099655bc11d829081df081c4168263004214c429d830d00ea00a40b280ef2e56132cab7823b87b255b20b2cc41189a2f7c58d86db02c903be13182070f1a0084298853b061a03bc11d86db1a1a092c573423b840e)))) (q (q (ReplayFast.packedGroup 6 0xd422edc3171991173e18b85fc8b1f0c5c572411d862e04722c0c3171fc915b618b90f88a9b0c5c8474527862e3f62291c3170e29147618b86c889e30c5c27844e3862e2ae226cc31715f9135618b8aa4896f0c5c52344b5862e1e1a257c3170b1d01ce18b807289570c5c4104111862e044223bc3170c5511be18b89cc83970c5c0e5446d862e274a22ec3171345111618b878088870c5c4c0443b862e1cba212c3171109102e18b8ea487f70c5c4054399862e1f7a1c7c3170fa90e2e18b899c826f0c5c09b4387862e18ba09ccb4f198a32ec09c8cc086ff3a843c1437b861e48ca1bcc9db1c4e37ac6cb839918550db603680ea86d73edc000845686bf031c65a4357849e53d21aac29f06290d4e1a28a7906ce471483b84a923910d161a6834f01290cd618b89ea8657022c60d424784a6091c6604327adea1a8c6ce431b9d6e3802183c74330450bee0ec8d8e85d3148435742cd8a8227d429540978096025a165c31700ea072418d42c1ab96207a158c00128050a8e1c3800107090a6646b898684ef0114bbb42698e2e1cf2131c7170996152a125c6690d0612d435a4159862e0562079c0f31a7610b463e4249862a015418c419f833e4abc171919284770c5c3ec422f86ae0d141ac9198844f1aa471b42179f6625b451e421580020a2a0feca17260507ee4a8899a83ef404c75141bf88be029c237415584922d2c74a412b906a384207bc1a50a39024e04982eb05ba4702049d1a905ca465a032c0652df10206166911b03fa47ba02fc05f253a000414582e322dd017e019930300ae438440d82b524f5015e00093b6806700049bc40278e62023c0488b3c80034864013805701260004019834301ee017c32d87e3037e148a02fc0f71ec603dc0278057004e024c1bd85d703ee017c051808106aa22cc43b95d0810303dc01380570e420004049834307f60ff410a92ad095207ec21289f680bf015c04980010066009c09582770686085c113805f010222bc399835507160ff416592a3268a4992040c03310e6235c0aa8081143d089e22d812b04ee213442b887312ca22c4117421788b601842528f4e83ef024c02b802701ee085c1aa88af06f6175c000834303ed085e01383fb07fa085494e41f78e4200cc095887312ca055c21c874c81ef009c02b872101260004019812b04ee1e3c1bd834327fa175c07b821703ee089c981823b02ae4a74439884f04964bcc22e80610cf257f47d688930a2a138c9ba92fa8497024c0fb8057000200cc013812b04ee0d0c11d826902ae4a741c588752b764d1497d927b08be029c02f8856844f085c0fb812b081634e411d8a7b0952382cadd92ac842f1c84019812b231e45bc254840b08ea07ec46b842505d107ee254821681ef015c1bd93fd0bae009c049800106861f8c39080330a461d344b288af08420d5202bc093000200cc013812b06f60d0c07b8227232607dc125921903f6015c338847b0aca169c3f99333265e055c31488730b76309a0fdd335232607dc0fd93068497089c1bc820c844f0dec07b81bf27fa024c000802702560d0c98393c1266a07ee2eb82b081ef03dc10781fa833f0b94177915081ef4ff40cf8093004e0db41bd8379068648642eb87f301ee013c55480d901b602c4c1f982916120b9452f41fb86f6486400082ef053246420cfd3fd023e0dec0cf80930f1e0a8c1bd8093004e00040cf812b03f60d0c2eb82ef056246420fdc2ef22e103de09587f30496083416087e701ee331c2869170833f00a48e840f78a0e3b7a068c66b2159001e01486b901a100063c7837b0126009c00080f7000e0cac28c83430e42196c3f1923d0082089c172819f13da07bc82f8969009e237ca4e94a92169001e07b80010a32024c013812b0f1e0db41bd8379068607ec32d87e305f6089c003826321b90bee0f78327287907ee87191012182197476f40f780021464013878f01260dec88390e103f642ec07b8fa1044d07ee1bd878f220e024c000851921c2009c390834307fa0d5445988af10ee259449e843913d903de0f781f7064e41b2000c78f00020dec250809306da0de487f81fb27fa021a000c4a1004e1e3c049837b06f20d0c17d87210cb61f8c10b80f70002067c83140018fc6196c39084a10fe650f410682e50e9a067c2918cc712ca417c83480010a02213c83384c509624dd48358d8720c903de049878f01ee07bc0fd832705ca42da10bc041042d03de17d84a1004e024c4fb8f63000f1f8c32d80270f1e024c1b6834305ca42c49e080f7000d0bee04980270f1e0dec1bc82fb1ec60c1c0f7832706570b9485e4327809e2362183d0e30cba1284095834308150bee83781f720de1fcc880820d0fce2a820cfc03903ee148a094c5410baa151a013d21906da0dec53c80270fca1f8c963402786860db4049878f06f629e4094819f06f24ff401392c7257207ec28484fb102a083c9604027a7fa0bec2808507004e083c95942fba43e455402782fb129a4ad217dd21f22aa13f410792be833f0dec3f9836d14f20de417d92c70fc6067a17dc36d06f629e43f983790fca067e1838e2b033e153417d430787621aa473983e907be0fac2d485971c0e36a46238e6d1cbe061434a42fb8b5a169c2d785951ce639b462387231cbd04a696292c921861f940fd865b006606749618565256e) (q (ReplayFast.packedGroup 6 0x235c42781a901a640447b782df0cc63b647cb83e582425f020d4c03d0cb6142c9cd88dd125603442d0902480b7157c2b2855f0b9e00e4015805b0a320bb47b2405b8abe00e401580310c02180c2ff85c50a321c3c38181a900b6396c28690331ede26d4bf4405b8a82177428c805b2fb62444494870a80b716642cb900d0cc63e4c13d805b206e19a434287850f9e1ac438885d880b7181430186792b42123c769805b02420f920d4c593241e00ac28c80390062181430082190446089430187071c9e39ec716850d0dae39e48198f6f005216ac4da8ba503523122383c5190b8a030c30185dd0a6614d438a870717362eac36b8ba88e0f180c38e8e5f0fc21c1a38ec0c919ae1b5c66a4715a67e098494c47038c0a180430185ff0e0630a47438e750a661b6c74447038b8a164c381470f8a3223a4495870b81a21c1e1768f6e8e0757b428c86010bfe39846d9850d0b2e3a3c2cc8c5d20221c0c474891305da5f6c7b44703878a086411187fb0c06198c4c795732b4254ea2afc0310072157c7fa97db122224a40688ff88abf173c7f880390062180c7fc87e10a1a0b9c7d586f92bfe483c2af8e5e8b9f00c401c85050c0a57d447c892b2fae173c7fc46f98c02180c2ff97fb1cb5173e28286052bea23e449597d712265f6c2e746638c0a180ca594383814e1814300866280730e0c80185731e7e00e482281f90df1198e28197c70cc51be62b98f3f00624ff42b28f7b20760da4359d6092fb512660cd949081a7162429084991cee034c30f846e870700c41c1903b2fb6244c46e97f920890e0e82280310c0217fcbfc850911ba24ac2fa81f90ad23cfa068c50d2fad00ae01584c305de400a015c02b09721284018803d01a2116480c40d1807a142c1c188d711ba213c49584872fae4042015c4b90d6600f425080310056235c42780d10a16413480c84cf05be3b8a068c6030bfe1be4298852f0a5a03442af8e5a8df3181430086032fe6393a359c4a1006200f4a44903b0706235c42786b309724032359c4a1090e0b7c81b84cf1da519f60908eaa8cc718042ff85032f95173e2b290328b4313fc7a697d08a7b5f6c38f890d12ca3e1a253c4b90b120ba222cc4a31f2110fe9d0848687170e2c75a82bd1ee90e2e15c82b71db90cbe2518486806300c482a4299909e235cabe40d19002180410c82250ff617fc7308bad0d663a32018c03101a240bc1758f7f041e3c44add82e71f79034606882eb1efe0a64803865d11e213f41258f1111ee236c197811f18c6025214cc03105d623ec7bf40d180620bac7bf84a101a241441758f7f05323b9c254838a8533128401882eb0f4a3dfa018c2eb1efe4074018829920a2128c2539007144e3b9a14cc2eb1efe35c480e803109420bac7bf82991dce129428c90068533407401884a105d63dfc302860300924d5c0909391200e5f0402d8fa30cfa123c427829880630bac7bf80311dce116442788d70a7a4d5c803843f1e2200f41c1453d80623b9c1758f7f0a7a3e8c024905105663fac00093528a7b0bac7bf80311dce012403584cd2721116602486050c061224243805b20a2133c9c8443f80623b9c1758f7f0c0a180c08d8c63012a10fc46b884f0912121c02d893120a110fe020865d08e900c61758f7f0c0a180c030848911ce23dc0188f11087e092c107902e887f0bac7bf80311e223d8c80340318c0a180c0308489109e235c1758f7f00620e0c1c5d3fd200d0e0e32e95ee85bf18143018061094a1222125c4fd2fa5085e38b824a835302341ab94ed0351016602c897e83072f9c3a58b16818303041ec916a81833024622400f8242047c00780c102df2cd47a240c180aa03047cc9345001e0ec408f825d00ea2f9c4bd8183022e4ff43d4941d0a6216844be816f27b601cc5ad82a7150e5712007c0c1023e01d40148055099650740078321268a513c65f82de801f00a41d8825d023e01542658fb500ea03044bd87b10f561e8c18a8be7042e0c042e78383001e4d6ca36901e842f1d3cb9b853c81830154060416f93ce05ba060c43f023e00a419080c109962b5412e811f087e0c5414e820d00a6221a0b7caf9057a198a060c43f062a0a7c14e825d023e045c1d8802906421164c0a9053093a0304409939302de262c106416f803210fc18a829f053a116424e825d023e045c0148321302a03041c580750df205bc10b8d848df3116421f811f00520c841258ad488b3047c21f802900ea1b5419083b1090a116416f8cbf15ad1b5608f96ea88b34ff464d443f823e01d401483b10daa1164b88843f1bba1b6cbac443f887e61047548ed088b3047c1d88a21087e08cc22c46d587625cecba1800f14423b4421f46c998720f4c6fc46638cc650e2363d3c50c7e4f14545858e8d5f0954bc142c1a6e60b020d7c08d049e24dc49c887f032a06bc10f83568d2f1ffc575422784aa089a348d5210d22037a34ad24d03f2468a18bc31712891a1e34a8686823304640e3469585560ae49464317862e0aac15c913a8d0f496c1599206862f44c4159911e800f0c5c0034671862e2922329c31721d5193618b8ec48c670c5c74c40bb862e02ea317c317133d150e18b854282930c5c0a4462b862e372230cc3170d0d184e18b8c888c1b0c5c39c42db862e0b6a304c31710c1181e18b86528bfb0c5c3df4351862e) (ReplayFast.packedGroup 6 0x2e15a8f18800b001446b884f121a5f2401640058c02180c00597c90ab200140838f3f2baa3cda005c90f11ca002c016c32f0cc600ac016803b09a215d478c403b80123cec2df8f9a805b0b7c0838eae8017243c472866305be00ac016800b1dba3ae433384cb00731eaca24400b808200b448788e50cc60024266800b1a223e6a005c4cd0cc600246888f9f2baa08ca004c05b026600f430085ff04d21424004800b03f217d4493892b121a2374be489870076128401c901901a640ea005c1a90072041c7958521097260541488f191d5e0ad479d859303d1002602d81330a12041c015816100123cec79f89870406235a004c05b0266142401e86050c02086411182250c0617fc0fc85f5124e24bc495884f10f2219446e82df1e7a00ec310848f0012002c067815702a20434434887f06b254fa148c4cd035200e429085932c3d09a60838f370266016c015856720665f2448988dd130e4112119c02b05be198c76c84d11f2d080e42782df0cc63abc2688f1882c304cc32b805b007a128c21f847280730a44083805b005600e42b382028073041c02d8133007a00e40b041a98c0217fc11981a91c7a04cc02d8e610a120d8413441a98c0217fc159823319b2181473e805b0a6206a473043618c0217fc30282331cfa148409984a10c0217fc3018e872022129476c8599292109a630085ff04660a447304233856617fc119838306c209a46604383805217fc1348b9c86c3031c02d42338c0a17fc1348e530bfe09a473482b3198208cc37c960527ce0d82119c5ff04d20acc66084ef0a420d84ab786030bfe396c57a802b0df21d949bd82330b210d86083805b1e7e07e482242b3820e0832155c719070d0a46099805b09fe142481242698266016c28585092089080e30085ff204a3cbcbe69020835303245d64133805615c409941619e7e40ac1c19044826704cc80141538aea3c9a099c2ef00b5041e2ba802a80c3121c0308edc81334f9401540698e5604cc825405b8056016c2ba8ee880b700ac02d88d7121a5f242b38f0080b7011477c80411e0a575478640458ae200aa018c6010bfe010432e85072ea500b6251843f0c5900ae0158045005a00c42b28f00806300ac02280691dd200c4786860100b50116016947f27fa15940838153008a40dc15d8f68808b026402297f5208102667bd82bb20990116018871f005a18043018099008a3dd47b295c70b8a3d7a0a9c107005a1594034947f006218043018f3f1e763ccc79b871f008a571c79785c51e55041e016856500d200c430085ff020e3abc79f8f331e6e046cbed87e1008a24440b08f2e820f00b49fe81070236054c016856527fa00c430085ff1ed23dec7b797db0fc201144888f6502c324a432581ef0bed054e08d802d0aca130c01881612076054c819416186d200fc30086b3052207bc0cd941882a7046c016856500a200c402280992fc2408204cc6010131041e01680310c025fac7718eb51db202664da8dbe80d315cc01640618c0a180cbe1402d805a16840188061006e157c034810703525f9481584fb0131041e030802d006e157c2d08069009a411401c97e12049026601886612736237449586010bfe1f942f9406980c200b401b803100d202642e79367121a054cbed855f006218143008107035240ec2538589205613ecbf784e518523ee435e97ec820f41148198039094e409204cc061005a00dc2af80310cc201e42d0887311ae26149cd84750942129404c810702a6080c8229041007209a425f81612049080e0168061006e01e42d08031035213ec8268033205609a40b0c0a12b81054e018901103524062083c0311ede06a47bd409986d202440a9406980623cdc0d48f3e80c3168401580310c0217fc77c90031ff21f84030892700d101860158ef90062400c7fc87e10b4218042ff806100d351442fb4061a00600ac77c85a1125a25a40308c630e050186018890d2fb63fd442790031ff201147f8802d1e4e01842538fec80c3181430180612bfa12242478fff094219d4313898d0d8a0da43c68d551eb100b62d0802b006200b477c90031ff23b1c02286fd1fe1011628097c4805b17742d08019005a411476c80451e6e318c7b780430072409405a81b30402080c0b083fa808b41142d0804100721bf4812402d8bba00c4034804103523b8c018804103521684016904d099e34447cf8a231fce0aac78f8f7a805b011401880410352006422c9019099a01b404c819b037207340e484431fce00b41b0853d024a40ec08380d30e0d01a62ee85a100d219f438580430d62318c75784cd0f1e5f0479282b31e311c2e01881a908b23cfc7718ffd203119f6018904d0cfa010c0d440698b42177403493c10d6300c47bd8f151d6a1ac47678eef124e01b47a3884f0cc63d7a034c031008606a479f80691dc51c1e27d902a8cfb3cec6318f748bbb00c40158f0d1e0a141c6df855f00825f7a2d0c5a1023e00ac33e45a1805616842ee470385d63d620d4c6610351168601b85a08d63141cbeb45dd823e3be22e7c4a505be4e8450f45a1823e157e018866100563c3478281a98a0e2df4beb40d19db2141c771405ba71224344b2889e8073092c47a949c805700c401c865b00b600f428597d52736237449580d1206600c401c802b00b600f432d850b27360bb446e892b01a2))) (q (ReplayFast.packedGroup 6 0x22cb15427799863304bca893912b642947be86a704df16b46554233846609a66608247064d092e1ec8225178908fe1ec8bc4844b32ac11281db83b616ac66042259956330c351878d044a32ac66186a300ea2d3c1f083e7191a31fc047854f198208cc4bc889d05060b12119c91b0b2632f2112c075169e32ac66186b9011e434c1128c7f276e2062112cf132f3e331a0edc075169e07ec66181db079e31fa0fdc257061e38bc63941db9e26331c4178075169e560c49c895b0d4642920e3c44d0b4a33141df83cb191a31fc3c48abb18f1071652c885a835311f49b9418983120084bb04189950a60320b3cbed0db62fca09ed71d05c22642020c5ab0b5e15042cc80410376073412d87190e261c5c01489f3023a07ec027813d0a52186424e81a913f226ec9fc413d80521c4c38c85af0b3227cc0fd85ab0a82096c02081bb088607140e6800b027a2d6c29589bb09aa271c27b835103b628c44b9413d8e261c6402081cd038a06ec2d585af0a8200a44f9813d04b6047402795a70e2e08d408081cd062a0f9c1f0833914d6266209eca6502ce1494080813d0d11059e12d84430a5626ec293404184b616ac38c8713001600a402085af02d216642a081c71f8650c451c9781031207ec05094c502ce14ac3ee86c70b9a48e49bd8fde83f701440fd41c78052071a0b3d3b1039d01062d7802902ce09dc2cc8ad3298a18d402080a082cf16ac2a081670e321c4c0058599044628c451c852b13761b1a111c0291431080e13e964c82bf4f6c4ee41538b621baa005c5a902be0a2c101802902a6086481e87a70f6e1ebc0e38841003216b42d88103025227d4257840d04460c3c9b9800b0235088e14595a7062a10f45059771067247340c789e08433014426197e101b216a405782cc840700a40a988410e2e080c0288571098603642d481330f71080e01481c713e60284640820321120c52101c30f0e2e08643ad8029038e02844f9810f02be0a2c0a985ad0405086601489f3108200ac0e380a081ff14ac9b980fe82bf1c5c3b1815f02a6210401480190ea616b42d485410b62103404f89f301b200ac02880a082bf16b42d488410052036c4f983e902a600642a089f5081a0c5406c815f26e601443d787a7095e48e42934203831e5df20f9c8310d5d06a60d484b90e2620ec01489f301b604542a085292a3607cc5088311101e162c30c41f39076546c18781e9ab4626620d4c4b9107653149a2844906fe1d943394161934247f20a9c1530052040a0a9c02913e61c5c2d685a90a8214a42cb82e9298a00a44fa82771082054c30c849d0c6a18fc32093870142036cbb881a902c228442018a7682c300a405087af07622104151828b239a05820d4c7af0b2e11440ed4161942229dcb8e93b505d627548fe8ac909fa0c4a0abc713070d054e407877d0c3104ce40b840d0a810496033852a82370e1c3e78526820f5b5c3ce40df9af217bc8b48bb281a720bc04583d909e503467838318813b14ec010409986e2184c7ee40698c3e09ba030c58b0ad9016e5e88bc107962eea022c2ff05a500f63b280451076546c01e976f2b4900f6022883b2a3607cc52d98350e6a09fca9080df007a1d6c030854d04b60fe402d406186e2016e1aa83ac808b0c7401ec73504be20fc22b950f06e2549419f403b85e6135c4d2403786025a5a018d51b06210016002885e805b01cc153402b94b2138a005c315013a0fba004c60d23990016002800b09761a0c01586670d6a1c5c005400580160014004947f1fda40640168f5f01323cac0189010805b001480880050056046c002800b20320024a3f8fed0a0e00ac51688d7121a5f24083400b800a002c80a803b00d20aec7af400b801600ec0168037056e3f8a01bc02d057600ea016c02d006e00ec034802b1eea3da403085751e2900de0228fff007601a401b400b807601a400580451ffe00de15d8f58801700ac2ba800b20823cec01b8567206d00de01d80372f92244c46e95d52099002e0158575007600b401e8061001500f601d84a900d23da481d803d05c24084add8fb0807701a4015803b00b6034c75a80d10aea3abc51688d7121a5f242b38ed281a70564004405b800a00240698ec100b63f5a069c06901a60e2a083c5751e55034e0698069000a041c15c8f5e8237159c806410780b60022069c0050012405402d8edc807701a400280090056034c2b88fed1eb2046c01d81cd1fa60ae47ff40d3805615c476340318fce00c2034c02b0d860022030d7cf1309016e08d8756808312c49c3403b897a01b4b6f400b80561804301898511ae24342ac8069024a3c8411f8397001500160158567007601140028009005618042ff8ff50946129481b8ed309a2046c81d8f930cc623a4473892b11ee092c81089b103de40cc28385f480770014022802d1fea0024015803b204240ec01e86c31ed100f627e824b11ea3bda01dc005005a002405a803b272e3b4a01dc005008a00b47fa8009041e3da414c82de80731eac510402d8ace00aa002c045000a00ac0a9800500121814be48915121e21e447286631f1600ec01c802d1ffe046cafe8ec68077128426584cd00c100b63318f8b0c0a180c01c8fff005a57f433c819b1d8e123c0e697c111d63f4c1ae8f58807300ac3338038805b198c7c580090c0a3ffcafe857d1d8d) (q (ReplayFast.packedGroup 6 0xbac115812f012a49642e2824b2496145428085bd2cee23e44958fca825f01f425980510a3204bc08f8faf255104be2e2856500fa0bac11584b3270e19442b9851908fa092c28a812f212629448d0422b8966014428c811f1f5e0b94909412f8a0204ba0dfc0bf0fa657fa03ec22b047e12cc28c8573006a085c2b285710b8a092c28a8247048609a404a812d03f200148ae826f014e16f42bf8aef1c460bb443181bf213601f4067426f85da492a134c47d0cb604bc1768f852341090e28c847d0cbe090c895812f2269090e28c824320de0aec8c842438cbe11f4097824322f904be3f0871f0d7e16f4b3b88f926ce254c489892b129e1b142ae85570be617e436f8773025e09344384247806a48b423082ed160e49548d2909524b24914096871f0d7e029cafa88f91226156c2bd94c5240609cca51422b8aca12cc28c822b23060bb4926422b896614642b28247045617141769242845712cc2b885650ae608fc28c82170456091c05386bf0cb200d417692530d2a1f84125851509d223f447c936710ca24ac4a780cf0bf60414307854b0e0a1b7a125c4b313561502123c51905d644b211fc4b30a32085c11f847d1482140428682430b8a44aa121c69305765edc2909066847f12cc28c847d042e2904897850505da171492242339f3a18d4adc422ba49e0bb48c241fba676060a0f6cac307f1079e10685030009076e8e982ef22220bac8cd81db01660b948dc41db85de079c88841838f6a001207ec1830762137438b80fd276e500c05083a5162e35f478440fd83060dcc106818306660dd41b983b109ba1c5c0c2804f1ec64efc18a86370dee03f453b830b1fde0e9414e89a71e1202d4bac873b14c2302a0c1c3b1030600a4631828b0d860e120c1d34107621374b75818283a320dc4148f1a838f071ca1b8fc8838f00643564185aee25dbc1d8984d162d04e612e95250032399c5b9820c80b305fc127808d03d9001609c822b03a2076c0148b4f00b22f140028cbd02fe32ac13493a3038e330209cc059178a08ac0ed8029169e022c3c681390a72076a02cc1d103f6330413f81db005207ec115878d04661aa46558139045608cc35086990d52076c1878c73005207ec6608b4f03a2001465e8773142601ec15a8d0b191a0614ac08059117e22e437786ed123a25bc3bb94dd09161f0a119c1db00522d3c0fd8cc104ae08ac0e880052dc632f20fdc1db00522d3c1158005197a1dcc29c8cab0d52023c1138c9f061e31cc0fd8cbb044b11fc80541fb8a66076e115878d1efa330c0e88005197a1dcc575897712f225d449d88d312b6076c64f81fb169e59fcbca8bc5198208942968cdb197507ee66181d10456001465e87730f1a3df4575897911a6076c02a8c9e83b707443b6824104de2d3a0e8c1d1193e08ac0fd8cab03b608fc11541fb83f616bc5e241fb87b208aa0e8c3d50455071e2998cba800b08ac0028c9f03a20f5c0e38bc483a308ac0e88cc1000a5db464f41d18456001464f82471956167c5e281d100520d2c5a741d1800a327c115859f178a0f5c4188251089e091c6558113198500160028c8d048e32ac11581d1169e00a403a8cc304962f14351823312f2227404882c505860a549e3828318fd074611581d103f633042cf823e83f7091c11581d1049607ec65541d1848e32ac11585931982095c19381fb198500161238cab045600145e28075169e07441218c9f061e1aa42a7808f078631cc66082970a660b0c65d889527ae5eaa121c247000a2f14115859f077e5db466041d1848e00145e2822b0eea32ac66182250d46327c2cf83bf20023302002c22b0eea32ac1e2800519861a8c1548aeb169e25e44698241193e09dc655822b078a001466187750d462bac121896e800b08ac0be844100522d3c17b824f0ba221ec18f93d705221fe44188825193e331c1878c7301ce0be400282c7059207442088c96852308ac0148b4f0d52471a134c22b0c1e20bca788269169e00a466141398a5e04e2123c2470b462f12123c59b1982091c5a780d30455091e1158029198601d45e2878d048e14ec6609039126e25c414c894a848f01d45e2822b12be24ec81c853b198108ae1238b4f045609be03a8bc4845708ac1d882b304de09fea5b8c9e84df0b3466182b3045633141f18c8d02fa0ec4a82826e84ef0c34639424784560ec415982cd198620cc66288c104fe327a115c2d30aa62f1415982cd19863314115830d052231ca115cb4f05660b346618553178a08ac646817d10660f0434e422b998a0b4c3bf8277075a08ac0bc82b3059a330c3078553178a091cae1893710fe0b7c639830d169e022c537872718fd0b7e15982cd19863314148c90704dd09de169829105660b34661860f0aa62f1412395c31272065449b887f05a633143bf8833142a022ca808d2b27720424639821f1976030c380829f14de31fc13b8cc72f2e0e3c17e84e10cd61ada169c553178a0acc6c08c9e859b331416682df056600a45a7825705a6186c32287f9198e0c3c63980e7268e219ca8793d7297a325a169c2df00522d3c49c819505a6043216fc029169e023c0458cab0b6e2f12169c0e7061e31ca166c2b3193e394438b8c9f198a10bc2138cc70eba31fa159ccc50b52330214cccc507b21c147be8696852301545a7427f87620fb41f18bc5191a) (ReplayFast.packedGroup 6 0x1b0c4f993bf0c6a0a9c9c5831502b603f217bc8371c390bd6335803327fa352213fc01904fd0b2e16586ea817b147405e41a18eb60682022c0b700890b4611a82d0859b08d416642f380aa490211bc235046d0b6e11a82da85c311343a041d58bce075216fc68711010b5e19883a885a706dc375427b8a3a26520adc27b02b50b461148608859b08a430342b38b5601d42a542a98ca60a8a14ec07507ed0a660638b9f0db22e8a148c0cb019a2d4a13fc91f0eaa3bfa13bc30105b21f241c3426f90525a7a134d6ed21e9092ebd997b880ff20a4ac1406d80da092c60d406d80fe311c0368423181d01b61348bd700fe311c02a8439000a277c03682d1311e53544f9833a80db0084620807f188e01b46218055167a10e400286d92c36170421a94f717da5e847e842698042310403f8c4700da310c02a8b3d0db21ba43c8842330d20b1c607961b0b81008601085a71855008603f8c47004210bc60d402180fe311c0368c4300420ec42d48593188a30f43b986d9080900860108b3d00da310c03f8c4704c20014bd686d9018e21ba130c84910a90086250824b0042306a125c07f085e311a123c42d000901febb7807e844b35f43f94221a7ee460203fc07f17da543c20d8c0e83cb20fcc118d6d0fd901fe5f68427183501b603f806d17da106c2198c0f000a037e35d8029007a370a03fcc4700da10d45f6406daede01b403f8c4708a2108c60780df02e654ba06fcc4708720012036c0df188a01b4620807f108e00a459e8855000a0c3c063877917ad037e0368c4100fe00a459e97a107d21d8c00281c7061e311c0638bd71052039c0f2406d8a7201fcc238c2b188a1aa4014802700fe0c3c5eb8593187a0894036407f80fe310460d80df188a5d64bb640df80fe1c5c60d80df076236144be877f0ec63c2206fd4b7188101fe0148b3d1836095406f8c452eb2575c468886d00fd037e0148533187614e406f8c1b167a03a461580270f3e52ec43387f91206147c23f859d1879037e38b83b10b3a30f40a980290c22311c2d98c2b013e009c0508533298a30ec23f90ed0fce43a203fc53918561e7c036c5331875012e025802900da14e4a8b406d809600a429c803f0b5615cc013821880971c4c01a802902a6092c9fe822126ae012c264847b013e4e4403f86370392019c2f184250a821c6411b806d048e1dbc99f920b205a037c113831a84434ff4125803f0052054c26182612eb2009c1104261a7fa130c2a081330ae6159401f8713006a28e429581bf15ad092e2b98565006a054c125830f27fa04cc2619711164257b439485b8849700fc01493570992289c1878f9d00fe272431b82d715b1091e26395b71aea15044e486370cda2b3c0364153898604cc0a9857114b216a401f85190ae600d4bc9835b0712083410c8d4d000a03c45fd808105da39c2018c31d107e5484b80820d14b600c418542438ed205cc151423f815e02c43384233a7c63f1c5f983cb18d506be17a886682232f441e48ca681771bdc37986f51e825aea028c1af2b0500be0888235246608541f0857d08a611441ce839f072e02ec581844307b60ec402a82490e261c5c4d48705070e08cc250852f0b2a13e408e89f301b64aa4017805127a207bc40981e100ca1d6407c867527f211cc3ed87f311ba1d0c49585fb151e21641bb823f1736281459e423f8116095caad8c3c8467110c11a89a916060f8411985330d9a0474013805101f108ce1f083e307b6410c2dc8d5d25523a7c3f9818f239a353a088c451073a04445ad841f14b6036a05dc2fd017629aa092c1252062496a092c2eb1535020e04191f080db01b4092422b85fa092210cc20d287a001210bcd69110635ea0fcc11f0205079e9ed8261300e4f74102412ba7de30ac7138e291bd63884095817f0ee6101c466874312325ab42bc41a1907251520cec7b10f46046a099c4c5301a1c5c2628669071a085c23d80150cfe3ed412483350266054627b85cd0fa63d42099c5a9310104be53a814d186d033e52a91b0814f285c998403f898600fa004c34300120d6a04bc453109501f6853901b148500fe2b995e3306a014401a811f0432047406c826104b604ccb294035896615c428c807d0ae6085c01a93870ca2029c04b80cf007e47c48d482bb210500fe01f925714a2426201fc03f033a4cc415d90fe819f441c92f82bb2669029e259807d014e164ca62821704661464b8e40a7896600d487984b300fa14642b29251042e4cb401489b9057643ea01ac5730aca01f40978035230e47ac0fc85c503ce4c7201ac07d0966146410b8035298a08ccb8e40358966085c2b9812f00fa14642b8857b012e054401a918f057641b201ac5710966146403e8565025e15cc10b857b012e054401a85990b2606842e2823f014e140c2de8243012a08ac09681f922ba15fc7118c3f10c6023406742438b7a140c053871f0aae244447b84e70a2a150211fc2bb26450686841910706d204b438f83491449054601a8b072266496c8d4909924be07e4096871f0ab62454487891110f2219442988f7125228940a881a1047e1714924423f814e140c2de8f6d019e139c2fc85f50c4a02343a298430d5508ae8c9809503f2001428185c5264d04be03e84b30a32495c10b933105760ae487f878f25c501f604b84b30a3215c42b2857300fa))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc2b880ce807701d408f809d0b52001cb7583f8800f09ac090811f01ea14ec2d4980d000e027429a8075005218742c981890ad2159423b8fc103f600ec8ad8b2708ce04aa0fdc97b0d160c620c4c11f024214ec2d4980d013a14d403a802903125d646ee897b149a1b6c3458a7b0a320c4c19097428313047c090853b0b52603404e853500522c649ba832103f60624345803b0a325cfc23387f3140507ee2ba857103f5062603a811f0242164c29d85a9301a027429a802900761464593915b0af2119c0a583788077047c05240078242047c29d809d0a6a01d40c483050dfe1bec1808007287e2044404866f051e00ec00984b48077146434d866f27ca0a3c585801506325aec0fd40078b52047c090803b006a15cc29d85190602062404e8075000e2c64189cb1f149900ee090811f060214ec0c4809d0a6a01d401d8579150216a4003831306335d644768a4c800f14ec04e812100ea001a01dc5a900ea027429d811f0242062401d83010a6a0c4cbac8a4d11aa23b2189c11f163100ee408881726ba0fe4339837d0075001e00383f8861b05a40c242f98166434418a8de908a60e1a17bc39708a2114c36042f5805233942168e1a8593328c0a68d44858b44e4939850b24d50b0e0f891248573098c2b542ab84960d9401342638f6e200c9fa826282231b44246405b9dc2016c1e881108553047c99d429b8202482214bc82f2c321e5a143c00107f10a1606d817a84871b9c121427d81d20eda13bd5210731090e416870c847f0f6c15442378902257caba42358bd64d32112c8290bd62a620ddd0232dbe08fcaa041638b7200d480440dd81ba1f3451f411d82c6326457940b7816e02fc2954041837604741f3804126a60f841f6830f108e0994340859904690476020826500ea06ec08e40418b5e01d4a66804082534a4c1719156808301d4094804101b504a62d5822507c20fb41f38243051a166431a85af002612741878017108e0a3431c86350f160bd41468639067a18dc6bb869b27fa01d43d489f5025208dc53f8409086d08961f3822504870c3c1f082650b32211c1f681bb0d0208d623686770475089e21a8ce08437152c4fa82aa842711443064211818a50ca102d35d140d0806177916483f708340fd412b825600120f8cf2305720adc83541dd9456463a0d8d88f018a53520d7c7690fdd064ea0980c52a5d063615e82b50729060601485a72a2d053ea0193b701560282011c3d50d4a008c22787ff2bb904ee08393f4827303149fa410784be07843d080c50411040e0a5980680370e643e6881d0de6006a07ec91d10da160c10f8213021503b67488e4c80bb3c5c02e40c5820605cc10081390956064c02a8a7c80bb41a422590fe806305a412d952f0061010e13e861480630f741d885ab00ea03f4018804300ba23344b894b716ea1aa40f8405da77610545bd4043806203f41ee83b10b56010c3ba8226808752dc20a8d88806303f41ee83e7076201d40218031011e2dc2018c0750b561dd40478b870d520174417937d1faa2d64109896f11720e5414a8a6d02d201d4018883b036260aca908a5b041a2b34508404381fa0f7400083e7076205a42d5825b00ea010c5c38d910d521dd406282c31136225444c886d117225d408496f30f36041c061831f0e865ba459640c581fa0f9c2d583dd008636443548dc500ea2e1c1d8816904b60a540628323030206bc508820503b903162d5804307ce0f746c88abd158201d45c380ed02760114250860b05360ec407e86a9018a0634000834302d207bc0cd82110d7a224443c814f0105084657881ca83bb12840ee42058ca6191c696413b8b56010c1f383dd1b220a5c67d80fd0d52371403a8b8709420ec40b4825b0e360c9409d865303bb182c0e690c28277040409d8e08818b031414281091eaa0b120d7c8bf10da06ba0c6c6a9050e0b1444d8899119225d4b2786610f3504ee19287c1027606340d7c1090186125a0c6c86910ce225c46182c505ba0ffa09dc21b04223bcc7bc93b881db16ac1f3804307ba364403a8295142208d407e86a90eea2e1c00083b102d2096c0768aeb1faa1e6c0838e1310461d0c0d8820509b20a8cad3834081db25dc4bc886d113a04ec084404381fa0f741f383b100ea20bc0d78b7716e226b4354877500ba3f549be8b5912ee25bc4bc8213119222e444e8ef3072a593c2568181058a0c9414a829b0cca010c23e8f07170611fc5c2818d01da28440b48a5a81db12841f5834304b607bc0cd862f05b203b4bd88873029e0be20d7c2030196153c6c740fd87ba0fac1f383b102d216ac03a830d1c2a2e246ca8dc701fa023c0d782c9032a090c49c82952b06570c41182f71c3260aca9081b114b6077413b830a85932e2408480cb1c09090e2d58e1500ea2e244348195117624e4ac187f705ee0e4418f8242835f33f47648a0101ce0b240d7430d876252dc20a8de083030c8c0c08ef285f305a400082f908d607341758a9c85f3469c25481cd20e1096639a8652812b096404a834f239109661a6836714f103f612c82571711036605793fd000202845de82bd20da0b9482f40af85165dbc7b18029009e036405780b503ae27cc7d7828b0002137463186c3277e284431a82a7271603f43218b0881fb0a2c000802918c6013c06c80af03ae13747d78a110da6) (ReplayFast.packedGroup 6 0x4547258e2714061794065918b0272623c2118dce81f7035c71f8cb5020a392ca8784211b9d035e07d8df50246035c7258115196a1f2c21481af1aa503ee06b80fb1c95035e09381230b2638ec06b85a9020604ec6fa4103986a3924412817f07ae040c0fb40d781ae431c6fa41278b56048a06bc0d7024709e408b40fb8f964fca06bc7db013a2e541af8e2701b6280c557918a81ab16b452e40a3818a06ca04dc2fd0b1a0be2006c00d01464e7406a405b9daa016a035c4cd0089012609181c303920f94024802902624edc9c8842500ce01ac2a8809a80d700a40358551142101ae16882a2808f46fc88c82e723e10116111806b024606040148551008e035ca22809b0d02072402282cd1db612da022c68103160e9c02294110582150204dcbdb03464edc00e80670c6e0e9c16c8a10808f049c111812b00921a040918551062a0bfc023809b01f612da095c1230386049c111812b0d02048c2a8809b01f60b2a095c123038604c4091855100d600a45ed93b700ce0a8c50882d1059503ee1dc82d1070101ae03580eb005203ec03582fd1392580a07dc3e50d01026e50d8123039204ac0c085410dea048c0148019013606e40a2813701f505162958b5b163228ccaff412b825604de02480a4825700a4bbb41278b62048e014809e8243006454994c92045047e0648cec820b041408bc007172904162f481ef0fb604141af8a0301b6462a07bc0cf2d8903d6b0796c0819f03d41ea81171c8a03dc014807901ea033c3b88939032a0424065853681ef03d45268d8d03160ec47e1842d01ed045e2d58a4c81ef0f5465b40f5949a16ac5268d8d0762045c07a94c502ee028428c85c32e2103d60148b7f1be6095c1de8df7022e186c49c8195126a23fc4448937123237bc6c68a4d228e03d429b86f501ee327451880790196080a07bc77304ae03242f6905d02160af4070821d043e1e5429581ff0b06134c09680f70a1d045e2cc8a4c82271c5ca1340f59bda00a45bf80e904ae062c1d8861b1fee24e403c81951f86188c08540cf87aa2e5a044c5f1231501d609396b709524bc2039c0e701d2340202dc22f03b60d8c1a6921a80ab44844b1402d9e9234ea007c27b1521001e00787f3001e1d6c0168055000e01d4014805b00e614c40448a3505c2233c4ad80cf296e2b9a067c05b00aa001c01480f48113044c0448029005a033c00384271af5044e044805b00e614c40168055019e001c03a80290db6109c69b81128113016ca5b802c80b700b40078055019e01d40c2805a80e701cc003802d00aa01d401494b7025603d40368e25011239aa02dc42d00b500b602a800700ea048461180cf005a0b240148e131c022c3c36d8145000e015409080291c26380436d802d161e01d40678d45157e045c0918137281205d2016c02900aa001c0908e13019e3514007802d00ea061408f8e010db61b848ad898902a24d74aff8a3d224e14240bac2832265051608f911a824301d4090806d02ea01d402a8121001e033c0168145030a047c8ad898902a24d7461095ff0bbe28f20a2c14517d105d603a80550242033c5f486e1028b10cc5e0412180aa0484067817518f6094c69e85ed028905d60148055019e04846a38253001e00b403a8185023e34f48ad81511312350caff84d30bbe278c5fa89230fd5054602a80cf03423b5a0a2c02900aa033c6a386db01ba610c69f85310d4e34ea094c2ef02510486007977100aa00a40908e19000e5b1c03a80cf0466051401681511c1e28144fd87230e86052c0fa415180aa00a40ba811704ba01d40678233032e204c70183f902a105d602a80292b1d04860078055019e01d40e981210122094cae1893710fe20cc02a83271f1e06b40a586e1194d0486129800f00aa033c03a81d303b214c40908e0502ea37ea090c055019e01d409041d980aa033c03a8deb02430fe409041d3830a10cc02d414584a601540678075005205141f983b303b2074c090d5c31272256c01681210db6435438482b5023e0aa41628a291631076670c81d91b25074e17d8e04828b5dc4007c00f028a015406780751b0905160a2800f00aa283a0c4ca3f03be158a0a2c00f00aa033c0038d3d296e357a089c2171a89003e01681450226003c0c44145823e0624039802d000e04844c4820d0b5a1edc2cb856926ba15041748515037e05120c4c055019e28fa039c0cf00e50546016811f0552504458c412b805a044e08f915a81eb39a4a5b8e02819f5dbc06740dd8db642e2067c0cf0daa001c02a8b0c819f015406786d5087201d400396bf005210bc65286d9000a26cc4e586e7127232844ad85310e8e3272067c6d500ea015417a80cf17a6360465440cf8daa015403a80072d7e00a431e861b1272256c21680cf1bf211e43a340cf805214c47068479308502fe869910320d60004176909680e7015476b402d8986033c02a800700ea00b40b1829c805b033c2b98035007e01540038541005a5d8416d84af15960372016c0cf07be033c01a8055000e150403a802902460c54bb0937305b612bc291840b005a1d3c05f8150805b01cc016863508f6165c0e940cf8266146401f81212e22015418a82fd15ad0226089824080771464b884007813a0c5401d800700ea047c090809d0b520fe4000853b301a14d40148089024a4dd47c08ae91312)) (q (ReplayFast.packedGroup 6 0x37ac389811f005a37e406581270dba41b40579098805b045464e80df005a07b40ea87cb1be1049e14082af2e3a04f49ba8a16823f37ac85582bf0dba050c0c38df881eb0ec414a948d057e33dc14082fd160500ee003801b16fe01ec2998ded01d2048c2d58c19011604344348897013e03d42428d3b0e2e00ec14a8283057d00ee01d80a081eb001c00d8b7f00f614cc6f680e9024616ac60c808b021a219c4908deb013e03d408a8df90dba032c86a906d0016033a07acb7f011637ac64e80c901be37e406d919c81bf21143b4886b1b8637c48fc8f311b8101ee03d80df076216c42a880ce80f7037c00d800701ea2dfc6f9807b18320614045811e81eb037c1d884dd01ea001c0938cb3169a02b441482350009049e21c80f5800e037c04f80f516762f0c0638127075610846064127876242a40058717061e053c0f840f581be0ec41e680f5075642a46ab877f0e2e2a8a07ac0df079a0f6407a8d2f1ba6374438b879881eb037c1e680f507b2211c1d881271c9a1dfc0a8412787621da40e38421196d03d62108c7c81bf006c00380f516fe37cc09180df1832022c07e8df72ee2047e6fc8829046a37aa06fc01b01ea001c5bf81231be6037c0ba85b107ba37dc2cc8def2ab61d0c3f98ad081eb037c07a804102e903d608f80df000e13740d884dd0b720c3c423846904be1c4c07a858919a23ab4306820b08de14a491740f5832e1e24234825f1cca111452d820d005e150a06fc0f501be047e1f1800b1632211c187871310b6251c201876081eb03d400380df01e630cc5c9808b1966027c063811f07b642ca08fccb30866354207ac0df01ea32dc0798007169a095c0568bc301fb15bc81c40f5800e037c07a80fd08662d8a07ec007075610845bc40f581ea031c12680df108e03f40458c372c9a24e40ca9503061e2f5207ec439018e093410181091c9a0654219893914ea1854435823881eb037c079c0410aa1037e00d8df3193a01ec06f8195127216c41de8fba81bf006c64e800701be01e403d8df316fe37ac0648ab3043a16c41de93af029603d41ee80f281eb01eca188a4f01ea03ca06fc00701be2dfa03dc007003632745bf8c19011601ec06fd05d1bd501ee00d8c19193a37cc0038b7f10d2065443f89392a7a40e46fc8df70e2e1e642da8d3a8037001c226813900f60ec406f812702aa006c5c98c331966022c0978195119e113c21483bd07be354200dc44d000e037c093815500f60ec4299812d003604ac08f8195119e575c1da83df01f9047e003811f015a4ee4656411f823e417200dc44d01be01ec098877f07be006c0ae413180f6049c226976f07f104b600380df085a2d32093c5ab00f60f7406f813902fe32ca06fc1270b5604e403d83dd1aa204b472380df08263732096c5ab07ba10ac6a841278272049c7128139024e01ec226812d07f23544bb8842b1c8d04b609c8127000e2e4c619808b0a2e01ec1d883df1c8a575c468886d01960422093c0070a6604542d480fd1062049a095c007004e387c45b8e2a80f704e4226800700f61e3441880cf025a05d40958115024f10bc093412b800e2e4c28b8c33066e022c095863a825b04e40968131085a32ca098c533132504be659905d1c4904b6226807b0f1a033c09c800702aa575c468886d025a2e4c6198f89196504b603d844d0f1a033c00381552bae234443685330e2e04b40138b8d2772387a096c007013e036c2bb915b0a320b0a08fc11f011630b203dc139000e01ec5cb85a9172501ee09c825500f605d40968e4518665dc41e9808b1c8e61f44158130825b01ec0ba8533022a16a407ec44d019e05da03dc07b0272113407e812d019e391465b853302ee1c4c40e84171ba104b603d8139108204b438b87b90b521302096c5a9085232ca07ec44d0b62033c07e407b82721134003877f019e04bc0ba812d00f603f6722818104ce03f4714412d82ea2e4c0c08267171a03f60da857322b501ee418812f02ea11343bf80cf0f121dbc09c8255028a575c28a8533119a23447128adb15ba38e4659891912e221b4064905d0d5e021403d821f01c605b40ed879d01fa1614096885112cd05b60b6817f885235420bac18b02e905164c9812f800e04bc3bf844d019e1e242dc853302ee20c4093876f02fe2cec5c88145080d05fe12a81452bb105de0038b971c9a50d445b8e32828b1d0c761412f889a1dfc06787890b72203c3b7811502aa50dc28d87430aea57640ed812f196d04e6a5b8139089a5dc40674139827205140c594b7076205d60358fc2828b11340a2844d10821dfca5b83b1090a054638b8ebc8273001c41b8127086211340a8813917860f4c4f4902c82a311340a2c0cf296d04e609c800b000e20dc0938431089a05440a283c728ae31f419881aa82a30ec40b4806b138505161dd8c8a8273002c0038837024e113409c94c1149d04e626f85e113d2388a093cb9904aa11340938c390d92022c09bc63b0263113c095c21f29c9049e2d8844d019e049ca5b8e46824f16ac2998c390c7603a471a412384ae093c6f985ab1831045e0658224820b164c716410387620614186942a81f71aec01e87f281ef001c18e409d813a035e003854a813b045c2d48e49013a37d42d58c3501ee035c2c98e3a81af0944aeb88cd10fe022ca65409d81ae38fc07d809d172a) (q (ReplayFast.packedGroup 6 0x42ba079c2eb21190036b8890a121a619ec05082732192197422d89ff009e0a2c9df80f7041e076c83c86c3068618e486690d709fa1afca4e88d711c24d9c44988790e421c7c00690bf219e13ac27481470b7614549fa8a5703d901d69fa80d701e601d4132818b008a073a03ad3f5108e043400d830f2922054c91981d300ea1dfc3dc800b29222adc53d87630ebe0a345394075a7ea043442381d3061e52440a99233003600dc821807509ba18a20e9c5711416058a0a9d485014216e42b88a68821b1c5c08640f3a7ea054c2cb8153290a03cc732837b01ad03ce07980d682a704349fa815301e616e20a9c10d0efe15d434f410da7ea035a02ec05d057a456a082ca1703ba029c281932280ff23b4174898880b3016403685ab00fd016602c85a700fd016607b8deb020a01fc0868dfd00b214cc6fd410d8b2601fa07ec04b014101fe03f85af01fa16c403f40fd9c0204146f58e0500fe023c2a7820301ae363c07e8005031205d207ec0c7020901fe03681051c02095c13e810d00fe3814bac80fc821b3804082806d01a616b4702407f84fa01b40828e0104ae52446f597711c0e20a412d807f1fee0ec46c2897d127237ec0a9877f032a04340738cf901ae028414f81d326e60b5c58441d390821dfc28e8717132d010e02180f682ab411cae187ff15ed010e0aa829b03a634fc297804283a7074c14e82a91a950a76bb8815517d2074c045829c855303a469e829b1a8a074c0aa8be9049e045a14ec29b1a8a05545f48a75207224e40ca81d3049e4ee2021c0431a750a6e0e9815517d214e469d85331a7e01642c98d4082ab16ac0aa42178dae1794288415582aa16bc69d415583a6023c6a28155042e074c69e861b1272065408480cb03a5010e6a2815503a62fa4ac18939032a34f41ab815503a62fa404680432b0624dc43f821f2a7e061411a8d4a82ab20bc4148a752ee2352a021c1d318f6055469e85ed008507ee06581fa8193022c0a240438192010a0a7c14f0491003e28e800e85331984b864235905208d2056c169285501de03b80ac85231c0414d42858e860d1208ec19b023909fe1438a5480c301841c34253819a094a13ec32b0209096e0468464831305a410680290311055e38c8156831301040c4803104b6064c57f4189808206243bd427b801603ea13cc08f035909762b485d8848310d4673419984ba0014063817682bb30e405cc08b034500963f987650c9220f43f887c904f213dca8e8025003a5c04a9080bd09e202e408a815d107a1fccb8093f508a200e42c98b5b039614840cc839d048109e63f985712a3a045413c81152bc6262213cc0051a9a10746e540fb803600b2003c00701f5028e00380a28423001c108400d800e003200cc01913b10486003812084ef001c142426b800e09f2133c0070555092e003824a8377001c0dd411d800e047210dc00704350976003829084a7001c14c419d80320672068c00701a1093600391168237006408d403d800e00f2034c00700d1090600c86908473001c8484155800e0552119c00713e908be00395ce8447001c5084221800e1f1a10cc0070741085e00387d083ff001c52941fb800e2bb20fbc00713e5009e003802683eb001c7b04191803206420f8c019148907b6003854883b3001c5a141d7800e2d7a0eac00716dd074e0038b60839b001c5b141c9800e2d720e3c00716d1070e0038b328373001c5bd41b5800e2cda0d9c0190c9d06be0038b56835b001c5a341ab800e2ec20d1c007173106860038b8c830f001c5d34181800e2eba0bfc007173905de0038ba082db001c5b34151800e2daa0a2c00716c9050e0038b48827b001c5a04139800e2d12098c007176d04be0038b30825b001c5a8412b800e2ed2093c0071671048e0038b54823f001c2a34105800e2e0207ac0071765037e0038ba281b7001c59f40d994ee1b2c18840ada8ba5edc249849e81532a7c2868f02813f0dc40544049a922073402482b280f7001c2a2407380ba086201dc0d91656463a01bc7f3006e0c3c01d8769029d00ee187802904fe54841cc881d154d00de3f9830f08a21da4014869b0d0200dc41d827728ca0b543069404806f1bc401b830901325012017c08b01f900a675882770f9a00a40eb806b020602bc53b8748805300a406d80c5306a1fcc014803d0016548401d8769061e00b401783ae80771fcc75887cd04ee29dc014803d0016006418a976f044200b61fa804107e100861b1834d2115006e003807b0a6616ac00d830f27ea0ec40108b8f185a01cc127808b021a21a443f94cb0209008600d807b27ea0ec400385ab005a00840138b8d049e4ee4434887f2996164c710402d803601ec9fa83db0b5600ec5f5802d000e10d42198c39022a02b2016cbeb000e2cec9fa83b10e2e032c141810910d2225c15f8295005900ee00d807b27ea0f6c003803b16c610d45cc811508662d3201dc24f00f614cc00d830f00e64fd41ed83b10b56022c086886910ce21fc9eb8717005a0a54a4694cb0b26340a016c26d27ea0c3c003809f0a6600b4b8e935327fa085414680151c822be2016c713000e027c016817b1aee2cba016c007013e14cc42280af13e6036c917860d1b322b7a00dc717000e006c03d85ab013e14cc6f68b7f1832022c0748123021a21a444b886727ae00ec07a83b11242) (ReplayFast.packedGroup 6 0x1a62d3807480a316a400d403b886a356201bc5a7004d006e036801b006e01a404f8019076239b473980df105e022c7fb80510075027e00d830f00321144025800500da000c21a809f01920004231409f803210d4036807d000205140508d5e80fb000c0bd80bf008901a600d80190096001403683e307d201f4034809f0146028450440a3803200dc38b80031aca106c4fe82051bb1028600c83b104b620a47fb84351ab214bc6a64069806e01a203ec03700da022c034c0df086a051200dc06d00320ec402c80a300b200641d8801b07f252dc6af842b2ee239b200dc05900da00641d8807d07be52dc0348e6b02fe14bc1a5801a80fb006402c821900da0ec41fb9771296e368c7318e6c809702840258019006e0fa421c84331ac9012e050804b00fa02a205fc003099a05ea054c0190006169c2ca84c30baa15d4785943c80fb1c5c187801908a200dc0f7800300f202a42d384c30baa1a6c4b98fdf0d0210cc11d80f100f902a603c80190e2e000c00080a587b627f203ac71700320ec40018074814752dc12640a1885a016203ac0bf02ee1aa40d0404b803200dc0f78045004e10cc13b84390002359201dce2b0a5e395a00cc03b013e028407e80030e2e0c3c00c881b019e053a00cc04b013e028407e80190e2e000c2d7807521ee2ef456b40758006029201dc03b009716b400c403b8142006401d85af2eb100ee0508059296e027c006803b0142016400c852f0152394c0bf824d1cd603a403681f302ea07ea01dc0a100b20064054809f01fa0a5401d800d296e05fc1268da304aa01b42db85a31cd6396c80b95d680770064050975f0b6e25f200cc71700ae027c05080fd015215043448075003200ec00697f701aa028c7a5403ba6e60c5200cc057013e028405485410466009c01d80190a5500ee0798057013e028407e80a90a821a24013801b00ea012c00187172fee16c450e803b1e9503ce04f80a101fa015c02580a90a8208cc344801b01e6000cbfb8b1881e703fc23340a9813e02849fa8539015200342d58026815316ac02c83d300d9028602b80a10006043405492e28177015c261803526e61502050c057000602ec0508112817704cc02b8003020a028615e809f00ae000c57c8133017614644f380a08177015c001809f09862be2050c003028e4262034ce5302fe39ac07483d500d102462ba820c80ef1aa40358a75072e1d9a035c00311e5015e03580030d0201dc420805727fa027c05080910176299c9bc8d7d0389024602b8090819f00ec58c40af8d0a4d6c3358015033901de02b806b00ee000c58c8717013e028e001803b0d0101de035800300ae2c6403b868127fa0a349db937926a6385c31b8015038213d43d4852f019d015e03580030d0201dc035800327fa015c0008033051a4d4c31b801509ea14bc29085250f52006c533822280ef01ac00188470e261c5c03b84510d020dac9fe805700021a6c14693530c6e005427b84f50a5e14843d480fb247212ba03bc71700d6000c03b8ad7013f13340224077861e4ff403b84cd061e053c048c06b00062c6438b803b800600ec17182ef21760af49564077808a01d4589406bb0220c3c9ba852f282257fc3eb81eb0a4a14ccadd87171452055c03581cb0f4e410c1fb406b808a385cb88404581de0112034ce6b090605fa001c06900d6000a034c159000500a626c823e80071c5c001400b8122023c09c400382b6002c0878069050e000c29c852f007e0ec401495e3018a01dcb8e8315013e028c9e78a5b0221028e1758160813f0164a5b8a0c80ef043c04d8069021e000c0ad800b2bc6031413f83f7072e0a1c297803f005260fc58495e301f202d42b3815e80d3043caf181072bc6097c08780c503ee02bc187884700520622001c003045a056c00580770b7200fc08782330a82114414383f707f201a43c4876b018a03cc38c821b09b2163c295849503661b3c051400382b6002c03b85b9007e043c01481f9013e211c18782332bc607dc0a083f5304a065c001810714b606c47bb8542831f45349184141813e07dc187810f07b60a84af180af032607a204fc10f02b601dc00583f7003616e40fc80af007e08cc2a095e314b6082404f818f1d3e0504295409f821e002c0ad83f92bc60fdc03b85b9032e15040c9803f015e1dac3c480290a421624c1d809f075e2c2404d80f881e716e4a6c90430a4212540f84077815e01da051c0f9004e2c0a03bc10f00ee028c07995e280ef00fc299861f03a201dc0878029039e578c0c98b0905d63f3a03bd71d00ee29ea0e7c10f108a00a40e74189b06a06c40c441d1821e2114005815b0052006c13d83f70002073e18795e303ee0314c039835032606267bb846d1331056eaf1810f02a716bc0c4410f8016578c26e803f0142073c29c852f2bc60c540a9815b021e00a406181f5047a07441358c1c82a7073c08785af12f5043e01f80a103ee043c0a941cfabc6137401f80a10e2e02bc18a82fd039e033c0c7803f01420c5417e95e3015e07049a2815b01f25d620e7c03f01420c5417e8153815e1d220a3d05b0a0a424a086c0a9153e140c96e40f38a66079a024c4cd0091003600690c9213a4ff4846400da1aa11ac079800d028e11ac086414790365d12006c0f305de0034830410d81e60434006d3c10019043607982e51036)))) (q (q (ReplayFast.packedGroup 6 0x20bc050825702d2593449b8939117625c40ca8109021601e410f872901ae1dd41e1818d0f3900be12b9035005d00ce01986db028a021c03d977114ea00cc00680d3023d021e04380330db616bc6a6408780661b6c0a2800d00f65dc453a86a304ae05541d884db006901eeb4a803380f616bc0068033010e0754bca8939032a2fdc6b280cb01160422043c0870e12257c49d895912e21fcc3a1977114ea01ec006883311961e6c7dd84cd0206050a043d7710d4a29d203dc00d00f65dc43f98743010e03f40e6874314ea232c0064087aee229d4351870912b2257c4b8893b0f36570c3b883b1048a507c021407b806600340ea80b900f629d43518bf880f700cc05c803502821a9c9b482632922440a033c95b22f500ee05e94fa802320cc12b948330d253dc065934d126e24cc49a893f2a021ffc3fe86e70dca1b8c5588921114623fc10e821f01c6039404285110a26117c254865700aa018c2e484ed1ed623f442e803b111e0ca4008872c80c726fca9184ec80ab09c413a82f08023195c254845f00aa00ec15d82f104ea0ff4008806309da23e49b3895311ae0a6450f813480c7172403189650531015647e896b09da0a642e4403b91420b3c0434033801a20cc21c86d90066095c02f8067290661a4a7b8055126e24d449c950108461ffc37386e50dc6195443f88bb114623fc4ad803b019608d408b851301c60214254807b010f0aec178407b837a0b3a01dc00514c633a4698803b04be0404409917b02f229d49b4908728d601b41d88d25034e22d41c940678fb603c44ea825f03c21e84083820908ae013440296a90241017e2178042806700340a285eb0872050c36c96610846542cadf89371272075c3ff86e70dd222ec4ad816d035e10bc080804304be204c0bc917b14ea4da4843946b03860ec40e4818d2cad003601a800d076200cc6bf807b19d6019c843805e80f700cc6bf800d076201ec0e386e901ce4cdc211951912aa34cc64193d710aa077c9f888051ac5019e0198d7f001a0ec40f1903517e209940c58457100e534418184231a6627e402fc439190500ce00683b109b65dc481a8bf0801b030c03384a1001a01ec0e380d10516500c01a8d7d00664d749a98015010e29d4352805f0db203ac595405f8066175c02f918f220647c4063808b0461021e0689353002e0a3431c800d26ba35f401a94030186019c250807b038e5dc41f683e31afe2fc419e86d9011610e404340eb83ca35fa068c03501a201ec6af86db001a2fc41f68a7500f620b435283e11a4e45ec7e6895881a300d4006845108a600b403d81c70186019c04580d1160635a407b830105fe18346af81650db60a44b8e40d1838e093c03d86e71e724ee453a886d2ee2257c5808d7e81871334033c00d02ae354403d86a7006a01fc033910305de0bac835828b212d019e01a807f1aa201ec35381c700920bcca4881b7024a29d406180eb06da06ec688810900ce27e443680d112be090c6b441579aa2023c0e3400d82ae00340e3815901162fc20acc5af038e055c006808f1aa1055e266804482a71334006415184aa16ac0e141159416117203fc263301900962d385ab0fe604543b485750b2615c4af18039292201cc012807f004d01d68ad818280a301440638074817b00d4a909701138220fc12f89c7017a082a0a7c00114cd051e0d686d901e503b605c86a901d9050604781d48173027472380b90b5630e205cc0b907b2393404e85a91c8d02e601a80b90336000ca48815d02823934c0686a501f6440a0a0c19b02ba52440d183e907c6355c6cf828302fa412465c841b1ba603ec0a082152131050604e8e4704da504a05cc0b90932003204ec60f0089000e001809c826f000c15c40ed800603b2099c00304d104c600182528257000c64340978006025a068c00301a1047e00181668227000c8724111800608ba087c0030441043600190f2820b000c0ff40ff800626f207ec0031fb503ee0018a0281ef000c11540f38006076206fc0031909035e0018d2881ab000c69a40cf8006304a064c0031bc902fe0018be08177000c6b540b78006313a055c00319b902a60018c648147000c0c040a18006054204fc00317e501f60018d6e80f7000c6bd407780062f3a03ac003025501ae0018d8280d3000c62f40598006309202bc00319c901460018ce28097000c03d40458006035a020c0031ac100de0018c6c806b000c07b402d8006092200dd2270261006608f800380ae000c00d8989003200dc261803501760114016816300820c52022c5730ae200643c782b100360a8c022804b006b15c400c878f056215cc01b801b0e2e00d4151804500d616ac13f40458e2e006418782f700d500d6001857300ae006c38b8105098615c401a80190f1e0ac401b802d00ee03ea01bc5ad0032006c01b800300ae0ac44c44037803616a401b8717008a015c0018207009702ec18a403780321e9c0ab87130a8201143d7805700060fa4025803715f1012e00c804100ae000c125803704ce10649ae8b28806f0c3c00c8003056200d434080b71bd1006e00c801b00820164123801902a6006e00d803700a2012c38b830f0032000c03e878f00024d740558d77165e420a025c04b000a000c0a5820c80a301440258005003600dc08a806d00320ec4375805907f209440348ffb026d) (q (ReplayFast.packedGroup 6 0x45e4007c00f005a0c1400a80af02250056007801526a600041478637041e01340168305006a4ff45148b1927ea014c22b822904ca005c52c802b081e007400f804309ee09741514017800e00d41ec80593046005a02cc1990256482c8c54017833e1fcc00b4053801e00d400a93530002083c5148b19033e0a3c31b8635009a4ff411c883f00a60eac00b4053806a20fc11c820f27fa28a4153801d09ee586c00bc01706de001200bc9cf0f262a0a00ac00f041e01340168303060a00d49fe80491452004c00a8053002e114c22a823900b2299c15382a30c7e111c3264059963200b401a8729000e40d415183ab0a7e0e8a00bc00f00a6005c00a8013041e00b41818305006a28a402c800700b60a7c02f828d0c6e018c1ce85fd09ee11442e98b5a80c700b41828b19005640d202fc053002a0a8c14483a50235016e53382a7054618fc346845d276a13da02cc0490e5209940a78456809b003c58a820c801f003c5148680801f02d49d5804d03ee578c008983514b600d4229845114ca003c5ad40439086467c08a4041a6e600b201ec25f03f200cc145800d2a4a016a019c1f9006500de185802c8067623caf1402f805e0a4c0c7402fa7ea1502011c2ff005900461ad83890019001e0368011004600dc0178007019e5dbc02f402f8022008c01b8077085a01642198421001a01c406740238046004401780a904ae032c13785eb0dba089449a80e101ce03a447f80bf016e14443808042805f00440128037005e10e403b402f8022009401b86dd0046032c01a813b00d217944248025022214b42c9918b000600fc08c81f903ee18c4c47858080230044019802f18ce16b4022402f802200cc01785a917a210e401d40338db61e34011802f0196578c3528032805f00d402086db0046032c017803d004a45ec4af886d021209e42d380b8807b00bc0088c69107e018c35d803d2bed018e0088c11005a00440178c6913823174c2680410db6008c06581ef0d4a45ec72c895f189a21b438081010212023c61980bd05220414a1381fd018a085420d97170462020a017c0410db6008c06580110fb600bc09d806317be45ec4ac895f12ae22ec43688a30212019c2118c1080cf01e412f878d145e586c69182c705fe0bf4178881305020adc15681792e7655c404b87371805018e0118423266e30444aa94ff2c3500be08880410db6008c0658011005e31748bd895f10da0424047852d186100be2f280410db6008c0658011005a00bc352917b12be21b44808109042e023c2698c330522029a017c5e500821e3436d852d026600ba020c6db0022008c01a802d04be01040318c671092115c09d8c61084630540ef806718a204045ad852d05a604ccc068c37011e440a033c8270db608da031c011006a0104bd08055886a0032020c03b0b525dc4634403b98de009463340118046032c016860f00320104008802304ae01540338c5b030a00ecbb88c2f064e316201dc9e50db6008c0b5801104ae20cc250803b18aa177c47180dd269a2ac4c348933126a087407180e5010a1ff437286e3124223fc2e585c90a26195c03140678db6008c12b826f086a10bc49c800d183e256cbd0917b18b10156011809d00aa245c499979480ab008c36d8011094201542f5806b017a16b40338c6e80d70404380860f021d015636d816b04ae20cca4180dd269a2ac4c348935043e038c07280850ffe1b9437188a311fe015428985110cae018c26981a90b0d004636d80108083183c2ca80448023010401180cb0021010e269810e8023008c02185ed087210cc00840438c1e011400c8bcb008626bc3e5892517a2008c033c06702e1010e011847117722714250851504ae20cca4180dd269a61a45588937126a1ffc37286e3043e038c0728085123223fc28985110cae134c031937308fa12442c38bc880831b6c01180cb0bbe578c8c54023808200940a381ad004604bc03695e3019a0222020c13d004604bc079806d2bc6033436d85ed2315008e01185ad0085008e0798041027a20cc011800d027201ac0d6874500da1b5c2f5807b01b61ef44c187e880f7010409e806b035a01b42f580f30dae008c00681390e8a1584999947d0d4a4cc2035c007036a008c02fc41b0019010e0228041804600340128435035900bec0693308047008cbb781ac804705cc21781270846623c0da400d801a16ac011805f013e0034127806b017614b4001808d005e010c2d48a7527ea52441d88041104a164c03e93810fc63e82035c00d0a2a169c025405f801a169c00680410b5229d42d5859300be1b5c352980d2922092c881405f804600342d48a7500da59fc6ad4041801a009403585a914ea008c2d5859317ee59fc6b940339442463a011c0230b520032011c04114ea0284006802503aa017c0218033008637fc53a80a10d4a0104006802503aa008c3f0896080bf1a949fa83b10fce1f94b4c917a808300340208a75014200940ea86a500be01fc0a286d72661017e2d3800c80830034012805f03a900ce12881508047010c050800d004a07544138022805f113401a400d806a00cc050800d008200bc53a977126d201ac406809e805f00cc05080410196003412b878d105e00bc04f807b01be10e42f6806b0c2e2ac49a684db126e087c1d883e11176035c2108775031a0354183829680f7) (ReplayFast.packedGroup 5 0x3c00193f5004d005e004878d006a603400780130172000c8948541007a4fd2009c0250089000e0098045002e006c01a830105fe00249fa845308a200049fe869b26ba00343068353012a1a94001401b80121e340108125008a00940768055006a008400b80a50035008601f80b305fe005c00d8211060200243c6800f006a114c22880330022036416c8099101e00841ed8ebb12e600942dc4021806a114c21d80090f1a003c1fa80611e0e00bc015876901f5006e0079710802f004ca484009801216a40224009801200d2009c5ab0089002600b80ef002e114c2288293008200249fe935d042a000434d828d26a600b4196800d0c6a004c1a9849b1d9a040430640098012005c149800f00560bbcaf18692801710cc12040098036005c229845105260104007802d0062002c021802b133205ec1758301004607e40199071212e002404c86a70042032400684230ed203b2021c00f27fa4d7410a80010d360a341fa8ed1092e00341a986390736150a018c01b002e0a4c020803107c205a4006988f00864ff434d959b06a5010e00b85ab07c2006c149810d13f9006e0778017808a0984c068045004a006c09580168037603400780492f160b7c9d6831700a21b6400d4041808601142d48041004a03ecc0680168087011402085a9004a03ec0078049301a0b7a020c045004a02e407d8035007b00f4015887d00a900f600080548057003c03f971c804f44a42a04017801e5d0cb9f400f802e003c3a8802c801f003c01a826d10920dac40d801727ea1a6c6eb8001033e003400fc28502520a141b3910e803b1a9402b400f803a1a3c03782a5001e043a00ec00f0082006200bc02b001e00d400b83db0d12012c2d3802b006a005c00783db003d005e015802d06060074182800f002e1ebc1fa85ab021d005e00e802b006a1144016830308a60c1421d803d002e00fc04d81491606003c1f080f9004e169c087403d86e2332a015c03500660d1c00b85552bc607e4049874916060694056800680532c0c03284a90fea4ab416e93a8803f1a2400c401d802e00d401681f900660c1418180118022114c2288008802f27fc02780352756578c0589828802b16bc0034009801200a4006400f801e28a401a80150d36114c34080b52bc607dc53281070a4d00560168303006a003c01c8a29002e01249f286c31f064ff458c801300e600541538729000e069415e8046802b003c5148035005a0c0c00b801527ea1b0c58c93fd009200e414f80450b5e030402e89ce802f1a043a497e72bc607e4019803d1606097c0498381034a09645188006802b005401a800f14521ebc8448680802b))) (q (ReplayFast.packedGroup 4 0x1a04000802d001a44a4219800b0e8a006a009c0150c1e004c016401b82462f4c4a48cce802b006c21c8015004216b42d7803a8043005400d85a7001e133401280c70866022c010800d006605ec0008137147500960d5977101e900862108de12ee2378a00ac0150036169c2ca8011099a10e4010882d023a1a941ec8025030e03d4765814d001a1da4c118421037100961ec86a5105a10cc045967f001a054cb1883db1b610086051843301160f640068153000209da00dc5a70022006c2d78bcc8037004409680ab0b2a334c045967f19be006c0a983e92ee2089c006401b9086004400783b10782222c6474017801e05ba008c01704be006c008820a803f080497540118022005c0ef8af10c6e4364106401b803e006c008800110aa20240078036803f005c12f93388023005c12f9339002e024400b8681005a0c04008817300350046c4780108037006c00b800304be082c2d381df0027004c00c401b802e006c340825f0c55006e00b800d04be35f41468fb70c6e18e4c4784971a5a153400f819e802f00b401980130221000e001802c8027000c007912928224842004c00302a6003cb9e4003806a004c004878d301a1aa400d80ef0006005c092803f0051005e00082150d364d740068b2b0b8d004e00b801301f5006e004878d301a) (q (ReplayFast.packedGroup 3 0x133400380390aea159c03a80010d361a02000c03300ea543c00781bf131200142198081001a04c40008692800f165400a85ad002600ccc1180ff0012052c005915b1d86397c4fd80068017004c00a860f001215a4019935d0d0200640df9211005900262d680133046004400482a3001a4734219800b26f2025421a801c8013004400a8013006616b4c11801b0b2a1334200801f001a0eacaa58021006604dc0168009001e2e2a010c00d08a611440008633004604fc2ed8b5b032227f200fc0333046006c1a18021003e11441fa80230c2500861a1802d00460c04010836703b500862298212803703fc0078b19033e) (ReplayFast.packedGroup 0 0x35000616bc00980010066133409b80168003130c00980330022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37195 : (runProg 6 (evenMask 217) (s37195,get4 s37195 0) p37195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h30 h84 h86 h88 h94 h102 h104 h106 h108 h110 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3244 63),Z6560,(R u1 Z3 1)⟩,⟨Z702,Z4134,Z7180,Z702⟩,⟨Z1490,Z4986,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5721 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z150,Z3436,Z6745,Z150⟩,⟨Z864,Z4428,Z7374,Z864⟩,⟨Z1773,Z5110,Z1773,Z1773⟩,⟨(R u113 Z2622 113),Z5833,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3677,(R Z6880 u110 110),(R u79 Z346 79)⟩,⟨(R u88 Z1159 88),(R Z4617 u102 102),(R (R Z7764 u110 110) u118 118),(R u88 Z1159 88)⟩,⟨Z1932,Z5465,Z1932,Z1932⟩,⟨(R u127 Z2852 127),Z6079,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3875,Z7015,(R u15 Z524 15)⟩,⟨(R Z1335 u94 94),(R Z4850 u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2210 u44 44),Z5584,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3056 127),Z6232,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3263 127),Z6607,(R u65 Z26 65)⟩,⟨(R u15 Z736 15),Z4174,Z7224,(R u15 Z736 15)⟩,⟨(R u30 (R u22 Z1508 22) 30),Z5007,(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u49 Z2509 49),(R Z5755 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3525,Z6767,(R Z193 u84 84)⟩,⟨(R Z964 u84 84),Z4498,Z7458,(R Z964 u84 84)⟩,⟨Z1818,Z5140,Z1818,Z1818⟩,⟨(R u20 Z2662 20),Z5890,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3733,Z6902,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1236,Z4708,(R (R Z7813 u110 110) u118 118),Z1236⟩,⟨(R u104 Z2004 104),Z5507,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),Z6119,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z576,Z3996,Z7045,Z576⟩,⟨Z1377,(R Z4874 u102 102),Z1377,Z1377⟩,⟨(R u108 Z2276 108),(R Z5617 u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3100 108),(R Z6288 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3295 127),(R Z6691 u110 110),(R u1 Z44 1)⟩,⟨(R u79 Z754 79),(R Z4336 u102 102),Z7264,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5025 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z5781,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z244,Z3579,(R Z6814 u110 110),Z244⟩,⟨(R (R u20 Z992 20) u24 24),Z4539,(R Z7610 u118 118),(R (R u20 Z992 20) u24 24)⟩,⟨(R u108 Z1853 108),(R Z5161 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2707 49),Z5983,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3765,Z6933,(R u65 Z447 65)⟩,⟨Z1287,Z4747,Z1287,Z1287⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5536,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2961,(R Z6164 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z605,Z4046,(R Z7080 u118 118),Z605⟩,⟨(R u20 Z1402 20),Z4910,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2302,Z5653,Z2302,Z2302⟩,⟨(R u63 Z3137 63),Z6404,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z6719,(R u1 Z92 1)⟩,⟨(R u79 Z788 79),Z4384,Z7295,(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5049,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z5807 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z300,Z3641,(R Z6846 u118 118),Z300⟩,⟨(R u22 Z1083 22),Z4577,(R Z7682 u110 110),(R u22 Z1083 22)⟩,⟨Z1886,Z5189,Z1886,Z1886⟩,⟨Z2806,(R Z6022 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u106 Z492 106),Z3832,Z6979,(R u106 Z492 106)⟩,⟨Z1304,Z4815,Z1304,Z1304⟩,⟨(R u106 Z2115 106),(R Z5556 u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3006,Z6200,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z648 79),(R Z4088 u102 102),Z7137,(R u79 Z648 79)⟩,⟨Z1426,Z4963,Z1426,Z1426⟩,⟨Z2351,Z5703,Z2351,Z2351⟩,⟨Z3194,Z6482,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3250 127),Z6568,(R u1 Z8 1)⟩,⟨(R (R Z720 u94 94) u110 110),Z4142,Z7187,(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1494 u94 94),Z4990,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5728,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u20 Z157 20),Z3452,Z6749,(R u20 Z157 20)⟩,⟨Z910,Z4448,Z7387,Z910⟩,⟨Z1787,Z5114,Z1787,Z1787⟩,⟨(R u113 Z2633 113),Z5854,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3686,Z6884,(R (R Z376 u24 24) u40 40)⟩,⟨Z1171,Z4636,Z7770,Z1171⟩,⟨Z1942,(R Z5473 u102 102),Z1942,Z1942⟩,⟨(R (R Z2882 u24 24) u40 40),Z6090,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z543 79),Z3883,(R Z7031 u110 110),(R u79 Z543 79)⟩,⟨(R Z1340 u94 94),Z4857,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 Z2217 108),Z5594,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3063 127),Z6248,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3267 63),Z6620,(R u65 Z30 65)⟩,⟨(R u79 Z742 79),Z4182,(R Z7234 u110 110),(R u79 Z742 79)⟩,⟨(R u30 Z1512 30),Z5011,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2516 49),(R Z5759 u102 102),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3540,Z6776,(R u1 Z206 1)⟩,⟨Z969,Z4506,(R (R Z7484 u110 110) u118 118),Z969⟩,⟨Z1834,Z5147,Z1834,Z1834⟩,⟨(R u20 Z2667 20),Z5942,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u1 Z411 1),Z3745,Z6908,(R u1 Z411 1)⟩,⟨Z1254,Z4724,(R Z7837 u110 110),Z1254⟩,⟨(R u104 Z2010 104),Z5518,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2930 49),Z6132,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z587 u44 44),Z4004,(R Z7051 u118 118),(R Z587 u44 44)⟩,⟨Z1389,Z4891,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5624 u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3109 108),Z6304,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3300 127),(R Z6700 u110 110),(R u65 Z64 65)⟩,⟨(R u15 Z760 15),Z4358,(R Z7270 u118 118),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5030,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z5786,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z262,Z3613,Z6819,Z262⟩,⟨(R u22 Z1025 22),Z4548,(R Z7630 u118 118),(R u22 Z1025 22)⟩,⟨(R u108 Z1859 108),Z5166,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2738 113),Z5992,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z455,Z3774,Z6938,Z455⟩,⟨Z1291,Z4754,Z1291,Z1291⟩,⟨(R u104 Z2081 104),Z5540,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2988 u42 42),Z6172,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u108 Z609 108),Z4052,Z7104,(R u108 Z609 108)⟩,⟨Z1406,Z4915,Z1406,Z1406⟩,⟨Z2318,Z5662,Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z6436 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3394,(R Z6727 u110 110),(R u65 Z116 65)⟩,⟨(R u79 Z792 79),Z4398,(R Z7330 u118 118),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5053,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),(R Z5811 u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3647,(R Z6852 u110 110),(R u15 Z309 15)⟩,⟨(R u30 (R u22 Z1093 22) 30),Z4588,Z7686,(R u30 (R u22 Z1093 22) 30)⟩,⟨Z1894,(R Z5422 u102 102),Z1894,Z1894⟩,⟨(R u63 Z2815 63),Z6031,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u106 Z498 106),Z3848,Z6993,(R u106 Z498 106)⟩,⟨Z1308,Z4822,Z1308,Z1308⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5562,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3010 106),Z6211,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z659 79),Z4100,(R Z7150 u118 118),(R u79 Z659 79)⟩,⟨Z1433,Z4968,Z1433,Z1433⟩,⟨Z2358,Z5707,Z2358,Z2358⟩,⟨Z3198,(R Z6488 u118 118),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3254 127),(R Z6587 u110 110),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),Z4152,Z7194,(R u15 Z726 15)⟩,⟨Z1499,Z4998,Z1499,Z1499⟩,⟨Z2470,Z5746,Z2470,Z2470⟩⟩,⟨⟨(R u20 Z161 20),Z3465,Z6755,(R u20 Z161 20)⟩,⟨(R Z914 u84 84),Z4464,(R Z7397 u118 118),(R Z914 u84 84)⟩,⟨Z1796,Z5125,Z1796,Z1796⟩,⟨Z2645,Z5865,Z2645,Z2645⟩⟩,⟨⟨(R u88 Z382 88),Z3701,Z6889,(R u88 Z382 88)⟩,⟨(R u88 Z1218 88),Z4676,Z7784,(R u88 Z1218 88)⟩,⟨(R Z1948 u40 40),(R Z5480 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2891 104),Z6099,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3934,Z7035,(R u79 Z551 79)⟩,⟨Z1363,Z4862,Z1363,Z1363⟩,⟨Z2241,Z5604,Z2241,Z2241⟩,⟨Z3082,Z6264,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3271 63),Z6628,(R u1 Z36 1)⟩,⟨(R u79 Z746 79),Z4314,Z7248,(R u79 Z746 79)⟩,⟨(R u30 Z1516 30),Z5016,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2522 49),Z5765,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3559,Z6783,(R u65 Z225 65)⟩,⟨(R u20 Z978 20),Z4516,Z7577,(R u20 Z978 20)⟩,⟨(R u104 Z1845 104),Z5152,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2694,Z5960,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z423 1),Z3756,Z6914,(R u1 Z423 1)⟩,⟨Z1262,Z4733,(R (R Z7849 u110 110) u118 118),Z1262⟩,⟨(R u104 Z2063 104),(R Z5523 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2943 113),Z6140,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4014 u102 102),Z7065,(R Z591 u44 44)⟩,⟨Z1394,Z4899,Z1394,Z1394⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5639,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3114 108),Z6327,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,Z6707,(R u65 Z68 65)⟩,⟨(R u15 Z764 15),Z4366,(R Z7281 u118 118),(R u15 Z764 15)⟩,⟨(R u88 Z1649 88),Z5034,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2541,(R Z5791 u102 102),Z2541,Z2541⟩⟩,⟨⟨Z275,Z3618,(R Z6825 u110 110),Z275⟩,⟨Z1063,(R Z4554 u102 102),Z7644,Z1063⟩,⟨(R u108 Z1864 108),Z5178,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2745 113),Z6000,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3813,Z6945,(R Z481 u42 42)⟩,⟨Z1296,Z4764,Z1296,Z1296⟩,⟨Z2096,Z5547,Z2096,Z2096⟩,⟨Z2992,Z6184,Z2992,Z2992⟩⟩,⟨⟨Z618,Z4068,Z7115,Z618⟩,⟨Z1410,Z4919,Z1410,Z1410⟩,⟨Z2340,Z5670,Z2340,Z2340⟩,⟨(R u127 Z3163 127),Z6448,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3410,Z6731,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4408,Z7340,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1734 u42 42),Z5092,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2577 113),(R Z5815 u102 102),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3656,(R Z6859 u110 110),(R u79 Z328 79)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4604 u102 102),(R Z7737 u110 110),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z1918 u102 102),Z5440,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z6040,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u106 Z503 106),Z3860,Z7000,(R u106 Z503 106)⟩,⟨Z1318,Z4827,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5575,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3019 63),(R Z6220 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u30 Z677 30),Z4111,(R Z7170 u118 118),(R u30 Z677 30)⟩,⟨(R Z1442 u84 84),Z4975,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2368,Z5712,Z2368,Z2368⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),Z6539,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3258 127),(R Z6595 u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z730 15),Z4160,(R Z7200 u118 118),(R u15 Z730 15)⟩,⟨(R u30 Z1504 30),Z5002,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2478 u40 40),Z5750,(R Z2478 u40 40),(R Z2478 u40 40)⟩⟩,⟨⟨Z189,Z3512,(R Z6762 u118 118),Z189⟩,⟨(R u20 Z924 20),Z4472,Z7444,(R u20 Z924 20)⟩,⟨Z1813,Z5136,Z1813,Z1813⟩,⟨(R u20 Z2656 20),Z5870,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u88 Z391 88),Z3719,Z6898,(R u88 Z391 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4692,Z7795,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1990,Z5503,Z1990,Z1990⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6107,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z562,Z3980,Z7040,Z562⟩,⟨Z1370,Z4867,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5611,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6280 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3291 127),Z6664,(R u1 Z40 1)⟩,⟨(R u79 Z750 79),Z4322,(R Z7255 u118 118),(R u79 Z750 79)⟩,⟨(R u30 (R u22 Z1520 22) 30),Z5020,(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u113 Z2527 113),Z5775,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,Z6790,(R u65 Z233 65)⟩,⟨(R u20 Z985 20),Z4524,(R Z7595 u118 118),(R u20 Z985 20)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5156,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2698 u84 84),Z5967,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z437 65),Z3761,Z6920,(R u65 Z437 65)⟩,⟨Z1282,Z4740,Z1282,Z1282⟩,⟨(R u104 Z2073 104),Z5531,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2953 113),(R Z6156 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z600 108),Z4032,Z7070,(R u108 Z600 108)⟩,⟨Z1398,Z4906,Z1398,Z1398⟩,⟨(R u108 Z2293 108),Z5648,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3119,(R Z6343 u118 118),Z3119,Z3119⟩⟩⟩,⟨⟨⟨Z87,Z3324,Z6713,Z87⟩,⟨(R u15 Z768 15),Z4374,(R Z7289 u110 110),(R u15 Z768 15)⟩,⟨Z1659,Z5045,Z1659,Z1659⟩,⟨(R u49 Z2545 49),(R Z5802 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3633,Z6839,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),Z4572,Z7657,(R Z1074 u86 86)⟩,⟨Z1875,Z5183,Z1875,Z1875⟩,⟨(R u22 Z2768 22),(R Z6015 u110 110),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z485 u42 42),Z3828,Z6970,(R Z485 u42 42)⟩,⟨(R u30 Z1300 30),Z4802,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2105 u42 42),(R Z5551 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3002,Z6195,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z634 15),Z4076,(R Z7133 u110 110),(R u15 Z634 15)⟩,⟨(R u20 Z1414 20),Z4958,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2344 u110 110),(R Z5679 u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3175,Z6460,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z141,Z3420,Z6736,Z141⟩,⟨(R u113 (R u65 Z847 65) 113),Z4418,Z7359,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 Z1753 106),Z5103,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2597 49),Z5825,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3666,Z6871,(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),(R Z4608 u102 102),Z7745,(R Z1153 u24 24)⟩,⟨Z1923,(R Z5455 u102 102),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6063,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z512,Z3864,(R Z7007 u118 118),Z512⟩,⟨Z1328,Z4839,Z1328,Z1328⟩,⟨(R (R u106 Z2187 106) u110 110),Z5580,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3045 127),(R Z6226 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z689,Z4118,Z7175,Z689⟩,⟨(R Z1446 u84 84),Z4980,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R Z2373 u42 42),Z5716,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3234 63),(R Z6555 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3247 63),(R Z6563 u118 118),(R u1 Z4 1)⟩,⟨Z708,Z4136,(R Z7184 u110 110),Z708⟩,⟨Z1491,Z4987,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5722 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u20 Z151 20),Z3437,(R Z6746 u118 118),(R u20 Z151 20)⟩,⟨(R u22 (R u20 Z875 20) 22),Z4432,(R Z7375 u118 118),(R u22 (R u20 Z875 20) 22)⟩,⟨Z1774,Z5111,Z1774,Z1774⟩,⟨(R u113 Z2623 113),Z5835,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z349,Z3680,(R Z6881 u118 118),Z349⟩,⟨(R u88 Z1161 88),(R Z4620 u102 102),(R Z7766 u118 118),(R u88 Z1161 88)⟩,⟨Z1933,Z5467,Z1933,Z1933⟩,⟨Z2855,Z6080,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z525 15),Z3878,(R Z7023 u110 110),(R u15 Z525 15)⟩,⟨(R Z1336 u94 94),Z4851,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2212 u44 44),Z5585,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),Z6234,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3264,Z6608,(R u65 Z27 65)⟩,⟨(R u15 Z737 15),Z4176,Z7226,(R u15 Z737 15)⟩,⟨(R u30 (R u22 Z1509 22) 30),Z5008,(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u49 Z2511 49),(R Z5756 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z194,Z3528,Z6769,Z194⟩,⟨(R Z965 u84 84),Z4500,(R Z7459 u118 118),(R Z965 u84 84)⟩,⟨Z1821,Z5144,Z1821,Z1821⟩,⟨Z2664,Z5918,Z2664,Z2664⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3735,Z6904,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1247,Z4712,(R Z7815 u118 118),Z1247⟩,⟨(R u104 Z2006 104),Z5510,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2926 49),Z6120,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z577,Z3998,Z7047,Z577⟩,⟨Z1381,(R Z4875 u102 102),Z1381,Z1381⟩,⟨(R u108 Z2277 108),(R Z5621 u102 102),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3105 108),Z6291,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3297 127),(R Z6692 u110 110),(R u1 Z45 1)⟩,⟨(R u79 Z757 79),Z4340,Z7266,(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5026 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z5783,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z247,Z3589,Z6815,Z247⟩,⟨(R (R u20 Z995 20) u24 24),Z4540,Z7620,(R (R u20 Z995 20) u24 24)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5162 u102 102),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u49 Z2712 49),Z5984,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3767,Z6934,(R u65 Z449 65)⟩,⟨Z1288,Z4748,Z1288,Z1288⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5537,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2965,Z6166,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z606 108),Z4048,Z7081,(R u108 Z606 108)⟩,⟨(R u20 Z1403 20),Z4911,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2303,(R Z5654 u102 102),Z2303,Z2303⟩,⟨(R u63 Z3138 63),Z6416,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3372,Z6721,(R u1 Z103 1)⟩,⟨(R u79 Z789 79),(R Z4387 u102 102),Z7304,(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5050,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z5808 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3642,Z6847,(R u15 Z302 15)⟩,⟨(R u30 (R u22 Z1084 22) 30),Z4579,(R (R Z7683 u110 110) u118 118),(R u30 (R u22 Z1084 22) 30)⟩,⟨Z1887,Z5190,Z1887,Z1887⟩,⟨(R u63 Z2808 63),(R Z6023 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u106 Z495 106),Z3837,(R Z6980 u118 118),(R u106 Z495 106)⟩,⟨(R u30 Z1305 30),Z4816,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2135,(R Z5557 u102 102),Z2135,Z2135⟩,⟨(R u106 Z3007 106),Z6202,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z656 79),Z4092,Z7144,(R u79 Z656 79)⟩,⟨Z1427,Z4964,Z1427,Z1427⟩,⟨Z2352,Z5704,Z2352,Z2352⟩,⟨(R u30 Z3195 30),Z6483,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3251 127),Z6572,(R u1 Z9 1)⟩,⟨(R (R Z721 u94 94) u110 110),Z4144,Z7190,(R (R Z721 u94 94) u110 110)⟩,⟨(R Z1495 u94 94),Z4991,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5730,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u20 Z158 20),Z3460,Z6751,(R u20 Z158 20)⟩,⟨(R (R Z911 u84 84) u86 86),Z4452,(R Z7392 u110 110),(R (R Z911 u84 84) u86 86)⟩,⟨Z1788,Z5117,Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z5860,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3688,Z6885,(R (R Z377 u24 24) u40 40)⟩,⟨Z1181,Z4640,(R Z7772 u110 110),Z1181⟩,⟨Z1943,(R Z5475 u102 102),Z1943,Z1943⟩,⟨(R (R Z2883 u24 24) u40 40),Z6092,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z544 79),Z3884,(R (R Z7032 u110 110) u118 118),(R u79 Z544 79)⟩,⟨Z1341,Z4858,Z1341,Z1341⟩,⟨(R u108 Z2223 108),Z5595,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3068,Z6255,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3268 63),(R Z6623 u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z743 79),Z4184,Z7235,(R u79 Z743 79)⟩,⟨(R u30 Z1513 30),(R Z5012 u102 102),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2517 49),(R Z5760 u102 102),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3542,(R Z6777 u118 118),(R u1 Z212 1)⟩,⟨(R u20 Z972 20),Z4508,(R Z7485 u110 110),(R u20 Z972 20)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5148 u102 102),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2668,Z5955,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z414 1),Z3746,Z6909,(R u1 Z414 1)⟩,⟨Z1257,Z4726,(R (R Z7838 u110 110) u118 118),Z1257⟩,⟨Z2029,Z5519,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6135,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z588 u44 44),Z4006,Z7052,(R Z588 u44 44)⟩,⟨Z1390,Z4893,Z1390,Z1390⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5627,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3111 108),Z6311,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3316,(R Z6702 u118 118),(R u65 Z65 65)⟩,⟨(R u15 Z761 15),Z4360,Z7271,(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5031,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z5787,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3614,Z6820,(R u22 Z263 22)⟩,⟨(R u22 Z1026 22),Z4550,Z7631,(R u22 Z1026 22)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5167,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2739 113),Z5994,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z459,Z3793,(R Z6942 u110 110),Z459⟩,⟨(R u30 Z1293 30),Z4757,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5541,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2989 u42 42),Z6174,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u108 Z610 108),Z4062,(R Z7105 u118 118),(R u108 Z610 108)⟩,⟨Z1407,Z4916,Z1407,Z1407⟩,⟨Z2319,(R Z5663 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6440,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,Z6728,(R u65 Z117 65)⟩,⟨(R u79 Z793 79),Z4400,Z7333,(R u79 Z793 79)⟩,⟨Z1712,Z5054,Z1712,Z1712⟩,⟨(R u113 Z2571 113),(R Z5812 u102 102),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3649,Z6853,(R u15 Z315 15)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z4592 u102 102),(R Z7687 u118 118),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z1896,Z5427,Z1896,Z1896⟩,⟨(R u63 Z2820 63),Z6032,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u106 Z500 106),Z3849,(R Z6997 u110 110),(R u106 Z500 106)⟩,⟨Z1312,Z4823,Z1312,Z1312⟩,⟨(R u106 Z2170 106),Z5563,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3011 106),Z6212,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z660 79),Z4104,(R Z7161 u118 118),(R u79 Z660 79)⟩,⟨Z1436,Z4969,Z1436,Z1436⟩,⟨Z2362,(R Z5708 u102 102),Z2362,Z2362⟩,⟨(R (R Z3224 u110 110) u118 118),Z6491,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3255 127),(R Z6588 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z727 15),(R Z4153 u102 102),Z7196,(R u15 Z727 15)⟩,⟨(R u30 Z1501 30),Z4999,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5747,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩⟩,⟨⟨Z163,Z3467,Z6756,Z163⟩,⟨(R Z915 u86 86),Z4466,(R Z7421 u118 118),(R Z915 u86 86)⟩,⟨Z1799,Z5127,Z1799,Z1799⟩,⟨Z2647,Z5867,Z2647,Z2647⟩⟩,⟨⟨(R u104 Z383 104),Z3703,Z6891,(R u104 Z383 104)⟩,⟨(R u88 Z1228 88),Z4680,(R Z7791 u110 110),(R u88 Z1228 88)⟩,⟨(R Z1950 u40 40),Z5484,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6100,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z555 79),Z3942,(R Z7036 u118 118),(R u79 Z555 79)⟩,⟨Z1364,Z4864,Z1364,Z1364⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5605,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3086,Z6271,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3272 63),(R Z6659 u110 110),(R u1 Z37 1)⟩,⟨(R u79 Z747 79),Z4316,Z7249,(R u79 Z747 79)⟩,⟨(R u30 (R u22 Z1517 22) 30),Z5017,(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u49 Z2524 49),Z5766,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3560,Z6784,(R u65 Z226 65)⟩,⟨(R u20 Z979 20),(R Z4518 u102 102),Z7589,(R u20 Z979 20)⟩,⟨(R u108 Z1846 108),Z5153,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2695 u84 84),Z5962,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z426 1),Z3758,(R Z6915 u118 118),(R u1 Z426 1)⟩,⟨Z1264,Z4737,(R (R Z7851 u110 110) u118 118),Z1264⟩,⟨(R u104 Z2064 104),Z5528,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2946 113),Z6147,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z593,(R Z4016 u102 102),(R Z7066 u118 118),Z593⟩,⟨Z1395,Z4900,Z1395,Z1395⟩,⟨(R u108 Z2285 108),Z5643,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3115,Z6328,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3320,Z6708,(R u65 Z69 65)⟩,⟨(R u15 Z765 15),Z4368,Z7282,(R u15 Z765 15)⟩,⟨(R u88 Z1650 88),Z5035,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2542 49),(R Z5792 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z284,Z3619,Z6826,Z284⟩,⟨(R Z1070 u86 86),(R Z4556 u102 102),(R Z7648 u110 110),(R Z1070 u86 86)⟩,⟨Z1871,Z5179,Z1871,Z1871⟩,⟨(R Z2750 u118 118),Z6007,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z482 u42 42),Z3823,Z6961,(R Z482 u42 42)⟩,⟨Z1297,Z4766,Z1297,Z1297⟩,⟨Z2099,Z5548,Z2099,Z2099⟩,⟨Z2995,Z6186,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z621 15),Z4070,(R Z7116 u118 118),(R u15 Z621 15)⟩,⟨(R u20 Z1411 20),Z4920,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2341,Z5671,Z2341,Z2341⟩,⟨(R u127 Z3164 127),Z6455,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,Z6732,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4412,(R Z7341 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1735,(R Z5093 u102 102),Z1735,Z1735⟩,⟨(R Z2593 u118 118),(R Z5816 u102 102),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3658,Z6860,(R u79 Z331 79)⟩,⟨Z1129,(R Z4605 u102 102),(R Z7739 u118 118),Z1129⟩,⟨(R Z1919 u102 102),Z5450,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6044,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u106 Z504 106),Z3861,Z7001,(R u106 Z504 106)⟩,⟨Z1322,(R Z4829 u102 102),Z1322,Z1322⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5576,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3024 63),Z6222,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z678,Z4112,Z7171,Z678⟩,⟨Z1443,Z4976,Z1443,Z1443⟩,⟨(R Z2369 u42 42),Z5713,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),Z6540,(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3259 127),(R Z6596 u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z731 15),Z4168,Z7215,(R u15 Z731 15)⟩,⟨(R u30 (R u22 Z1505 22) 30),(R Z5003 u102 102),(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5751,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩⟩,⟨⟨(R Z190 u84 84),Z3514,Z6763,(R Z190 u84 84)⟩,⟨(R u20 Z926 20),Z4476,Z7450,(R u20 Z926 20)⟩,⟨Z1814,Z5137,Z1814,Z1814⟩,⟨(R u20 Z2657 20),Z5871,(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u104 Z392 104),Z3721,(R Z6899 u118 118),(R u104 Z392 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4696,Z7805,(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z1999 u40 40),Z5504,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2912,Z6108,Z2912,Z2912⟩⟩,⟨⟨Z565,Z3990,Z7041,Z565⟩,⟨Z1371,(R Z4870 u102 102),Z1371,Z1371⟩,⟨(R u108 Z2273 108),Z5614,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3095 u44 44),Z6283,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3292 127),(R Z6667 u118 118),(R u1 Z41 1)⟩,⟨(R u79 Z751 79),Z4324,(R Z7261 u110 110),(R u79 Z751 79)⟩,⟨(R u30 Z1523 30),(R Z5021 u102 102),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u113 Z2528 113),Z5776,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3575,(R Z6791 u118 118),(R u65 Z237 65)⟩,⟨(R u20 Z986 20),Z4536,Z7602,(R u20 Z986 20)⟩,⟨(R u104 Z1850 104),(R Z5157 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2699 u84 84),Z5968,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,Z6929,(R u65 Z440 65)⟩,⟨Z1283,Z4741,Z1283,Z1283⟩,⟨(R u104 Z2074 104),Z5532,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2955 113),Z6159,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4036,Z7072,(R u108 Z601 108)⟩,⟨(R u20 Z1399 20),Z4907,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2295,Z5650,Z2295,Z2295⟩,⟨Z3124,(R Z6344 u118 118),Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z88,Z3325,Z6714,Z88⟩,⟨(R u79 Z785 79),Z4376,(R Z7290 u118 118),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5046,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R Z5803 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3635,Z6840,(R (R Z297 u86 86) u102 102)⟩,⟨Z1075,Z4573,(R Z7663 u110 110),Z1075⟩,⟨Z1879,Z5186,Z1879,Z1879⟩,⟨(R u22 Z2769 22),(R Z6016 u110 110),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z486,Z3829,Z6972,Z486⟩,⟨(R u30 Z1301 30),(R Z4804 u102 102),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R Z2107 u42 42),(R Z5553 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3003 106),Z6196,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4080,Z7134,(R u79 Z645 79)⟩,⟨Z1421,Z4960,Z1421,Z1421⟩,⟨(R Z2345 u110 110),Z5684,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3177,Z6464,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3432,Z6738,(R u20 Z147 20)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4420,(R Z7360 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1761 u102 102),Z5104,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2598 49),Z5827,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3668,(R Z6872 u118 118),(R u79 Z341 79)⟩,⟨(R Z1154 u24 24),(R Z4610 u102 102),(R Z7746 u118 118),(R Z1154 u24 24)⟩,⟨Z1929,Z5460,Z1929,Z1929⟩,⟨(R u127 Z2847 127),Z6064,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3866,(R Z7012 u110 110),(R u15 Z513 15)⟩,⟨Z1329,Z4845,Z1329,Z1329⟩,⟨Z2189,Z5581,Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R Z6227 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4120,Z7176,(R u30 Z690 30)⟩,⟨Z1447,Z4981,Z1447,Z1447⟩,⟨(R Z2374 u42 42),(R Z5717 u102 102),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3235 63),(R Z6556 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3248 127),(R Z6564 u118 118),(R u1 Z5 1)⟩,⟨(R Z718 u94 94),Z4138,Z7185,(R Z718 u94 94)⟩,⟨Z1492,Z4988,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5723 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u20 Z153 20),Z3439,Z6747,(R u20 Z153 20)⟩,⟨(R u22 (R u20 Z876 20) 22),(R Z4436 u102 102),Z7376,(R u22 (R u20 Z876 20) 22)⟩,⟨Z1783,Z5112,Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z5836,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z353,Z3683,Z6882,Z353⟩,⟨(R u88 Z1162 88),Z4628,Z7767,(R u88 Z1162 88)⟩,⟨Z1934,Z5470,Z1934,Z1934⟩,⟨Z2859,(R Z6087 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z531 15),Z3880,Z7024,(R u15 Z531 15)⟩,⟨(R Z1337 u94 94),Z4853,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2214 u44 44),Z5586,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),Z6236,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3265 63),(R Z6615 u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z739 15),Z4178,Z7230,(R u15 Z739 15)⟩,⟨(R u30 Z1510 30),Z5009,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2514 49),(R Z5757 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3536,Z6770,(R u1 Z200 1)⟩,⟨(R Z966 u84 84),Z4502,(R Z7466 u118 118),(R Z966 u84 84)⟩,⟨Z1822,Z5145,Z1822,Z1822⟩,⟨(R u20 Z2665 20),Z5922,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z406,Z3739,Z6905,Z406⟩,⟨Z1248,Z4716,Z7816,Z1248⟩,⟨(R u104 Z2007 104),(R Z5512 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2927 49),Z6123,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z579,Z4000,(R Z7049 u110 110),Z579⟩,⟨Z1382,Z4877,Z1382,Z1382⟩,⟨(R u108 Z2278 108),(R Z5622 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3106,Z6292,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3298 127),(R (R Z6695 u110 110) u118 118),(R u65 Z62 65)⟩,⟨Z758,Z4348,(R Z7268 u110 110),Z758⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5027 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z5784,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3596,(R Z6816 u118 118),(R u22 Z259 22)⟩,⟨(R (R u20 Z996 20) u24 24),Z4544,(R Z7627 u110 110),(R (R u20 Z996 20) u24 24)⟩,⟨(R u104 Z1856 104),(R Z5163 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2717 49),Z5990,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3771,Z6936,(R u65 Z450 65)⟩,⟨(R u30 Z1289 30),Z4749,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5538,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2978,Z6168,Z2978,Z2978⟩⟩,⟨⟨(R u108 Z607 108),Z4049,Z7097,(R u108 Z607 108)⟩,⟨Z1404,(R Z4912 u102 102),Z1404,Z1404⟩,⟨Z2313,Z5659,Z2313,Z2313⟩,⟨(R u63 Z3140 63),Z6420,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3380,Z6722,(R u1 Z104 1)⟩,⟨(R u79 Z790 79),(R Z4388 u102 102),(R Z7305 u118 118),(R u79 Z790 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5051,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z5809 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3644,Z6848,(R u15 Z305 15)⟩,⟨(R u30 (R u22 Z1085 22) 30),Z4580,(R Z7684 u110 110),(R u30 (R u22 Z1085 22) 30)⟩,⟨Z1892,Z5191,Z1892,Z1892⟩,⟨(R u63 Z2811 63),(R Z6024 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z496,Z3842,Z6981,Z496⟩,⟨(R u30 Z1306 30),(R Z4817 u102 102),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5558 u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3008 106),Z6203,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z657 79),Z4097,(R Z7148 u110 110),(R u79 Z657 79)⟩,⟨Z1430,Z4965,Z1430,Z1430⟩,⟨Z2356,Z5705,Z2356,Z2356⟩,⟨(R u30 Z3196 30),Z6484,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3252 127),Z6579,(R u1 Z12 1)⟩,⟨(R (R Z722 u94 94) u110 110),Z4146,Z7192,(R (R Z722 u94 94) u110 110)⟩,⟨(R Z1496 u94 94),Z4992,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5731,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z159,Z3463,Z6752,Z159⟩,⟨(R (R Z912 u84 84) u86 86),Z4456,(R Z7395 u118 118),(R (R Z912 u84 84) u86 86)⟩,⟨Z1789,(R Z5118 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z5863,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3697,Z6886,(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1216 88),Z4644,Z7773,(R u88 Z1216 88)⟩,⟨Z1944,(R Z5477 u102 102),Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6095 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z545 79),Z3885,(R Z7033 u110 110),(R u79 Z545 79)⟩,⟨Z1343,(R Z4859 u102 102),Z1343,Z1343⟩,⟨(R u108 Z2224 108),Z5598,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,Z6256,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3269 63),(R Z6624 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z744 79),Z4186,(R Z7236 u118 118),(R u79 Z744 79)⟩,⟨(R u30 (R u22 Z1514 22) 30),Z5013,(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u49 Z2518 49),Z5762,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3543,Z6778,(R u1 Z213 1)⟩,⟨(R u20 Z973 20),Z4510,(R Z7486 u118 118),(R u20 Z973 20)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5149,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2678,Z5956,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z415 1),Z3747,Z6911,(R u1 Z415 1)⟩,⟨Z1259,Z4728,(R Z7840 u118 118),Z1259⟩,⟨(R u104 Z2061 104),Z5521,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2935,Z6136,Z2935,Z2935⟩⟩,⟨⟨(R Z589 u44 44),Z4007,Z7055,(R Z589 u44 44)⟩,⟨Z1392,Z4894,Z1392,Z1392⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5628,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3112,Z6312,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,(R Z6703 u118 118),(R u65 Z66 65)⟩,⟨(R u15 Z762 15),Z4362,(R Z7279 u110 110),(R u15 Z762 15)⟩,⟨Z1606,Z5032,Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z5788,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3616,Z6821,(R u22 Z267 22)⟩,⟨(R u22 Z1027 22),Z4552,(R Z7632 u118 118),(R u22 Z1027 22)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5168,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u113 Z2743 113),Z5996,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z471,Z3794,Z6943,Z471⟩,⟨(R u30 Z1294 30),Z4758,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2083,(R Z5542 u102 102),Z2083,Z2083⟩,⟨(R Z2990 u42 42),Z6176,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u108 Z611 108),Z4064,Z7106,(R u108 Z611 108)⟩,⟨(R u20 Z1408 20),Z4917,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2338,Z5668,Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R Z6442 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,(R Z6729 u118 118),(R u65 Z118 65)⟩,⟨(R u79 Z794 79),Z4402,Z7334,(R u79 Z794 79)⟩,⟨Z1724,Z5055,Z1724,Z1724⟩,⟨(R u113 Z2575 113),(R Z5813 u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3652,(R Z6854 u118 118),(R u15 Z318 15)⟩,⟨(R u22 Z1095 22),(R Z4600 u102 102),Z7733,(R u22 Z1095 22)⟩,⟨Z1897,Z5429,Z1897,Z1897⟩,⟨(R u63 Z2821 63),Z6036,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u106 Z501 106),Z3854,Z6998,(R u106 Z501 106)⟩,⟨Z1316,Z4824,Z1316,Z1316⟩,⟨(R u106 Z2171 106),Z5564,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3013,(R Z6218 u110 110),Z3013,Z3013⟩⟩,⟨⟨Z669,Z4108,(R Z7167 u110 110),Z669⟩,⟨Z1439,(R Z4970 u102 102),Z1439,Z1439⟩,⟨Z2363,Z5709,Z2363,Z2363⟩,⟨(R (R Z3225 u94 94) u118 118),Z6535,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3256 127),Z6591,(R u65 Z20 65)⟩,⟨(R u15 Z728 15),(R Z4154 u102 102),(R Z7198 u110 110),(R u15 Z728 15)⟩,⟨(R u30 (R u22 Z1502 22) 30),Z5000,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5748,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩⟩,⟨⟨Z176,Z3508,(R Z6760 u110 110),Z176⟩,⟨Z917,Z4468,Z7422,Z917⟩,⟨Z1808,Z5128,Z1808,Z1808⟩,⟨Z2652,Z5868,Z2652,Z2652⟩⟩,⟨⟨(R u88 Z385 88),Z3706,Z6892,(R u88 Z385 88)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4684,(R (R Z7792 u110 110) u118 118),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨(R u104 Z2902 104),Z6103,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z556 79),Z3976,Z7037,(R u79 Z556 79)⟩,⟨Z1366,Z4865,Z1366,Z1366⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5606,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3092 u44 44),Z6272,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3273 63),(R Z6660 u110 110),(R u1 Z38 1)⟩,⟨(R u79 Z748 79),Z4318,(R Z7253 u110 110),(R u79 Z748 79)⟩,⟨(R u30 (R u22 Z1518 22) 30),Z5018,(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u113 Z2525 113),Z5767,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3561,Z6785,(R u65 Z227 65)⟩,⟨(R u20 Z980 20),(R Z4520 u102 102),(R Z7593 u110 110),(R u20 Z980 20)⟩,⟨Z1847,Z5154,Z1847,Z1847⟩,⟨(R Z2696 u84 84),Z5963,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z429,Z3759,Z6916,Z429⟩,⟨Z1265,Z4738,(R Z7852 u118 118),Z1265⟩,⟨(R u104 Z2065 104),Z5529,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),Z6148,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z595 108),Z4020,Z7067,(R u108 Z595 108)⟩,⟨(R u20 Z1396 20),Z4901,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u108 Z2287 108),Z5644,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3116 108),(R Z6336 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3321,(R Z6711 u118 118),(R u65 Z70 65)⟩,⟨(R u15 Z766 15),Z4370,(R Z7287 u110 110),(R u15 Z766 15)⟩,⟨(R u88 Z1652 88),Z5042,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2543 49),(R Z5794 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3620,(R Z6827 u118 118),(R Z294 u86 86)⟩,⟨(R Z1071 u86 86),Z4560,Z7649,(R Z1071 u86 86)⟩,⟨Z1873,Z5180,Z1873,Z1873⟩,⟨(R u22 Z2763 22),Z6008,(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R Z483 u42 42),Z3826,(R Z6967 u110 110),(R Z483 u42 42)⟩,⟨Z1298,Z4767,Z1298,Z1298⟩,⟨Z2102,Z5549,Z2102,Z2102⟩,⟨(R u106 Z2997 106),Z6188,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z622 15),Z4072,Z7117,(R u15 Z622 15)⟩,⟨(R u20 Z1412 20),Z4956,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2342 u110 110),(R Z5677 u102 102),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3165 127),Z6456,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,Z6733,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4413,Z7342,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1736 u42 42),Z5098,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2594,Z5823,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z334 79),Z3661,(R Z6861 u118 118),(R u79 Z334 79)⟩,⟨(R Z1150 u24 24),(R Z4606 u102 102),Z7740,(R Z1150 u24 24)⟩,⟨(R Z1920 u102 102),Z5451,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6052,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z505 106),Z3862,(R Z7005 u110 110),(R u106 Z505 106)⟩,⟨Z1323,Z4834,Z1323,Z1323⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5577,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3025 63),Z6223,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z686,Z4114,(R Z7172 u118 118),Z686⟩,⟨(R Z1444 u84 84),Z4977,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2370 u42 42),Z5714,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),Z6547,(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3260 127),Z6599,(R u65 Z24 65)⟩,⟨(R u15 Z732 15),Z4169,Z7218,(R u15 Z732 15)⟩,⟨(R u30 Z1506 30),Z5004,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5752,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩⟩,⟨⟨(R Z191 u84 84),Z3515,Z6764,(R Z191 u84 84)⟩,⟨Z960,(R Z4478 u102 102),(R Z7451 u118 118),Z960⟩,⟨Z1815,Z5138,Z1815,Z1815⟩,⟨Z2658,Z5872,Z2658,Z2658⟩⟩,⟨⟨(R u88 Z393 88),Z3722,Z6900,(R u88 Z393 88)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4700,(R Z7806 u118 118),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2001 u40 40),Z5505,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2917 49),Z6110,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z567,Z3992,Z7043,Z567⟩,⟨Z1375,(R Z4872 u102 102),Z1375,Z1375⟩,⟨(R u108 Z2274 108),Z5615,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3096 u44 44),(R Z6286 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3293 127),(R Z6668 u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z752 79),Z4326,Z7262,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5023 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z5779,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3577,Z6792,(R u65 Z238 65)⟩,⟨(R u20 Z990 20),Z4537,Z7604,(R u20 Z990 20)⟩,⟨(R u104 Z1851 104),(R Z5159 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2700,Z5970,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z3763,(R Z6930 u118 118),(R u65 Z441 65)⟩,⟨Z1285,(R Z4742 u102 102),Z1285,Z1285⟩,⟨(R u104 Z2075 104),(R Z5533 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2956 113),Z6160,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z602,Z4040,(R Z7078 u110 110),Z602⟩,⟨Z1400,Z4908,Z1400,Z1400⟩,⟨Z2300,Z5651,Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6347,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,Z6715,(R u1 Z89 1)⟩,⟨(R u79 Z786 79),Z4378,Z7291,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5047,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z5804 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3637,(R Z6844 u110 110),(R (R Z298 u86 86) u102 102)⟩,⟨(R u30 (R u22 Z1081 22) 30),Z4575,(R Z7665 u118 118),(R u30 (R u22 Z1081 22) 30)⟩,⟨Z1880,Z5187,Z1880,Z1880⟩,⟨(R u22 Z2773 22),Z6019,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u106 Z489 106),Z3830,Z6974,(R u106 Z489 106)⟩,⟨Z1302,Z4813,Z1302,Z1302⟩,⟨(R Z2108 u42 42),(R Z5554 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3004,Z6198,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z646 79),Z4084,(R Z7135 u118 118),(R u79 Z646 79)⟩,⟨Z1423,Z4961,Z1423,Z1423⟩,⟨Z2347,Z5701,Z2347,Z2347⟩,⟨Z3189,Z6472,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z148,Z3433,Z6740,Z148⟩,⟨(R u113 (R u65 Z856 65) 113),Z4422,Z7361,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z5105,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z5828,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3670,(R Z6878 u110 110),(R u79 Z343 79)⟩,⟨(R u88 Z1156 88),(R Z4612 u102 102),Z7747,(R u88 Z1156 88)⟩,⟨Z1930,Z5462,Z1930,Z1930⟩,⟨(R u127 Z2849 127),Z6068,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3868,Z7013,(R u15 Z518 15)⟩,⟨Z1330,Z4848,Z1330,Z1330⟩,⟨Z2203,Z5582,Z2203,Z2203⟩,⟨(R u127 Z3050 127),(R Z6228 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u30 Z691 30),Z4130,Z7178,(R u30 Z691 30)⟩,⟨(R u30 Z1452 30),(R Z4982 u102 102),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2401,(R Z5719 u102 102),Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6558,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3249 127),Z6567,(R u1 Z7 1)⟩,⟨(R Z719 u110 110),Z4140,(R Z7186 u118 118),(R Z719 u110 110)⟩,⟨Z1493,Z4989,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5724 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u20 Z155 20),Z3451,Z6748,(R u20 Z155 20)⟩,⟨(R u22 (R u20 Z877 20) 22),Z4440,Z7385,(R u22 (R u20 Z877 20) 22)⟩,⟨Z1786,Z5113,Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z5853,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3684,(R Z6883 u118 118),(R Z375 u40 40)⟩,⟨Z1168,Z4632,(R Z7768 u118 118),Z1168⟩,⟨Z1941,Z5471,Z1941,Z1941⟩,⟨(R Z2880 u40 40),(R Z6088 u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z539 79),Z3881,(R Z7025 u118 118),(R u79 Z539 79)⟩,⟨(R Z1339 u94 94),Z4855,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2215,(R Z5589 u102 102),Z2215,Z2215⟩,⟨(R u127 Z3062 127),Z6244,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3266 63),(R Z6616 u110 110),(R u65 Z29 65)⟩,⟨(R u15 Z741 15),Z4180,Z7232,(R u15 Z741 15)⟩,⟨(R u30 (R u22 Z1511 22) 30),Z5010,(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u49 Z2515 49),(R Z5758 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3539,(R Z6775 u110 110),(R u1 Z201 1)⟩,⟨(R Z967 u84 84),Z4504,Z7467,(R Z967 u84 84)⟩,⟨Z1828,Z5146,Z1828,Z1828⟩,⟨(R u20 Z2666 20),(R Z5938 u110 110),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u1 Z408 1),Z3742,Z6907,(R u1 Z408 1)⟩,⟨Z1251,Z4720,(R Z7817 u118 118),Z1251⟩,⟨(R u104 Z2009 104),Z5517,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2929 49),Z6131,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z586,Z4002,Z7050,Z586⟩,⟨Z1388,Z4890,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5623 u102 102),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3107 108),Z6298,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3299 127),(R (R Z6696 u110 110) u118 118),(R u65 Z63 65)⟩,⟨(R u15 Z759 15),Z4356,Z7269,(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5028 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z5785,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3604,Z6817,(R u22 Z261 22)⟩,⟨Z1023,Z4546,(R (R Z7628 u110 110) u118 118),Z1023⟩,⟨(R u104 Z1857 104),(R Z5164 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2719 49),Z5991,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3773,Z6937,(R u65 Z452 65)⟩,⟨Z1290,Z4750,Z1290,Z1290⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5539,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2986 u42 42),Z6171,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z608,Z4050,Z7098,Z608⟩,⟨(R u20 Z1405 20),Z4913,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2314,Z5661,Z2314,Z2314⟩,⟨(R u127 Z3151 127),Z6428,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,Z6723,(R u65 Z115 65)⟩,⟨(R u79 Z791 79),Z4392,Z7329,(R u79 Z791 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),(R Z5810 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3645,Z6850,(R u15 Z308 15)⟩,⟨(R u22 Z1086 22),Z4584,(R Z7685 u118 118),(R u22 Z1086 22)⟩,⟨Z1893,Z5192,Z1893,Z1893⟩,⟨(R u63 Z2814 63),Z6027,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z497,Z3847,Z6992,Z497⟩,⟨(R u30 Z1307 30),Z4818,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5561,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3009,Z6204,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z658 79),Z4098,Z7149,(R u79 Z658 79)⟩,⟨Z1432,Z4966,Z1432,Z1432⟩,⟨Z2357,Z5706,Z2357,Z2357⟩,⟨(R u30 Z3197 30),(R Z6487 u118 118),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3253 127),Z6580,(R u1 Z15 1)⟩,⟨(R (R Z723 u94 94) u110 110),Z4148,Z7193,(R (R Z723 u94 94) u110 110)⟩,⟨(R Z1497 u94 94),(R Z4993 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z5740,Z2454,Z2454⟩⟩,⟨⟨(R u20 Z160 20),Z3464,Z6754,(R u20 Z160 20)⟩,⟨(R (R Z913 u84 84) u86 86),Z4460,Z7396,(R (R Z913 u84 84) u86 86)⟩,⟨Z1791,Z5123,Z1791,Z1791⟩,⟨(R u113 Z2636 113),Z5864,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3699,Z6888,(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1217 88),Z4648,Z7775,(R u88 Z1217 88)⟩,⟨(R Z1946 u40 40),(R Z5479 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6096 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z550 79),Z3886,(R Z7034 u118 118),(R u79 Z550 79)⟩,⟨Z1362,Z4860,Z1362,Z1362⟩,⟨Z2235,(R Z5599 u102 102),Z2235,Z2235⟩,⟨Z3073,Z6260,Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3270 63),Z6627,Z35⟩,⟨(R u79 Z745 79),Z4188,Z7237,(R u79 Z745 79)⟩,⟨(R u30 (R u22 Z1515 22) 30),Z5015,(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u49 Z2520 49),Z5763,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3553,Z6781,(R u65 Z221 65)⟩,⟨(R u20 Z974 20),Z4512,(R Z7488 u118 118),(R u20 Z974 20)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5151,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2684,Z5959,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z421 1),Z3749,(R Z6913 u110 110),(R u1 Z421 1)⟩,⟨Z1260,Z4732,(R Z7842 u118 118),Z1260⟩,⟨(R u104 Z2062 104),Z5522,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2940 113),Z6139,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z590 u44 44),Z4012,Z7058,(R Z590 u44 44)⟩,⟨Z1393,Z4898,Z1393,Z1393⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5629,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3113 108),Z6316,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3318,(R Z6704 u118 118),(R u65 Z67 65)⟩,⟨(R u15 Z763 15),Z4364,Z7280,(R u15 Z763 15)⟩,⟨(R Z1631 u24 24),Z5033,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2540 113),(R Z5790 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z269,Z3617,Z6823,Z269⟩,⟨Z1049,(R Z4553 u102 102),Z7643,Z1049⟩,⟨(R u104 Z1863 104),Z5171,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2744 113),Z5998,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z480,Z3810,(R Z6944 u118 118),Z480⟩,⟨(R u30 Z1295 30),(R Z4759 u102 102),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2095,Z5546,Z2095,Z2095⟩,⟨(R Z2991 u42 42),Z6182,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z612,Z4066,(R Z7114 u110 110),Z612⟩,⟨(R u20 Z1409 20),Z4918,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2339,Z5669,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z6444 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,Z6730,(R u65 Z126 65)⟩,⟨Z810,Z4404,(R Z7339 u110 110),Z810⟩,⟨(R Z1733 u42 42),Z5056,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2576 113),(R Z5814 u102 102),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3654,Z6855,(R u15 Z320 15)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R Z4601 u102 102),Z7735,(R u30 (R u22 Z1096 22) 30)⟩,⟨Z1911,Z5439,Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6038,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z502,Z3858,(R Z6999 u118 118),Z502⟩,⟨Z1317,Z4825,Z1317,Z1317⟩,⟨(R u106 Z2172 106),Z5574,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3018,(R Z6219 u110 110),Z3018,Z3018⟩⟩,⟨⟨Z671,Z4109,(R (R Z7168 u110 110) u118 118),Z671⟩,⟨(R Z1441 u84 84),Z4971,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2364,Z5711,Z2364,Z2364⟩,⟨(R (R Z3226 u94 94) u110 110),Z6536,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3257 127),Z6592,(R u65 Z21 65)⟩,⟨(R u15 Z729 15),(R Z4156 u102 102),Z7199,(R u15 Z729 15)⟩,⟨(R u30 Z1503 30),Z5001,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2477 u44 44),Z5749,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R Z188 u84 84),Z3510,Z6761,(R Z188 u84 84)⟩,⟨(R u20 Z922 20),Z4470,(R Z7432 u118 118),(R u20 Z922 20)⟩,⟨Z1812,(R Z5129 u102 102),Z1812,Z1812⟩,⟨(R u20 Z2654 20),Z5869,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3716,Z6893,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4688,(R Z7794 u118 118),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1989,Z5499,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6104,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z557 79),Z3978,Z7038,(R u79 Z557 79)⟩,⟨Z1369,Z4866,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5608 u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3093,(R Z6279 u110 110),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3274 63),Z6663,(R u1 Z39 1)⟩,⟨(R u79 Z749 79),Z4320,Z7254,(R u79 Z749 79)⟩,⟨(R u30 Z1519 30),Z5019,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2526 113),Z5774,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3564,(R Z6789 u110 110),(R u65 Z232 65)⟩,⟨(R u20 Z984 20),Z4522,Z7594,(R u20 Z984 20)⟩,⟨Z1848,Z5155,Z1848,Z1848⟩,⟨(R Z2697 u84 84),Z5964,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,Z6917,(R u65 Z434 65)⟩,⟨Z1268,Z4739,Z1268,Z1268⟩,⟨(R u104 Z2066 104),Z5530,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2952 113),(R Z6155 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z599,Z4028,Z7069,Z599⟩,⟨Z1397,Z4903,Z1397,Z1397⟩,⟨(R u108 Z2288 108),Z5647,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3117 108),Z6340,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,(R Z6712 u118 118),(R u65 Z71 65)⟩,⟨(R u15 Z767 15),Z4372,(R (R Z7288 u110 110) u118 118),(R u15 Z767 15)⟩,⟨(R Z1655 u94 94),Z5044,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2544 49),(R Z5795 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3632,Z6828,(R Z295 u102 102)⟩,⟨(R Z1072 u86 86),Z4568,(R Z7650 u118 118),(R Z1072 u86 86)⟩,⟨Z1874,Z5182,Z1874,Z1874⟩,⟨Z2767,(R Z6014 u110 110),Z2767,Z2767⟩⟩,⟨⟨(R Z484 u42 42),Z3827,(R Z6969 u118 118),(R Z484 u42 42)⟩,⟨(R u30 Z1299 30),Z4799,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2104 u42 42),Z5550,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2998,Z6194,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z632 15),Z4074,Z7129,(R u15 Z632 15)⟩,⟨Z1413,(R Z4957 u102 102),Z1413,Z1413⟩,⟨(R Z2343 u110 110),(R Z5678 u102 102),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3166 127),Z6459,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3418,Z6735,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4415,Z7353,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1737 u42 42),Z5101,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2596 49),Z5824,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3665,(R Z6870 u110 110),(R u79 Z335 79)⟩,⟨(R Z1151 u24 24),(R Z4607 u102 102),(R Z7744 u110 110),(R Z1151 u24 24)⟩,⟨(R Z1922 u102 102),Z5454,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6056,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z506,Z3863,Z7006,Z506⟩,⟨Z1324,Z4838,Z1324,Z1324⟩,⟨(R u106 Z2182 106),Z5579,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3037 63),Z6224,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u30 Z688 30),Z4116,Z7173,(R u30 Z688 30)⟩,⟨(R Z1445 u84 84),Z4978,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2371 u42 42),Z5715,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3233 63),Z6548,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3261 127),Z6600,(R u65 Z25 65)⟩,⟨(R u15 Z735 15),Z4172,(R Z7223 u110 110),(R u15 Z735 15)⟩,⟨(R u30 Z1507 30),Z5006,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5753 u102 102),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩⟩,⟨⟨(R Z192 u84 84),Z3517,Z6766,(R Z192 u84 84)⟩,⟨Z961,Z4496,Z7452,Z961⟩,⟨Z1817,(R Z5139 u102 102),Z1817,Z1817⟩,⟨Z2661,Z5882,Z2661,Z2661⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3724,Z6901,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1235,Z4704,(R Z7812 u110 110),Z1235⟩,⟨(R Z2002 u40 40),Z5506,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),Z6112,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z568,Z3994,Z7044,Z568⟩,⟨Z1376,(R Z4873 u102 102),Z1376,Z1376⟩,⟨(R u108 Z2275 108),Z5616,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3097 u44 44),(R Z6287 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3294 127),Z6672,(R u1 Z43 1)⟩,⟨(R u79 Z753 79),Z4332,(R Z7263 u118 118),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5024 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z5780,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3578,Z6806,(R u65 Z239 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z4538,(R Z7608 u110 110),(R (R u20 Z991 20) u24 24)⟩,⟨(R u108 Z1852 108),(R Z5160 u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2706 49),Z5980,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3764,Z6931,(R u65 Z446 65)⟩,⟨Z1286,Z4746,Z1286,Z1286⟩,⟨(R u104 Z2076 104),Z5534,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2958 113),(R Z6163 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z604 108),Z4044,Z7079,(R u108 Z604 108)⟩,⟨Z1401,Z4909,Z1401,Z1401⟩,⟨Z2301,Z5652,Z2301,Z2301⟩,⟨(R u63 Z3128 63),Z6348,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,Z6716,(R u1 Z91 1)⟩,⟨(R u79 Z787 79),Z4380,(R Z7292 u118 118),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5048,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z5806 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3639,Z6845,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1082 22),Z4576,Z7675,(R u22 Z1082 22)⟩,⟨Z1885,Z5188,Z1885,Z1885⟩,⟨Z2774,Z6020,Z2774,Z2774⟩⟩,⟨⟨Z491,Z3831,(R Z6978 u110 110),Z491⟩,⟨Z1303,Z4814,Z1303,Z1303⟩,⟨(R u106 Z2110 106),(R Z5555 u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),Z6199,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4086 u102 102),Z7136,(R u79 Z647 79)⟩,⟨Z1424,Z4962,Z1424,Z1424⟩,⟨Z2350,Z5702,Z2350,Z2350⟩,⟨Z3191,(R Z6480 u110 110),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3434,(R Z6744 u110 110),(R u20 Z149 20)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4424,Z7367,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1770,(R Z5106 u102 102),Z1770,Z1770⟩,⟨(R u113 Z2621 113),Z5832,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3672,(R (R Z6879 u110 110) u118 118),(R u79 Z344 79)⟩,⟨(R u88 Z1158 88),(R Z4616 u102 102),(R Z7763 u110 110),(R u88 Z1158 88)⟩,⟨Z1931,(R Z5464 u102 102),Z1931,Z1931⟩,⟨(R u127 Z2850 127),Z6072,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3874,(R Z7014 u118 118),(R u15 Z519 15)⟩,⟨Z1334,Z4849,Z1334,Z1334⟩,⟨Z2204,Z5583,Z2204,Z2204⟩,⟨(R u127 Z3051 127),Z6231,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z693,Z4132,Z7179,Z693⟩,⟨Z1473,Z4983,Z1473,Z1473⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5720 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),Z6559,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37195 ok37195)
