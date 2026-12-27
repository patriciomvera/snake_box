import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s22932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135017066924834832) (lf 57349) (lf 57349)) (node (lf 59927477723173) (lf 1098983323579875366) (lf 59927477723173) (lf 59927477723173)) (node (lf 1567303803656110108) (lf 8117306064141126238228) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658034753) (lf 9003074076237361938520) (lf 8658034753) (lf 8658034753))) (node (node (lf 5033271307) (lf 1116998268757737516) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974220161174) (lf 1062926485121237000) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16040911015) (lf 9002776810074652622884) (lf 16040911015) (lf 16040911015)) (lf 3195187)) (node (node (lf 10537312403) (lf 927851487286640704) (lf 10537312403) (lf 10537312403)) (node (lf 1614019) (lf 120952453529608) (lf 1614019) (lf 1614019)) (node (lf 7852679251) (lf 7748515307749944885286) (lf 7852679251) (lf 7852679251)) (lf 3539291)) (node (node (lf 221199) (lf 105015977410568) (lf 221199) (lf 221199)) (node (lf 1089990970752647314) (lf 8707601870102859120652) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 1062957271447273528) (lf 8255135803) (lf 8255135803)) (lf 13423370284))) (node (node (node (lf 1335431) (lf 1080949679992438812) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 107764957921348) (lf 131403384971407) (lf 131403384971407)) (node (lf 1802456) (lf 9002812830075578630164) (lf 1802456) (lf 1802456)) (lf 3252619)) (node (node (lf 9731940491) (lf 1117012562409111596) (lf 9731940491) (lf 9731940491)) (node (lf 138001260109995) (lf 765702099425329160) (lf 138001260109995) (lf 138001260109995)) (node (lf 7181262891) (lf 90166933258276) (lf 7181262891) (lf 7181262891)) (lf 3375425)) (node (node (lf 14429905047) (lf 9150666030031676768320) (lf 14429905047) (lf 14429905047)) (node (lf 118211393167559) (lf 990899676335603720) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727329415253) (lf 990885382684344362) (lf 68727329415253) (lf 68727329415253)) (lf 3195245)) (node (node (lf 319523) (lf 666609717040283660) (lf 319523) (lf 319523)) (node (lf 48933972254741) (lf 8707628891700623392780) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329235005) (lf 134148204068920) (lf 68727329235005) (lf 68727329235005)) (lf 1135014321366990912))) (node (node (node (lf 4630683653) (lf 9150449837458353291292) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 115455096930378) (lf 16308953267) (lf 16308953267)) (node (lf 1990887) (lf 8707709960891962720276) (lf 1990887) (lf 1990887)) (lf 3490065)) (node (node (lf 13892706439) (lf 963865983540953134) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311901) (lf 91264431472648) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175177957) (lf 9002893903664964468772) (lf 16175177957) (lf 16175177957)) (lf 3260743)) (node (node (lf 14698111123) (lf 1117012567778066522) (lf 14698111123) (lf 14698111123)) (node (lf 12175256455500754599946) (lf 1062964968028782600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147447) (lf 97863514652722) (lf 8121147447) (lf 8121147447)) (lf 3309941)) (node (node (lf 56628540137479) (lf 76972794044428) (lf 56628540137479) (lf 56628540137479)) (node (lf 1108004270018969750) (lf 1098955282677432332) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104127525053) (lf 891820483325509700) (lf 139104127525053) (lf 139104127525053)) (lf 136347495596067))) (node (node (node (lf 4765048839) (lf 1134992876326518812) (lf 4765048839) (lf 4765048839)) (node (lf 134153036513444) (lf 129749620686943) (lf 134153036513444) (lf 134153036513444)) (node (lf 7852564517) (lf 9003001981259928535060) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 5570224147) (lf 981884780365381686) (lf 5570224147) (lf 5570224147)) (node (lf 1564859) (lf 97860293378056) (lf 1564859) (lf 1564859)) (node (lf 16040943791) (lf 1062939679261524004) (lf 16040943791) (lf 16040943791)) (lf 3227987)) (node (node (lf 85837127663781805736230924) (lf 1117010363385823316) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13893157006) (lf 6936642381429482881036) (lf 13893157006) (lf 13893157006)) (node (lf 66528306077785) (lf 1062947375842918450) (lf 66528306077785) (lf 66528306077785)) (lf 3383707)) (node (node (lf 90068884532267569981440010) (lf 891817740586237988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 2040025) (lf 76972793872396) (lf 2040025) (lf 2040025)) (node (lf 2105595) (lf 9003074065242245660740) (lf 2105595) (lf 2105595)) (lf 1116971880478507024)))) (node (node (node (node (lf 548869) (lf 1080943082922999824) (lf 548869) (lf 548869)) (node (lf 11068532865973856059404) (lf 891817740988891178) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14832853149) (lf 6936723450620822208532) (lf 14832853149) (lf 14832853149)) (lf 17249050817)) (node (node (lf 10403029131) (lf 117661166649388) (lf 10403029131) (lf 10403029131)) (node (lf 171531867521081) (lf 765693303332175880) (lf 171531867521081) (lf 171531867521081)) (node (lf 1108016365720617126) (lf 7748434241857140441124) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359031)) (node (node (lf 1286293) (lf 1080973874617516096) (lf 1286293) (lf 1286293)) (node (lf 1459221260487139394) (lf 882808885621522440) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577896691) (lf 9002902911963730853926) (lf 16577896691) (lf 16577896691)) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 108858027065352) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327403610195) (lf 6936723446222775697420) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980598971) (lf 118753161986104) (lf 16980598971) (lf 16980598971)) (lf 1116999921649516590))) (node (node (node (lf 1597579) (lf 900815593455075356) (lf 1597579) (lf 1597579)) (node (lf 1974447) (lf 990899676537126980) (lf 1974447) (lf 1974447)) (node (lf 843877) (lf 81368826970132) (lf 843877) (lf 843877)) (lf 3522823)) (node (node (lf 10537246853) (lf 900819992709611566) (lf 10537246853) (lf 10537246853)) (node (lf 9224227824150620029082) (lf 882795691481792520) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943787) (lf 7305757420083579682852) (lf 16040943787) (lf 16040943787)) (lf 3506497)) (node (node (lf 14496743572) (lf 1117005970708299854) (lf 14496743572) (lf 14496743572)) (node (lf 7896134315035445444742) (lf 108856617779208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13724936103172250681428) (lf 7231970447087142141994) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3342701)) (node (node (lf 1368227) (lf 860280996711710732) (lf 1368227) (lf 1368227)) (node (lf 64327672045589) (lf 7231925394598193938444) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658288700) (lf 9002893916859104002108) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 119860190797914))) (node (node (node (lf 13221601413) (lf 963880281889751068) (lf 13221601413) (lf 13221601413)) (node (lf 8929061901273685835922) (lf 6980100170) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990851) (lf 882786897804951572) (lf 1990851) (lf 1990851)) (lf 3293461)) (node (node (lf 1140973577) (lf 1135002771931168814) (lf 1140973577) (lf 1140973577)) (node (lf 139101174472891) (lf 1062940778772611080) (lf 139101174472891) (lf 139101174472891)) (node (lf 1957999) (lf 90166933405732) (lf 1957999) (lf 1957999)) (lf 3195211)) (node (node (lf 8043618171440365453450) (lf 1135043458961997944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15906611397) (lf 1098997064119549960) (lf 15906611397) (lf 15906611397)) (node (lf 16712130743) (lf 9002857882564526833714) (lf 16712130743) (lf 16712130743)) (lf 3449251)) (node (node (lf 11745419399) (lf 738671709124853780) (lf 11745419399) (lf 11745419399)) (node (lf 1549304248486510676) (lf 7969840193544191967244) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445872513899808129212) (lf 107759119450180) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1117012567442522202))) (node (node (node (lf 11208417415) (lf 109962840096812) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 738667307118723080) (lf 1499191) (lf 1499191)) (node (lf 15906676901) (lf 6567788577942053109796) (lf 15906676901) (lf 15906676901)) (lf 3162407)) (node (node (lf 12013707411) (lf 864793388674187322) (lf 12013707411) (lf 12013707411)) (node (lf 11806208975238779568160) (lf 945853783786012680) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8855513644349823500462) (lf 801731996895559718) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408215)) (node (node (lf 103914386137229) (lf 1135026961187029076) (lf 103914386137229) (lf 103914386137229)) (node (lf 22549495886) (lf 666609717644263436) (lf 22549495886) (lf 22549495886)) (node (lf 113643749955258445950943320) (lf 891816085010481208) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 13086916643)) (node (node (lf 837765199679471754) (lf 945846088077295652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 67626072694859) (lf 8707836057283482812428) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056439) (lf 8707854103567829532742) (lf 2056439) (lf 2056439)) (lf 783705505637187600)))) (node (node (node (node (lf 155659) (lf 9150666003643397701648) (lf 155659) (lf 155659)) (node (lf 11142328850567594819598) (lf 93465468461098) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810589) (lf 9002758786880050085908) (lf 1810589) (lf 1810589)) (lf 2105585)) (node (node (lf 765696608578928779) (lf 138551887888428) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 67624059232307) (lf 882786895388639240) (lf 67624059232307) (lf 67624059232307)) (node (lf 1621361843598311524) (lf 8707664933691781955620) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3277113)) (node (node (lf 5838921751) (lf 7896134310629814681664) (lf 5838921751) (lf 5838921751)) (node (lf 11953940565910645915652) (lf 972880879511109640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577880275) (lf 9002983976757023670310) (lf 16577880275) (lf 16577880275)) (lf 3228003)) (node (node (lf 1237135) (lf 120952453586952) (lf 1237135) (lf 1237135)) (node (lf 51132995624981) (lf 8707610877302113878028) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250171) (lf 1098993765584617528) (lf 16846250171) (lf 16846250171)) (lf 109964250529850))) (node (node (node (lf 872488965) (lf 9297978754052024352796) (lf 872488965) (lf 872488965)) (node (lf 1974417) (lf 1062957271447494724) (lf 1974417) (lf 1974417)) (node (lf 942183) (lf 1062930883168108564) (lf 942183) (lf 942183)) (lf 3260681)) (node (node (lf 5301723143) (lf 9297996778346138517550) (lf 5301723143) (lf 5301723143)) (node (lf 35738222026797) (lf 972867685371379720) (lf 35738222026797) (lf 35738222026797)) (node (lf 68727060930605) (lf 8117414159328276348964) (lf 68727060930605) (lf 68727060930605)) (lf 3195205)) (node (node (lf 3959660571) (lf 131954818023508) (lf 3959660571) (lf 3959660571)) (node (lf 119310502125765) (lf 1062958370958917640) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712114419) (lf 8707746001783609655338) (lf 16712114419) (lf 16712114419)) (lf 3457393)) (node (node (lf 1315075282931302404) (lf 891789698409218060) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1761367) (lf 846753699786588172) (lf 1761367) (lf 1761367)) (node (lf 139105067245805) (lf 9002956967253887303740) (lf 139105067245805) (lf 139105067245805)) (lf 113262784577614))) (node (node (node (lf 1105927) (lf 1135017067730141212) (lf 1105927) (lf 1105927)) (node (lf 12013838485) (lf 990907373118521426) (lf 12013838485) (lf 12013838485)) (node (lf 7315726437) (lf 9002902902068126203924) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 10035172900632860393480) (lf 9298023804341949300790) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16980123837) (lf 846770192460890120) (lf 16980123837) (lf 16980123837)) (node (lf 7584210991) (lf 8707809048879858073636) (lf 7584210991) (lf 7584210991)) (lf 3178833)) (node (node (lf 33537050976269) (lf 1117005965339295822) (lf 33537050976269) (lf 33537050976269)) (node (lf 15839494340) (lf 129749620686856) (lf 15839494340) (lf 15839494340)) (node (lf 16577781943) (lf 891810589734125618) (lf 16577781943) (lf 16577781943)) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 990873288258060308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564384969) (lf 7305793435686459179020) (lf 14564384969) (lf 14564384969)) (node (lf 1056863) (lf 8707809066472044118084) (lf 1056863) (lf 1056863)) (lf 7084252365015470014480))) (node (node (node (lf 1188959098322862084) (lf 864793387331960876) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339772698647) (lf 76969572139016) (lf 31339772698647) (lf 31339772698647)) (node (lf 1099008066820014244) (lf 6936741473815424745508) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162411)) (node (node (lf 14161436819) (lf 963880283903017018) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705568800) (lf 1062947375842476040) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584194665) (lf 891803990382542886) (lf 7584194665) (lf 7584194665)) (lf 3227993)) (node (node (lf 846763051944411276) (lf 9150566962934502342742) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728595) (lf 6567779557548658819084) (lf 1728595) (lf 1728595)) (node (lf 136905775554777) (lf 990895278289027128) (lf 136905775554777) (lf 136905775554777)) (lf 107212048072720)) (node (node (lf 8633913991695749628042) (lf 90166933577764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 137453719216282) (lf 1062926485121990668) (lf 137453719216282) (lf 137453719216282)) (node (lf 2023615) (lf 1098997064119550026) (lf 2023615) (lf 2023615)) (lf 864770298930003984)))) (node (node (node (node (lf 1204357) (lf 109961632120860) (lf 1204357) (lf 1204357)) (node (lf 11745419407) (lf 129749620613176) (lf 11745419407) (lf 11745419407)) (node (lf 778327) (lf 8707628896098669903892) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 24740957921293) (lf 138546787287084) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393267) (lf 990873288056143880) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315742795) (lf 891802890870915108) (lf 7315742795) (lf 7315742795)) (lf 3391803)) (node (node (lf 1499287) (lf 1080969471202066496) (lf 1499287) (lf 1499287)) (node (lf 1630279) (lf 1098981670956531720) (lf 1630279) (lf 1630279)) (node (lf 16309182643) (lf 846770192461004842) (lf 16309182643) (lf 16309182643)) (lf 3260777)) (node (node (lf 2214830097) (lf 6980100104) (lf 2214830097) (lf 2214830097)) (node (lf 51133264076869) (lf 7231889365801174908940) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727732084845) (lf 1098997064119550008) (lf 68727732084845) (lf 68727732084845)) (lf 963877535526600768))) (node (node (node (lf 1409392645) (lf 9150422815860589019164) (lf 1409392645) (lf 1409392645)) (node (lf 11289920813158002606098) (lf 990900776048754758) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1925349) (lf 846758098772656148) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 13892722831) (lf 1080973873409556526) (lf 13892722831) (lf 13892722831)) (node (lf 68723570860077) (lf 1098968476816801800) (lf 68723570860077) (lf 68723570860077)) (node (lf 13429788191944845590572) (lf 7748515306650433257508) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342661)) (node (node (lf 10537361547) (lf 1080981571735781462) (lf 10537361547) (lf 10537361547)) (node (lf 118760746303684) (lf 6979928072) (lf 118760746303684) (lf 118760746303684)) (node (lf 1135043461982863588) (lf 9003001993354556440618) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3178869)) (node (node (lf 10773348923200854310916) (lf 972854491702034444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119311441748167) (lf 972854491232010252) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653501) (lf 990895279094595644) (lf 141304224653501) (lf 141304224653501)) (lf 117660831105108))) (node (node (node (lf 4764803079) (lf 963856087936303132) (lf 4764803079) (lf 4764803079)) (node (lf 16443220133) (lf 1062968266563772504) (lf 16443220133) (lf 16443220133)) (node (lf 7852630117) (lf 945837292588253204) (lf 7852630117) (lf 7852630117)) (lf 3408159)) (node (node (lf 1543675923) (lf 1080973873946427446) (lf 1543675923) (lf 1543675923)) (node (lf 516155) (lf 990885382684229640) (lf 516155) (lf 516155)) (node (lf 16175194347) (lf 9002983975657512042532) (lf 16175194347) (lf 16175194347)) (lf 3293521)) (node (node (lf 85835946946058649289785356) (lf 9298122896727891165262) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1695823) (lf 6124985642184786214924) (lf 1695823) (lf 1695823)) (node (lf 66528440393833) (lf 8117513246216660074546) (lf 66528440393833) (lf 66528440393833)) (lf 3473789)) (node (node (lf 32438747504683) (lf 860280998322323492) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564384969) (lf 9002893890470824935436) (lf 14564384969) (lf 14564384969)) (node (lf 974959) (lf 9002983993249698086980) (lf 974959) (lf 974959)) (lf 9297861653864642740240))) (node (node (node (lf 145136608681990) (lf 1135009369000722476) (lf 145136608681990) (lf 145136608681990)) (node (lf 135801968418983) (lf 76970780098568) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274535) (lf 7748398213060121411620) (lf 7047274535) (lf 7047274535)) (lf 3408175)) (node (node (lf 1243039678521843730) (lf 1135017069743407162) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 565315) (lf 108856349229064) (lf 565315) (lf 565315)) (node (lf 16175194349) (lf 1098969576328593446) (lf 16175194349) (lf 16175194349)) (lf 3359067)) (node (node (lf 990895282651824268) (lf 81370235961352) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 102158438020455122562727954) (lf 7305649320498383061004) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140754200461528) (lf 891820483057057848) (lf 140754200461528) (lf 140754200461528)) (lf 1116999920441557020)) (node (node (lf 33538124898317) (lf 105014500982822) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133398294557) (lf 738671706507608084) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 9003002015344788996178) (lf 8658067577) (lf 8658067577)) (lf 963880281084444688))))) (node (node (node (node (node (lf 90117) (lf 927820693713305616) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 1098969576328912934) (lf 59926403915789) (lf 59926403915789)) (node (lf 1567320846287716380) (lf 8707601874500905631764) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8657969217) (lf 1062970465587101788) (lf 8657969217) (lf 8657969217))) (node (node (lf 5033287691) (lf 1135012667535654956) (lf 5033287691) (lf 5033287691)) (node (lf 1107989974220062870) (lf 1098955282677071880) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16577781959) (lf 801730897383931940) (lf 16577781959) (lf 16577781959)) (lf 3277107)) (node (node (lf 1220755) (lf 109964048367680) (lf 1220755) (lf 1220755)) (node (lf 1630403) (lf 6979780616) (lf 1630403) (lf 1630403)) (node (lf 7852679219) (lf 8707745999584586399782) (lf 7852679219) (lf 7852679219)) (lf 3244381)) (node (node (lf 778267) (lf 107764957872136) (lf 778267) (lf 778267)) (node (lf 8929206034056095482002) (lf 9002749775282748817420) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 1098986069003108408) (lf 16980599027) (lf 16980599027)) (lf 136352529055788))) (node (node (node (lf 1597575) (lf 1116978477548273692) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 107758515470404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 17181671640) (lf 846758097833099284) (lf 17181671640) (lf 17181671640)) (lf 3285391)) (node (node (lf 10537246859) (lf 1117024657037197356) (lf 10537246859) (lf 10537246859)) (node (lf 138001260109979) (lf 801730896981164040) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040960235) (lf 1062939679261130788) (lf 16040960235) (lf 16040960235)) (lf 3408193)) (node (node (lf 14563860629) (lf 9298276011418640646208) (lf 14563860629) (lf 14563860629)) (node (lf 127008023060679) (lf 107759119400968) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727597867109) (lf 93465468141610) (lf 68727597867109) (lf 68727597867109)) (lf 3244397)) (node (node (lf 352291) (lf 860277698176778252) (lf 352291) (lf 352291)) (node (lf 64327403610133) (lf 9002776796880513089548) (lf 64327403610133) (lf 64327403610133)) (node (lf 68726792364093) (lf 1099008059235991608) (lf 68726792364093) (lf 68726792364093)) (lf 113263121031246))) (node (node (node (lf 4630814725) (lf 9298023790048298139676) (lf 4630814725) (lf 4630814725)) (node (lf 12550824083) (lf 118753631862858) (lf 12550824083) (lf 12550824083)) (node (lf 1892547) (lf 9002857866071852417044) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 13892968591) (lf 981880382318870574) (lf 13892968591) (lf 13892968591)) (node (lf 68723570745373) (lf 945847186716147720) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980517101) (lf 891802893152731172) (lf 16980517101) (lf 16980517101)) (lf 3293511)) (node (node (lf 12550627467) (lf 1135026966287581274) (lf 12550627467) (lf 12550627467)) (node (lf 12175328513094792527882) (lf 1098993765584617480) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986667575) (lf 1098976173398360114) (lf 7986667575) (lf 7986667575)) (lf 3342709)) (node (node (lf 10847144907794593103878) (lf 1062954524816015372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108003719927611542) (lf 7231970430594467725324) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131228) (lf 7969885260326791331908) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 136352529055828))) (node (node (node (lf 79187223900077411688054791) (lf 8043744272225569259548) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 134153036513428) (lf 134148204068959) (lf 134153036513428) (lf 134153036513428)) (node (lf 6778560549) (lf 1062930883168501780) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 5570453523) (lf 1135007169977679926) (lf 5570453523) (lf 5570453523)) (node (lf 1564855) (lf 846774590507466760) (lf 1564855) (lf 1564855)) (node (lf 16040911055) (lf 1098968476817358884) (lf 16040911055) (lf 16040911055)) (lf 3277139)) (node (node (lf 86322065875085) (lf 1135024762163740756) (lf 86322065875085) (lf 86322065875085)) (node (lf 15973605518) (lf 7231790286609372577804) (lf 15973605518) (lf 15973605518)) (node (lf 66528306077753) (lf 1098976173398753330) (lf 66528306077753) (lf 66528306077753)) (lf 3408255)) (node (node (lf 102816082649227) (lf 891802892548751396) (lf 102816082649227) (lf 102816082649227)) (node (lf 16711885001) (lf 8117513225325939146764) (lf 16711885001) (lf 16711885001)) (node (lf 2105591) (lf 7969939304621831503942) (lf 2105591) (lf 2105591)) (lf 1134986279256424464)))) (node (node (node (node (lf 90119) (lf 1116971880478834704) (lf 90119) (lf 90119)) (node (lf 11068532865973856010252) (lf 972870984376451114) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16980353243) (lf 7231871355800711905300) (lf 16980353243) (lf 16980353243)) (lf 17249018097)) (node (node (lf 11476770955) (lf 119860189937708) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 801722100888010760) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044900) (lf 7969795170742057713700) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424567)) (node (node (lf 1220741) (lf 1117002671636545600) (lf 1220741) (lf 1220741)) (node (lf 1459212463387459588) (lf 891816085010481160) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846332147) (lf 91266445033510) (lf 16846332147) (lf 16846332147)) (lf 3514795)) (node (node (lf 1269911) (lf 12818399240) (lf 1269911) (lf 1269911)) (node (lf 48933972369429) (lf 7305658327697637818380) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315739) (lf 6979928120) (lf 16846315739) (lf 16846315739)) (lf 878307492667850806))) (node (node (node (lf 1335443) (lf 783712102706954268) (lf 1335443) (lf 1335443)) (node (lf 16174669969) (lf 107764958167108) (lf 16174669969) (lf 16174669969)) (node (lf 876645) (lf 972858889278521364) (lf 876645) (lf 876645)) (lf 3178761)) (node (node (lf 702640716170477700) (lf 7084387489496965791790) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9224227824150619963546) (lf 891802890870751240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846250155) (lf 846766894865678372) (lf 16846250155) (lf 16846250155)) (lf 3522881)) (node (node (lf 1769622) (lf 1135020369217814606) (lf 1769622) (lf 1769622)) (node (lf 8486430125394151096454) (lf 945864778902454280) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13724918087124272316500) (lf 846770195413827626) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3285391)) (node (node (lf 1400995) (lf 765688908842614796) (lf 1400995) (lf 1400995)) (node (lf 64327135043605) (lf 801717706465624076) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672121417788) (lf 891816087292264508) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 136352865214584))) (node (node (node (lf 13221666949) (lf 981894680399265820) (lf 13221666949) (lf 13221666949)) (node (lf 12685041829) (lf 129755190755402) (lf 12685041829) (lf 12685041829)) (node (lf 1990819) (lf 8707745989688981749780) (lf 1990819) (lf 1990819)) (lf 3326229)) (node (node (lf 1140957193) (lf 900822192269770806) (lf 1140957193) (lf 1140957193)) (node (lf 12685107357) (lf 1098969576328445960) (lf 12685107357) (lf 12685107357)) (node (lf 7584211051) (lf 1062939679261278244) (lf 7584211051) (lf 7584211051)) (lf 3244363)) (node (node (lf 1286173) (lf 963883575726997582) (lf 1286173) (lf 1286173)) (node (lf 14832672909) (lf 120953259130888) (lf 14832672909) (lf 14832672909)) (node (lf 16577880279) (lf 7748515314347014651954) (lf 16577880279) (lf 16577880279)) (lf 3539321)) (node (node (lf 15503581351) (lf 860278798225293332) (lf 15503581351) (lf 15503581351)) (node (lf 189121973370964) (lf 846753702739410956) (lf 189121973370964) (lf 189121973370964)) (node (lf 9335178535360133824700) (lf 7969939303522319876164) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1117024662070427760))) (node (node (node (lf 13355901063) (lf 864791188308672556) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 747674506507681800) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443547845) (lf 6936723459416915230756) (lf 16443547845) (lf 16443547845)) (lf 3211559)) (node (node (lf 14161191059) (lf 9150449853951027707962) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705601592) (lf 972875381952888840) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1974385) (lf 8707664934791293583398) (lf 1974385) (lf 1974385)) (lf 3424599)) (node (node (lf 121506572181645) (lf 1117024657037197396) (lf 121506572181645) (lf 121506572181645)) (node (lf 22549217296) (lf 8707529812508821061644) (lf 22549217296) (lf 22549217296)) (node (lf 113643749955258445950943288) (lf 103359059558456) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 878307490117713936)) (node (node (lf 1053944579064422562) (lf 972867685841567780) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 104576584825608357357961242) (lf 9002983962463372509196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 9003074066341757288518) (lf 2056431) (lf 2056431)) (lf 900819990696345616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298275985030361579536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 1062954526829281322) (lf 11745452199) (lf 11745452199)) (node (lf 16980353181) (lf 765693304271880212) (lf 16980353181) (lf 16980353181)) (lf 17248952513)) (node (node (lf 1155085) (lf 1117005965339246636) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 891794094777597960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1621361844068098150) (lf 9002812838871671652388) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3309881)) (node (node (lf 10256777044238822162438) (lf 8043708263219759530048) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15369576645) (lf 990895278289027080) (lf 15369576645) (lf 15369576645)) (node (lf 16577880243) (lf 1062940778773151782) (lf 16577880243) (lf 16577880243)) (lf 3178857)) (node (node (lf 1564823) (lf 120959097602056) (lf 1564823) (lf 1564823)) (node (lf 64327135158341) (lf 9002758782482003574796) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 990910671452045368) (lf 16846119099) (lf 16846119099)) (lf 109964250579008))) (node (node (node (lf 1409359877) (lf 7084387479601361141788) (lf 1409359877) (lf 1409359877)) (node (lf 131954281660560) (lf 1098986069003329604) (lf 131954281660560) (lf 131954281660560)) (node (lf 942187) (lf 1098959680723943444) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 5301985295) (lf 900825490267832366) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026781) (lf 990882084149297160) (lf 35738222026781) (lf 35738222026781)) (node (lf 13429788193594314408036) (lf 846766896878944292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227973)) (node (node (lf 6107144219) (lf 136352864600148) (lf 6107144219) (lf 6107144219)) (node (lf 118760746303684) (lf 1098987168514752520) (lf 118760746303684) (lf 118760746303684)) (node (lf 16980549875) (lf 9002893906963499352106) (lf 16980549875) (lf 16980549875)) (lf 3482023)) (node (node (lf 1315106069726666786) (lf 105012756299788) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 48934106587207) (lf 882782497342423052) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067180221) (lf 972880880585080892) (lf 139105067180221) (lf 139105067180221)) (lf 963883583041880142))) (node (node (node (lf 1006706695) (lf 927827290783072284) (lf 1006706695) (lf 1006706695)) (node (lf 16443138213) (lf 1062964968028889170) (lf 16443138213) (lf 16443138213)) (node (lf 7852597349) (lf 1098959680724090900) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 9731956877) (lf 927851486615552054) (lf 9731956877) (lf 9731956877)) (node (lf 16980091037) (lf 891806189405683720) (lf 16980091037) (lf 16980091037)) (node (lf 7449960527) (lf 9002956954059747770404) (lf 7449960527) (lf 7449960527)) (lf 3211601)) (node (node (lf 51129237020685) (lf 1135020364117213262) (lf 51129237020685) (lf 51129237020685)) (node (lf 14765555852) (lf 134148204068872) (lf 14765555852) (lf 14765555852)) (node (lf 16577650871) (lf 9002902918560800620594) (lf 16577650871) (lf 16577650871)) (lf 3391869)) (node (node (lf 1368229) (lf 81370840555540) (lf 1368229) (lf 1368229)) (node (lf 16711885015) (lf 7748515293456293724172) (lf 16711885015) (lf 16711885015)) (node (lf 1007735) (lf 9002956971651933814852) (lf 1007735) (lf 1007735)) (lf 900805697044971536))) (node (node (node (lf 1188959098322862084) (lf 109963645501484) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 93696104730989123407855638) (lf 846753699786227720) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892455) (lf 7231889378995314442276) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 1220629) (lf 981894682412531770) (lf 1220629) (lf 1220629)) (node (lf 17248559293) (lf 1098976173398310920) (lf 17248559293) (lf 17248559293)) (node (lf 8657969261) (lf 972868784883171366) (lf 8657969261) (lf 8657969261)) (lf 3277145)) (node (node (lf 990878240020267148) (lf 9298140915524447191126) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50033618231379) (lf 738667308461096972) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956283609) (lf 103361072824376) (lf 141303956283609) (lf 141303956283609)) (lf 878307490923020316)) (node (node (lf 33538124898341) (lf 1062954526426628132) (lf 33538124898341) (lf 33538124898341)) (node (lf 137453652033690) (lf 1098955282677825548) (lf 137453652033690) (lf 137453652033690)) (node (lf 1958079) (lf 8117540285406610391122) (lf 1958079) (lf 1958079)) (lf 9298023783451228373008)))) (node (node (node (node (lf 1597573) (lf 927827290380140572) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 990895278490615868) (lf 16040452263) (lf 16040452263)) (node (lf 778319) (lf 9002776801278559600660) (lf 778319) (lf 778319)) (lf 3195139)) (node (node (lf 9887580933094851559428) (lf 1080981565829988396) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399583387) (lf 81370839941128) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315742763) (lf 90164919992356) (lf 7315742763) (lf 7315742763)) (lf 3506491)) (node (node (lf 1761431) (lf 1116998268757901376) (lf 1761431) (lf 1761431)) (node (lf 12027736550504854511682) (lf 891820483057057800) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224480056519836713138) (lf 882798990016839722) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309929)) (node (node (lf 4362346525) (lf 129755190755336) (lf 4362346525) (lf 4362346525)) (node (lf 64327672078421) (lf 7305676342096147333132) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926889558125) (lf 1062970465587003448) (lf 70926889558125) (lf 70926889558125)) (lf 981891934036115520))) (node (node (node (lf 2483134469) (lf 9297996768450533867548) (lf 2483134469) (lf 2483134469)) (node (lf 11289920815357025861650) (lf 108864469794886) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990885) (lf 7969840197942238478356) (lf 1990885) (lf 1990885)) (lf 3260685)) (node (node (lf 11745222795) (lf 1117002670428586030) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860061) (lf 801731996492808200) (lf 68723570860061) (lf 68723570860061)) (node (lf 13429788193594314358828) (lf 8117450188125295378468) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3162439)) (node (node (lf 12550643867) (lf 1117010368754810966) (lf 12550643867) (lf 12550643867)) (node (lf 14497161414) (lf 134148203823112) (lf 14497161414) (lf 14497161414)) (node (lf 2023543) (lf 1062942977796407338) (lf 2023543) (lf 2023543)) (lf 3195253)) (node (node (lf 1351813) (lf 990868890211549196) (lf 1351813) (lf 1351813)) (node (lf 135804250415303) (lf 990868890009927692) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664527069) (lf 1062952873401057340) (lf 139104664527069) (lf 139104664527069)) (lf 119859854393428))) (node (node (node (lf 4764852231) (lf 981870486714220572) (lf 4764852231) (lf 4764852231)) (node (lf 16443220117) (lf 120953259155548) (lf 16443220117) (lf 16443220117)) (node (lf 7315693637) (lf 9002956945263654748180) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 1812111379) (lf 1117002670965456950) (lf 1812111379) (lf 1812111379)) (node (lf 516151) (lf 93465468026888) (lf 516151) (lf 516151)) (node (lf 16175194343) (lf 990882084955062308) (lf 16175194343) (lf 16175194343)) (lf 3342673)) (node (node (lf 85837127663781805736280084) (lf 9150566958536455831630) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5302214727) (lf 6272559594774731063308) (lf 5302214727) (lf 5302214727)) (node (lf 66528440393785) (lf 9002956961756329164850) (lf 66528440393785) (lf 66528440393785)) (lf 3506557)) (node (node (lf 58827831894059) (lf 765702102982148132) (lf 58827831894059) (lf 58827831894059)) (node (lf 16711885015) (lf 891789699013197836) (lf 16711885015) (lf 16711885015)) (node (lf 974943) (lf 9003002007648207601732) (lf 974943) (lf 974943)) (lf 819734300642869264))) (node (node (node (lf 145136608681988) (lf 109964048203820) (lf 145136608681988) (lf 145136608681988)) (node (lf 135801968320663) (lf 945832893064773640) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986798663) (lf 7969759141945038684196) (lf 7986798663) (lf 7986798663)) (lf 3506479)) (node (node (lf 1243039678052057092) (lf 981886979388637242) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 581699) (lf 4966514696) (lf 581699) (lf 581699)) (node (lf 17248952557) (lf 7305757421183091310630) (lf 17248952557) (lf 17248952557)) (lf 3391835)) (node (node (lf 270363) (lf 105014366601224) (lf 270363) (lf 270363)) (node (lf 1089990970954113218) (lf 7748371178268217606156) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 945863679390810168) (lf 2056315) (lf 2056315)) (lf 1135014318951071772)) (node (node (lf 59927477723179) (lf 860290894061338662) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718605853) (lf 6936714443421567451156) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 1098993765584797778) (lf 8658067569) (lf 8658067569)) (lf 981894679593959440))))) (node (node (node (node (node (lf 155653) (lf 963849490866536464) (lf 155653) (lf 155653)) (node (lf 59927477723149) (lf 882810541734133802) (lf 59927477723149) (lf 59927477723149)) (node (lf 1810651) (lf 9002749779680795328532) (lf 1810651) (lf 1810651)) (node (lf 17249050865) (lf 9003074078436385194076) (lf 17249050865) (lf 17249050865))) (node (node (lf 5033517067) (lf 113263120072748) (lf 5033517067) (lf 5033517067)) (node (lf 66524816023607) (lf 738671705165299720) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577781927) (lf 7231925407792333471780) (lf 16577781927) (lf 16577781927)) (lf 3309875)) (node (node (lf 10537312403) (lf 963880284305670208) (lf 10537312403) (lf 10537312403)) (node (lf 1728707) (lf 129749620293640) (lf 1728707) (lf 1728707)) (node (lf 8255332435) (lf 9002893904764476096550) (lf 8255332435) (lf 8255332435)) (lf 3277149)) (node (node (lf 778263) (lf 107758515421192) (lf 778263) (lf 778263)) (node (lf 51133264076883) (lf 6567788564747913576460) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980599019) (lf 972886377069330488) (lf 16980599019) (lf 16980599019)) (lf 878307492130979886))) (node (node (node (lf 1204363) (lf 1134992876326191132) (lf 1204363) (lf 1204363)) (node (lf 1581231) (lf 945863680263340100) (lf 1581231) (lf 1581231)) (node (lf 2097372) (lf 882786895388934164) (lf 2097372) (lf 2097372)) (lf 3318163)) (node (node (lf 9731940485) (lf 1135039055815114796) (lf 9731940485) (lf 9731940485)) (node (lf 7010609527555859234970) (lf 90163711868936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16846266603) (lf 1098968476816965668) (lf 16846266603) (lf 16846266603)) (lf 3440961)) (node (node (lf 1228948) (lf 113263120121934) (lf 1228948) (lf 1228948)) (node (lf 118210990497927) (lf 1062957271447273480) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727597867093) (lf 1062942977796014122) (lf 68727597867093) (lf 68727597867093)) (lf 3260781)) (node (node (lf 417827) (lf 738667311078342668) (lf 417827) (lf 417827)) (node (lf 64327672045637) (lf 801717703244398604) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672658419804) (lf 882808888037507132) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 13423370324))) (node (node (node (lf 10000375941) (lf 927851484870721564) (lf 10000375941) (lf 10000375941)) (node (lf 16308986035) (lf 120952655151178) (lf 16308986035) (lf 16308986035)) (node (lf 1990891) (lf 7748515297854340235284) (lf 1990891) (lf 1990891)) (lf 3195157)) (node (node (lf 1187857) (lf 1080959575597416494) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 990883183660941320) (lf 12953559227) (lf 12953559227)) (node (lf 16980484325) (lf 8707755005684329529380) (lf 16980484325) (lf 16980484325)) (lf 3342663)) (node (node (lf 14698111115) (lf 1117024662405972080) (lf 14698111115) (lf 14698111115)) (node (lf 12175328519691862294538) (lf 118754235842568) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130803) (lf 846774593460338738) (lf 16712130803) (lf 16712130803)) (lf 3252619)) (node (node (lf 10847144912192639614982) (lf 1062926485121916940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1777753) (lf 7305757406889440149516) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 8707755023276515573828) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 981902379597906006))) (node (node (node (lf 11208351879) (lf 9150666010240467468316) (lf 11208351879) (lf 11208351879)) (node (lf 134152365310100) (lf 1099008059235991647) (lf 134152365310100) (lf 134152365310100)) (node (lf 16443613413) (lf 1098959680724336660) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 10134659219) (lf 8043744286519220420662) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 891810587452260360) (lf 1564847) (lf 1564847)) (node (lf 16040911023) (lf 9003074047650059616292) (lf 16040911023) (lf 16040911023)) (lf 3342675)) (node (node (lf 103914386186381) (lf 1080983764853276756) (lf 103914386186381) (lf 103914386186381)) (node (lf 130855776862350) (lf 7748299120674179547148) (lf 130855776862350) (lf 130855776862350)) (node (lf 66528305946681) (lf 9003074055346641010738) (lf 66528305946681) (lf 66528305946681)) (lf 3506559)) (node (node (lf 129205167055019) (lf 105014366912548) (lf 129205167055019) (lf 129205167055019)) (node (lf 1794139) (lf 9002956940865608237068) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 9002956972751445442630) (lf 2105583) (lf 2105583)) (lf 6862972500923845558288)))) (node (node (node (node (lf 155655) (lf 1134986279256752144) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 990885382885965866) (lf 1433647) (lf 1433647)) (node (lf 14832853149) (lf 7748380189865518874644) (lf 14832853149) (lf 14832853149)) (lf 2105593)) (node (node (lf 11476787339) (lf 131954818023468) (lf 11476787339) (lf 11476787339)) (node (lf 33539064487979) (lf 81367618715656) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196226605860044900) (lf 8117369123332002562084) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178809)) (node (node (lf 1237015) (lf 1135017070146060352) (lf 1237015) (lf 1237015)) (node (lf 1459221259480481796) (lf 103359059558408) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662547) (lf 9002956955159259398182) (lf 16443662547) (lf 16443662547)) (lf 3162467)) (node (node (lf 1269903) (lf 6375948296) (lf 1269903) (lf 1269903)) (node (lf 51132995625029) (lf 7969741114352389636108) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 972892974139195448) (lf 16846315707) (lf 16846315707)) (lf 107214598209590))) (node (node (node (lf 7158066364012550996100) (lf 900819991501651996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581201) (lf 107759119622212) (lf 1581201) (lf 1581201)) (node (lf 942181) (lf 990873288056438804) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 3154255887) (lf 900822191732899886) (lf 3154255887) (lf 3154255887)) (node (lf 9224227823600260169882) (lf 90164919828488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126030764565946538) (lf 7748479277853414228004) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 3547567)) (node (node (lf 1769620) (lf 117661166649428) (lf 1769620) (lf 1769620)) (node (lf 8486466154191170060422) (lf 990900775847247880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724936101522781798484) (lf 8707709972986590625834) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3408241)) (node (node (lf 1466531) (lf 882782499154460684) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632852) (lf 8707664920497642422284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852565098911132447113276) (lf 103361072939068) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 138551888470140))) (node (node (node (lf 13221798021) (lf 1080973872201596956) (lf 13221798021) (lf 13221798021)) (node (lf 12685041813) (lf 129749620613194) (lf 12685041813) (lf 12685041813)) (node (lf 8929278100447367282850) (lf 9002893894868871446548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227927)) (node (node (lf 2214731789) (lf 900825490804703286) (lf 2214731789) (lf 2214731789)) (node (lf 16980091067) (lf 801734195516096520) (lf 16980091067) (lf 16980091067)) (node (lf 7584211047) (lf 1098968476817113124) (lf 7584211047) (lf 7584211047)) (lf 3260747)) (node (node (lf 15944730714125) (lf 981897974504915022) (lf 15944730714125) (lf 15944730714125)) (node (lf 15906414733) (lf 1062970465587003400) (lf 15906414733) (lf 15906414733)) (node (lf 16577880247) (lf 8707746006181656166450) (lf 16577880247) (lf 16577880247)) (lf 3187075)) (node (node (lf 12282290311) (lf 882786897200971796) (lf 12282290311) (lf 12282290311)) (node (lf 189124053770326) (lf 8707709956493916209164) (lf 189124053770326) (lf 189124053770326)) (node (lf 9445872510601273245884) (lf 8117513256112264724548) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 1135043458626453624))) (node (node (node (lf 13356032135) (lf 109963377033260) (lf 13356032135) (lf 13356032135)) (node (lf 31339772796951) (lf 765688905285599240) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443547813) (lf 6567806592340562624548) (lf 16443547813) (lf 16443547813)) (lf 3309863)) (node (node (lf 12013723795) (lf 9298023806540972556346) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288241696) (lf 990889780730806280) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211053) (lf 9002812839971183280166) (lf 7584211053) (lf 7584211053)) (lf 3178841)) (node (node (lf 121508719730837) (lf 1135039055815114836) (lf 121508719730837) (lf 121508719730837)) (node (lf 184725470298128) (lf 9002677717688710758412) (lf 184725470298128) (lf 184725470298128)) (node (lf 113643749955258445950812216) (lf 945859281344233528) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 109964250185744)) (node (node (lf 1053937981793255562) (lf 990882084351082532) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 104576584825608357357895706) (lf 990868890815528972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 972892974139195466) (lf 2056383) (lf 2056383)) (lf 900822189719633936)))) (node (node (node (node (lf 1106053) (lf 819740897712635932) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 1062942977796333610) (lf 11745452175) (lf 11745452175)) (node (lf 16980353181) (lf 6936741465019331723284) (lf 16980353181) (lf 16980353181)) (lf 2105537)) (node (node (lf 24740957888523) (lf 131948912214060) (lf 24740957888523) (lf 24740957888523)) (node (lf 94905178124558541550600218) (lf 81368826675208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1621361844068098148) (lf 846766893926121508) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3326265)) (node (node (lf 1237139) (lf 963875879145603136) (lf 1237139) (lf 1237139)) (node (lf 13490495621) (lf 103361072824328) (lf 13490495621) (lf 13490495621)) (node (lf 16846315731) (lf 9003074048749571244070) (lf 16846315731) (lf 16846315731)) (lf 3211625)) (node (node (lf 1564815) (lf 120952655151112) (lf 1564815) (lf 1564815)) (node (lf 46734814781461) (lf 765688906225369100) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298289549712696230074) (lf 118754235842616) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 927848738507571264))) (node (node (node (lf 2483101701) (lf 900822190524940316) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 108864469549126) (lf 1466419) (lf 1466419)) (node (lf 106994141370981130044981282) (lf 7231970434992514236436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326217)) (node (node (lf 9731956875) (lf 864786791604420654) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311931) (lf 90166933094408) (lf 68723839311931) (lf 68723839311931)) (node (lf 13429734148749317144620) (lf 8707709969688055742500) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260741)) (node (node (lf 6107389979) (lf 138551887888468) (lf 6107389979) (lf 6107389979)) (node (lf 118760746303684) (lf 115454224449544) (lf 118760746303684) (lf 118760746303684)) (node (lf 16712114405) (lf 8707755008982864412714) (lf 16712114405) (lf 16712114405)) (lf 3506545)) (node (node (lf 10773348923200854310916) (lf 76972189892620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 103367511432038939215151174) (lf 891789696731381772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224719085) (lf 8707836083671761879100) (lf 141304224719085) (lf 141304224719085)) (lf 1117005970372755534))) (node (node (node (lf 1543577607) (lf 7896134290838605381660) (lf 1543577607) (lf 1543577607)) (node (lf 16443138197) (lf 1098993765584617535) (lf 16443138197) (lf 16443138197)) (node (lf 7047258181) (lf 7969939277134040809492) (lf 7047258181) (lf 7047258181)) (lf 3522845)) (node (node (lf 9731948684) (lf 109963377279030) (lf 9731948684) (lf 9731948684)) (node (lf 1135012671898730652) (lf 93463454760968) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449927759) (lf 972867686445547556) (lf 7449927759) (lf 7449927759)) (lf 3244369)) (node (node (lf 51131384569877) (lf 8043744299713359953998) (lf 51131384569877) (lf 51131384569877)) (node (lf 15839297676) (lf 1099008059235991560) (lf 15839297676) (lf 15839297676)) (node (lf 9150697582724241866934) (lf 97863514800178) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3416479)) (node (node (lf 1360036) (lf 1062930883168428052) (lf 1360036) (lf 1360036)) (node (lf 1777879) (lf 882782499758440460) (lf 1777879) (lf 1777879)) (node (lf 1007727) (lf 8117540277710028996676) (lf 1007727) (lf 1007727)) (lf 702640712344371216))) (node (node (node (lf 1188959098322862084) (lf 102260219002924) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 93696104730988573316399126) (lf 882782497342062600) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7986815079) (lf 7305676355290286866468) (lf 7986815079) (lf 7986815079)) (lf 3457325)) (node (node (lf 1243008891726479364) (lf 1080973874214862906) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 140750441922748) (lf 103358120001544) (lf 140750441922748) (lf 140750441922748)) (node (lf 8657969257) (lf 91266444886054) (lf 8657969257) (lf 8657969257)) (lf 3293529)) (node (node (lf 990895282651873428) (lf 105012755791880) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 102158438020456222141603906) (lf 6936714439023520940044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140754200477940) (lf 1062952873400696888) (lf 140754200477940) (lf 140754200477940)) (lf 109964250284060)) (node (node (lf 24741897609229) (lf 1062939679261450276) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810525) (lf 9003074034455920082956) (lf 1810525) (lf 1810525)) (node (lf 1153058960071049406) (lf 9002984000946279481426) (lf 1153058960071049406) (lf 1153058960071049406)) (lf 927851484065415184)))) (node (node (node (node (lf 1138823) (lf 85767544471580) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 891820491177246788) (lf 96218744414351) (lf 96218744414351)) (node (lf 17248788697) (lf 6936777493816350752788) (lf 17248788697) (lf 17248788697)) (lf 3219847)) (node (node (lf 9887652990688889487364) (lf 1117010363385823276) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138001394393259) (lf 1062930883167813640) (lf 138001394393259) (lf 138001394393259)) (node (lf 7449960523) (lf 972867685371543588) (lf 7449960523) (lf 7449960523)) (lf 3522875)) (node (node (lf 12282159251) (lf 1135012667535818816) (lf 12282159251) (lf 12282159251)) (node (lf 12027736546106338197510) (lf 945863679390810120) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007157) (lf 891806189405798442) (lf 2007157) (lf 2007157)) (lf 3342697)) (node (node (lf 4362346513) (lf 129749620613128) (lf 4362346513) (lf 4362346513)) (node (lf 51133264076821) (lf 7969759128750899150860) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329366109) (lf 1098999263142838328) (lf 68727329366109) (lf 68727329366109)) (lf 1080971125838446656))) (node (node (node (lf 4630618117) (lf 900825489059872796) (lf 4630618117) (lf 4630618117)) (node (lf 12550856883) (lf 1062958376529264710) (lf 12550856883) (lf 12550856883)) (node (lf 1876163) (lf 8117414150532183326740) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 13892706443) (lf 1135017068938100782) (lf 13892706443) (lf 13892706443)) (node (lf 35738221912093) (lf 91263223513096) (lf 35738221912093) (lf 35738221912093)) (node (lf 16175177963) (lf 882795693897973796) (lf 16175177963) (lf 16175177963)) (lf 3211591)) (node (node (lf 14698127515) (lf 1135024767264325718) (lf 14698127515) (lf 14698127515)) (node (lf 14497161412) (lf 990907372917112840) (lf 14497161412) (lf 14497161412)) (node (lf 8121147495) (lf 1098971775352242218) (lf 8121147495) (lf 8121147495)) (lf 3228021)) (node (node (lf 1876133) (lf 76972793782284) (lf 1876133) (lf 1876133)) (node (lf 972895731106496662) (lf 76972793724940) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104664527037) (lf 1098981670956892220) (lf 139104664527037) (lf 139104664527037)) (lf 131948912214051))) (node (node (node (lf 2617434119) (lf 1080949679992766492) (lf 2617434119) (lf 2617434119)) (node (lf 16443023509) (lf 1062970465587028060) (lf 16443023509) (lf 16443023509)) (node (lf 7315693605) (lf 8117540251321749930004) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 3422724115) (lf 1135017069474971702) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 1062942977795899400) (lf 516143) (lf 516143)) (node (lf 16175194319) (lf 8707854084876131860516) (lf 16175194319) (lf 16175194319)) (lf 3162451)) (node (node (lf 85837127663781805736280076) (lf 9298140911126400680014) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7449731147) (lf 6567707499954620760076) (lf 7449731147) (lf 7449731147)) (node (lf 66528440295513) (lf 9002983983354093436978) (lf 66528440295513) (lf 66528440295513)) (lf 3539325)) (node (node (lf 90068884478223274941366282) (lf 882810541331480612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16711885001) (lf 8707754992490189996044) (lf 16711885001) (lf 16711885001)) (node (lf 909407) (lf 1062957271447568452) (lf 909407) (lf 909407)) (lf 864770297587662864))) (node (node (node (lf 1138699) (lf 105558753935404) (lf 1138699) (lf 1138699)) (node (lf 855784546461073558) (lf 990868890009567240) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6912794663) (lf 765702103586127908) (lf 6912794663) (lf 6912794663)) (lf 3522863)) (node (node (lf 10182981046450943836164) (lf 1135009369000935482) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 614467) (lf 115454224302088) (lf 614467) (lf 614467)) (node (lf 140753663541484) (lf 846767996390572070) (lf 140753663541484) (lf 140753663541484)) (lf 3440987)) (node (node (lf 778273) (lf 91263693275144) (lf 778273) (lf 778273)) (node (lf 981902380672499858) (lf 7969732107153134878732) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615707) (lf 972885277557686328) (lf 8389615707) (lf 8389615707)) (lf 107215269134380)) (node (node (lf 59926403964941) (lf 105014501376038) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718556701) (lf 7231862348601457147924) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 9003002018643323879512) (lf 8658067521) (lf 8658067521)) (lf 1080973871396290576))))) (node (node (node (node (node (lf 286725) (lf 981863889644453904) (lf 286725) (lf 286725)) (node (lf 11068532865973856059428) (lf 882798991828877354) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16980353243) (lf 747678905762365460) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 1099008059235991656) (lf 2105597) (lf 2105597))) (node (node (lf 9597722763) (lf 13422460972) (lf 9597722763) (lf 9597722763)) (node (lf 171531867463734) (lf 747678904554258440) (lf 171531867463734) (lf 171531867463734)) (node (lf 15503777959) (lf 7305712384087305895972) (lf 15503777959) (lf 15503777959)) (lf 3326259)) (node (node (lf 10537312389) (lf 981894682815184960) (lf 10537312389) (lf 10537312389)) (node (lf 1613893) (lf 134148203675656) (lf 1613893) (lf 1613893)) (node (lf 7718199347) (lf 891803992664358950) (lf 7718199347) (lf 7718199347)) (lf 3293533)) (node (node (lf 516111) (lf 108864469516296) (lf 516111) (lf 516111)) (node (lf 48933972369477) (lf 747674507715854348) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599003) (lf 1062958370958917688) (lf 16980599003) (lf 16980599003)) (lf 107214061338670))) (node (node (node (lf 1335435) (lf 6862972507520915324956) (lf 1335435) (lf 1335435)) (node (lf 1433745) (lf 972885278027612228) (lf 1433745) (lf 1433745)) (node (lf 2097368) (lf 891794094777892884) (lf 2097368) (lf 2097368)) (lf 3350935)) (node (node (lf 10537279629) (lf 1135043453861691436) (lf 10537279629) (lf 10537279629)) (node (lf 9224227824150620029098) (lf 846766893925957640) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906726059) (lf 7231970443788607258660) (lf 15906726059) (lf 15906726059)) (lf 3473729)) (node (node (lf 14496743572) (lf 981897981886939214) (lf 14496743572) (lf 14496743572)) (node (lf 8486466157489772093634) (lf 1098986069003108360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13724936103172250681444) (lf 1098971775351849002) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3309933)) (node (node (lf 1351843) (lf 747674510333100044) (lf 1351843) (lf 1351843)) (node (lf 51132995510293) (lf 6936777489418304241676) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658419772) (lf 8707746011679214305340) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 117661167542358))) (node (node (node (lf 11074117765) (lf 109961632448540) (lf 11074117765) (lf 11074117765)) (node (lf 133603213598867) (lf 12818645066) (lf 133603213598867) (lf 133603213598867)) (node (lf 1925315) (lf 8117450179329202356244) (lf 1925315) (lf 1925315)) (lf 3277077)) (node (node (lf 1140973581) (lf 1116988373153251374) (lf 1140973581) (lf 1140973581)) (node (lf 106115557187741) (lf 91266444738568) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135039063399416036) (lf 9002902910864219226148) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162443)) (node (node (lf 14698373275) (lf 1135039060915486832) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 1062968266563715080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 8707709977384637136946) (lf 16712130791) (lf 16712130791)) (lf 3424633)) (node (node (lf 12282355879) (lf 1098955282677751820) (lf 12282355879) (lf 12282355879)) (node (lf 66526426882133) (lf 846753700726145036) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513900345000124) (lf 972885277557735492) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1117010368419266646))) (node (node (node (lf 13355835527) (lf 9298275991627431346204) (lf 13355835527) (lf 13355835527)) (node (lf 134153036398740) (lf 666609712007053320) (lf 134153036398740) (lf 134153036398740)) (node (lf 15906676933) (lf 9003074038853966594068) (lf 15906676933) (lf 15906676933)) (lf 3326245)) (node (node (lf 10403094675) (lf 900825491073138746) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 97861501337608) (lf 1581121) (lf 1581121)) (node (lf 16040714415) (lf 9002776811174164250662) (lf 16040714415) (lf 16040714415)) (lf 3424597)) (node (node (lf 121506572230797) (lf 1117012562409111636) (lf 121506572230797) (lf 121506572230797)) (node (lf 7583948817) (lf 8117234002149041668108) (lf 7583948817) (lf 7583948817)) (node (lf 66527500640313) (lf 882808885621522488) (lf 66527500640313) (lf 66527500640313)) (lf 3539327)) (node (node (lf 129205167022219) (lf 90166329425956) (lf 129205167022219) (lf 129205167022219)) (node (lf 51133398278219) (lf 972854492306014220) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 9002983994349209714758) (lf 2105535) (lf 2105535)) (lf 900815592649768976)))) (node (node (node (node (lf 548871) (lf 9298140877041540218896) (lf 548871) (lf 548871)) (node (lf 11142328850567594852366) (lf 105014769811498) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2072797) (lf 8707610881700160389140) (lf 2072797) (lf 2072797)) (lf 17249018049)) (node (node (lf 11476885643) (lf 136352864600108) (lf 11476885643) (lf 11476885643)) (node (lf 33539064487963) (lf 846758097832804360) (lf 33539064487963) (lf 33539064487963)) (node (lf 1621357445551800420) (lf 801730900605157412) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3211577)) (node (node (lf 5838659591) (lf 927847081992372288) (lf 5838659591) (lf 5838659591)) (node (lf 11953940565910645915652) (lf 945859281344233480) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443662515) (lf 8707836071577133973542) (lf 16443662515) (lf 16443662515)) (lf 3195235)) (node (node (lf 1564827) (lf 118753631862792) (lf 1564827) (lf 1564827)) (node (lf 64327672045651) (lf 747674510937079820) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250203) (lf 990907372917112888) (lf 16846250203) (lf 16846250203)) (lf 878307492936286266))) (node (node (node (lf 1089541) (lf 819740899725983772) (lf 1089541) (lf 1089541)) (node (lf 1974465) (lf 1062957271447273535) (lf 1974465) (lf 1974465)) (node (lf 876647) (lf 81370840236052) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 5301723147) (lf 8043618181331607306286) (lf 5301723147) (lf 5301723147)) (node (lf 1548349) (lf 945846087204503560) (lf 1548349) (lf 1548349)) (node (lf 1941613) (lf 7969840206738331500580) (lf 1941613) (lf 1941613)) (lf 3178821)) (node (node (lf 1269787) (lf 119860189937748) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 108858631045128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936103172250566740) (lf 882798992432857130) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3441009)) (node (node (lf 1351717) (lf 891817738975625228) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400518164) (lf 9002812825677532119052) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792886373586534460) (lf 945859282820808764) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 113255335444515))) (node (node (node (lf 882795696851353733) (lf 1117002669220626460) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16443220147) (lf 134148203995210) (lf 16443220147) (lf 16443220147)) (node (lf 1876069) (lf 891794097059708948) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 2214731785) (lf 864791189650931766) (lf 2214731785) (lf 2214731785)) (node (lf 12953559197) (lf 93462246801416) (lf 12953559197) (lf 12953559197)) (node (lf 7584211023) (lf 8117513238520078680100) (lf 7584211023) (lf 7584211023)) (lf 3342667)) (node (node (lf 18143888187405) (lf 1080977167783460942) (lf 18143888187405) (lf 18143888187405)) (node (lf 15906611341) (lf 1098999263142838280) (lf 15906611341) (lf 15906611341)) (node (lf 16577781975) (lf 9002893911361545863218) (lf 16577781975) (lf 16577781975)) (lf 3219847)) (node (node (lf 15503646887) (lf 81370236403732) (lf 15503646887) (lf 15503646887)) (node (lf 189124053770324) (lf 9002857861673805905932) (lf 189124053770324) (lf 189124053770324)) (node (lf 1056891) (lf 945863680867319876) (lf 1056891) (lf 1056891)) (lf 702640709660016656))) (node (node (node (lf 891803995751956615) (lf 1135007169977434156) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 65424767508531) (lf 801717702841434120) (lf 65424767508531) (lf 65424767508531)) (node (lf 15369543845) (lf 765702100364902436) (lf 15369543845) (lf 15369543845)) (lf 3326247)) (node (node (lf 12013756563) (lf 109963645714490) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705601568) (lf 97863514603528) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211049) (lf 846767993437749286) (lf 7584211049) (lf 7584211049)) (lf 3211609)) (node (node (lf 121508719730829) (lf 1135043453861691476) (lf 121508719730829) (lf 121508719730829)) (node (lf 22549495824) (lf 6272631652368769122316) (lf 22549495824) (lf 22549495824)) (node (lf 113643749955258445145505848) (lf 972880879511109688) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 79170474893328)) (node (node (lf 1053944578863022218) (lf 105014367158308) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 137453719216338) (lf 9003001976861882023948) (lf 137453719216338) (lf 137453719216338)) (node (lf 2023663) (lf 1098993765584617546) (lf 2023663) (lf 2023663)) (lf 900825488254566416)))) (node (node (node (node (lf 1138821) (lf 864776894657429532) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 1098983324385181746) (lf 16040452267) (lf 16040452267)) (node (lf 778331) (lf 7231889370199221420052) (lf 778331) (lf 778331)) (lf 3162371)) (node (node (lf 15944059559941) (lf 136347495596076) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916399648939) (lf 945837291111350280) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925227) (lf 882795691481956388) (lf 1925227) (lf 1925227)) (lf 3359035)) (node (node (lf 1237127) (lf 981890277923520576) (lf 1237127) (lf 1237127)) (node (lf 1026930679425286276) (lf 1062952873400696840) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846315699) (lf 9002812842170206535722) (lf 16846315699) (lf 16846315699)) (lf 3228009)) (node (node (lf 104463940632718) (lf 12818645000) (lf 104463940632718) (lf 104463940632718)) (node (lf 64327135158293) (lf 6936741460621285212172) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 1062968266563715128) (lf 2072701) (lf 2072701)) (lf 107215269298240))) (node (node (node (lf 4630585349) (lf 837755298235498524) (lf 4630585349) (lf 4630585349)) (node (lf 11289668611578869858322) (lf 108858027098182) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1892581) (lf 7305757411287486660628) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 9731956871) (lf 109962840408110) (lf 9731956871) (lf 9731956871)) (node (lf 33539064438813) (lf 1062939679260966920) (lf 33539064438813) (lf 33539064438813)) (node (lf 13429788193594314407980) (lf 9002857874867945439268) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293509)) (node (node (lf 10537361555) (lf 981902379933450326) (lf 10537361555) (lf 10537361555)) (node (lf 13490503876) (lf 120952453677064) (lf 13490503876) (lf 13490503876)) (node (lf 16980549861) (lf 8707836073776157229098) (lf 16980549861) (lf 16980549861)) (lf 3539313)) (node (node (lf 1315106069256880132) (lf 945832893937762316) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 103367511432038939215151126) (lf 76970780459020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719069) (lf 9002983988851651575868) (lf 141304224719069) (lf 141304224719069)) (lf 1135020368882270286))) (node (node (node (lf 2617319431) (lf 8043708243428550230044) (lf 2617319431) (lf 2617319431)) (node (lf 12684927125) (lf 990910671653404760) (lf 12684927125) (lf 12684927125)) (node (lf 7047258149) (lf 8117513229723985657876) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 1204243) (lf 981894682144096310) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 945849385739436040) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 8707836070477622345764) (lf 7449731119) (lf 7449731119)) (lf 3260753)) (node (node (lf 51131384569869) (lf 9150548944137946316878) (lf 51131384569869) (lf 51131384569869)) (node (lf 15839494284) (lf 6051198665889813790732) (lf 15839494284) (lf 15839494284)) (node (lf 2039929) (lf 1098976173398507570) (lf 2039929) (lf 2039929)) (lf 3441021)) (node (node (lf 1400875) (lf 1098983322371915796) (lf 1400875) (lf 1400875)) (node (lf 136903762043081) (lf 8707745985290935238668) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007711) (lf 8707836088069808390212) (lf 1007711) (lf 1007711)) (lf 8043483056850111528976))) (node (node (node (lf 145136138895364) (lf 1116994970222805036) (lf 145136138895364) (lf 145136138895364)) (node (lf 100617327796375) (lf 891789696731021320) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274567) (lf 765702101572861988) (lf 7047274567) (lf 7047274567)) (lf 3359023)) (node (node (lf 10182981046450943836164) (lf 1117002671233892410) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1597507) (lf 107756703383560) (lf 1597507) (lf 1597507)) (node (lf 13577380161132323242088) (lf 1062940778772758566) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342681)) (node (node (lf 990895282651873420) (lf 76972189384712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 102158438002440724053245970) (lf 7231862344203410636812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905708437720) (lf 1098981670956531768) (lf 136905708437720) (lf 136905708437720)) (lf 107212853379100)) (node (node (lf 59926403964965) (lf 1098968476817285156) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725718605909) (lf 6272631656766815633428) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 990907373722501202) (lf 2105473) (lf 2105473)) (lf 109960827142160)))) (node (node (node (node (lf 1204359) (lf 963856087935975452) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 891820484734795844) (lf 131403384971431) (lf 131403384971431)) (node (lf 17181671640) (lf 7231925398996240449556) (lf 17181671640) (lf 17181671640)) (lf 3227907)) (node (node (lf 9887652997285959254020) (lf 1080983764853276716) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102816351084699) (lf 1098959680723648520) (lf 102816351084699) (lf 102816351084699)) (node (lf 8255266891) (lf 990882084149461028) (lf 8255266891) (lf 8255266891)) (lf 3350935)) (node (node (lf 12282159239) (lf 8043744292016778559552) (lf 12282159239) (lf 12282159239)) (node (lf 12027736550504384708614) (lf 972885277557686280) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727597867123) (lf 972870983906426922) (lf 68727597867123) (lf 68727597867123)) (lf 3178861)) (node (node (lf 303139) (lf 134148203995144) (lf 303139) (lf 303139)) (node (lf 64327403610181) (lf 765688909446594572) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329366077) (lf 129749620686904) (lf 68727329366077) (lf 68727329366077)) (lf 1116999922857476160))) (node (node (node (lf 2483200005) (lf 864776895999770652) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 1062958370959122502) (lf 12282388627) (lf 12282388627)) (node (lf 1925351) (lf 846758100785922068) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 11745222791) (lf 927837186387722286) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311917) (lf 846767993437601800) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980484331) (lf 8707745998485074772004) (lf 16980484331) (lf 16980484331)) (lf 3227975)) (node (node (lf 12550627475) (lf 1080983770759037018) (lf 12550627475) (lf 12550627475)) (node (lf 12175328519692063694914) (lf 115455700910088) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121147479) (lf 9003074050948594499626) (lf 8121147479) (lf 8121147479)) (lf 3277173)) (node (node (lf 1368103) (lf 105012756545548) (lf 1368103) (lf 1368103)) (node (lf 1108004270019068054) (lf 1062926485121597452) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664395965) (lf 9003074060844199149628) (lf 139104664395965) (lf 139104664395965)) (lf 131954482479188))) (node (node (node (lf 4764917767) (lf 1116978477548601372) (lf 4764917767) (lf 4764917767)) (node (lf 103366039732372) (lf 129755190755432) (lf 103366039732372) (lf 103366039732372)) (node (lf 7852564549) (lf 9002983966861419020308) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 5570207763) (lf 7896134305132256542774) (lf 5570207763) (lf 5570207763)) (node (lf 1581247) (lf 1098971775351734280) (lf 1581247) (lf 1581247)) (node (lf 16040943823) (lf 9003001990056021557284) (lf 16040943823) (lf 16040943823)) (lf 3195219)) (node (node (lf 85837127663780156267462668) (lf 981902372551442516) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15973605574) (lf 666609714423037964) (lf 15973605574) (lf 15973605574)) (node (lf 70926621122617) (lf 9003001997752602951730) (lf 70926621122617) (lf 70926621122617)) (lf 3359103)) (node (node (lf 90068884532266470469812234) (lf 882795693293994020) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1777865) (lf 9002902897670079692812) (lf 1777865) (lf 1777865)) (node (lf 115457138689183988937637950) (lf 1098986069003403332) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 109960826814480))) (node (node (node (lf 2885787659) (lf 1080969471201902636) (lf 2885787659) (lf 2885787659)) (node (lf 1107989974220161190) (lf 76972793364488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16040911047) (lf 8707628904894762926116) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 1243039678521843716) (lf 8043744288718243676218) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 680003) (lf 118753161838600) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 8707709970787567370278) (lf 1990771) (lf 1990771)) (lf 3490139)) (node (node (lf 221207) (lf 105014769303560) (lf 221207) (lf 221207)) (node (lf 1089988771729391762) (lf 738667311682322444) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615675) (lf 107759119401016) (lf 8389615675) (lf 8389615675)) (lf 13423108140)) (node (node (lf 33538124849165) (lf 1062940778773078054) (lf 33538124849165) (lf 33538124849165)) (node (lf 1567320846287716436) (lf 7748371182666264117268) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8658034801) (lf 1062968266563846232) (lf 8658034801) (lf 8658034801)) (lf 1117002668415320080))))))
set_option maxRecDepth 524288 in
private def p22932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d634f86348d0f1a7c34347078e121c1a37ac7090de91b6638486d88c7b1c2431e472b8e661cc233ac7330ce91b9e3a486e68dd71d2437547118eaa1d4a37dc7550df51a663aa86988ce71d5433946578ec2195a30fc7610c3d1be63b086f88d2f1d8434b46898ec21a22387c72b0e7d1c1639587048de71cac37946918e561a42381c7450e051b563a286d48d971d1436546398e8a18e2377c74f0ddd1b4e3a786d28d1f1d3c34746298e9a18a230bc74d0c2d1b763a686dc8bbf1d9c2ef470d8ec6177a32dc7650bbd195e3af85de886b1c4421a464d8e1e10d2314c70d0869062632d81888c3f195c0c441138c9a044a031c62900c5004e30f80128c37186c00946178c2e004a149c2d905250a5616c829487d7105c1f543b588320ed21dbc419076d0d0617e8340868b0bf41a2433f85fa0cfa1bcc2ff06f13b4e0d58ed29d8f0b847634ead85c23ab2758c3051d613a562508e9486230be418841b988ba06e2731c2d91cc5397e17d8e5e9c5f0b84717422385ca088a0f4c1ab03d107b60d581ec83d706ac0f5427f85c609fa141c2e305050dee182837a855b0b8415642a785c20a9a152c2e1054907460d481d083df06ac0f7421d811a08721c1c30507050df6182837c865b0c0c196427d85c609f2140c2e3050109260d6824883e306ac0f8432f86060cba195c30306550c9e181832686530c0c1944381860a0e0217ac2df05e902fe18180be8d8f0b8c3634e7d81ba08e473e80fc9daf066404c80d10302056232cc65903113a3e747830e8d171d243454ed580ca065a682c52b061e1adc3a04c0d981a3412769c215011a07b2768c6490e8102fe0368487065d02ee05f80bb00590c3e17c830e9a030b8c2a4811905010dfe182837e981b3b4460683ab1a013b461cb839318153b3e0cd82b31d9b04c40ad4ecb872e37326e7c3ab072e373a32ac6ad0ca93b2609a858106e60faa763c589054d30066008cb917fa0e4465d4ec589b613642264ec385c6046413e47478e921d1a760cb1514fe054454d4ebf842607aa686cc611bb60e546fc48a185f2010407d8e8f061d0dfe28c837e9073228442088390562208a682cc111a1a0e546824db1988636c41ca8da89d7b0f7c094437f81e20dfa450c8a111020acc43b4ebb808a12ea211c3df0c0e108a154c2e105513ae60c581249d6f2afc543815114d53ad60928eb3831605d2758c0eb070123ae124802d03c6050c1554485890a12042fa4239834a08e2450c2b7057a23aa44ec89d06e62282757c30501d60dfa756c589055130067568bff071a3002756c3a7072a333a755c30506fd3aa623b805909223a9e03b8ea58e3618ce38486329d470b7c16882f49d4302b410842ab85c20aaa74fc2e10b120aaa74ec45509213a6e27284e108990c2e17c830a9d3318442134e978bf616a21dfc11b077d049e0c581269d2b068c04281de8d6f1c2435b4e93831604aa748ce3901f5192638486489d1f1ae4325c69f0c952c8659e8b4f07262c82746ce8d07520e445a14e8d967a0e5c5a74595887e11042ca4e8b85be185417a4e898c2a1092743c4d105ba02b41074e858bfa0bb2741c4590b3e12e2740c45d0936068c03f81b903ba389c32e4e7f8a060e8c06e80fb047239f633f86429cf718542134e79874603ea73bc08503b919fe3a6867e9ceb39d4230845d1bc139d665f8459198109ce16d82729ce700dc186807380e639c631686b09cdf00dc1864e6d8d4219de3b086769cd7065406a46518eaa1942734c11b0255160e2c28583089931de0618c769ccf0114072802c9ccb04640954e638b0204d41494e6185c2164426c85f4836f115c0db4e5f88fa018418f4e5d836a01d472dc65f0c5b1d3c316457980b201da2bbc5790bc615da72cc7230cc1395e71484b29cab067c0db4e538062032c04e4e51886a1c7c3a6870c9c9f16741d4852c8373067c01d82030371393624c84b49c97126c0fe84b4896f167c25b47238e8a1c8a724c59f0a59391e278848e8c4b1adc3128e458cca06d2363c55302420a0230cc6c70c3219740da4e438d8e1d3435746218d6618843918e4189e212d2188c45f00820eac1884e3f872e037c07e4e3d88c206e271dc55302420efa71cc6630c8f1cac3234e378d8e1d3431b44bb811602aa25bc4bb085612da71ac499097138ce6118259186538c612c824b184138be2c882a69c5310bc2474007800e00147174e258116084c0f640e581ce03940cb46699c5219a270ec4771c4a388a63bc4e706c5173663b81fb1955172e2e585e10b99002600480031c3938be28182388cdf046409246278c4e19ba70bc66d0d871c2436146719c2e19c2716c74d0d8d1aee30c86ba9c57001c0008479038538a63a687129c4f1d343384e258d861244312871a8dc71af436446958c4e1a52311c6230dc5388e00480011c4311dc18e4e1f83a62e2238ac4910c3b187438a46838c461a0a35ec61d0d79387624c83429c371b2c3a286e0862f0c0418b4e198d8e385e3a6871e8cd71d3c3354e158e9a19a2709c4790921047608f811d0059384608b81150059061e0c381810afe0a542d58e0f8d2e1d843a842ef85ae0bba068c09901a108760d4821d03d106d60cf81b49c1b179c2f0813b0551382e0328069032d38267048e0b006200d45ab4e0b9c122a1401d8a669c1300cc01c803f14d1) (q (ReplayFast.packedGroup 6 0xd6c040834292f718f472947098932291a371c7091fb225ea004c35b00121b8c711497b92f600042f88fa713de27847e389dd13e63f6a7bdc6cb0e2d27662f985e71ef525ee3848fd10be23e9c7e48fd913de27844ee89d912f601644f94fdf88ee123a7eecfc90be11c262f887091fb23f6e7e489d89fb3074c2f847098be2074c3844fd78c6e27967168342934725d402c89ae8e1317c47d389ef13c2268c03f89e506b612841a186c90d7a1c2402c897a9fab12847ea49f3869a27944f9849906b602147eac7091fa71b8c1a14fd18be23f440e989ee9fa311542f88fa7061a1ac430e86b90c6a1abc35d81d313c225ec7dfc05908ee3efa7e7c50d1d553f362d18fa09f973954774830c9f8f010c7e341f1888a07c2039c03700e60c3a7dbc0371f6d3f2617082e305ca3e8e0f58fa303d128ae515845708aa2772515ca2b08c627ba7e3c03712f516ee23285bb0a713f1601f8f5a9f5b3eb40da4fc380fe02727e0c667036917b62f682e10be60b8c1728fc1087e12b40e8801d03d13f0617082e503ee07ac4bf4fbf8e1201d41b3848e9f7b01647d64fbb806a01647dcc62b00ed3ede35c8fb58c6a01da7d9c035036d3c9679284909f633c1c2474ed189420d0a3a9c0dd1f523b443a94fa988a63ea217fc31f08620bfa7d7c4571e1206da7d6ce5b00ed3eae72d81b49f53140c7c14fa785c60b947d2c48700da07427d1c43f003a07427d0c45d036a396471a4eeb9dd60c3a7cfc6671ca93e7625a87290cce06ca7cdc65d0cca1984716863d0e460d0c04e836709693c3e787815a9f3302047cbc6650c7a027a7cac47706353e4e04284a106893e46040809e91fb0acc16088fc9f0715841d1852a9403052c16a4871857621c24fec6630e1e149a2f8c5f103a927ee286853893f303c428c8248939706c441ccf83013917c64fc82e10bce17c416f89fd1f22272c12e8257140215d44fd856310713e460798f889f1f0b841728f809073042441c4f8d85c20b9477e4f738a0603747c682391ee61a127c6c2851f1703ec768852a9f13064c0924f879e16027a7c2c07f013d3e0e31c86609f03022c0f44f7f88ee016418f4f7d9c72395274ec4771d393dee27e8f7985ca0b7c1194f7787723aba7bace911ca93dce32480fa9ee306d4295870f0cc53dbe2868eb09edb0b642bf86568d131a243504f6b8d56177a7b4c0430c4a0c22289c5170a253d9e2bf85aa9ecb00fc0d84f638bca109a7b0c64301f53d7e04383549ebb00d42308f5b80ee3c0e72d8e54852704c42bf829283b30b0c0ec8f02847f0474016823f0501399e04581ab1ccd3d667ac8d9f0aca381a7acc5610ace368a7abc4b10b5d3d5609083c29ea704ec16581709ea30b8409d81969e9f1ffc4a2836712513d361ef83169e97071c1114f4983da137c1b14f4789ce3d1606183649e871a643514f4181163cfa791cf2306193cfe25381ec9e7b132427e45878816161a14ac58105293cee02b81c49e7312ac0f74f378afa16aa34dc69b02b53cd608d83c0830f07640c3429583b23a1c79582949e6705141f84f318222150c6824f2f8bc217941f8818d06c53cb676f815c8d37194c34d4f2b8d3219e2794c04501553c9e09983ea9e4b18743264f2389223c8630e86b09e3f0f7c2104f1d8c22393a328c65102b93c6e26184fc9e330f7c73d4f17823204a278ac5eb09f93c4e1a784249e230bbc0ae8f0f8ca61aa2780c1311e0104de09b813900593c0615d8f009e1b178c1414f0b8c7e1ca22a5c54b0be9144e28985f49e131244783c61d0cbd3c162c882aa9d930b047644f0382623c062bf82949dff18442124efd894e07aa77dc46b062d3be63088ebe9def17f477ac2ef0b563bce38886a29dbb041c76e4ef183b20a52777c3d51cd1104e30384128b0f161c09e4423881e108a776c607081e1092775ce551dd3199c35c4ee783220492772c59307e53b8e08c8280848f163409f824705593b8632886589dbf19543ae4b9d973a080c69b4edd820200b276dc11905053b660f581e9097a028c1ab4ec98bfa0bba209c41308493afe2088424827b04f41f84ea1890e0cb2742c18d01a90fb62be83ec9d03396425c41878afe16ac0c387510cee083a73fc1470b260fc273cc19b1cef180c1774e7385de082c33a86a69cdf161c1f847378d561cda727c3df084d38f6099857d06e60faa718c4d7042138962be83ea9c4306440954d058312196a475c45f1a091d9e26e84fc8ecb16a422c85aa8ec706b44754761834a39fa3afc2f91ce51d5601a8e5c8ea700cc73c474f88b2393a068c19901a11d3620b8ec88e9306a475f474585ba3a8239fc2d71d091cce1018e808e630be4737470b894239da384c2fb1c411bfe01f8e3c836f067c0db46ad84ae38c21bbc1ab1c4908de0d282368363067c0d842f185ae0bc2107c2dd041d077e0d181de83c3068c0f041dd834607721a3c2fd068d0c6e17d831a863f0bec18f41c5834207120e1c1a10385084616e821086870bf41a1427585b609d20d9c19f036508ee0d2823a85db0b5c17642eb85ae0baa174c2d705d10c3617c830c86130be418442ff85fe0dda18ec2fb06390dd617f837487db105c1f640638d5a018a355c6ad0d551a76356869c8cfb1ab433e41898e160622329c70b0ca51a7e38586fe8c831c2c32046678d3e199a31fc69f0c7d) (ReplayFast.packedGroup 6 0x1a8a722c03b1c8a3f0a0bdc1331e5a3cda0b0c29704c9057e0af817b02c1420e01f81b49d2317ac2f28e90a1030eac509507f852e0b5283ac08920e941f60b78350a0f7051c1564e719ce201ea83cc4791f7619a6334848ea0ef18ac03a45c38bd6179420785c281630054058507582ca02aa839c66d0d86397a838c24f05013cd61ea8f34a0df17942f785350ae941b60198aa8a0d70a6c0f750699d4a01d2700c5631c01419e01280aaa0cb071c76d506382760aa2274c6b720a9087e10f84e8a0c3140c06e823aa0bf3f84186505d81fa004404f505b811e07b2791c4551e453e7622e8f9c948f141c523497588a625d2736c19d1cd9403603f900c9eaf17ec7ab5051873e414282bc03d061d261e22889869c8311447204e3d87f238f2823c46320ad047e08f90469f8f00d47e34e5d80863972149c2bb05253b260cd8ec8a0b3102c737470b83461c2a37fc19f0dfd3a8e3048ea2a0af010c186505588aa1cc27b4c463074e3da2829c49b03b9414622f830ea09f02f41b04e2388aa388a826c06b0651412e0c58172881b10341c0504980ce065a823c1cd050539b61748e6d0e89411606e8a20a08711e40e150418e061b8226fc4df089940fe2028f2f9e5e109281ec50f0a7140ee04581eea073384409250378a0608e2510c03f144140d60b48ebaa06700d472a4fd587ce3f5430c5031806615e2817c0cb013540b6237804d202540ae0b48f28a05300fc72a502781be0e2c07d5025872e14aa322c62d0c893dd601f80df1ee9408e35990218e4612ca80fc057092219a40e1501d811607b280dc4a706ed406631a86c49eb700d402b8f5a9f97010c7e5501780920c5a80ac7130915404e1988316a023015c7dbcfb70e61403e27888a4a01b07e4805c157013d4026790830c8c431144310830ca00f1404295500586b63fb2723c4511c8d400e33381b6a003015c7db4fff90be02644054ffd88f2123a7fdc4a703dd1896312830c9ff31c4c7234ff781963fa239dc35b06811c5638a873a9feb129c2634ff388ae3fc601d81b49fdf0a3474a4fed80c211f418e401380261b2c7d3405b80b6185a450c45f114103de07b86470d6a0c2a058c01d015502be05780b10c2d3fae14082830482073c22646ef8dde1ac27f4c0570ebd3f9e30182ea9f573eac03d4fe581d60df27f1c593028e0aaa77ac5fd0afa3bd2750c06d1d410b361668eac9fc33c842474fdd8c1a10927c1c4531f053f6e03081c28c33020430c4fd983ea2b727eac43306f13e6e0da808109323e6a31dc6470c75391631e8e449fa717bc27e4fd18ac20f227e4c2131e7d3f1e22b81b4813b020404e4fc1801a01da720c4991c813eee23c805703853e9e0408f7c9f0b11dc02c831c9efb12641a142df88ee0b7a7aac4791e753c4623b84909dd719ac30d4ee982360ef2748c5370b893a3e2a98f549cbb00ec01a8a74948f038c11d8a4703693966335865e9c93118c711c0431ca9297e3008a4b85da1d2c2b64a478cfe197251ecec90c3e1a8251dc19b1e2128d623180431dd528ae06e8e9094433df407e4a1d88c6010c0da4a1388c63da2507c0dd01e92826008823a940b126c25c474b8d561d2a500c6010ada1d2c35582f093e70b0443c49ef9d1e03f24f2c43913c3111429c49c3886208e24d7c2bb11d126a635c864b01f5268e02b80709337126c25c82bb1d29264e1cb85011c91260e02b807692eb158c295470980121b8e0df81d48c330f9c1a245f181963f0a2f6ce5909690b7e02c870880131b8c30c8457001217b42f881b50cbe18744c3898305be0d344ba899a8be3260c16f834d0bda0024371861908ae17c47d38a3d146a13c424c8981896a3f0439442df85be17b400486e30c32115c0da865f0c3a26044c3c4771c8d26062f686e30012186422b85f1036a199431e86331f4e261c4d7897f9ca6032c005807485bf0b7c2f680090dc6186422b85f11f4e270c51e89a313350b7e4c183490bda0024371861908ae17c417082e505be39ac7e4897f046613ac26181b50cca197c31e861d13263e14500898093271b8c30c84570be23e9c7ef89ae93033f0c7c280cb1326055c4c0497f8bda0024371861908ae17c47d389a9141225fc4d1c059019639722f6c9830dc617c42f38fc90bda268c0fa8203142626ce1a48424934717c47e486191f4e26bc4d489a313660d6c0428fd48bdb186437189830bda17c47e4800908ae3e9c2f985e705ca0b7c1a684fd046603144ba81f7141211dc02c84f113bb01d44dfcea5091d25d630c86e30be23e9c51e8fbb149611dc02c835b0d760c722f6c6e30be226fc4ba834d0bda266a4dfc5f11f921b8c0fa897e932f159c248498b9dd206da4c1c00913061b8c30c8457061a1ae433380090dc606dc30c49838be23f2437186191f4e28745028a21036e0214250835b13ca1972004c6e3008600ec01a897513060d3437180350c3217c47d38987133600244c5470986b60c7230cc5e7137e18647898a5e8c331c244df89dd0be23e9c51d89970dc600d4523835b1fba283c04281f70686186437149dd8dc606bc515845d069a297a4dfc997137e277421589e093bb26fc4f789dd1fba283c2508a4693df1b8c2f881f51f92283a4f0c5f11f4e28ec02c8429148e0d6c0408fd3063927764df86e3132e00d40da85f11f4e28ec32e8e2d148e))) (q (ReplayFast.packedGroup 6 0x4f624185f4824f049c0b9411788ce0c5a083c46f062d04060d48222814f10442098781022e029c77c914d027a0f7c1ea82e50202048c08391010176065c09c802d216231dc8a3413da09643ba033c0670651045e0538411022e04247428172822f104477c8e89046504560ce82ee814f104474480a70152028c084844b0249029e08a8ef90f020f7c053823318ee1e8c1b3876c822b3be43c083e107be251408b813d0229112e8808e10827b045c77c80a704661e041ef83d507c202a42088317087611ac21284130bc61784832813d06f624e44a39091127e14941b98d90822f3be43c083df1261045605480a30f020f5408a844b21dd04560848eb9022a3be4053878107c20f7c11981090822052c0ba890905a61a0c60b81170726302c686411798ae37dc1d580411a1a09641278c011ab2388c06e8116982f10441d283a7071a316c605c2591f963002341cc470d0631141d48dd304b2093c4f08c011a9638e2341c20d071e0e446268c49184a096412789e1050a300460f8c4b225a141c07181f70472305c3408683042619ac3318c0b1c563952623cc471b9a037c1cb8d0d04b227846008e39a25a1dfe01f8e55022f38e407a41159df202a405180a70f020f7c11982e50822453c8688165032e045408b877ea29f030c845d08b1119278623289e1098d45361808447087a131c1a84dfb9bf6377a3c0c41108411dfe3bf87810059452e21b843f098d45260fd8cb288970454182844aa28f439c7508327209a0ca421f80671ea207bc111514583320b0c04c817aa2871294263513987c203fe306842681f303fc00280f89a97037c06e8d4a934700cc4d1499388b2264a10fc4a9043d44be231912ea22b12bc88a5051806e4142120c54d0481418e2c690628243154c090499b83f6266a696c20318dd2e665b78d2c972f2e5c10181fd18e52e5e5cc81f716ed2dbe5b78b969a77338469d8bf096df08140fd820116dd2e5e63d8b7503ee2e5a63dc20318f53f2e2318fcaa2530e5c5e94d379a6e44e26fdcdfb072a319269bc1f303fe2e625ffcbff225230125ffc39307562ffa008c01101352e765ce8d36843f120410f514188ae0164781513f99462efc0fa8d2498f707f41028c7094db44fc5364b9d973a31ec0fe8b7ca27f07f41018aa09a6f34dc5f481f519ad3b460428ed0a27b0e2c1ce8df8a2770e8c1cd838918ad44e663981f916ed21d643e881d056621d289bc3a5071a2d0a89ac07f02a6026a899c45f19c517261a585c8a263115c703512f88b61154670512d88ae11742318ddca25714042818ae8952344ac5488a9707262a7a895d12b07560e545a1512b964e0e5c58e5129872a334a893ce2d06894496280852c9d2314dc89245c58bd617942e28e91224b14cc762510d85664432536ca6d03ee29a269dc1f51a753f665408fd9156d2e760fb8b9ca247096c096512188ba3c0e01a8f02a23f32fc69881f31b4d4476708812a9ce31cc401b8e7091d701041d588eaa1e7146487949cb80fe07d44e5511b807e2a4288cc45d1ca9445e3898986a22b116c73a5113962e36ec65a8da7131700dc4c59054a2232b3c0fb8aa49a37346c0fb8c96a21f443c41e887b056e239a46cc945050a2362887d10f057a0acc439510f90320ac441a510d826228ea885c1a7037600b2225c44b1c2144266cf8203194123ce099813111e5441e5e58203196534b65e68d2d03ea32d2882cc570726311a881c60305e118962318624a20306a40d381d4a1ff042413350c78e5613da85fc60309ed3fae85f8fea9c8b07d47224ec79d8e431c75650fd8322035219ac30306020cd287dc57d02660fec1f550f987aa109a87bc18b0322024470850f580c2071209ec40902793b561ea8128847f17cc11f8ed503a143ce0788380a1e3046411f50ef82120492876c0f304c90a0611e8281055143ae160817a85db180417650e9856a20d205cc0b906c1435605b806e847f01a486a411f823e08fa873c47f064d0086010801d002a073408e806ea1cb241448583c71205112e2258eaaa1c7116c3af50d58be617ac2f290d4a1c302240438196a1bf012405550dd80ce0caa86dc4a903d9436619b833d07b30f6419750d7811e065a86ac48503a11d2e708874b0059434e12582aca1a3042475a428183160a022e1c4c30b85433e25481eaa19b189c7dd50c5a18a08ea865c0470975418e165824520c51d2e08181248e7f066c160873f0e9642ca864c12f0559416e153905b0551431e0a181ec9dbf0ff476f50c580ea18cc34250c38946131a860c13b059608f415450bf835206b413f50bd9eda15fc15d90bb8ea216a285cc4191c7a15f437d870c89bf138c26f50b7848a0aa285ac82105822292859c5f90a4a15b2858c1c900dd42be02980748483090477145818b0204d41f550ad856a15fc855c5250b5142a604681eca14f15f40998edf8b523b7c0ad50a58d321962851c29703d5428611e86c6a13f04441db5019a03201d2839d0731fb5427603a861b8c5a186a84dc3f107de050475550999d620efa84bc0bf066d3c0e7818070a12b11dc7d7506980b241a47ef509384ca090c16a509191b2242414289449f5700d47d5508f8b46167c6ce508d828e04fc1c0412182420a0a845c88506ce1f7a312c0430c493f6e23e8fdaa1130424794508783360b0439f50858df6) (q (ReplayFast.packedGroup 6 0x1bc471686d50e060dac0628683138a01241a58a4d14ba1bdc2008a152163052c25d504b869a0d244cf841b20960e6c4dd8a450dfe1b24369836b01962652825c159133e106c4f886ed0de238b436a870306d60da42758fd10dfe032c4c64fd18836105c4dd89b507fe0cfc2cb8497098d3dc6306841e9e731b5435f4e3581960daa524c03d0dfe390c18649e9873e0eac1c989e893eb13e42fa49e9888a290451b8a431eee273a37bc41b082e27a21bac453074600fc4f88f9f0ded05660ac846f133e0dd44fa8e3514911b6e278841b06d21b6c3338fb294cb106c53283691c731b4c3644e3589e2106c1b486d10db638b43338a651f66279a524c375133e29240ac4c578c1613f2530c41b06d2290c3688e2d14c929264fa84f108360da43688e2d14ca263250cca3314231aec88b49f78db21c6c24a49f588de119c4fa844f082e29344ce80351432158c72a8f5d1f5e1974005842f224d278e20b89e293e310647e849e3873610024e0c6650c6600024ccc0cb00011b961b5868381962672201c41b09e20da434186da86eb05641ba846f13e2119c20146838cce06e2201c9c100762984101841b14921a0c065899886eb056423789f108ce2984227899f0836105c024834b14b629242ce8a650d9a1b2471687050da61c7c201836b1c6a052c06281f7097628420acc37502b21b94511846913be113c4f186ff069e26b24f1c6cf0cce0d3c4d689db80763952372c159083628c437286d106d213c4516473584023a0a372ce2d14ca288a25bc205096d0dd60ac8a2d02b20dd44cf43c9871e0ea45128f7713990dd6514844f08320dd4513856107360f2437686f31c5a1c6420d841714460cfc217849086eb10ec5148735146211a44ef8439089e106c20b841913c62894280838f06ea1b9436f86e10cce1b4c365870306d610044ed8c57135a27dc7b88a2298af02640da49e393c60d4a4f5c6bd1466287a4f1ca2313c610ec5148735146211a44ef8439089e27ac4e689f7010a281a4fbd03b1cfe0cca042c03f0836105c04283411f3e1b3a4f5ca23087610e420d841701d63ddc1c08a1f1cfe28cc81d86bf140e1b2c4f4c0850681278e21d8a290872106c20b83a9139a3ac47bb8a1f14661afc3658a231cfe1bfc1a089ad010a40ec50349db8836105c001834114451cd620d84f11e720da451286d10dae1aec3828a331d0a287c1d4839b139a3ddc5134159933e056439a89db06a1271e20d89c693b711a4227841b082e315c3578e2d13ee0d0403e80851f96106c227846918ae1abc35d8a33208210e420b841913d6278c4f489db077207bc0f68e7f18ee255262bd04706120e944f649f788d227da4f4cc571c7227a24fbcfcb13cd1cd60ac844f08361cd44fb803d061a1abc3588e2d0da61bfc1b484f1149a11a44f349f7933e113c4fb83931c733e5431186b5061127de4cf81590e6a27dc1a78e38a0871afc35d86cb0d5e0d04001830c9c73267c0ac843b089e106c8218a33208238e418886b10da60da42788a5314b228fc1dc840506f5410620c839f0ac20c2437783c89c7310ec227841b1c720c2435886d32081410e227841b082e1afc35d86d50d961abc1b4830d09e2000c1a08a4c9c7310ec20d8e3920830da42788a5313aa29647bb8a3e9c7310ec227841b082e1b443698e2d0d620c340018341139e412c5208f77146d27de21d844f0836269423489c509e20da436886d30d761ac4519831106120e7c1c985dc8e6b05640d784710e6a113c021830d0d5e385471684390836105c1a789b50682002c03e8085135607b4109820d2086269a39ac44f00860c3471c86af019638b4396c98d0dff106c20b89f682b305644cf45dd936e26844d88f771371056622785dd0836105c0c1817d0ba226648588a5b074a1cc428586af0d721ad435880cb1c5a199c38286d31d0a0ffc2008369208213dc2d087350e5a194c339815914921bfc1a08085041142c6227841b082e292439886af1c5a29941a08a6101020d3c4e043338836105c20c892f129a257c19083d10665412e1cf8a429d0b105c742504194c211a44f84f95882e106428083748a17106c1b5850b06113dc619f84a1140d3ce620b84190a020e3c79c904106e93ce620b859d071e0ffa780c01f1d553a162ce83fe9c6f032c6fb4a658836105c24c833e94c701d4527c6350db528ce20d84191f2924b61dc892c93ef02041a0499f94c627dc5198a4f1c6e1b4420d899f14ca271e2788368933f27dc5198a4f1c6e1b4420d834d138e0dac065899e9c6f106c20b8e2d067e0d0424c808114ca0d344e34a0387aa25523b3c6110ecd27de50189f7133e106c20b90470d5e38b471b800b0682293a71cc41b208e142c1b54a03933e298c82a900103a6280a71bc4631f6d38c628382389c57159c24a4e0f89320d126fbc03100e9366686783629ab301b46ac4d8d9c1607426acc4870655352e14e8f38999f11847b8469b82621a6c78045118a2a14442fa4cb9871e32e262bc3a5188f0e4c66746b38bf215fc7808e0f0b51142e36a86b28a13142c28485f4983f0664161809902b916962be83f70b49305e0ce82bf05dd302e0598e309803151c2a2844c8edb36346cc83931af90d960c883648d07027471b8fa688970f44190833a80f731dc119407986423d1a000c07b000201e2209c32721ce) (ReplayFast.packedGroup 6 0x10642018973123e25c421083f5083e0bb4211c2851dc6239220fc41708320abc16082b510c6383447f42ed8b523bcc17644038792021428685e3077d0566042850d079217942f0815887e73d9401f8a2a87b70a1439f43c9a07e43e472783c1882e106449b43758eba0d9635582ee81ff0f6c2134085810a108420280fe866717941af4141828200b20acc15906c50c862f1842681ff105c20c837501fe0c8421189728643106420b80ff06ea267c727860d12e214944af40ff810a0dd44cf80ff06420d9489c833286cb0214303842681ff03fc21385e30bca181c1e0836506650dd6042899f082e0dd420f860d07910dd60428427081e267c20b860d06e90f2630383748667106c20b833312990f0e1af83610bde06441e14159831a0fca0a3c1471dc9021689c83df07aa267c0428405082e10644b8840f12be14944b9408587aa0f2479783d5010a05644cf841b0832100a199c41b082e0cca2c5c58b0b1e11322c3c4dd06c5101e230838f0b424492201c94b14b60e941d48a2d13a60ffe02583168793106420b899f079225c44af84170832149477689728793105c20c83dd126d0dd649789430a4a2502199c95b0a4a2572042c375133e02141998a2309e229921bac3c907fe0dd4042815906620d2c18b804d080e13c4532840313cd101e4bb86db13490f26203858707fe0dd4198808502b20c5c4ca804d0791161e1ff837506620214278899f02b2106c2c386db06d21b5c3828e8507520c5c025804d1391161e1ff8375066205644cf858707520c5c02589788b0f267c229808509e2167474287050e0e1c943a084b3086614b2203c99f010a0ccc514899f010a1674278845308360da436986d90e421c6c72b43ff810a13c45328a37143202121bac99f010a13c4229841b06ea15844fb836887931b6c4f64375810a13c4530433389e2114c4e38a650da61ac4398898c810b267c2298683010a28c48208a5906660e941d5839314ba2754529833f077228fc519840714990cfe075840506f90cce2298a312082296418486af0d761b745198f95147e294c1dc8333080a0d42199c4170832257a042c333069e1a0c1ba83ff1452288c4cf841b082e02142c38497088a0cfc1e489eb0d91161e341837506660ffc4cf834f145202141c78a25075227340758a2302b2106c4ce8a070dee1b2435e86d314660dac1b48a1f018a13ac1e483b9098e14541be85871e663ca2042c68306660dd41ff834f02b2267c0428a291446106c20b899d140e1bdc36686c90e0a1b4c3684085869e28a451184530836105c24b8445094a129c19f8a070d9a1b2431187050d7a1b4c7ca840114660dac512814b143e03141dc8f7706f627340428f3313be142e02380aa87ff0d3c4cf845302b2106c20b85dd0612142c35786b90d6a1ac406286bb0dba199c38286d314663e541b484eb0d82291451b8a4108020ffc1dc814b0b2e131c8a1844506f626347998fb30156011c4f346c18836267c22985dd06121ac4369836909d61ad438286af1c5a056420b833f0dee125c4ce84c7141a165c1ff45dd88a60e941d58393148a27445288407146628e47bb8445133a265450687311c861bda203c41b082e410a199c3750d06267c229841b082e0d4c19986df080e1b0451986bf0d761b2c357830d000600f41a089b4880f267c22983930dc20f1420d83190772101c27583690da61ac41868731007a25da203c99f08a60e4c37083ab02b21b9452489a10bba03ac222840706f91b964cf83ab02b227a44e784c701d6102c1be46e1936e292452043338d060ccc36fc9ad14461bfc36486d3138a2612199c68306a6267c22981590836105c18486af0d6238b4369836909d61b7c4da833f092e0ccc203c407098d1b7e18486b10da61abc716872c8d8326c45248a3686eb1a0c4cf837508a610643608561208226b451186ff0d9a1bcc1e6437588a60d3c370904114520e6c36f8047008a277c1ba89cc8dc3114c20d8417144e290c52b83a506660c2473f86af1c5a0d0437b807d1ff6282a36fc453083641044f88a2314521bb43788e2d0daa1c0c37b836b13c6281c06290b08da30da41ff84eb0b2e131a360ca271372292452146838d061b941a683490d8226e452186ff0d921b4c4e2898e8d8305644cf86c10dbe1b4435d8e2d0dc21bfc4dd83a912591b8620c8a45131a0ea47bf89cf146e012c80946df82b21b044cf86df07521b8436486bd125a27144bc804b062e0cc45198988925b10644bb89a11efe012c80989b08dc3106c20b872d136a25dc4d083410dee012c03e89ab062e0cc44d88a331e7e3f24362820d219a269a36fc9bb138a2652360c159133e1b047ca86df0dc21b4c3658703125a1cb64e2872c925b106c71a46c18836106450a89b7125a26c451986c10d7e1c1436a86cb1c6b0da42758fd0942b106450a86ff148226344e286d10d763dfc4968a36942b1b3436487050da627144ca84170802054c4bc89ff80963d324e2c41b1c6924b6198892c933b106c20b84192076407473f8c7714051b963418a5902b2106c20b84190dca27140248317149a0cc451f8a330d7e1b2c19f86f7092e28541bb89ff203a083483946e5933a106c065836b0da238b437f8a4c8d07267c20d904b0d060e6c52e834b138a293437f86c90da61b92341d04b133e106c20b89f10dda)))) (q (q (ReplayFast.packedGroup 6 0x1fe776801b014e1dea00dceed003626543d6401b860a006c1fa83fb07fa1eec014c3ef0bc2109200dc01b0052066c01186151c9e1e92014c0290f3a006c3d88779057610542fc807f0f0e1dac04184cf09a613541b2801b0f7e1dac3b482bb082a17e42bf813105ee1d742d48765131e147c21a822b0e461dc43c784b481070aec2fc857f02620b642ef90bd0caa1aac34e852302ba1ed48438083052501fe15d857f02620b6418084d70bbe1c3432a871102ba14ec4c7402980361de415d84150bf215fc09882d905ee262405c87a90f0e1dc43df8199015a134401481850bbe42f432a867d0d3a148c0ae87b51d0e0844149807f007203640ed81c11ec100a61818305207e0f0c1af87c50992341200dc449087a3bb429c8415075e0c0415d8525060a36c40a5828b00360b9c16a401b829610f401484470602006c011822f098e08b40558354875f112421e8eed0a7204c42bf84150bf20aec29286b30b521d4434b82930eb6194c3ab86e7066a03cc76f83af075a057c767819901c6008c3c4878d84ae3a2a3c4c03d00fe068c17b830313962ae466380592139186e30d80768ef3105418183050ef11e0e1b9909e8ef314fc2a0878c8a7712bc0498354882b10543088e4f0f5510564c6840f0ef21f343c182c3133a1dac3c482dd131a103c3e684050f9215f420b892d0ef20fd43e584150f860c0c3c184b11e6e1d6c3a8869f0cae38f429d8f350f8d26764c6840f0f9a10143e4857d0ef20fd43e582c103361e0c2588ef6931b3bb48a64981837e302a496c5fb0bf21f2a3e2c419082e1f123dcc1d304c11ed615d8ecc8f67178417a47a18336180c87546e185821b823cac92d073e0e1c6c84335878a0cd43ca87a5078e44e43d54795878a1e543d043338666393a3d0c3c5066a1e9a3bcc4110ef11e7e78781148f37329469381f517811e660cd813302b51e5e2be85fd0b511e5618183051dd11e4e7a182928f1f026451d478b84062ee23c2c26b0dae1a043358146810700e47b9405b8106016a3bec03508ba26023b9d00120a911f622a90551e423f7a221c2c51d15105626884cf0f6a26243c441d986020c146e383931bd9051e23e90f48047008c3c9814701720c0422190d881730c0c05c41478ed608cc0a387a10602130c1aa81470f42006c01481d9082a02aa0ecc1470f42130c0ec41878572061a20dc4110f7107661808350828f051c0538772828f26343b5878505ba44e43cf878b0bf21ecc0a3841b0e1a1a640ec877c8837105c20d879b207e1e520a3c1470f320ef608d83bc828f44e43cf85f90f661dac3c282dd0f160c143c781470f3642e43cb498d860a15fc4c647b38ed61e1418184c909ae0d7c3ca47a9860625e23b5c2270ed51e7618183050832106c3d983d51dd10ef6181830507aa0ef23c8c3050f22051c3d4476b844a1daa3c5c303060a150429f878b1d1e1e623b5c2290ed626243ca83670f392656180830307be0ce24c7c2bb1ecd26262738988931b1e3c2be81470f3526261818f44930b37cc6ea83931bf925e626e835e8f733be48a6478d8f1a3a3c3dc4977845207b24b9c57d1c7a17e429286f9217505860b0826692e314d42bb495d87aa39ea251c4a3094a17d24adc2bd0fb12566286838092af44b48978cbf08a232f24aaccd50ac6336249bce011bfd24b66bd83891b05247e01e830c9227002c0ee491184ba15da47fc0410619239601e88df88aa11e482f48639942158465241df851a28240ef45dd8a06177242bc479132d215624386c703a11cb614582d48e0b0904680825f04c611b429c470387c604b2338c5491db512e60fd84b90ce23a520bdc3fb02f5183e30782f48dff07a405e8d988df73a040da46f788c20e3c7ba46f38b3e21ba378c0812015070633f81a10a0603743148617038240da374c51304911b9628080df1f151b862fe813307f628ea36fc58d216d1b6e1fa8e888db307a4046c08d21ad1b0622e86c08daf038c71846d388ae06ca343c6870e391b465c081f317411b368798f6f04c11b2622a91328d8300ec1018f9a883f107c6e141018356040235ec13702e11a0e1ef812c8c772e5c6988cbf03ea2f5a311ceeb0385181e0c9812a813f00e40a8809e8bdb11742f681b88bbb11e413584910e26385433f81c5001a08e22edc1a300fe185a083c04d020d175e31d80fa8ba3032c722458f8e3a391a211c0591f89107e6f383931bc510262d385d509ed060e1fc8f2682fb1bec374415985ca13942fa40858832105c20d815902fa280c0be83d5080a05f40ac808522723a2420c841b1222252c1e285db12ae3bb4053842512b221542f182c107b60ff446f8a1b023241c20bece7b02b2021428e85d70836105c0c1817d0ba2106420489551226249c210840f12ba2534208885705823b7c079811b1d7910262028420880710242104141828a05021e4c25904a60aa21e0cf2d0b51056681f815885db11ac29c41598792181c176855702b2178c0428539083e100c1ef83c0883f021423583c902b2107c19e83c085db05641e482ed083f178c201c3d50236426409442ed882e1064306897082b30f24042851d0a1e056430686070c2a0bb41e283d50bc6176c20b817d0ba210644b9891f12e2107c5258419082e108c48f42ed87921854303860d02b2021428785e30a3a175c20b817d0ba2) (q (ReplayFast.packedGroup 6 0x3432252c4a50a9f1634226454b8a96153c2264247848e0ab4525c591089924de7ac893694932f642b18bd4948b0e541d58be494872d8c5b6839316c919165dc85611779154607a8645000115366168d9d072e363a0a0c5510a9a113200dc01b02820fc2520c1ef088a092251fc4a7089928f614d808f1ff528e614d8196937306444dc812489c3138439b906303dd28a65148a391b7a15946d94a398ac6159c6db4a378ac636a2519d0210e2d28c63bb8574945b026441e4a2b8246065a514cd771ae615846b745dd8ac6114c2ee45c78b8e17a42448582944f0aac2c887c2876f022c1db81e8944b022405549f588d23fd21f1c70307c624424adcfa51ad11f464ad87d08a2727d45e54279837e00242898279094611324cfc99f1b69288e0df8009032e04746c64a1f83ca1f0e88081bd0f85281e50d8a071079286e15f82bd10a11fce3f982bf057a21824adc2bf12b51fce48e82c3107d1f463e882c30fe5286679c836c942b037c5104a0d8b6a1422505ccab06b632a2504c3b11cbd281e161890c940b115482f4a0388aa3f8448f49dd80ae11e44ee49f7978e0d6c5e249f58ac62f3a4f8c0e9005927b64f68b8108a22dfa4f6c45708ba2fc24f5c7eb0ffe0a143f747db8fba1f6c14287e093d341fc13249e78072192431e905c93c73e5c0d849df88c240a24eac4a72145274e01d809c93a3080c24c85ec939f24041b389088bb73f0c2ed86369397272c4e78bdd03ea34d24e7c1f704062e6a25cc49b09711d861358760939b006c1f847b189320bf422c85011ca2393207ec0df02a600e43d8864301f9175e01c85d70139272e5bc8cc503fa31d24e4c1f71931271e0a1813f005927161718119032d26ee7f190f29373040c08580ba936f0cc41de49b580fa026a4d8c3fd131d26b629283fd082926ae08d8ed4934f1cdc4d2c0bb0445004600880f49343114c709499f9b76267c4d0871b0e3a18cc34a8d75162e0a1c0e98cff00ae09ac23f8d4704a231024d0cd75133e26946df8453092211e44d049a5933e09741298c411a8e26943498633162e00cc4c189a0934b0a1c13589a183a633fa4cfc5671ae92676090837e932b26544ce8c5b074a31124cec38d071e31324cad10518c116262c482c90b8d137626e836318ee42a24c7c5f921550f06098857f0781263663b8f4893130d6c02c8a6306d91c5622987150a5524b61668538829b00cc065913481b7036c0a680fc90ab10bc1a1483989e2392a3e6c43306851f2e41c8ff28f93197c30e8fde8f8f141c11d47c5806a3eba3ddc7bb1f651f0e36f844c8f7f080c31247bb9cb600d44c147b7804a07ba3d8ce2d0dba3f523d6c1f714091eae13586d681ef010407b47a78f4e21423d4ce631e56302a16cc2d90166429477842ff80b20bfa3d3d0e9107901fe3ad869f0eae1bac03f47a589f627d2376cbf503ea34fa1e5c4bd098211321d9c5350a62113217fc3b301be0f2c37686bb0dba0bfa296c0410615077e28184590b3e126c29687391c4e19fc0ef47a383fa33921e9c60d06be109c1ee83d306591e765028e191f251e4603590488f130fec8a24173826e05ca3c3c5e11e291e0e75c81708ef70304016477981be0de2037c06f005912562f785e50ae9124e24a8429092511fe0198076827b11fc09e458b9c2e3f6a0bec17d0605006e00d858a8283006c0a046bd80361af209bc01b026d1dde00d8c008eeb006c88e4771803640e23b5c01b1d21171600d85c48ed3006c87b476580363faa3b1c01b2215008600d8020823f006c08f474b80361d2a26fc01b09bd1d7600d8edc8e9b006c733473780363a6a396c01b1d891c3600d87628b07006c2c1411d80360472364c01b1c2100b600d802c889b006c22646b39de6105234ec503199d10f6160843c866b0e6c19a469780da2152347c3df1cc916be23186c88b5b115c81445a98116352a05dc01b220202ea2b6c3fb214d12062fe90ac852b0e8c89e423f890208fa09ac1350529150e2088fdc8a771b2c76844d58a7e195a269c1ad03523b0a267c5fd182d13263028f1a889342fc39b8fe6888f067488141018186139c080417d82fa1d3221ec3fb0f2d10d61358bac883f17ec25885a68837138411144158b5e173c2d643c38bc60b1417a43bd87723a821dbc2a9054a12ac80e43af8ae215cc2fa4399885e408a1c4c54709110d968958af30a0e2d0a19ac39f07123732199c39b07320e146e94305a2222c12181c5430f05006e89c801a8603182c2ba42f794da3f62115c68f0cbd076e2f585c683b30b5c0998a3c830b02b47708c1e82ff0b1c17a401b9dda006a041c25103a901fe1b983b702fe389200dc01b132a1e9200dc01b01060ef44ca807e810710540c285f906060764224843d0a720c146f2808306b6295419a8df50836006c1de83df0f221e8c3ba87a706be14fc26490b8830b0c0c0ec8449087a14e41828de501060d6c0c287ac83b3105429287ad082a14941828083089210f429c833506020c0c0c2835b07be107a0c2c30306661eda05cc5e51c9d020e20a8335010614940ec83df0f59020e224843d0a72006c19a83051bde37c41de83df00ff1e9c1b9879080471504142856c80373bb420d807f0106008c15a841500361ddc2928449087a3bb429c80b9066a36dc1ef87748173020c776872c8107006c30a8e4f0ee9) (ReplayFast.packedGroup 6 0x132426084bd1c860b6427582f51a4a3c746d889eb140e032c58a8abf11ca2c22692ce111e3a294a17ac23109d6281469287d105e92e5e2b288cb8ace2fca264c2d906a90bd63ee87e305821f3a16cc2f505b213ec21242f586a20b6616c834f023608c40228a251e52021c5158e9885b30b64118834f0f0e08bc7768b9703a90b661a78cd91db63b9c2c387871c960bd47c48eb907ea024c1188f1d03aa08a486582ab09923bbc2028dd31b6227ac887810d010a17140ce88cb117623dc4948949109e15fc16c48cb8c020a14416910d119517164858903107a241c4828973121913262e284c89c970bd475c823109d60d3c3c38f1d1a4a443c15590cb03a91bce13586f29c8b010401b8a8e9c87050476d49b99372088a71cc01920cd38d685486d89c6302a405186c89c33048c70bd0e11e51384e2b184530dc938465e18b8917961dcc53942b5974221ec43982b51121294e5038a529c1b1f5440383fb1019382e5fa8b910bba2eb26c7cd8f09f928b651687ee9c030d8c5b780c1065916868478da30b42366a6ffd1011be3363c62b4def90320aec43945f3954217ca2c5c58b1fd906460fb877c823b09f40c8811c940b37bc50280cb15ee239455e4a0594e22ecc01b8a05170d37be58180cb1779281623c8bbd140a2eca170c48905c12e5e023907521962e5a6f6c77319fd34966b98af51ace33bc01b88de87330c341cc8a0485b304c416c4d1b806e010c5524ca39a36360213dc27b194634926f3cc951bcb3f2c6b34dd3a1c2142a3cacea7091d1db63ca876c9b0714441bd476989361df2037c0910ed201ba00fc01f1ba508ae144822b1ca931e68848bbc89073564241461380961dd217ac61305e92dee02b8f5c907731e45bd81fd19a10e8e41d8c250746360a6f1c4f10925120e0908327209a120c14144e99f7613a43364dd59cb23eea20dc4e70186088a0f2c1e50835374e00e81491c1537360a0827e8f472e0c3d18c80994707ec1008c6e933b00dc0208a8c90770e7c1d08c328a5f26744fc427b9076328a10ec2f314b23e8c867821d0bea09ec36c424981de092200dc01b1d6114a6297842d0a511e2625885fb0f110c2e18586b9001a3ed2322c6451781371e0458dc3842e436a6dfcb010b3a2c125b7c4df06bd26be0ff8bf091fb441c6dd4595888a165241cc8fd107226bc48e4a5182a6279a47ec8fd1071293639b8222883702ec20d499588c2381a368cb6f0da11c36077870c8fe71fcc44c887d058220720bdc5f902f5091e63b80be827f04fc123416582ca065a077c0ed01dd16c6526899507522942251c465094616c42634db788ae3c240da4b6380862d8a529cd9110f50b8e1718a5283e30a7c0f882489b6b12ac1d7454f84ce153c1324c7d807a31f25b1c03b007e2d8a4d4c38d1be9239e16088e6907320dc43082b5107d165621d84c6883b101420e859509091eb622888388dcb0e5c372407f87ee01fa02dc2fb00b507660cd81d88d7b440435e40db8072036a304c45d0f59008e30080228a5b0e9c296458d8b1a36d22c4c11921dd145e3048588879744041e542a38a2e0a8a3cfd101089912160df8484830b06640c2441988323cc2311c1990f3d105e0d0862283b3105c0ec47a187f61e823c7c2bd0f1d25ce1fc89728bdb080c2f6469b85761a6a2e2d1010b8922066cc8880861701044d4830a94a30e445288dd281df03bc0cb4db5848a0a9a04ec09d1e163932154c50f0551343615988f8949b34345268ecb132936c6447887b050a21b22a5c54b0be9366641182c1114d27ce15989f29b2322441608818988b180417547cb80761f2a09bc1371889363e26c84db07661252242c009090935ee448887b10321b8444548e988a62772192c8e9056e20fa00dc323064a006a07ec39101f935a66b78c9d03fe2ee208ec18b01220472151c2a301de092268ccbb1192a07d468c4d2d88ca34b26a3c4552012122a69fc23d1dc534d619b813d21b134b6284853898fb01045ab4add812204dc0a182d4943331f41008a18937f11444df4a1998fa07dc69545c98c0a13f42f585c8937f11e44df45f394322ada08dc5e70be613f2035c06b02360cba334c4790cd23d5250cca1915b9349668c8c9503ee35d266cc5e31fa533560fb8203173d333e15f8e729733115c5cc4aa1999e2a840fd8aa6999f07dc1008ad098fb452463e4c5b940e04ec5d04b99806a41a2368cb990da207e40ff8c7e988b271c16a4c17886e110429c46e580661b9250cc1f3162d23b65aa83931681210e802835b143120ee69281f31ae920ce476883b10660ae44214c0b895617d21b6c35b1f4e38e41b64c0194e22a941018b0497cf2dfc0fe8c7c978f2b3c0fe8b04978b44fc5e281fd1a592f165b981f717291e2e6cb878b193920ee15882bf107523b615e82c3056e23b25d0cba1121a0ae44734ba1857e0ac447c49bf937e00023a5c1a703761d2a5cdc04b022d2e5e86982d494db023c835456f8bfe15ba532c0a501421dc2231c45f08c644546724a4b855a16345254a3982161d2a454c2851151153e11e82d485c30b842fa8e610a9d1b6651c86d894c7128c2634a59895629622c9c59320f5298625d8a5d81160b2c0f44a5b9f4a1b1c7504a59853a07aa52bcbe70ac62faa52ac4851b190f6e2a083da94a705042fa4a51874e2652526c9950756))) (q (ReplayFast.packedGroup 6 0xb0c420438d87b20caa1c3c5b90b6612fc2a5429f909e242c4a086e1129109f627889dc845b42d443f41a9a0b2452c4e6412b90e2220a06ac47903890086010810901a902962e9856a8043008409590fd22020292091c6df1259034e0408e0e816b126c489407392e6227a010c3d507c2008405a8227203a111421c843f1f1e034c0398a2b1f020a7c09186d901163d243a683df1dda0c9c29c87b921a9039e22884f11466261a039c0b5004206ac532402181aa048c05a804507c20f7c1ea80d3012608c4062822d220200841a68eed229616544f08a5301420d3c75784250bee17842f285e721360d8c0728a2b064e00b4097805121aa1edc0e983870f2a3c0c1c64021845a035409180b507c20f7c1ea8231018a039c7768a530042074c12e82570206094413e80a10ec601441a884051fca01cc84881a907de13c46d290e316290fbe68188ed1bda36ea0d4c90311aa0a14499402181aa039c776823107c20f7c880822d024602d402283d501a60f14062895703aa06fc750800901ca4384016805100422adc08f875f212212c409cc949121a0a1446e411f910e21b443d888f10320f6c44840e784620f841ef80d52202089c11680b5008a0f540698093018a041c80b834b016e07540508eed086e113c21d84251d42294c0d48eaf0bee178c2f0812f01ce0fbc0168d7b0f6e047c028862d1242265484884f115b604e24cac99519ba0e3c5a08f0319a118b63168c9f07f20fdc42847b79206211c3db8a3a81ab035405a475f860a1d7c651446388c639d2039c0731ada35dc1c98d668c5b18b418241399992330c55a835b02712b6e89081f715b526567038b511eba3382490c231018a2d3466a8cdb0ac613c44328a3b124118b6000862b0c5a38b432f899518de3e4c64d4995806a3ecc4ca4c9f9a42327c0fb8d9a99b7335422c8cdb1e062d2a66ecce516aa45046f54b4d969a33746f491411c0503568808a64816f11ac1ff40b581aa02dc05a90fd024a28e68808a389a0735346f08ddd1a0617746c04dc194d629bc2ee8a829b332afc58c8af50bba2b8a55bcab71f963c0c5924ab7956e1d7c65f4a41837e00243378eb91b1903be04780ef053e29020bec873110e21b4444817d111501ce57a8d671aee117c039458d9c5e16326c8cea5000134ee8878ead14a5029605080a50d9126fe27889be85732c847fa42b79a760adc42882b9106934ee6f788909a4b3a84111841b21cd128e2f485e10945343675081d490cf366415f82bd10cd33565a78cdf2242381265ec45708a61144672458d8b1a113265dc20516fd2f9e69d8be719aa34ea4cace552232265209fc19701de04fa5d1c1f7174532e60fb8d28861311541844c718132219a17cc2f905f63702048ce931c420242242c48503a131762b38f228faf0fdc3eb4c158eee0c0256ecc3f17f630545478b6108ae174251fc0df07222882270c6331f810bfe0d584e083e30e2c17f413f811e07c2015c02b027d077e0fd81de81ff183407f4221895208824f8c1ad13e1289e0d58a3e9447007456e418585ba0612270c4e121b506a60d48a22943f287c5134279835a09e220cc2db0831286e50d8d908997132c2668628948b3bf428b8ff489cf139c4fe48379bce28dc7e58a4485630ac441b41db83b6430a5f1cc4702ae05545af4b6796ce2fbc1cb8be282ef09140bb432f93fa0cba4f1c03b13c531660e582228beb370c2fa4c47984635c40a98bb0946f28dc6d24a45948a32da590c4a71d8e3bf2150c2a10be925ae4b5880b06ce254258ec1c70465088611090a8949f158c4d04a458ac632ca3b2c82f10be0a1441f4387870e2c82271c11902821d92224c5d908910cb61b1836109c60cb2521c7d3109a0d9c4224a0598ba37f41cb8df29353356463b89a88f2b1e542d78cc108a632f24fec0bd06c50dae28189fd036504e60008a4f06d5049e8808139024d091e1238336937700dc0208a8485c7129c0d584871f4a129417149a99d4238ec7d248e79d5e3f9422089cc8f4f0ee41bf45c58f4e1714473828b05761e9a4d3c909128e0b04426477b996632bc2b08cb6817b02f43bd41db8bca076a4c2c0ef0dd124462a08a0091cb213c1e388488fd71fc440682c10fa91e562d7846108ae377a28ac801128e0d9c495438d8a2a0e343ca47b7926a211c1fd892e866b032c5ba433386660cd23caccb919811716686890c8a2b337c6238cba870f44dc58e838f164d0cce1998387074a17121c3c33313523762153cfe321e60a9a19ac985066a376c1c38df8854f0a9c1528515211905de12189a6827305dc09c875c871b0e941c68cd28ceb32ac7688c708b8b0e3c6e54547937627e215bc2b7058623e22a2cdfb1b9e31641c98c48895715d41e5c5450a8e0f2a105c20b07c21712150c4ab05421edc37445c583aa2444096420b9df2082a264ca43148a44a45ec42d999b23b6a105c20b05b21322267c05708f21e52264c4c306a9082e11891010992130425e8e43045e1fac78e8db113d6082c516809905eb20b4142884e84170bd426482312202130425e8e430fd608bc78e81d5035e27ac6d882af09f612bc10586750d4e3bbc21284050b8a133c08a860112911fae17a822f0462440426484c1097a390c16c84eb140a075412b812d078a3c7440087eb0ffe1f4c3f783db0fed0bd611782312202) (q (ReplayFast.packedGroup 6 0x146e8508ea104fd088e08d81090566088c19fc34b0841088e12b8e8b02123ca40438045144a074c105825d1cd206f48658251220208cc40a82230bde17ac28d833f11cd046e08d85f180423de208dc009037e046c2f4c34d041516862d08d771ae216746ba442d886210b44cb45c1808227ba2d9ce4d01023e1a296d1010ee908861af822106c1138610981d488e7042488084731ea238c47a944ab83aa041c1054489a0fa0d52239c1091dcd105e08381d487e3062c0c786d8879728dc6b34383938e3a7a0c3c4d10962061a185c50120490b4e30182d7050a15047b58446857307fc01d835b01021bc431b863d1c5a19941a1842b036905ee486890702f620f20f1c025002e078c4d242a588d6405a14dc9c10b5909f60a88574844f118481940519f6619743328633006a19fc08286e3044e11cc2188077001a014411c823b04d20a2c0e88efd19ce07d45c942279f661f14332863300023ecc32e86bb0cca18cc22b80350cbe18747df80cb03aa1edc5ef8fcb0d2e2f641988ea083e73bf4253802104660a6c0ea414d948a08ca082c1051926358c0a68ced0f762bca0a6cd6303e6084c68b820d020a324c22b8af31a86089411381c7029a2ebc13e81f51fe2197432f8e270c3a077421784910aae0b4a14ec4570f923f1a14dc29d05360bcc71a811914a907ce5798d63020a324c7d986650c66350c13081f3054a031400042a5854a08ca0f9cd63020a324c7d9865f0c3a199435b81f3175e115c2758e2b1aba032c8a08d53123e1a5c75083311a9d0a966b1810519263ecc332863d03e62ebc50b82c5054a087468b8105192600ec2f842a5820a324c10181f51aca3bf468b41f39ac605360a68c2103e6052c5798105192600fc22b8fb30efe138433241f3854a04140108d491ac6324c5798fb30cca198435b872320aa353c024834d069612ec6b28d5f1a2e168c304414d80420a946a48d63020a324c0848ebb1a2e355c0f9857515e6041464981f308ae3f1c32e86611c4e1c8c4cd8d650c4a0532152c1051926285c1528021057205a4022902b1d7628940438d17145607dc6b282cd869e108215cc10504c90ace0108e18854b04141328d63037e2bcc0b482af020a324c7e3865d1c4e38b40108ebb1a2e355c7c98ed10e161ea474a427d8102355a08ec021046504166b18af3023a35940828baf03a633b40edc03108a2032c13e410583a633b4082811d018a35946b189bf15e5041608281db1841041608490cb1a2e041408e8d6515e6076c3568d4903f635240e98d6319da1dcc6a7834b07de357c2d1900e83b704740ed4105823a041461081db9aca2bcc01981d31ac633b40b5c47900ae01dc7528e46820b095c6a48047023a35940d38a1703b6058c0b581050146357c01685a30f22354c6ab849901ce358a0edc22f023a359412b8d491d76345c0fd8575008e2894152811d1aca095c6a481fb03b60d2c1f78d5f0b462084159888283b704746b28d4903f6126c2758d4f08b6358c25a87270d6e4154579411d823a2ebc0a68af303a633b43b98d62829b0d346a74127874e00cc185852c823b049c68b811d03f235243568af30196358c000862f0c6a18e435c814d1abe0d2482a8d4e823b047401081d315e6358c67687731a9e076c35682b9046608347dd866d0c66032c4d142b9859e15d41a482cc83b711a408e8af31ac6074c67687731a9e00840dd81271a92098c1a48d5f03b6055c2ba8105134a3a2c119411d8572049c04981a70376074c08e42b9845e0ae430584aa857308c46a187db01962bca093c4691a86069c2538127057208c411781d315e630546e682d381961f6a15cc12708d23fd415c86ad05a617042ba82cd82a6357a15cc4691fea103c1318d49024e357c0ab81090ae9049e25381271a9229b423482b91e7e3fec11482cd1fe90ae657981d319da015c6b18479024e352435684a714da00c423481a7142e01f40128d5705fa0e0c1068229042e13a420b8ff51a9e037c1a485b90b6639bc15c43839aae00940e981271a921ab42538a6d08d2069c50b8efd14b20b34263820b09f613e41a48d5f07e203f415cc3831ab5049e57984a7012611a46a181a7055e074c6b18dcd104a01f400e808f10820ae477e8b210462082c11784fb09f2416c3e18349079617a424480cb13d61f4419881269083074c6768af3006208347dd84e90cda353c1a4863d1abe055c817482588d23cfc11488239dda3fd2410c4af0b46172c43c46c59f3e1b12302c60509f9207e68e89c91b0d20760e48232903708cc40bc21903a920560d3823303a62932187c763061d1f3e0e481d4830300ec7cc8ff0818f0604063815c82930b140a447b990c6159c2b28ce28f6f19144658bea8f27273c3f745758aea208478e88188aeb207401087cf10323c6440b819d2272208c01087cf06ce206440d8eed1e32112c4128817103e149429f83c714020a143478814879715d41e584fc8beb352c2fa477996b62dac0fb8b568ec72d8c63e475f8f263b222d5c5fd0b55184e309812c8d930e9c51a454b806a3eb205dc1ab0d9207bc0f680bb1ea114460e9820a87d31ffc04c884e870714442a58382868f127c1f487791c360d1a16dc2db05ae23323a6c9310c5b24941b387f68bcf3644249444f876e04ec7c043ef869a0d2c2e543d98b3a24d2161c8671246) (ReplayFast.packedGroup 6 0x20243b787e90b4e13441ac80b30c5a3c6478f87f10fd60fd4202819b1d92201c35486a103b21b8477a86530cee12c43cc820f042200e406c805d0bb5025e89c8eed014e02143038f191e3e0fd4202809710be217441f882b10c2216c268857d05a61a3c417409781c2393c2f185f7227202140cc8097123a25b4464896f12d20d9c0888e7905e220e41428d3f11c504464a9844b12c604cc05681990d520624088868f11c5025e0cc80e11c9e17842f185f72272021404b8965122e230c4b383671d9202b4268894d0d4a1a84225868b0cee257c743853f03ae3db447d8d3f11c20a1408882730c3e08d4864409781c2393c2fb8133012e231448c80ad0582188c0ec80f3021a3af2070c2d705ba22d204bc3670afa066472785e30bee44e40428097118e22fc45a844b05823b2477a88c10d4213b426a40978afa04cc0cc80ad09a2025c41c82c11a7e243c467844b0832245204bc0ad0266066407089510f82246c2258e790dc23bd431181d912c21aa404b80d9021e1a7c00983ec81c31344056857d026606641ef80e10c9e1a840ad8ec901e6243c2258f17122a106446740e189a202b42be86770df2187c32b8e870e8a0fb41f5853f0a823b4402e80e10d96044a303ceed014e008449a8847126218b481f85f1925e1e2444345a79dda0084401880d207e201c2be85a7100a112c3fb45a7804220243f484d105ba3bb44069139101617e405387d5010a14fc32b86a10fee3c64294cec90fe1029605285a6832b1ee44aa8c9c832716b4331870f0ac60ea42ce852880130024384418f8cc61c3c18540098012041c2f8406f87fe10ec7bb401385fa020400940098ec600241a685f0801339ac00485f1037e27640ea804d1f1a44042f88009037e064c0ca818f0c0e0494081833100dd1d8e01089d88be31c2428885f08e4f115448f470d8a1a3dda2e7c3b91f9d11fe2b18f1086c3173c88f40bd817a0d8214ac05708fe158414a470b80ae15846fb82959d4a268204ec4f10196027204fc205093202047418f0b013d07ce0f9829507520e446fa46f196c230fc3638c0889730a3425c46279c1a1f641fc880e8b9f173c1008cb88b9f31cc0fd8ca689c7134410840a58b9e02921f8c0590c4d001600281b4842f16f410b4383a2020e0a159c18d07e1046e08d82b289a7134c27146d9860e1d8a361c4a71da50be617e82f885cb0b9438644df802e288a1ccc451073106b626f8e0082ef06b40bb436b88c20daa356c11b1c2d1076207841c8cdb15f43fd408d811a07b2334c5ff0bf6252231fcb670c7e01441c88be48c7f0e3c1d48b648c6f0e3c54b45e997c6311c5dd81511859085e7c68a0d0a1e085c59041878bf6061a0a4c2cf0291171e4b883168b1f13c43be428983ee349a0f9c295140901460288c4d03e62a7c0e98c650ee630420f9c051189a3f2c602416184262752062c3e70f39014654f8c5318ca031460280511f8e199431e81610f6e2db2028c0c5180a1c2c2c78c6702c22db402889d703ea07fc60d8c43042607ca062cc6502c22db42c78c67186600c402881d318a6304404080570b8e17a462f8567130618ac318862f1c2a1a4431c8f551f760a24135820d05ce1ab41198c43018a0af404d45e98bd23144313c0810062032c30490768bd3013419881168b8f05845b6858f18ce074c6088c651866171c628812d06920cc46308b6d006217a43568c4302f2055c40c45e984d63d5433686331305171e0e98c1118a6171c62186ad04d63d5433686c32009171e62981d31822171c01886370de20d2463045c78d7640122c7cc6508a205845b6803100a2032c2789069025a27746288c1106621eec36c417190ae3a944c1416182c21dd4632416198ca30cc0b081d3182211e41a6834b18ce314c63084511c8e126438987171c2a1c8c7aa84b304d6168c3bf416182e230141a68c6703ee306c27081611f0105c6028888d02e2314414ec331025905c60108c650e4e0a7460281d3182230cc02884510b1e41e4313820d1eaa08cc13586ad1d1501460288c65153e1444602898b1899014654f817116da014463384eb18a612642f68c0503a631946088c3308a218fc1028c430d5a0646135866882e305c460d82310092022c055834b0452297475a417180a2319c24d8a9f09d605c40e98191180905c660881710e1630120b8ca9f00a2319c2758c65186611447fe87130e2e38543918f5504d61ab462181fb1c82314a028c05116da17a41148c65153e13ec27c81d3180a115c0b88c51090e3e947d986650d6e2a7c132827908ce1cc4626417198ca2a7c2758fdf0e261aec7c2835b18a501460288c0508d2319454f8031012608c488084eb09f213ec06587c31822015c23c8075140618ac31a8c4d1c2a1c740e28493045e09a42ab8c3313d61f6c135812d1d721ab41a48331188605c42e387d08f871b64028c0510e151eee27882031119014663287bb012606bc0fa81ff1836310c1098c6513aa014454f47bb88ae3fc4332863d18a61ede4e980cb153d1ea622b84f11c5217b2362c4570d8a40123bfc6ad188518fe040858f0c7e394a2c7cc1108f2163a3bac4f10e4f0d34633470b982206bc37146d983a63012363c0cb11d11a5e69e8bf303ea338a14fc3e9053d048636382790241182671686bb00b20d6c42a831c80cf3a8420d80671a49))))) (q (q (q (ReplayFast.packedGroup 6 0xdc46f853b83a6301a14ecc3118520d4429d829d184d14ee278835b06d21afc16f8a8c86d31b541b441a7834e37c229ac2df06b614ec35f41f7894207dc2c7444d807a00dc0218a688813032c22e8ff10eaa1994005897a83cf043c0a186df089a079c78243d38ca214d2060c36301820f4a052c5fb08121d1c052856b0eb2176486344098bf61cbc3ab84088b4f221c04c87f6880f34e45f781f519bd0de61c79006800b1184280840707ce1ce43a186dd0cce00141bc4587993a365c3c5877c8a9344044fe4069806a446a032c06500d110ae04081811f2210ac7eb401d802a0074296453da2021cda042c0851a09061604281848a6b021432c4533810a187a298c0850bbd14a6042865a8a130d3c77f44e586623bea25fc201143904f623285b5097e04f422644d5a18607bc4f041cd82d2046a09fc021044501be198806e80d301a40e6813e8993020430442c782760b1c0ba44a981961322251c35b094512962528f1d116d129608e8f19116d0ac61738875057a0ac2251cf8500b24062239c45d0df511b610d82328603309c1f88c2883e70c040f9913b00a1104e3bc81fd04062fda1fdc25703a90fb60db8fb3007629c21dfc23309ca31621d7ce8d00a218dc54c43878aea066c0cc87dc860307cc5028051071e315217fcfb3006a3ef2124c5bd05a500260048248843b002410e42f1801217d216ec009070d03be00480ee85a70024696413f801204fa154c00913090a860048d82803f002400f42798012298a139c0090945059600481648487002469a4241801228aa10bc00914a908460048790827b002409e420f80121e920f7c009075d07b600486e883b3002487041cf801214220dcc0090825039600480e4832f00240cb41898c22101421241598fee221c04c8846825300240b187910eb9044e0048d8c8177008404590890042022c05d90cb022627940c440bb8226279481d808b015202ec1659063048614e4236825e8227002404581ab0a6a044c718847302120bfc0948db503dd044e08980211d76432c09685730ae200240ac84a91815056600485350a62022c0d581ed07661cdc0ac82a10b52097a0c4c4e103d904ae4468099109904963fb893111de24bc09a88b68227046468081130c1e093409241138a923404095811304a60c02089c671039e044c680812b0ce20624133860b2202090429a872d04f213f20c4c5490256340412a8300825719c4090c0211639043e419810e8227340412785490ce200841808b1c821f15d44f9812a812f14cc29b844c811b30fc0898bfb151e3ecc089809718822fec0ad8b61024230f4278845d011a30d4330865f0e4618744c38e47186e10bc259810f0b3a0cc4152805082b71ea478381b88243025c62084f102262fec0468c35012e31041a58c3913a22d82089cc3f012e31040468c35151e044c0908331186e261c38986bb05be30e2090c097188213c40468c3518462a3c2288c3b0ace38ac389871b0e2e38b431986f50e4600040658b6103a60d2c6048c39187a05c424c800309660f3c1fb8344822702340838c34811b0234547410f9876025c6208c2309e238aa070c6650d6e1cc204bc097151d031e1ad87f5110a02644224097812e2d841a68c35011b30fc04681d30ee6302204bc09717f630fc0e98c0900ae308c01880cb00ea18ac31a8e150e3a3d54527826b00a2094c60e4097835e024c56e80c700a2025c2338c3907e230dc41186c30062024c27584fb09f2161c37880bf0426121c06cc1211f49031e0658c3f012e119c22b81af0062024c56e80c7186e0fc461c40c7801230fc0598c0913ba13ac2518ff5042e16d409e8a268167129c8808fc9090e1d24047844d094a0aa204bcc3f131630d2046ca8f13162fea03cc3671da10176004808c80270084776913900263bfc1fa840500ba01e404b891d12de20344b486010165025e009822900263bfc2028f1d125e01e402e80131dfe0fd474c83d51e3a184489c8eed014e00843f9809701b217f406340d980263c7402e8902818f04cc3c78886812f15f40708085101620143f885f90a7e066c7648ef70d4212bc79e865680f3004c78e80a7108d01761178013814e004c78c88471d12101404b8eed126a17c44984013812e017489c8eed014e004c42f885d107e21842fc8367033a211c4298f1f1c9e01e481f83f50bc6216442d853f018e0bc48328764818f21842be883f05ae0214350865709da1fcc77b4013812e3bb4009891d12da180c1b3893512a63c7c81f83f512d202ce099878f1131004e00980b31d922462059c09700263b24059878910f902ce009809701660d9c063903f1d92245a009c09700ba004c059836718ee031e010894d0c5a101478f40b392ca101478f893080271a8c38886a90d3e194c350913900420214099857d07f60fb487d8c1f18ee25ac2fc80130f7a24644a782d7058210f41ae8f370cae14f43d8401386e20fec0cc802106ce18b43d7890f07be393c16087990bc61b8477a80c70072037c1df81d90026043c4a540979dda029c01087d5101a202406c880702223c643f887eb012e02ca088c0210fed02ce010880d01661f5206cc0211012101481f8f1f0c5902ce0108528812f0fec2be813303361aa435186530d3e1c443cc815d07da0fac2d580df0962175a02eceed014e008404b87d5101a) (q (ReplayFast.packedGroup 6 0x1c6438b867f1c5a18cc3878723096e266455f897d04ae092c5438abb158200e40d280dd0a0640dc17e80811f4e149c137826d0c2e02bc1ae835b0b361664031853083d73bb40e9823109d60a540f5825d07f614e42b5851b19ee2af42b28cf88ad736846cf8b030acb08142cf80cb0fc5146e28d8da303b62c1a28dc45309ce3ff458287170e4612da0f5c4eb03a60a54288822f04523bb403c8039034e15942b5851b08b217d429c824b03d633d455e8ce901961d4c834809b205a33c20f5c4eb03a60a5411782291dda01e401c81a70aca15ac28d84590bea14e412581a10c0e0a2c16a814b0c0607f43048b0315c22f1c23c8ffd0a0607ac30e8afb092e0bf4326460980ae032c0ed80751a4618bc0f486391369181e01c86071606350402b80cb01ba140c862451b8a3633e2303c4e71ffa2b8406e85030d0e08ea301c511052a08bc0e982291dda069c2b284eb00f200e42b5814b025a40b403c80390c0633d455e8cf919e2114c06590688c0701e401c86030a37146c583460388b216cc6c584e715f517d603c8333055e05442f8c2050bd31e0c2ba456b9b4615ac67b45658f0e0ccc12c825313ca416c29c8783021d14e66778d7315ea076c6ba451b9b46076c6d0429586662efc28d8bbd08a229c40e98b871dda06f428884eb034e3ff43898bb70d760ccc0d08479177e114417e82df0c522ed427f902d0a72026c5e082950a0601e41288ba48a3712645db447fa2021dc2199c2310446144409683df08de011c18b41f386662e6c0f944758aca441a10ec45308fd0636109821c80d31b6423a4043808601a2077c18d01dd137e12b825900a1009e01384de861f0c1c1874505855e34ea273c0310d8d131611e851a868f14141a342dd898a0b72080c10109cd16b67d885ac8bbf43ec3cc83970879176e33b89808bb314940ba45d7a10a3b221eec3dd06ed17461e883768b6f022c86f45b581360e8403c458da2963fd42c645ab87fa1a6a1d1c3a30135144e1cd83d8817b440405e444d889a3974554803116ed11d65b18b7700722ff21dbc9351206211c370892e86eb04b40d78305160a080457a8275804240d210ac19d02eb17f41ba879682c710440ba40e5a2023aec045816313e200b41db821501c9063e0c789de844f15cc2db89fa82e32f2c2298bb10a3a144c0b88b7504c208d45398227006a1f147ae8f5b0cca198c32f822b08ea015431986910c3a00041438e2b033a09d43448e7682e316ac539808d17622f2c229803302e116ae5d88251174e29cc0038e1e8b4319fc70a826b206e003406a417182e2387a2c3c8fd0aca26bc6704565840232ea251c5672129001e2b2826b050e1a34349867f0c66001c4c143698ac64252158c203142507de158887482d70f842bb409b81362bfa0abc3690d7d026e6ca81571b2e13c40b5809b19e6074c64e815b1772362424c81f70efa347c100808b042635bc0f4829714b6361450882de82d736240ab8d970932008404d8cf3067a13c40e98c9d0b0e07dc3be80491a3e08041098a611add055e1bb81571772032c018809b19e6074c64e845702d6347c27080211b121f7c2518d691b0a275452d416b8ba22ee20abc09b19e6074c64e845702ae0d346be80352036347c82a86af0d721ac435d8e2d0c6a18747df8d851ab20d647688d8882af0d3419e409b9b1205ac6cb809b02ae16841a68d7d11be41541b386af1c2a38b47dd8ed1041a3d0468f4157806e055a2d0c0571b1201d404d816b1b2e18d435c905502af0d346be409b8dc636240b58d9700ae2ee401880cb010201d431786350c721ae404d87271afa055c1a48d9282af054c0ab807904ae35ba0b5c49908f2015c723871b0c6605ac71b8bb882d706fc0ea84791c8e1c6c35b90551afa114427887170e4612cc257816b006601e41a5825d04ae16822d4c0431375163e020803f20d9104e2098779180607d460c456b9b3e1b1c582453b96760d6c5994517807e08047e6432584061022158c2b106490b0e161888086ef0cf41a4842086030b042ba42e39c1a189c1fe87d68143093409640878142022c04383be859338e425d89a4853b18ac059ce150cfe270c79d407981662d7c03c8c25069a0b245fc8c2f1862114427880b316be01e4612829d087211ac028834b185230b424c859d09661c8430e82e306ee304c0fb8a8c85c730bc618845109e23ff4603429d80f2309461780b316be0d2c14e9016859330bc618845109e202cc5af8079184a074c6038ffd0e2e1c8c1a58c29185a1264259859d0b4638ca059ca8d016630ba0a6cc77029902ce0658079184a14ec61884670ad62fe40ea845705922e6461385d10166304c11484f909f60b8c77e42c989d602ce2b58bf908ae075403c8c250a7630c423385d1182600842708efd1fea08cc1a482c90a2e02cc180456b80f2309406581d3180e15ac3858c2b205a0c022b5c079184a074c60380cb00ae37dc3158e151f76083431786390a7630c4018809300a238cc1a48259185a17a4806809b182601f479f453b819600c4278815b08a22fe44ee853a80f32a3461784550b1e01e45af80cb0b6901e661784550b5230c454687310d5e38b470a858f0ad616ac2da8c1300f230a22dac1d31fd2301a2d5ca8d1e82406c1068fbb180d16a62b584f1185d15ae2b5858f9f962fe22b5ca8d185e) (ReplayFast.packedGroup 6 0x368a020c6671c92010432580f5001a03e41d083ab141e18d406b822d00ee2d22116c0771562094c57540d78cce3924020864b01ea035c00680f9072a283c31a8279046e010403b8ab5155e11547e785cf076208b455542378c6a192c07c8041141e03d4006827901ae0e54129827d1f9e173c1d8807715de08dc572427d80ee2ba213cc39507560104082827900ee2d0a13cc04106fe0ec41dc807716a62ccc11bc455045b11dc18f86bb0d5e23fa10ac1091d75062e48582c1109d01fe89c807f0db6062a03fd139004201fc400890d12922144300811582660fe43c7889080ff09e489c802107ee01fc87288e5058204543fc893b0a4a085208ac5d71c7901fe2be8115107a213c424853f00fe286c4c74115804208b471e82370e02242c3ff86ab0bfa0b0408a427987aa0c8479a42379c7a1bf437583030df21d4437383730a4a25cc21e83ad055e171446680f3047a1c12116c9051276066c16085d883172574116818b088623c20c5c18b0266110c41a418b86e615f471286f90ea208dc42785f90a4a062c2d24237888623dc15b8972845b110c47c418b87ca3a2c11782af131e251442784b10315080e49c893f12e625120f5c439088a2dba0ecc3fd0781069e3d182031745068622e9130832328d4552418587ae15da0bec327065211047804073911a3bb445291391146029c2ba88951dde226c78c8f1f045a1014039412588d209e2086ce8907ea39ec1ef810707aa029c0108e8b1dda10140c8834f1c7202c412c80470a160df45128f5f03b20cb44e2810d044a074c3c68e7b07be041c1ea80a700420f14745822f055e0b14125817d024a2a442a28c0d0ee6340c521851509e223cc3fe818511710646776878d1cf60f7c08383e107aa08bc30a866f06aa452c2ca84690aaa09e20c5c8911112223c4438973111505c609883d2824701242db8a25055902ce010818b0d5a3ae203ac50f001101c67ac89370135018e5e781711791004619984eb045e074c2888eed03d60044031807104ae09641258dc10342114403a82370ac617745ac80330ea63aa45c6902d171501c603181bd066613ac0d380b3150229ac53984511ffa1c4c38c867f0e1e064454180710245064612989fb14de1eac53d412394ce114453982631506158c2cf89930586149c53d817909fe03c420640b381660684228812304fa1144267803300a20644046427d97262e240c8c5630f060b0a091c1bd04a608dc0c88b890f06043c75c8122846f2e145ae8033099d06865b58b910066015c03b84cf0c56114c70a8bf501aa094c21a40b384ba0944705845100ea01c45c485dd174d01d65c98191020901c62b181090585018e19984eb17e229fc5c7805700c62f2c66c878700e22eac13f826b00ea09745f9859f10de234415e8109106101d611b8bca80e309441298b6917e600cc22c859f00ee18bc39184b309322f82031c05704ae092c5b48bab006609ac06e80b31f710096102827c802307ac77681bd037608a428881d3045e08c466c87871bfe018c00880250062015c06580750c5638547aa82691e3a27aa012c025066613ac03881a1053a0a545aa8a9d04a627ec01c815115e22d0413585070f0a39f4598838b09ca2d1a14ac33309d6114414a429d811a2c6401c825313f62b8c587826b0f0a1b5c585868509ca19248138b10852b081411b825300a200e40a885b3167508de1318eb90f060f2408741a184ba094458c8b5504fe0414102826b10de21ac084830080e311e42b18453091a1c4c38b85a10e4601c41288ae3096e2bc2038c453091a1c5c39187190e1e14741318071061606845a08b170a3203c4161840d02f10686229848d0e2e1c8c3898e2d096e2c3c28c80f107022c341f280d280e32a7425b808c804b11e4275825704b2092c038802509be2a2c2b18453015f168480a402589d602bc0828b5501ba09ac2288ffd020a1c4c38b867f0e4608e411b87ad09fe0d941458adf05aa07a476c8025081902be23c81a109d6158c229848d0e261c5c2d0872315e22b9c17e84991e4a12cc290801280e300c402b80cb09ce014408280af00e9004611781d30a223bb40f580631bfe3364118807116a2032c0088dbb04ae092c6318d61134602be06e826b053900460088c6304a209fc3ed81090fa100460188151134618c431786470c720042038c22f03a6144477681eb00c633641998071015e2c5410282951d8217a214ac25d04a22d4c13f86f315dd02be12b825904962a6c5a98aef00720374281876104d62d1411c86810cd6051c8168b2e80e3144411781d303d6018c6ff823109d600c402b80cb05b21f6c038862b1c2a02bc12b824b025a40b414a8843028e09ac6aa4295989e3544137c0dd04d602ca057c205019600c42758dad131236ac8168e9880c733640318edb1a262b1c06580311bfe08c427587db040a33f412b812d1a1626248168d0680c737fc66c8063015e11440dd84eb04de2b2c01880cb20d2342411884eb1db600044f5863506621c747158d1084df0ccc12c825304ba09fc13780cb157e3adc2f8426f84621f6c1028abf000211442758031019641a431786350e461c74247842f096a04b410284e519f502be68a8ac904b2094c12e8031019633fc6758c0f02a203742a8406389d6158c0318ac90196179a031c4530ac613ac24987130e36))) (q (ReplayFast.packedGroup 6 0x4c169811f053e06ac03f828b05aa20da0d5c943120e212c1ed88d6835313ec4d941a189522a42057c479015d00ee50e81b10da600ec5ea40d99e3a0364750820b01b23a8420b40d98956130406c4185979636b458a83f11b55036624384f909f608a406c418183022be207ac10f05aa27da02dc257025900a6776801588ce08dc5cd810702fa0d240538e892186450c0d08015005239fc2a789f8802b08dc5cd810702fa43cc1a484672186450c0d08e89014e00540f980f4802b452c2338237062e00541a48e89046631dc1958b9b020e05f487990c3228606847fa80a7069a016c40b8f4b00260f8431f8185019627aa0d0c9e103de3dc20c2c3af0a9a0614171418f94e22b3c0fa8aa4830b032c5de8bb5176e14d45ca417d82fa09920c0c35b15f505f612f817d09f213ec89c824882fb119c12f85bd04e6430c4f081ef0259041613080b704bd036e6478eed030a05f46418181020a158c5cd8c85031e0d3c5b887270d6218745278c6901b63a74643418f82fa06040c28b9b190a04140c78c8c830b0604132417d82fa16540c08185190a09941a48c8d020a004c1c78c890ba23aba0c2c18103423234132817d0b2a06145b88021190604142b183dd04c205b41568307073e0e4c6458c891eee0cda0d0c181020a063e1d28012830b04142298c830ac60d3c64683a506121ad43878265030a0de46444185990604142b1817d00423abc225818512d506060be913913c105f62848b711546032c0be862f000105f606584eb0daa0dba0a7c39f079d053623081a081d70084794401b81d6006c75540e381c61f1a07ec1090235008e62286a50e8e008a06dcd59011f31dc52d405f84e6119426a405b86920d3415e808f1c120b6402d805f08c2395433280db01fa2b540fa814c81fb38242308e550cba38b4198814f02fa07d456c8153075203f48228ad70f4e2b320bec18102a62b64768835902c335640ea414f95322a2476884a106b2186408b8a96829b2cdc54a83a914a1036e1a6808f1c120b6415e805b00be118472a865f0c3a198c38783310692036c6ac8117075e0c040a68afd1586293c59f414d8a02053407e830300f1053658089751695045e198827e81b7129c010834908ce13740a6405f86620d245a780511676054c07e808113c62d0c0fa83b915be045c0be86c3002e263202dc2d9069a023c70482bd0692119c02d8b4f1666014429d8b3b02a603f415c842b16862c640fa8adf0356129c1108a3d16a6115c23b85ad0d8a13ac56584c7043e06a42dc82dd0541016e16c834d011e382415e834900b6017c59b83a91529017e1d784611caa1974716867f0102017c1d48b2d06420d6c768834306822b6424b83e50e9243cc145906115d9017e04083af08c2395432e8e2d15260d6c1a083e521e6099202dc34d011e382416c84611caa197471682bd06920584180808100b62a6454b8a9307ce1cea02dc08105fa118472a86650c9219747168e15033e036c0ff8b0113222cb459e835b01be38fc0c783470686185c02d814f0ab6157c24e805f010907fe230815301fa28844f38289165600340ff81f506b62c3c56b89d5041a084c13e4301966e2a5437b8b3482c30d340478e0905b2118472a8665057a0d240b08b37152a054c82289e715ce07d48798ad51cfe129c3a4852e82c338242308e550cba38b470a808102c20c7c190830100f22a1c1ad82b91fb6051c768808d041a09ac54489d515150c867168e1516022b141ad8147068209ac1f290f315d90c7e5968a9302a6278c82281ff03ea2b945858ad3052e14ba0b0c08108c20c7c5968a9302a6278c82281ff03ea2b94585816115a50c7e04083711c12118472a86630e1e1994324865d1c5a0c7c58089911532036c1ad8343068210cc24e849f07d614ac34f855b0abe14a218fc0811c12118472a86630e1e1974716830100f20d6c1a18433060725d454d43019c12118472a86650e0e054c13290f307ca100216cc08f057a0d245568a8515722acc04080fd155e2ad41a48ab3150a0ea45568453154a158c1808aab08ee0b647bd8490860326dc0ea42d988ee0d6c3e68714811f0af41a4846707fe0cc40478aa5156a2aac5568ab91566158c229847701020d6c24887130d7638b418d834107620f941f38fe5155d023e23383ff06620af41a4803b011e2be45818b0115f611dc040835b036e197435d8e2d06360d041d883e507ce3f9457e408f857a00ec23383ff06620d2416c8b5316662cec3628acb011e400c367408f9676119c1ff83310a763b4456f8fc90d86023c12042d98076118472a865d0cc638b438782d9165e2cb4594856301023ebc2178431068a25d41fb852685b300ec2308e550cba38b435d836916722d2c040835b06860d0421783e507ce0c6c59f83b11fc90af61a68467150629a45388a7908c20af41ff8a7f0662158c53b835b1c3a0da215ec34d150629a45388e09069229f453383a914fe118472a86630e1e158c4ba84311f5d0ade22b87c5086214aa156cfff112d0196072806503a90a762c78bfc852b41bc29e426d9d921a840cd82d70ebe04c413685328513288450a80dd15d109fe1dc817c84fb02041a18341085e0f9c0e18ac284f311e4791423787be0dda116c87b11223bd444540f9907a214477a884a81eb05641db40d789da166429840778512) (q (ReplayFast.packedGroup 6 0x103c2028947134e24fc292856c824f03ec04e80a7109a25140098eed128e269c29283fd1b3a096c6b840fb814e213404e8909128a004c4d589390a7e0f1c39f8eed128d0276053884d00421ff409581991d160abc173894500263a8c2218947026623d429281d880df13c4581405780161f2a019c4f111bd00c61348fa4805316142c882d4803700c400d8057000e114405b808d00de32b40148caf154e13c40f88ca913522a9c0198007099e31aa02bc007003600a4657805709e201bc00d8029154e0d2c5ba83351956076c1b68c6b135232a2037c01b005232bc553806f011a02dc3bd8057004244e41a583350ffd015e65b84af00ae32c2037c01b00de03cc133406f88d63bec00c895900de32c4205913913f501be235901716ea03cc0148caf07ea0e740a98179108d015e2e585128037006c0038451005232bc553833509e232546c88e2a803700a419d8049195e44041a58cb10626015c009839d070a0234656850d0035015e0148caf196232dc1cd801280532a9c0148b75069a32d4037833100ae001a037c02916ea0d2c658806f011a0a9465b83a9069a32d42ce83ef126901be0148b75069632c41a68cb500922a9c003805700de0cc42728cad196e0fbc1c783d880af13c46558ca91416055c16f4029805200c61058cb48053001c55381db18d613c42288093066a00c4655836d013a32a463d848706623a840368d5904260eec37f84c503a100560108014800f008402b80071b7600a407d4007824e001c0ea412781f6015c58a80070042049c0c28a190b6e022c109834b03d2080c1638232830b03ec58a81270092015c01081850116084c25d81f3069608cc16381e8830b001c659845d162a00d40da86610e461994319865d1a5638b458a8dad1da239341b38000824f001c6598bcb08ea102207dc00701f5015e003805701f7083c6d2405780ae2c5400380d91b7613ac659822901f634ac50c876881f703646dd84eb196600846d684990efa161c22785b680af03646dd8b1500ae12646d64057804203646dd80071966117427580350efa28642c385b71b8e022c4bb85c90296395462b84390cc20d2c3918db9096616746de825513f6023451f8dae800f015c237812701f6001c1ff83310309001e07d825d1b7a09446a28b1503a633f46b980071b6503ee58a81d319fa049c5e580cb1ae602344d1862b0d7609bc6a282531b7a03ec6d7812d00ae40b41bf8a091b55049e02b802104461a0c083405783a6087c6dd8b151b4a008402b8bcb04460234093834f1b71015e67e80571ae6032c7fb8df70852117c3158dbd1c2a071413582531a89087e6d281d3162a116c8088cfc81f7087c07d8b14843f008422f84591b4a36ec10ac0d9005103ee1cb80df01f622846d240fb81f6082c6dd40fb8a3a0854019839701be140407d86430c921d043a78db9020e0d2c6d68331179613246d5421594521b92107cfcb1965082e06c80210051080e23a81f380420852072c04501c906e61f28e0e8357182c88080d91b1d062e06c8bc503130364008417b86b243620aec2131f4505061d58a348273036426341338cd204cc2fc890b045e2512099c90d045e251a08cc57f1361034604180cd0239020e04281c71d86020c33740cd810a03343b38483015a03444854115815a21ea068ce9907aa241448180a7107a06247768907121a01fc15d8972815b008477680d1015a1ffa068c0851dda029c529801301a2180405380f510a203e408a894281f300840c4903f0a2903d600980a7004203d41fa83fd07ee3bfc425903f148503d600985250c02067417786a30e221a8433b86a50e8e029c240898f02ea10542e985d5095e03d42f18553084a109c20283c50ad213c44258cd9040503d608c9065050606fc3a28d3f11590346053802110021f4c1608ec907fa14940cd86a302ea1c443fd8481080a1fb421285e31a7d02b60ce80a71292062c42785fd05de1aa435186530d3e1c4400983fd015a177c4a040ad8042062481f8f4e810b3bb40428139014e0bd405683fd002502b609c802113d6021407a80f9015a029c17a80130266034446c80cd03123a643c386110ece0f141ea8db103720a7c03f81aa81a3021405382f5004227ac07a80f9015a3b2435187110d4219dc3548641058217f40ce84e31b6202642588f5701a22dec66741339d921a8c388826d0902236a07cc8a9117503d605380850452236401089eb033a0d9c00980f5050a149441688d305820ff481f817511ad03d663b8f4e810b021445980f504522422042c0a71dda20f401089eb03fe03d448480cd121623342a082db027217e43b3890109ae02140c4890681eb029c07a887a810b15f4099808481eb20f401089eb1dda04e41b38789120240fc4834085815a14c4042867d04e21d1206ccf1d019b13ec21385091df2184421284c3045e294c0a08231095e0fd420281f309f2083c2bd81ff019a250c77b8906819b130c1178a53095e08c40f981ff01f2033406c897904521844260910102f604cc49588bd02ba03d432785db05c107fe0cc819d107905ee2bd84c3045e12bc1188a5303e6033477b817b2272242a0f9c7d30fde20043fd819b1de906a63368800819b294c06680f9013208b20a0c1a9097a130488085e30bde05043bb822f0a22130c06c81a914a60f141188425080a) (ReplayFast.packedGroup 6 0x50601e8b0100660d3c582403d9606115401e8191027e096403c8253007e05542e080dd15c1034e0c78a12807b0c1c1fa8352806700cc183828301a604fc5528141007e0804183803c8283034c09f8d1b095e09d45678305050900ce0e983070065034e183803303a601e42578af7154a034c60081410d922c1c13f8b0081a72a9403c8af7051229c406982b085132a9457b807905123da45804289954a2bdc13f9081160d09fe57d849916062bdc13f813f154a346c12d803f0402188213fc4af00662bdc22d807911fe1ae433381d3154a12fc01f85bf007a02ec182403d8c4a2bda019cabd16062bdc0ea803d027e2674019403d957a2c0c5388af7007a00ca069c0f314e22bdc01e845b07560e542da8b0715fa143418686af0d7638b406983b107722be472f827f1579034e1bd83e501a62bea142c49b0c422c0a141caa514e21efc57b427f95ee29c40e987bf154909f6102845109e22bec72087210c3a074c0bccffd157900960bc8024829f158482886ef029d09e67778d0c84e70fd42104231840608c208cc2bb023102b617380ac824b0364092427181b22782046c06d011909be06c8ff481b7036c648401581b20052136c0d913e909ae06c914a83cf0abc0f34005871e00120fac10908fd07965ec8cc103ea34ca0bbc10b009d00ae0ea80d9229627d423481bb02ee131c01581e484a324cc0ac82388183125406042498bfe13da11ec0d90b2908e63228b9714ad017e06c805e846703648618362838b07144474023850a008a0fec1fd16e1010e2d48043053900860108792805f008401740e5804203920d4c021035108c601083be83d744040f541598042056204bd101012d08be880832e845b44042c6422980420b22111c0210b4d079e88081e6844300841c3421f804211b2063c021018d0856880875c82534404094420fa202271a101c021103507fe010881c83e3008484541e9804220520edc0210e9907668808612838b00841f441b58042290a0d6c0210a2906ae0108e38834f440452541a3a20206b20ced10116dd02c601080b0826f440409b419b804240aa0c9c021219505ce8808172831744045184189804228920c2d101076501ee010807a82df00847a74157a202160a055c0210155054e01087e4805b4404016414780421f8209ec0210fdd04ce0108800825700843ef412380421fea07ac0210fcd03c601087fe81ab008440940bf80421f4a057c021102102763598fe680ef01dc652408d817e3564191838c809b12c4030403f809a2c24003808d01e200fc55381d3157e366446f825d1c8901360958af5000e02340788ae3007e2a9c228804d1632158c0e980af157d0136026808d000e2bd4588856709261c7434a80f115c600fc55381d3157e09ac143406180220272026c007007e2a9c0268af501e22b8c2728b0b130e1c4c70a80f504d6018406a408d800e13c458b820b01e22b8c00384f1162e2bd401f8aa703a62afc13584790246023423480dd09d6440458484551c8a3c8c6cc830d0aae09cc3578e150cfe051c11c86d7161613fc587813d13f5048e078803f154e001c0e9825d1b3103c601f8aa704a200fc5538123162e094c58c8af5000e158c09984f108a202340a9848b0e261c6435d870f06162c3c28c80f1025a40b45858eab07620c6c1ad8b0c82a72bd4003856308a210c423b847916162afc6f187190e1e0c2c7c18b0f136e2c42099c00709e202345848e4511d610c46a34123804208545848e45000e048c10a8b09007e2a9c13c80f48247001c01f8aa715ea158c1298b1880cb04ec0b1403f95ea06bc0108007024604cc1058b1709e2138458684990bda29cc1a580490b6e2c4c2278065007d048e09181339f962c22091c1230257082c58b4123800e2b4424d84f1035e2a847ce403f800e023401f91190cbe187433286f503261b2458c8b090092001c046898716161394588839d0ace0f3a07ac1d3157d03363d181a70dd90176292853f078e297a008c189002100be62282e9033a1ffa008c02f00ba03d406c82290356004417380cd024500be02e802f002203d415f80d90f0e08a40d582e7019a04ac00381d515ea09ec64a8fb31f0219746b590c10d760b7c4ad412b80ba05bc77f405d81ea036411481ab00220b9c066861109fa136c26c8e9903aa43c4520805d02362f1207ac0a7005e004411887df03560b9c2cb8a1b111e3a6407a83c5023d048e084858903aa2f147a98fa2805f00bc06c91010c0a1dac2e1402f9df2036411487670356004417380cd0462286c40088bd1256135c3718e6c802308bc43d802f04623be406c8eed045e06ac0668229002204ac0588787140e075409182d5047a1844242412381b208c413d8c950b6e3792017c0d90452004409587870246041401741239dda08bc77c823105aa048c017c0d900223be40d5822f019a13ac0ea8a5b02a6055c64b802f0265055e7e58aa508fa32620a9cca11f9635fa017c0d9046213ac22b8fdf0e3a199c0db8fb3005e12ec182413381b208c440f85b71af104ae776822f1df204ac16a81ab019a08c451680d918f207545b98c0103160fb414b865d176e296c35d82df176904ae776822f1df208c45168a07035603345d84127814e07fa07dc19f0346081a04ed139013a0344053884d013a24240cd89450c02004c07d80f3024e)))) (q (q (ReplayFast.packedGroup 6 0x11604081cd067e02040e68191008a06240cd818f03a611c4776807883233bb401c40818356063c06a8213039605040e9812d00920644776834f05aa39fc040419183223bb416a419184ca0a6412281908103074c04085b10025064625684710f3d063e09d8ee703a604ec13282f3011608940c7819704ee08fc154418f82763ae20c0c11d147105e67778ea08227096c36840b3827619bc059811282df13c4039411383aa0894089413b8212046c73d408b858a05bc09d817f0bc20aac0458179008e07d20bcc16f027605fc2f082ab03e605bc112813b02fe1784155901d0c1e3bb44f2826682df1ecc1128179078605ba0bcc0b3055505be0588193203a075421f828103a1058e2b38bf081a7156420f40c799ae18946eb40af97ba2e04540842316d50206879895904c901fe0698099015d01de2718745215d01261ef81070102073404083df00fe035463b81171dda012477d834b069a029c4f48077018e0082040c3df020e0f7c0248efb00fe099c06a87cf010101fe1a58e8880f3035404580a3010e0b540d38299048a14f403f407780f201dc64f83a90025010647f86b91ce20264020403986ee00e2026c04d005d056e14987b5046a43b209ac12d0267042c296402fa27203e4068802e818f44e4056402f81f2243405388510266018422386a50dd6031c89c8949002640fc4a183f91dde24f41e383730a7e0ed418c802e81f304cc0308891044a3a2c45e82af088623e409a80f91285056610680d482af056c5914155997e35345238dd080230044118402180220082039c01100e50546008822c810f004404341418022087a090c011024104960088202823b00440ff4117802207c2077c01103b5039e00881b480f7004403d40d9802205ba06ac011023902be00880ae81a7004443240c7802206b2062c8a718e2035203fc4ad0f3d00be03f828b0b02171438086ab005d030e6548c7503f63312055c1f50155027e0e782ec80233c740084097997a2f1406682f71396158c75440818236028c10a406f812e055c25640658f12249a01ec0d9227203443cd81db02de14940d64039802a0b3473d823d06a61e04202857701a209441d18eb10ed900961a7805f0841001602f8376800700cc57b820b160a2c0c01e8aa50006009402480388007000c002803d154a00cc57b820b160a2c0c13a803982b629c2012c005007a2a940198af704162c1458184f1007201e403285971b7e2c1c01285ed017629c2012c03315ee082c0128b0480cb00cc57b820b160a009401e8aa500662bdc1058b05160613c422884b30e52199c2f6908313be039c5388375160e139457c403d80662bdc1058b05160613c4228800300722c0412b824b04b201e45708b070a0636fc3a7873d0e4612cc012c49915f500160198af7041600141828aa5160a2b3c24d8b0309e23e72002cacf0006001412b8078800b000c01c803315ee082c0028dbf0079001657d8003000a009401ec259160d00960198af704162c1424d845900de12ca002c00300722c040198af70e3e1c94716870f1da23e4c1ac818107ce2bf408b809b04b2092c5838b031f522b82001c039160200cc57b820b160a00fc2d18afb007a2c1c22c8003013e009403c8acf0752077c0fd879d018a2b841f290f315f9000e01e8b0700662bdc1058b0515f6126401c8b01007e168c552851704021cd403c80051f421c7c57e80031c5a06e436640258072027c03c8081004a064c75980651f02058c75f82131e1a03ba040c263007b00cc57b820b160a2bec24c8039160200fc2d18b0308a213c425987210c3a0d5c01e80790a2e2a940408acf0326094c227821302f102060198af704162c1401c8b01007e2bec01e80790a2e2a9458184510b4612e41298ae0807b00cc57b820b00720d5c5828b0309e200fc09f8aa504023bfc0394025807e00cc57b820b160a00e4079802514e100e60198af704162c141a58a711606114427880c300f200e401e803f040a05442d98afa807b2bec0198af7069629c41058b050102096401e40c3807a030c12d803e818700cc57b8afb16060d2c538820b160a09f4040c6c1154900f60198af7069602045528a7100662bdc105803d16090206040809f827e027c12b803e813f29c40198af704162c1413e8b0281030204019834b15ed020603c803315ee082c5828b0714e200e40618afb05fa1264040809f007e092c570803315ee082c582845903a62af458181c108f23fe2061c03315ee082c5828aa5007b1b0457d403381a600cc582823700662c1401e8b07028210441a78a71081e09ac092823d018611a457d826d01b207a486e80c715f10496745825700f20eac0ac40c380662c140a0840f08d2030c73d8e8b05e608f4135812503460eec0ce414180662c140a08aa5046e00cc5828e8902aa3bb406c846904da047411e826b03d2074c10690dd157a2be40c0858a82ab3bb401e8b0716020e940198b051d120644061c46901b204740618232828300f45838b01074a28d201ec03d01a73f2c552403d807a00cc582846504ba096403c85b5007e3a2c1ca83a715fa2c042868227081e16ec75f826d07ba0a9c2e2403d960611540198b05007a2c042078afb028229c482b86af1c4e034c1368acf04b2094c01f8ae103f23fba069c03d160200cc5828465081e0504552826f01a5) (q (ReplayFast.packedGroup 6 0xf422386a30ce603ec353872b041a00540028249014a133428f85230082197470a84cb001e070c6894041804a148c01e80610aae020c22386a30ce61aa432086530072049c01585ff000a010402681d708361e04073404d8412276c10340418132333c72a89df006a3b5a01ec039005600942ab808300c204f4776802f057e026c01e80a50a4a044201ecc450d461c443558eed005e0b5c03085ff0aba13bc29881a9080602fc4d6811080733bb4026402b804a155c04183c500f600e40158020807300942ab8083078a01ec0108eed005e009403082bf188a1a9435187470e2200dc85980ee805701840128eed009a00bc15f802a806f174c069402b8bfe0bac3528747089215ba012c0611dda00bc01291390c2a00ac0bf88f7044a22ec36d8186805744e40788eed005e0184427878906ce250481f8928804b0354776802f000a075401282af14a60afc15a8c5b1216418c50f81bb037a03fc3068295087e0e240c580670422097405d86bc804b00140ea8eed009a0054012803f000e33fc0158455020e369a012c00503aa06bc0308eed005e17ec0268025006e03c44858127019639ca01bc00503aa09640b54025800a0754776804d002a000c5a88ac904ae0964012402b81aa083423c901e804b00540268a9d16aa293c38d86b70622041c5924015802a08940158eed004a00ce05382d4804b08dc0158eed174200942ab80150106082c10680051ace001c67784e9006500ae00a8eed000a00aa013c00503a9009689c8015046e0014012841b01b10096776800504da075200ac0d5000a04340ea40059dda009c01b80d518ee00142e88015212d00167768027006e035463b8079000a14740e98025007900de002851d1dda009c01c826b03a6009489c83d507be0054750822502ee29040178103002602f429280d8804f01e400281d31dda009436882f70082035410c8be7004e00dc5ce814f03b218ea01bc3df006d010678c8037804a074c5e280050a3a00dc2bb8e651cf6021201bc00503a600945f3851d006e03540208e0900d2025a020c1d3004a1b447768037024a009c0c0403785ce00dc1129139000a074c0128bc517ce158c36882cf049a07140204037800a074c0128bc517ce158c28e8cbd05ee104c7048e13012e08ac1de883a800b01440e98025006e0014776804d1702001403c81d3004a01ac7e5863a80d7001401281d3006e01e406689ed1dda0bdc03589cb00b2014402680b717023f145b5406b80d60146028868280d7023c034cc771ab1001601b80911dda023c63b80051ab200540e9802500d22dcc5bf8b7716f211dc0358b7d089a3172034ceed08ca04e424b801505f201e40e98025033e3f2c5ea8bd11a6e115c23b8bc3049e096c5d48069036e425432e85570c5227ec2838bd281233bb401b801500f2074c0128092811f00dc03c81d31dda009404780150122024e34b8b831506262c0f24091811e3bb489c8270811f0354745803700f2074c01280cd04b6093c341804180f200940e982f717ce3bb452d89cb05fe01345c0403783a6009401b808f00f20102047c079006e014477681d3004a023c12d825508ca3a2c0a880d51742346489c8082811f00dc02881d3004a1e6c89c808f1d160342047c03700a209340e98091011e0582048c0251dda00540e981e51f96333455c83f1198d0146048823700a1024610980d50c2a3a2c52c82b30d1e085a028c1d3004a010608980cc806f1a0c0208037025a014403cc21300f2020674580d480a3074c776802500be093c3684041806e01040e9802504ce014403c81e50b5e1a5c040830f0d5e1ae471686671c4632046668f9307ca43cc66980df044603da040c1d304ce01e401281e500a20e9c203840521e63f2c5ff404183a63bb4012804104ce005403c80cc80833bb42359139207900de09681d304be01e401b82651dda017c020407984260354162818c8083074c4ab802508260bdc020863a806f074c1328eed006e44e4032cc17148100de09681d302fa00947048213082600dc63b808c806f00940e982f717ce272c17d805920620bfc31880370c8e069406e8a0f012a186a01bcc6d03fa036a016c09114710096012802d011601e41798f1309123a2401b81d3083a02ca016c037005a0194035ceed00bd0196012802d01aa093c0e58213028201e40498081091201ac2c980d50152018406a8eed18ee0134017806502461e8409e406580c20d9c03240a980c202fc1b38c771089020606a803700f201be1e8824680d70b5429b806e806f0094891802c804b3a2c0e9802d00f2035410980250be609ec4ab83610396048408e87310d5e1ae47168667010200dc724817b0ce900de090802d01aa074c1098079004a09ec2f9895706c239c47db800b0e621abc7168081006e072c08e8fcb00d6165c0548ccb18fe05ec76840a9943217341cc83671ef901ae0e980d5042600b403c80250be6255c1b08fb700b209ec7e580c30242002c39886af1c5a0204713820d0396047403585cd02f63df2035cccb18fe128476881e106b20a2c03590ef021d020689c8084804b3bb4012407980f201240964079805a0d2c78f80b6805b00b4022c049067d00b60e9802d04ce04ec06a8213024243fc08d8577032209ec19e8084805b074c0c7811d024a01140b4816504ca03b405480a30059) (ReplayFast.packedGroup 6 0xb601a81af03aa00140d8865f0c3a199431e86330cba1aec011802d066200a64bf8028805b00b40d781d5000a00d40d886650c7a18cc4bf402d800e06bc1308011006a075400281b10cbe1874025802317ea2fc45d68bbf0ac608741b58bdd0b2e01b452d8225043204dc120402997e22f744f68fbe804700c401181af005a0834270822500860cf40d781d5000a3f2c0118035223219747138011000e00cc12d8029006e01f404480a320a614146944037825203aa014cfcb005200da019c1af03aa00147e58031004600d488c865f0c3a15dc06880331afd010e0d781d5000a00c40118339007100b60d781d50062008c003802d00220354021825b0101010e01180352232004409d8fcb0cbe1874192803e8063004407e81af03aa001401180352232197c30e8fcb006208342708042806300c40404043806600da018c011039a06bc0ea800500460c94018403f97b22ecc5ea821d17a100c67e580352232197c30e803317a9008e01f8023000e06bc082803106963c7a018c1af03aa0014039803522321994319865d1c5a1174192854b0002002c1b38f7d17c1008e01f80230022096c19f8325035e0754002803522321974713803117e608342708f5d016a2e7a018c6630d2219943198bbd047215e45ed8031050d00fe0d781d5000a05ba014c4f100c1008e0118049035e00440038029020a0cc401a91190cca18cc192857917b500a602481af03aa001401a91190cba1aec07982af04b60c945f989bd00520cc45ed8059224201cc2798367063a10bc23d847301ae167432a8bed02be05b42ba402984b601241928bf3035e075400283ff086e045c4438eed005e1494060888e804706bc0ea8005006a446432f861d0065004609681af03aa00d400281b10cca1adc8238035035e001c13281d5000a06c43328649004600446a68c4b141e052c3198ddd206237141f98a2f12ae197433f825f055e00a414d8fc517ae032406780550356173c6e880e3072205c2008c049004606bc01a81d5000a06c43328633002226645f84011835e001c0ea80230092001422b8029177e02bc1988a5b044a00440414029806a06c433286331c6e032c02b4023804611740d7803503aa001407081b08047008c22e81af006a075400281b10cbe187432e8e2d006631247e28fab001601cc1b38f7d1b91008e89c81af000e09940ea802304be089416880648047008c3818011835e001c13285710ae6075412f8efb002e0bc40a0801103de06142a1802880470f7c0d7800704ca0f140ea80050a3a097c157812110da21ec011888e806713c4723842f1f3900b619e8a5a80130f7c0074007801201140034009800e00b4235850f04aa06bc0ea80090066138440b81cb038e1e7c75c8f0500e900ce0048080805b00240d7826703aa00cc04084e1039200b2019c007001206bc13381d5009600cc04088170392090415182e508763d32019ce8b02410026003820b049a04b40d7800703aa0014039824f029a06cc3328633037e093411a80491c1200240018033058a01da019c1af03aa04841ef803305963bb40d783c503aa00141f0811e80673bb40194009835e0754126803f00860b14112800880870f7c1f080d0807f093433740099dce29042208008800f013c0d781d5038e086c0e484e1044a010c0038547007e095451c806f0aee1db419e808280df06bc0ea8005021203a4079804f038e0494120812f028a050c0f685f700de15d4095887b221e222c1fc8622807f06bc027804303aa071c112800504ce04b434183c50a3a04ac436887b024e0f840418911111d001e02781af03aa072400284e1044a010c03c82550f2a06cc331870f1426001c085810903ee0e0c3f94007807e001c6d483cb056d01e60d781d5000a04b41ef8886809f0204021c24d049e04b40278043069e3a2400a80d507be31dc08b40439f9606bc23180431caa1994319804f046a07540df800500e601ac03c808b00ef089416782d1004a15d426880770cf21a6478c8873052600ba03cc1af03aa0014092814107be0d8c08b406b964a13c4591404f8d06013a034ca7502ae2c92027c1af009e009c0ea80691dda3a2408b811d028205cc849854880d304ac20290f30342221a033cdd70ace377201bcddd006e2f52028c225004b03542218024809b15fc0ad851d1d2d00960128f1910d1009675180a7009a39ec1ef88bd07be12940288025026204641fe875b0ca6307c07a405187be20a2026c04d014e209a026c1531dda22c402888ab0332013445784051e3e22b2028cf19115901362528ec90d521a7c32982c107fa15f40ba8799072e060a023cf6306bd01060078116807b34c43128c7e801f003c06a40399e8e045a01bc7331a5d00ae01b802b001e0054002868307c60f7c12e82570266078c08780631452031403f84b1133d00de05c800e8057011c0028037045217ac2f280b1001e00ac63b8049048500de63b822500560124023800f007200dc0b3821121b2021c05540398056012400a8350806f012419b402b827e04b2007c2251dda003c015878114a5003e0078c770041003e0078eed005d003e03080250aae020c01e84470d461c4409380390056083400a8005001e013401b8d0f140201046ea8b46809b018400780250072155c041802b0ac209cc04e400f8072018401285570106))) (q (q (ReplayFast.packedGroup 5 0x5a004c3df07c2002477683d5014e005e110811510f6223c01788871112294c02e401587fa0132008c02b00490006000801a801b00040ca400b83c60092003c9b9004900160e5802480073bb41ef805b07be1e040ea80d505aa047427081cb067a0c54189820f0142069a000c001001a000a000c00500020f7c19e4001800a00047e5806b00c100160228003800e08dc0d781d502f2001c1058e5d035e082c77681d5000a00040018fcb022e2c6c59181eb06d204e42328b26800f06bc0ea8005000e00ec33286b70002411c03440078022012c003800b035e0754243806d1cf605040818eef045d0046003812d001706bc0ea833102f1001e0d781d5000a001c0058e5d0076199435b90470002000c58f8b1b09462c8a005c00b000e000473d804b00060cec2e380ad008e0082005c12d000f001c0008fcb00d1001e005846b13fe002c2358007062a3d32003c1af03aa001c12f800b1df6006400b846b000a045c7768f47207e07ac06a82f32272052404f84d3047d002e0d7800704ca012c00583131e99002e00381af04c209940ea80050072045c06a903f209e0b14167801f14710006000800b001b0d3c74480d518ee08dc020400b835e07540008eed000e00341bb800b08ca00446ac8a5b043208ca005c001001a0ddc0d78279001500360008eed00be0032008c001041600d400a81b10cbe1874332863d0c66197435d8fcb006a25fc5ea8bd108ae3efa006c1af03aa00d400080150362199435b863d0c663bb4003826504161e5411e800b011a0f847bb903f0e6200344bf8ba917b229245e9869d005a174444e400d92fe2eca005c001002a082c01a81b10cbe1874332863d0c663f2c4bf803e800300040228023002200d400381af03aa255c0028e550cba198c32f8e270cfe1a4430e802900623f2c0638d811a9a37742a58067085a002c0068db7050e08ec217826905163e940ae820d03ba00f2018c1af03aa01b40028957000e073413091130e1a03947e5803d1a9a0a340aa4029806a000402281af12ae3954332863300463f2c2bc8dc4800300040118035035e07544ab80051caa1994319863d0d6e25fc5eb905517e1000601a81af03aa00140d886650c6618f4014803112fe06bc0ea800500e6004412d80350362197c30e86630d22199437a86330cba19fc011800717e22fa45d68bbf179a27b427a84ef0a96058c2168001050e003402980cf04760f34148828f083100c601481af03aa0014008804b004601c42bb8073028e0d9c73d889301aa040c080402d800a223a014c035035e075400281b10cbe1874332863d0c66197435d80110096008c01684e50051) (ReplayFast.packedGroup 2 0x464443400182b23bb4053913900023bbc00180b90022029c110857500023bb40e98159001200743a59139025a0fec09f825d01e6001c00581d7021e018c5148013018a16ac43b4003801e005a000d139014e3bb40ac80090032000c09a81d5000a0cf400082c303ce11ac0064019a272029c776800f1dde)) (q (ReplayFast.packedGroup 1 0x41ef8eed01f2000408683df00a23a2c1678575055e110c89c81d5037e04ac03984d103321d1433d86790ca61a64388800310ee005444b400390e6) (ReplayFast.packedGroup 0 0x239ec000810d004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22932 : (runProg 6 (evenMask 217) (s22932,get4 s22932 0) p22932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 18] [30] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h76 h84 h86 h88 h90 h101 h102 h104 h106 h112 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u90 (R u84 (R u76 Z1434 76) 84) 90)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s22932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4867 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1094,Z6290,Z1094,Z1094⟩,⟨(R (R Z2370 u38 38) u48 48),Z7049,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3271 63),Z7848,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z5371 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1390 u92 92),(R Z6729 u68 68),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2633 113),Z7201,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3555⟩,⟨⟨(R u76 Z486 76),(R Z5709 u36 36),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6825 u68 68) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2920 49),Z7356,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3741⟩,⟨⟨(R u15 Z732 15),(R Z5986 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2134 u106 106),Z6915,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),(R Z7650 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4276 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5085 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1171,(R Z6538 u101 101),Z1171,Z1171⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z7106,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,Z3322⟩,⟨⟨(R u102 Z277 102),(R Z5410 u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1491,(R Z6749 u68 68),Z1491,Z1491⟩,⟨(R u49 Z2719 49),(R (R Z7235 u92 92) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3614⟩,⟨⟨(R u79 Z557 79),Z5750,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1796,(R Z6844 u68 68),Z1796,Z1796⟩,⟨Z2971,(R Z7430 u92 92),Z2971,Z2971⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6031,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2151,Z6944,Z2151,Z2151⟩,⟨Z3196,(R (R Z7686 u92 92) u116 116),Z3196,Z3196⟩,Z4552⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5146,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1265 90),(R Z6607 u101 101),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2531 113),Z7126,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3397⟩,⟨⟨(R u79 Z344 79),(R Z5488 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1516,(R (R Z6771 u68 68) u101 101),Z1516,Z1516⟩,⟨(R u102 Z2791 102),Z7256,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3647⟩,⟨⟨(R u79 Z657 79),(R Z5781 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1893 u38 38),(R Z6872 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3025 63),(R (R Z7575 u92 92) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3848⟩,⟨⟨Z937,(R Z6091 u116 116),Z937,Z937⟩,⟨(R Z2240 u111 111),(R Z6981 u92 92),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3223,(R Z7733 u101 101),Z3223,Z3223⟩,(R Z4665 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5177 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z6703 u116 116),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u49 Z2550 49),Z7169,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3491⟩,⟨⟨(R u1 Z421 1),(R Z5633 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6806 u68 68) u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2847 127),(R Z7290 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3701⟩,⟨⟨Z697,(R Z5841 u106 106),Z697,Z697⟩,⟨(R (R (R Z2025 u101 101) u104 104) u111 111),Z6890,(R (R (R Z2025 u101 101) u104 104) u111 111),(R (R (R Z2025 u101 101) u104 104) u111 111)⟩,⟨Z3085,(R Z7630 u116 116),Z3085,Z3085⟩,Z3881⟩,⟨⟨Z1049,Z6198,Z1049,Z1049⟩,⟨(R u112 (R u76 Z2287 76) 112),(R (R Z7013 u101 101) u116 116),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨(R u127 Z3248 127),Z7768,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4797 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4886 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1100 u24 24),Z6314,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u112 Z2378 112),Z7057,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z225 65),(R (R Z5376 u36 36) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R Z6733 u68 68),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R Z2645 u116 116),Z7221,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3572⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z5714 u36 36),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6829 u68 68),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z7369,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3756⟩,⟨⟨(R u15 Z741 15),(R Z5995 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2139,Z6921,Z2139,Z2139⟩,⟨(R u127 Z3154 127),(R (R Z7662 u92 92) u101 101),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5092 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6555,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u49 Z2509 49),(R (R Z7110 u92 92) u101 101),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3349⟩,⟨⟨(R u102 Z291 102),(R Z5433 u36 36),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1496,(R Z6754 u68 68),Z1496,Z1496⟩,⟨(R u113 Z2739 113),Z7239,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3618⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z5766 u36 36),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1813,(R (R Z6848 u68 68) u101 101),Z1813,Z1813⟩,⟨(R Z2988 u26 26),Z7434,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6042,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2155,Z6961,Z2155,Z2155⟩,⟨Z3200,Z7696,Z3200,Z3200⟩,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5151 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1287,(R (R Z6619 u101 101) u116 116),Z1287,Z1287⟩,⟨(R u113 Z2537 113),(R Z7134 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3418⟩,⟨⟨(R u40 Z360 40),(R Z5493 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1530,(R Z6777 u68 68),Z1530,Z1530⟩,⟨Z2806,(R (R Z7269 u101 101) u116 116),Z2806,Z2806⟩,Z3663⟩,⟨⟨Z669,(R Z5788 u36 36),Z669,Z669⟩,⟨(R u102 Z1967 102),(R Z6877 u68 68),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3051 127),Z7587,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3861⟩,⟨⟨(R u84 Z949 84),Z6103,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6987,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3227,(R (R Z7745 u101 101) u116 116),Z3227,Z3227⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5317 u36 36) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R Z6714 u68 68),Z1341,Z1341⟩,⟨(R u113 Z2574 113),Z7175,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3498⟩,⟨⟨(R u65 Z440 65),(R Z5656 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1627 u24 24),(R Z6812 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2855,(R Z7320 u92 92),Z2855,Z2855⟩,Z3718⟩,⟨⟨Z714,(R Z5846 u106 106),Z714,Z714⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z6898 u116 116),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3092,(R Z7634 u92 92),Z3092,Z3092⟩,(R Z3946 u106 106)⟩,⟨⟨(R Z1070 u86 86),Z6211,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2312,Z7029,Z2312,Z2312⟩,⟨(R u127 Z3253 127),Z7792,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4806 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4901,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),(R Z6339 u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z7067,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R Z244 u101 101),(R (R Z5381 u36 36) u86 86),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1454,(R Z6738 u68 68),Z1454,Z1454⟩,⟨(R (R Z2671 u20 20) u36 36),Z7225,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3585⟩,⟨⟨(R u15 Z531 15),Z5726,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1737 u38 38),(R Z6834 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2952 113),Z7391,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3769⟩,⟨⟨(R u79 Z751 79),(R Z6013 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2143,Z6930,Z2143,Z2143⟩,⟨(R u127 Z3165 127),(R Z7677 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5126,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6563,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u49 Z2515 49),(R Z7116 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3355⟩,⟨⟨(R u15 Z318 15),Z5453,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1502,(R Z6759 u68 68),Z1502,Z1502⟩,⟨Z2768,Z7244,Z2768,Z2768⟩,Z3633⟩,⟨⟨(R u15 Z621 15),(R (R Z5771 u36 36) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1846,(R Z6854 u68 68),Z1846,Z1846⟩,⟨(R u90 Z2995 90),Z7451,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3829⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z6067,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2189,(R Z6971 u92 92),Z2189,Z2189⟩,⟨Z3208,Z7722,Z3208,Z3208⟩,(R Z4624 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5156 u36 36),Z88,Z88⟩,⟨(R u90 Z1322 90),Z6659,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2542 49),Z7144,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3452⟩,⟨⟨(R Z374 u24 24),Z5607,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1539 90),(R Z6782 u68 68),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 Z2815 63),Z7281,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3689⟩,⟨⟨Z688,(R Z5821 u106 106),Z688,Z688⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R Z6881 u68 68) u116 116),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R u127 Z3062 127),(R Z7602 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3873⟩,⟨⟨Z969,Z6155,Z969,Z969⟩,⟨(R u112 Z2273 112),Z6992,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3235 63),Z7757,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5352 u86 86),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1349,(R (R Z6719 u68 68) u92 92),Z1349,Z1349⟩,⟨(R Z2593 u116 116),Z7191,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3517⟩,⟨⟨(R u65 Z452 65),(R Z5666 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1631 u24 24),(R Z6816 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u40 Z2871 40),(R Z7334 u92 92),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3727⟩,⟨⟨(R Z718 u80 80),Z5855,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,⟨Z3100,(R Z7639 u92 92),Z3100,Z3100⟩,(R Z4024 u106 106)⟩,⟨⟨Z1075,(R Z6223 u116 116),Z1075,Z1075⟩,⟨(R (R Z2345 u101 101) u111 111),(R Z7034 u116 116),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨(R u127 Z3259 127),(R Z7811 u101 101),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5078 u36 36) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1161 88),(R Z6487 u92 92),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7080,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3318⟩,⟨⟨Z261,(R (R Z5402 u86 86) u106 106),Z261,Z261⟩,⟨Z1480,(R Z6744 u68 68),Z1480,Z1480⟩,⟨(R u49 Z2706 49),(R Z7229 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3591⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5735 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1765,(R Z6838 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2958 113),(R Z7423 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3797⟩,⟨⟨(R u15 Z760 15),(R (R Z6019 u68 68) u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2147,Z6936,Z2147,Z2147⟩,⟨Z3182,(R Z7681 u92 92),Z3182,Z3182⟩,Z4532⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5136,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1259 u26 26),Z6587,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2526 113),(R Z7120 u101 101),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3375⟩,⟨⟨(R u79 Z335 79),(R Z5470 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1509,(R Z6763 u68 68),Z1509,Z1509⟩,⟨(R Z2778 u38 38),Z7251,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3641⟩,⟨⟨(R u79 Z646 79),(R Z5776 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z6860 u68 68) u101 101) u116 116),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R Z3012 u106 106),Z7485,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3842⟩,⟨⟨(R Z889 u26 26),Z6083,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2217,(R Z6977 u92 92),Z2217,Z2217⟩,⟨Z3218,(R Z7727 u116 116),Z3218,Z3218⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5172 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1332 90),Z6683,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u49 Z2546 49),(R Z7160 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3462⟩,⟨⟨(R u1 Z408 1),(R Z5614 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6789 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2834 127),Z7286,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3694⟩,⟨⟨Z692,Z5827,Z692,Z692⟩,⟨Z1977,Z6885,Z1977,Z1977⟩,⟨Z3073,Z7619,Z3073,Z3073⟩,Z3877⟩,⟨⟨Z1025,Z6174,Z1025,Z1025⟩,⟨(R u76 Z2277 76),Z7000,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3241 63),Z7762,(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4767⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z5362 u86 86),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1382,(R (R Z6723 u68 68) u101 101),Z1382,Z1382⟩,⟨(R u49 Z2598 49),Z7196,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3538⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5671 u36 36),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6820 u68 68) u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u88 Z2889 88),(R Z7342 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3733⟩,⟨⟨(R Z723 u80 80),(R Z5959 u68 68),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z2108,Z6908,Z2108,Z2108⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7643 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,Z4184⟩,⟨⟨Z1084,(R Z6246 u92 92),Z1084,Z1084⟩,⟨Z2355,(R Z7041 u92 92),Z2355,Z2355⟩,⟨(R u63 Z3265 63),Z7839,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4862 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4876 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,Z6291,Z1095,Z1095⟩,⟨(R (R Z2372 u38 38) u48 48),Z7051,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3273 63),(R Z7849 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z5372 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1392 u92 92),(R Z6730 u68 68),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2634 113),(R Z7215 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3559⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R Z5710 u36 36) u106 106),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2921 49),Z7360,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3745⟩,⟨⟨(R u15 Z734 15),(R Z5990 u68 68),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2135,Z6916,Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R Z7651 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5086 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,(R Z6539 u101 101),Z1181,Z1181⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z7107 u92 92),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,Z3324⟩,⟨⟨(R u102 Z282 102),(R Z5415 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1492,(R Z6751 u68 68),Z1492,Z1492⟩,⟨(R u113 Z2727 113),(R Z7236 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3615⟩,⟨⟨(R u76 Z595 76),Z5752,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1799,(R (R Z6845 u68 68) u116 116),Z1799,Z1799⟩,⟨Z2976,(R (R Z7431 u92 92) u116 116),Z2976,Z2976⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6034,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2152,Z6945,Z2152,Z2152⟩,⟨Z3197,(R Z7687 u92 92),Z3197,Z3197⟩,(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5147,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1267 90),(R Z6611 u101 101),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2532 113),Z7127,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3412⟩,⟨⟨(R u79 Z346 79),(R Z5489 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1520,(R Z6773 u68 68),Z1520,Z1520⟩,⟨(R u102 Z2793 102),(R Z7262 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3649⟩,⟨⟨(R u79 Z658 79),(R Z5782 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1894 u38 38),(R Z6873 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3037 63),(R Z7577 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3849⟩,⟨⟨(R Z940 u20 20),Z6094,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2241 u111 111),Z6982,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3224,Z7736,Z3224,Z3224⟩,(R Z4668 u106 106)⟩⟩,⟨⟨⟨Z113,Z5178,Z113,Z113⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z6707 u116 116),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u49 Z2551 49),(R Z7170 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3493⟩,⟨⟨(R u1 Z426 1),(R Z5637 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6807 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2849 127),(R Z7291 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3703⟩,⟨⟨Z702,(R Z5842 u106 106),Z702,Z702⟩,⟨(R (R (R Z2027 u101 101) u104 104) u111 111),Z6891,(R (R (R Z2027 u101 101) u104 104) u111 111),(R (R (R Z2027 u101 101) u104 104) u111 111)⟩,⟨Z3086,(R Z7631 u116 116),Z3086,Z3086⟩,Z3882⟩,⟨⟨Z1063,Z6199,Z1063,Z1063⟩,⟨(R u76 Z2288 76),Z7023,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3249 127),Z7782,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4798 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4887 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1102 u24 24),Z6331,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u102 Z2382 102),Z7058,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5377 u36 36) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1447,(R Z6735 u68 68),Z1447,Z1447⟩,⟨(R Z2668 u36 36),Z7222,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3575⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z5715 u36 36),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6830 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z7374 u101 101) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3763⟩,⟨⟨(R u79 Z747 79),(R (R Z5998 u68 68) u101 101),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2140,Z6923,Z2140,Z2140⟩,⟨(R u127 Z3162 127),(R (R (R Z7664 u92 92) u101 101) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5095 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1218 88),(R Z6558 u116 116),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u49 Z2510 49),(R Z7113 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3351⟩,⟨⟨(R Z294 u86 86),Z5443,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1497,(R Z6755 u68 68),Z1497,Z1497⟩,⟨(R u113 Z2744 113),(R Z7240 u101 101),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3619⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92),(R Z5767 u36 36),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92)⟩,⟨Z1814,(R Z6850 u68 68),Z1814,Z1814⟩,⟨(R Z2989 u26 26),(R Z7441 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6043,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2156,(R Z6968 u116 116),Z2156,Z2156⟩,⟨Z3201,(R Z7702 u116 116),Z3201,Z3201⟩,(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5152 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1319 90),(R Z6622 u101 101),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u113 Z2538 113),Z7135,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3420⟩,⟨⟨(R u40 Z366 40),(R Z5588 u36 36),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1532 90),(R Z6778 u68 68),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 Z2808 63),(R Z7270 u101 101),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3665⟩,⟨⟨Z671,(R Z5817 u106 106),Z671,Z671⟩,⟨(R u102 Z1968 102),(R (R Z6878 u68 68) u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3056 127),Z7591,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3864⟩,⟨⟨(R u84 Z950 84),Z6106,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6989 u116 116),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3228,Z7754,Z3228,Z3228⟩,Z4724⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5341 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,(R Z6715 u68 68),Z1343,Z1343⟩,⟨(R u113 Z2575 113),Z7177,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3500⟩,⟨⟨(R u65 Z441 65),Z5661,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1628 u24 24),(R Z6813 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2859,Z7330,Z2859,Z2859⟩,Z3719⟩,⟨⟨Z715,(R Z5850 u106 106),Z715,Z715⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z6899,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3093,(R (R Z7635 u92 92) u101 101),Z3093,Z3093⟩,Z4008⟩,⟨⟨(R Z1071 u86 86),Z6215,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2318,Z7030,Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z7796,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4828 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4903,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1156 88),Z6342,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u112 Z2390 112),(R Z7070 u92 92),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3299 127)⟩,⟨⟨Z247,(R Z5395 u86 86),Z247,Z247⟩,⟨Z1470,(R Z6739 u68 68),Z1470,Z1470⟩,⟨(R (R Z2672 u20 20) u36 36),Z7226,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3586⟩,⟨⟨(R Z536 u12 12),Z5727,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u102 Z1750 102),(R Z6835 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2953 113),(R Z7395 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3793⟩,⟨⟨(R u79 Z752 79),(R Z6014 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2144,Z6931,Z2144,Z2144⟩,⟨(R u127 Z3166 127),(R Z7678 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5127,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6567,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u49 Z2518 49),(R Z7117 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3357⟩,⟨⟨(R u15 Z320 15),(R Z5454 u36 36),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1503,(R Z6760 u68 68),Z1503,Z1503⟩,⟨(R Z2774 u38 38),(R Z7245 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3635⟩,⟨⟨(R u15 Z622 15),(R (R Z5772 u36 36) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6855 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u90 Z2998 90),Z7452,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3830⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z6070 u101 101),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2191,(R Z6972 u92 92),Z2191,Z2191⟩,⟨Z3212,(R Z7724 u116 116),Z3212,Z3212⟩,Z4628⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5165 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1323 90),Z6667,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2543 49),(R Z7151 u101 101),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3456⟩,⟨⟨(R u88 Z382 88),(R Z5609 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1545 90),(R Z6784 u68 68),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 Z2820 63),Z7282,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3690⟩,⟨⟨Z689,(R Z5822 u106 106),Z689,Z689⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z6882 u68 68) u116 116),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u127 Z3063 127),Z7604,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3874⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z6159 u116 116),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u112 Z2274 112),Z6995,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3237 63),Z7758,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4758 u36 36)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5353 u36 36) u86 86),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1364,(R Z6720 u68 68),Z1364,Z1364⟩,⟨Z2594,Z7192,Z2594,Z2594⟩,Z3528⟩,⟨⟨Z459,(R Z5667 u36 36),Z459,Z459⟩,⟨(R u88 Z1647 88),(R Z6817 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u40 Z2873 40),(R Z7338 u92 92),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3729⟩,⟨⟨(R Z719 u80 80),Z5856,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2084,(R Z6905 u92 92),Z2084,Z2084⟩,⟨Z3109,(R (R Z7640 u92 92) u116 116),Z3109,Z3109⟩,Z4148⟩,⟨⟨Z1081,Z6226,Z1081,Z1081⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7035 u116 116),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨(R u127 Z3261 127),Z7833,(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5080 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1162 88),Z6519,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7081,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3319⟩,⟨⟨(R Z269 u38 38),(R Z5405 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1481,(R (R Z6745 u68 68) u116 116),Z1481,Z1481⟩,⟨(R u49 Z2707 49),(R (R Z7230 u92 92) u101 101),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3595⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5736 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1786 u36 36),(R Z6839 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2961,(R Z7424 u92 92),Z2961,Z2961⟩,Z3799⟩,⟨⟨(R u15 Z761 15),(R Z6022 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2148,Z6937,Z2148,Z2148⟩,⟨Z3188,(R Z7683 u92 92),Z3188,Z3188⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5137,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1260 u26 26),(R Z6590 u116 116),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2527 113),Z7123,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3376⟩,⟨⟨(R u79 Z340 79),(R Z5471 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1510,(R Z6766 u68 68),Z1510,Z1510⟩,⟨(R Z2779 u38 38),Z7253,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3642⟩,⟨⟨(R u79 Z647 79),(R Z5777 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z6862 u68 68) u101 101),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z3018,(R Z7486 u116 116),Z3018,Z3018⟩,Z3843⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z6087,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2223,(R Z6978 u92 92),Z2223,Z2223⟩,⟨Z3220,(R Z7730 u116 116),Z3220,Z3220⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5173 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1333 90),(R Z6691 u116 116),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2547 49),Z7162,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3465⟩,⟨⟨(R u1 Z411 1),(R Z5615 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6790 u68 68) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2837 127),(R Z7287 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3696⟩,⟨⟨Z694,Z5830,Z694,Z694⟩,⟨(R u40 Z1978 40),Z6886,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3075,Z7622,Z3075,Z3075⟩,Z3878⟩,⟨⟨Z1038,Z6175,Z1038,Z1038⟩,⟨(R u76 Z2278 76),(R Z7006 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3242 63),Z7765,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4786 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R (R Z5363 u36 36) u86 86),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1387,(R Z6725 u68 68),Z1387,Z1387⟩,⟨(R u49 Z2608 49),Z7197,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3542⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5688 u106 106),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6821 u68 68) u92 92) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u88 Z2900 88),Z7344,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3735⟩,⟨⟨(R u15 Z726 15),(R Z5962 u68 68),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2130 u106 106),Z6911,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R Z7646 u92 92),Z3124,Z3124⟩,Z4188⟩,⟨⟨Z1085,Z6250,Z1085,Z1085⟩,⟨Z2358,Z7042,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z7841 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4863 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4883 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1096,Z6310,Z1096,Z1096⟩,⟨(R u112 (R u102 Z2376 102) 112),Z7052,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u127 Z3292 127),Z7851,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z5374 u36 36) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1401,(R Z6731 u68 68),Z1401,Z1401⟩,⟨(R u113 Z2635 113),Z7217,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3560⟩,⟨⟨(R u90 Z491 90),(R Z5711 u36 36),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6827 u68 68) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2929 49),Z7361,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3746⟩,⟨⟨(R u15 Z737 15),(R Z5991 u68 68),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2137,Z6919,Z2137,Z2137⟩,⟨(R u127 Z3152 127),(R Z7655 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5087 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z6547,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R Z7108 u92 92),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,Z3326⟩,⟨⟨(R u102 Z286 102),(R Z5416 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1494,(R (R Z6752 u68 68) u92 92),Z1494,Z1494⟩,⟨(R u113 Z2731 113),(R Z7237 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3616⟩,⟨⟨(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92),(R (R Z5761 u36 36) u106 106),(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92)⟩,⟨Z1800,(R Z6846 u68 68),Z1800,Z1800⟩,⟨Z2977,(R Z7432 u92 92),Z2977,Z2977⟩,Z3814⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6035,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2153,(R Z6959 u92 92),Z2153,Z2153⟩,⟨Z3198,(R Z7694 u116 116),Z3198,Z3198⟩,(R (R Z4564 u36 36) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5149 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1268 90),(R Z6615 u101 101),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2534 113),Z7131,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3413⟩,⟨⟨Z353,(R Z5491 u106 106),Z353,Z353⟩,⟨(R u90 Z1527 90),(R Z6775 u68 68),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u102 Z2796 102),Z7263,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3651⟩,⟨⟨(R u79 Z659 79),(R Z5786 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1896 u38 38),(R (R Z6875 u68 68) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3045 127),(R Z7585 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3854⟩,⟨⟨(R Z941 u20 20),Z6095,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2242,Z6983,Z2242,Z2242⟩,⟨Z3225,Z7739,Z3225,Z3225⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5190,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z6711,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2572 113),(R Z7171 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3495⟩,⟨⟨(R u65 Z434 65),Z5638,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6809 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2850 127),Z7292,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3706⟩,⟨⟨Z705,(R Z5844 u106 106),Z705,Z705⟩,⟨(R (R Z2028 u104 104) u111 111),Z6895,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3087,Z7632,Z3087,Z3087⟩,Z3885⟩,⟨⟨Z1064,(R Z6202 u101 101),Z1064,Z1064⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z7786,(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4888 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,Z6335,Z1129,Z1129⟩,⟨(R u102 Z2383 102),Z7062,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5379 u36 36) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1452,(R (R Z6736 u68 68) u92 92),Z1452,Z1452⟩,⟨(R Z2669 u20 20),Z7223,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3581⟩,⟨⟨Z512,(R Z5716 u36 36),Z512,Z512⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6831 u68 68) u101 101),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),Z7387,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3765⟩,⟨⟨(R u79 Z748 79),(R (R Z5999 u68 68) u101 101),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2141,Z6927,Z2141,Z2141⟩,⟨(R u127 Z3163 127),(R Z7673 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5117 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z6559 u116 116),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u49 Z2511 49),(R Z7114 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3352⟩,⟨⟨(R u15 Z308 15),(R Z5444 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1499,(R (R Z6756 u68 68) u101 101),Z1499,Z1499⟩,⟨(R Z2750 u101 101),Z7242,(R Z2750 u101 101),(R Z2750 u101 101)⟩,Z3620⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92),(R (R Z5768 u36 36) u106 106),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92)⟩,⟨Z1815,(R Z6852 u68 68),Z1815,Z1815⟩,⟨(R Z2990 u26 26),Z7442,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6063,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2159,Z6969,Z2159,Z2159⟩,⟨Z3202,(R (R Z7709 u101 101) u116 116),Z3202,Z3202⟩,(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5154 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1320 90),(R Z6623 u101 101),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2540 113),Z7136,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3425⟩,⟨⟨(R u40 Z368 40),(R Z5598 u36 36),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u90 Z1533 90),(R Z6780 u68 68),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 Z2811 63),(R Z7271 u101 101),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3666⟩,⟨⟨Z676,(R Z5818 u106 106),Z676,Z676⟩,⟨(R u102 Z1969 102),(R Z6879 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3057 127),Z7595,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3866⟩,⟨⟨(R u84 Z951 84),Z6131,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6990,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3229,Z7755,Z3229,Z3229⟩,Z4732⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5342 u36 36) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,(R Z6716 u68 68),Z1344,Z1344⟩,⟨(R u113 Z2576 113),Z7189,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3505⟩,⟨⟨(R u65 Z446 65),Z5662,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1629,(R Z6814 u68 68),Z1629,Z1629⟩,⟨(R u40 Z2862 40),Z7331,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3725⟩,⟨⟨Z716,(R Z5851 u106 106),Z716,Z716⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6900,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3094,(R Z7637 u92 92),Z3094,Z3094⟩,(R Z4012 u36 36)⟩,⟨⟨(R Z1072 u86 86),Z6219,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2319,(R Z7031 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R Z7803 u101 101),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4839 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5075 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1158 88),Z6343,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u102 Z2394 102),Z7071,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z255,(R (R Z5400 u86 86) u106 106),Z255,Z255⟩,⟨Z1471,(R (R Z6740 u68 68) u101 101),Z1471,Z1471⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7227 u92 92),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3587⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5732 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u102 Z1751 102),(R (R Z6836 u68 68) u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2955 113),Z7397,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3794⟩,⟨⟨(R u79 Z754 79),(R Z6015 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2145,(R Z6934 u92 92),Z2145,Z2145⟩,⟨Z3175,(R (R Z7679 u92 92) u116 116),Z3175,Z3175⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5128 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z6570 u101 101),Z1235,Z1235⟩,⟨(R u49 Z2524 49),Z7118,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359⟩,⟨⟨(R u79 Z328 79),(R Z5457 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1504,(R (R Z6761 u68 68) u116 116),Z1504,Z1504⟩,⟨(R Z2776 u38 38),Z7246,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3637⟩,⟨⟨(R u15 Z634 15),(R (R Z5773 u36 36) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6857 u68 68) u101 101),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u90 Z3006 90),Z7459,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3831⟩,⟨⟨(R Z887 u20 20),(R Z6071 u101 101),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2210,(R Z6973 u92 92),Z2210,Z2210⟩,⟨Z3214,Z7725,Z3214,Z3214⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5166,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u90 Z1324 90),Z6669,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2544 49),Z7158,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3458⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z5610 u36 36) u106 106),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R Z1550 u86 86),(R (R Z6785 u68 68) u101 101),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 Z2823 63),(R Z7284 u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3691⟩,⟨⟨Z690,Z5823,Z690,Z690⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z6883 u68 68),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z3068,(R (R Z7609 u101 101) u116 116),Z3068,Z3068⟩,Z3875⟩,⟨⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z6163,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6998 u116 116),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨(R u63 Z3238 63),Z7759,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5356 u86 86) u106 106),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1367,(R Z6721 u68 68),Z1367,Z1367⟩,⟨(R u49 Z2596 49),Z7193,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3531⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5669 u36 36),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6818 u68 68) u92 92),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u40 Z2876 40),(R (R Z7340 u92 92) u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3730⟩,⟨⟨(R Z720 u80 80),(R Z5954 u68 68),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z2104,Z6906,Z2104,Z2104⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7641 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R Z4152 u36 36)⟩,⟨⟨Z1082,Z6227,Z1082,Z1082⟩,⟨Z2348,Z7036,Z2348,Z2348⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7836,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩,(R Z4860 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5081 u86 86) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z6534,Z1167,Z1167⟩,⟨(R u112 Z2492 112),Z7096,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3320⟩,⟨⟨(R Z270 u38 38),(R Z5406 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1482,(R Z6746 u68 68),Z1482,Z1482⟩,⟨(R u49 Z2712 49),(R Z7233 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3596⟩,⟨⟨(R u79 Z550 79),(R Z5737 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1788 u36 36),(R Z6842 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2965,(R Z7425 u92 92),Z2965,Z2965⟩,Z3800⟩,⟨⟨(R u15 Z766 15),(R Z6023 u68 68),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2149,Z6941,Z2149,Z2149⟩,⟨Z3194,(R Z7684 u92 92),Z3194,Z3194⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5138 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1262 90),Z6594,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2528 113),Z7124,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3378⟩,⟨⟨(R u79 Z341 79),(R Z5472 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1514,(R (R Z6767 u68 68) u92 92),Z1514,Z1514⟩,⟨(R u102 Z2782 102),(R Z7254 u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3644⟩,⟨⟨(R u79 Z648 79),(R Z5778 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6870 u68 68),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z3023 63),(R Z7487 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3845⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z6089 u116 116),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z2237 u111 111),(R (R Z6979 u92 92) u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3221,(R Z7731 u116 116),Z3221,Z3221⟩,(R Z4661 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5175 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 Z1334 90),Z6695,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2548 49),Z7163,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩,⟨⟨(R u1 Z414 1),(R Z5616 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6791 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2840 127),Z7288,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩,⟨⟨Z695,Z5831,Z695,Z695⟩,⟨(R u40 Z1980 40),Z6888,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3079,Z7626,Z3079,Z3079⟩,Z3879⟩,⟨⟨Z1046,Z6194,Z1046,Z1046⟩,⟨(R u112 Z2285 112),Z7007,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u63 Z3244 63),(R Z7766 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4788 u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5366 u86 86) u106 106),Z194,Z194⟩,⟨(R Z1388 u92 92),(R Z6727 u68 68),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2610 49),(R Z7199 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3543⟩,⟨⟨(R Z484 u26 26),(R Z5692 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6823 u68 68) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7350 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3737⟩,⟨⟨(R u15 Z730 15),(R Z5965 u68 68),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2131 u106 106),Z6912,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7647 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4272 u86 86)⟩,⟨⟨Z1086,(R Z6282 u116 116),Z1086,Z1086⟩,⟨Z2367,Z7043,Z2367,Z2367⟩,⟨(R u63 Z3268 63),Z7845,(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4865 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4884 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1098 u24 24),Z6311,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u112 Z2377 112),(R Z7056 u92 92),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7852 u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R Z6732 u68 68),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u113 Z2636 113),Z7218,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3561⟩,⟨⟨(R u76 Z496 76),(R Z5712 u36 36),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1712,(R (R Z6828 u68 68) u92 92),Z1712,Z1712⟩,⟨(R u49 Z2932 49),(R Z7367 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3747⟩,⟨⟨(R u15 Z738 15),(R Z5994 u68 68),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2138,(R Z6920 u92 92),Z2138,Z2138⟩,⟨(R u127 Z3153 127),(R Z7658 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5090,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6551,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R Z7109 u92 92),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,Z3328⟩,⟨⟨(R u102 Z288 102),(R Z5417 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1495,(R Z6753 u68 68),Z1495,Z1495⟩,⟨(R u113 Z2733 113),Z7238,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3617⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R Z5763 u36 36),(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨Z1812,(R Z6847 u68 68),Z1812,Z1812⟩,⟨(R Z2987 u26 26),(R Z7433 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3816⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6039,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2154,Z6960,Z2154,Z2154⟩,⟨Z3199,Z7695,Z3199,Z3199⟩,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5150 u36 36) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1280,(R (R Z6618 u101 101) u116 116),Z1280,Z1280⟩,⟨(R u113 Z2535 113),Z7133,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3417⟩,⟨⟨(R u40 Z357 40),(R Z5492 u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1529,(R (R Z6776 u68 68) u116 116),Z1529,Z1529⟩,⟨(R Z2801 u86 86),Z7264,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3661⟩,⟨⟨(R u79 Z660 79),(R Z5787 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,(R Z6876 u68 68),Z1897,Z1897⟩,⟨(R u127 Z3049 127),Z7586,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3860⟩,⟨⟨(R u84 Z948 84),Z6099,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2245,(R Z6984 u101 101),Z2245,Z2245⟩,⟨Z3226,(R Z7743 u101 101),Z3226,Z3226⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z6713 u68 68),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u113 Z2573 113),Z7172,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3496⟩,⟨⟨(R u65 Z437 65),(R Z5653 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1606,(R (R Z6810 u68 68) u101 101),Z1606,Z1606⟩,⟨(R u127 Z2852 127),Z7306,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3710⟩,⟨⟨Z706,(R Z5845 u106 106),Z706,Z706⟩,⟨(R u40 Z2040 40),Z6897,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3091,(R Z7633 u92 92),Z3091,Z3091⟩,Z3886⟩,⟨⟨Z1069,(R Z6203 u101 101),Z1069,Z1069⟩,⟨Z2300,(R Z7028 u116 116),Z2300,Z2300⟩,⟨(R u127 Z3252 127),Z7790,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4803 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4897,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1153 u24 24),(R Z6338 u116 116),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7066,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5380 u36 36) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1453,(R Z6737 u68 68),Z1453,Z1453⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7224 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3582⟩,⟨⟨(R u15 Z530 15),(R Z5725 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1736 u36 36),(R Z6833 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2947 113),Z7390,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3767⟩,⟨⟨(R u79 Z749 79),(R Z6011 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2142,(R Z6929 u116 116),Z2142,Z2142⟩,⟨(R u127 Z3164 127),(R Z7674 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4472⟩⟩,⟨⟨⟨Z35,(R Z5120 u106 106),Z35,Z35⟩,⟨(R u88 (R u84 Z1226 84) 88),Z6561,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u49 Z2514 49),(R (R Z7115 u92 92) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3353⟩,⟨⟨(R u15 Z315 15),Z5449,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1500,(R Z6758 u68 68),Z1500,Z1500⟩,⟨Z2753,Z7243,Z2753,Z2753⟩,Z3632⟩,⟨⟨Z618,(R (R Z5769 u36 36) u106 106),Z618,Z618⟩,⟨Z1817,(R (R Z6853 u68 68) u116 116),Z1817,Z1817⟩,⟨(R Z2991 u26 26),(R Z7450 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3828⟩,⟨⟨Z864,Z6066,Z864,Z864⟩,⟨Z2162,Z6970,Z2162,Z2162⟩,⟨Z3203,(R Z7720 u116 116),Z3203,Z3203⟩,(R Z4621 u106 106)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5155 u36 36),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u90 Z1321 90),(R Z6627 u101 101),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2541,(R Z7142 u116 116),Z2541,Z2541⟩,Z3451⟩,⟨⟨(R u40 Z371 40),(R Z5601 u106 106),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u90 Z1538 90),(R (R Z6781 u68 68) u92 92),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 Z2814 63),Z7279,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3670⟩,⟨⟨Z682,(R Z5820 u106 106),Z682,Z682⟩,⟨(R u102 Z1970 102),(R Z6880 u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3061 127),Z7596,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3868⟩,⟨⟨(R u84 Z952 84),(R Z6139 u101 101),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z6991,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3232 63),(R Z7756 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5351 u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1345,(R Z6718 u68 68),Z1345,Z1345⟩,⟨(R u113 Z2577 113),(R Z7190 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3506⟩,⟨⟨(R u65 Z449 65),(R (R Z5665 u36 36) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1630 u24 24),(R (R Z6815 u68 68) u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u40 Z2865 40),(R Z7332 u92 92),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3726⟩,⟨⟨Z717,(R Z5852 u106 106),Z717,Z717⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),Z6902,(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3096,(R Z7638 u92 92),Z3096,Z3096⟩,(R Z4023 u106 106)⟩,⟨⟨(R Z1074 u86 86),(R Z6222 u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2342 u101 101) u111 111),Z7033,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨(R u127 Z3257 127),(R Z7807 u101 101),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4849 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5077 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1159 88),Z6446,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7072,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3317⟩,⟨⟨Z258,(R (R Z5401 u86 86) u106 106),Z258,Z258⟩,⟨Z1478,(R Z6742 u68 68),Z1478,Z1478⟩,⟨Z2700,(R Z7228 u92 92),Z2700,Z2700⟩,Z3589⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5733 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1762 u106 106),(R Z6837 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2956 113),Z7422,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3795⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z6018 u68 68) u116 116),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z2146,Z6935,Z2146,Z2146⟩,⟨Z3177,(R Z7680 u92 92),Z3177,Z3177⟩,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5131 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1256 u26 26),(R Z6571 u101 101),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2525 113),Z7119,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3372⟩,⟨⟨(R u79 Z331 79),(R (R Z5466 u36 36) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1508,(R Z6762 u68 68),Z1508,Z1508⟩,⟨(R Z2777 u38 38),Z7247,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3639⟩,⟨⟨(R u79 Z645 79),(R Z5774 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6859 u68 68) u101 101),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u90 Z3009 90),Z7481,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3832⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6079,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2212,(R (R Z6974 u92 92) u101 101),Z2212,Z2212⟩,⟨Z3215,Z7726,Z3215,Z3215⟩,Z4648⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5167,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1331 90),Z6675,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 Z2545 49),Z7159,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3460⟩,⟨⟨Z406,(R Z5612 u36 36),Z406,Z406⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6787 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),Z7285,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3692⟩,⟨⟨Z691,Z5826,Z691,Z691⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6884,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z3071,(R Z7611 u101 101),Z3071,Z3071⟩,Z3876⟩,⟨⟨Z1023,Z6166,Z1023,Z1023⟩,⟨Z2276,Z6999,Z2276,Z2276⟩,⟨(R u63 Z3239 63),Z7761,(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4763⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z5361 u86 86),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1381,(R Z6722 u68 68),Z1381,Z1381⟩,⟨(R u49 Z2597 49),(R Z7194 u101 101),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩,⟨⟨(R Z481 u12 12),(R Z5670 u36 36),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1659,(R (R Z6819 u68 68) u92 92),Z1659,Z1659⟩,⟨(R Z2881 u24 24),(R Z7341 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3732⟩,⟨⟨(R Z721 u80 80),(R Z5955 u68 68),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z2107,Z6907,Z2107,Z2107⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7642 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,(R Z4164 u106 106)⟩,⟨⟨Z1083,Z6231,Z1083,Z1083⟩,⟨Z2354,Z7038,Z2354,Z2354⟩,⟨Z3264,(R Z7837 u116 116),Z3264,Z3264⟩,(R (R Z4861 u36 36) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5082 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1168,Z6535,Z1168,Z1168⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z7097,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3321⟩,⟨⟨(R Z272 u38 38),(R Z5409 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1490,(R Z6747 u68 68),Z1490,Z1490⟩,⟨(R u49 Z2717 49),(R Z7234 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3613⟩,⟨⟨(R u79 Z555 79),Z5738,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1789 u36 36),(R Z6843 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2966,(R Z7429 u92 92),Z2966,Z2966⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6027 u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2150,(R Z6943 u116 116),Z2150,Z2150⟩,⟨Z3195,(R (R Z7685 u92 92) u116 116),Z3195,Z3195⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5141 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1264 90),Z6595,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2530 113),(R Z7125 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3380⟩,⟨⟨(R u79 Z343 79),(R Z5481 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1515,(R Z6768 u68 68),Z1515,Z1515⟩,⟨(R u102 Z2787 102),Z7255,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3645⟩,⟨⟨(R u79 Z656 79),(R Z5780 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1892 u38 38),(R (R Z6871 u68 68) u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3024 63),Z7488,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3847⟩,⟨⟨Z917,(R Z6090 u116 116),Z917,Z917⟩,⟨(R Z2238 u111 111),(R Z6980 u92 92),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3222,Z7732,Z3222,Z3222⟩,(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5176 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z6702 u116 116),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u49 Z2549 49),Z7166,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨(R u1 Z415 1),Z5626,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6792 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2846 127),Z7289,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3699⟩,⟨⟨Z696,(R Z5838 u106 106),Z696,Z696⟩,⟨(R (R (R Z2024 u101 101) u104 104) u111 111),(R Z6889 u92 92),(R (R (R Z2024 u101 101) u104 104) u111 111),(R (R (R Z2024 u101 101) u104 104) u111 111)⟩,⟨Z3084,Z7629,Z3084,Z3084⟩,Z3880⟩,⟨⟨Z1048,Z6195,Z1048,Z1048⟩,⟨(R u112 (R u76 Z2286 76) 112),Z7008,(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,⟨(R u63 Z3247 63),(R Z7767 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4789 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5370 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1389 u92 92),(R (R Z6728 u68 68) u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2632 113),Z7200,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5693,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6824 u68 68) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,Z7351,Z2912,Z2912⟩,Z3739⟩,⟨⟨(R u15 Z731 15),(R Z5970 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2133 u106 106),(R Z6914 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z7649 u92 92) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4274 u36 36) u86 86)⟩,⟨⟨Z1093,Z6287,Z1093,Z1093⟩,⟨(R (R Z2369 u38 38) u48 48),Z7047,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3269 63),(R Z7846 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4866 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22932 ok22932)
