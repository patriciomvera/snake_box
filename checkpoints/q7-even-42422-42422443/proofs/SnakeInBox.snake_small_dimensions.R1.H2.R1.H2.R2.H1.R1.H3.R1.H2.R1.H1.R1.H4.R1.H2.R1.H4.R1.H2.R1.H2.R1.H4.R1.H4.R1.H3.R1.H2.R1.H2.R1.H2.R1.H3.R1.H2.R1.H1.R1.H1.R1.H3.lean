import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954852741669879836) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 1080969475228827712) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135043605) (lf 118760813355082) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956185305) (lf 91264834207782) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9195012228) (lf 113260167282716) (lf 9195012228) (lf 9195012228)) (node (lf 11289668611578869858322) (lf 860278797419986952) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827035) (lf 972870987127537672) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 118760812396592) (lf 17249050865) (lf 17249050865))) (node (node (lf 117108525670533) (lf 119860995244116) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738222026781) (lf 122605479362580) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781927) (lf 891789696731316236) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 1044942872669552708) (lf 3326259) (lf 3326259))) (node (node (lf 1319055) (lf 8265006121918684200988) (lf 1319055) (lf 1319055)) (node (lf 4765294601) (lf 122607492284464) (lf 4765294601) (lf 4765294601)) (node (lf 13577380161132323209296) (lf 8560172037099036901396) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342709))) (node (node (node (lf 1597575) (lf 1134999476013858856) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 7896071250339426730030) (lf 128104447385737) (lf 128104447385737)) (node (lf 1761367) (lf 122609640112210) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 1098997067475222566) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624270987) (lf 123156577386536) (lf 13624270987) (lf 13624270987)) (node (lf 12013838485) (lf 122610043125768) (lf 12013838485) (lf 12013838485)) (node (lf 942183) (lf 972880882732335112) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 1099005860212703280) (lf 3293443) (lf 3293443))) (node (node (lf 1261021641035644936) (lf 837755296490422296) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12684992669) (lf 909832139095752740) (lf 12684992669) (lf 12684992669)) (node (lf 9150666052579048063144) (lf 891789697402585100) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3547567) (lf 118761349333072) (lf 3547567) (lf 3547567))) (node (node (lf 4362346521) (lf 9298167905236374257692) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 134153237332016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 1044953870738718740) (lf 16846315731) (lf 16846315731)) (lf 3441023))) (node (node (node (lf 10000343173) (lf 1080966176089964602) (lf 10000343173) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 8855392024062220468288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136904298930389) (lf 5460866824533992112136) (lf 136904298930389) (lf 136904298930389)) (node (lf 1056887) (lf 93464663031850) (lf 1056887) (lf 1056887))) (node (node (lf 1171471) (lf 100067235512366) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 891817738975625228) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990851) (lf 909801897694150664) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 8560181066288524214332) (lf 3490073) (lf 3490073))) (node (node (lf 14698373275) (lf 1135023662652096536) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288176160) (lf 860285396503117862) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1974507) (lf 738671708118220820) (lf 1974507) (lf 1974507)) (node (lf 3457359) (lf 1099005866923688040) (lf 3457359) (lf 3457359))) (node (node (lf 1315073083908046852) (lf 8043735271623384268840) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1071978770998018190) (lf 1004418178241675324) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549861) (lf 945846087204601892) (lf 16980549861) (lf 16980549861)) (lf 12483584058))) (node (node (node (lf 4765048839) (lf 11274616856) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 9298167939321234718810) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555817045) (lf 8559955857719852957704) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 103360267518000) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (node (lf 136352328237224) (lf 105013292957716) (lf 136352328237224) (lf 136352328237224)) (node (lf 1876133) (lf 6051198665889813790732) (lf 1876133) (lf 1876133)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 1008900885000749084) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295801989) (lf 1044957720237375526) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 81370034864148) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 88859811084653856798556166) (lf 954863188104085558) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605092909203) (lf 122608700588100) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 118758262308900) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 11544059928)))) (node (node (node (node (lf 155655) (lf 981891931620196380) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 981901278542774356) (lf 26940786647049) (lf 26940786647049)) (node (lf 134704470319301) (lf 1099000918181838922) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302812360920) (lf 8560090982201348735014) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 860285394489851912) (lf 12282388627) (lf 12282388627)) (node (lf 12987084341976450695200) (lf 882780298319101960) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 6174670896) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (node (lf 1423205656064114716) (lf 860278799299035172) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 8121032807) (lf 76971988353036) (lf 8121032807) (lf 8121032807)) (node (lf 3522871) (lf 118760544010310) (lf 3522871) (lf 3522871))) (node (node (lf 1269903) (lf 8043708243428550230044) (lf 1269903) (lf 1269903)) (node (lf 7047094341) (lf 108864469516336) (lf 7047094341) (lf 7047094341)) (node (lf 140753663541480) (lf 9002902902068126203924) (lf 140753663541480) (lf 140753663541480)) (lf 3449251))) (node (node (node (lf 1089541) (lf 107215270019136) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 9150666024534118629430) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248573974) (lf 14497079388) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329235005) (lf 93463857463338) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7453250302387237781643) (lf 11678351406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548437) (lf 1099000913752653832) (lf 1548437) (lf 1548437)) (node (lf 1892581) (lf 7305793433487435923464) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 972885283597484082) (lf 3178765) (lf 3178765))) (node (node (lf 1946378259) (lf 1080949679992307736) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 945860936114782244) (lf 1564735) (lf 1564735)) (node (lf 1117024664621449384) (lf 118756651696140) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3342661) (lf 14496268368) (lf 3342661) (lf 3342661))) (node (node (lf 15100813469) (lf 783720904437121064) (lf 15100813469) (lf 15100813469)) (node (lf 1613965) (lf 1004413779524010034) (lf 1613965) (lf 1613965)) (node (lf 2007157) (lf 9003056024455457079316) (lf 2007157) (lf 2007157)) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 1135012670153392192) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 9298239982621621616704) (lf 103915460059277) (lf 103915460059277)) (node (lf 136354006221012) (lf 7231754255613330292744) (lf 136354006221012) (lf 136354006221012)) (node (lf 2105595) (lf 9003056036550084984874) (lf 2105595) (lf 2105595))) (node (node (lf 5301985295) (lf 116559910174766) (lf 5301985295) (lf 5301985295)) (node (lf 12282388647) (lf 122604942393356) (lf 12282388647) (lf 12282388647)) (node (lf 7852597349) (lf 74772965359624) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 945859281344397372) (lf 3522845) (lf 3522845))) (node (node (lf 33537051025429) (lf 774711505353768988) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231151776) (lf 882810541465698342) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925293) (lf 747678905225494548) (lf 1925293) (lf 1925293)) (lf 3359063)) (node (node (lf 1315106069256880132) (lf 9298122875837170237480) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62128917192783) (lf 1044940129527726140) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 1098968476816900132) (lf 2023543) (lf 2023543)) (lf 13826023502))) (node (node (node (lf 13355786375) (lf 13825064984) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 9298276029010826690656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 7231862342004387381256) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 945863679390810160) (lf 2105473) (lf 2105473))) (node (node (lf 12013756563) (lf 119859653066816) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 1004406080929234964) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449944167) (lf 7748299120674179547148) (lf 7449944167) (lf 7449944167)) (node (lf 3195179) (lf 945863679390908484) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 6862972507520915324956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834057990151) (lf 860290894329774122) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194347) (lf 7305757411287486660628) (lf 16175194347) (lf 16175194347)) (lf 3539297)) (node (node (lf 127004935774343) (lf 864793394579767354) (lf 127004935774343) (lf 127004935774343)) (node (lf 8929206032956583854226) (lf 1099000917779185732) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1693423836756623476) (lf 945846087875969060) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 119859854393368)))) (node (node (node (node (lf 1106053) (lf 1116999920441557020) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 1008926174841929818) (lf 11342766245) (lf 11342766245)) (node (lf 119311307415701) (lf 12818546768) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615675) (lf 972880884745601062) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033287691) (lf 11544100904) (lf 5033287691) (lf 5033287691)) (node (lf 133603213631667) (lf 1004410478170505224) (lf 133603213631667) (lf 133603213631667)) (node (lf 140752589668568) (lf 118756382998536) (lf 140752589668568) (lf 140752589668568)) (node (lf 17248821441) (lf 115454895603760) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159251) (lf 136354072559706) (lf 12282159251) (lf 12282159251)) (node (lf 12685107373) (lf 122606552743972) (lf 12685107373) (lf 12685107373)) (node (lf 7584161833) (lf 7305757406889440149516) (lf 7584161833) (lf 7584161833)) (node (lf 3277117) (lf 8560235114981610897478) (lf 3277117) (lf 3277117))) (node (node (lf 1826967) (lf 8265096193911231774748) (lf 1826967) (lf 1826967)) (node (lf 1477237857751449668) (lf 14965932080) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 8255332403) (lf 81370035126292) (lf 8255332403) (lf 8255332403)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 138550009159804) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 9150449853951027707962) (lf 102816082665643) (lf 102816082665643)) (node (lf 9076798002144061571270) (lf 134154915668084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227422780) (lf 8560090984400371990570) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 147336437276682) (lf 13825835086) (lf 147336437276682) (lf 147336437276682)) (node (lf 2007189) (lf 860278797688422412) (lf 2007189) (lf 2007189)) (node (lf 1876131) (lf 882780299929878536) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 882808886426894396) (lf 3326221) (lf 3326221))) (node (node (lf 10537361555) (lf 105564659515416) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 105014367060004) (lf 516143) (lf 516143)) (node (lf 2056427) (lf 945832893736435724) (lf 2056427) (lf 2056427)) (node (lf 3457353) (lf 134148203970640) (lf 3457353) (lf 3457353))) (node (node (lf 319523) (lf 1008900885806055464) (lf 319523) (lf 319523)) (node (lf 61028331806791) (lf 122607492628530) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724936103172250681444) (lf 747687704271306788) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1409059))) (node (node (node (lf 7231862348606289805445) (lf 1117012567442522202) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 8265123246295321624660) (lf 11611185293) (lf 11611185293)) (node (lf 51133398278219) (lf 6051198663690790535176) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 945853783786012720) (lf 2105535) (lf 2105535))) (node (node (lf 13892706439) (lf 136351119769646) (lf 13892706439) (lf 13892706439)) (node (lf 1581239) (lf 122604942491660) (lf 1581239) (lf 1581239)) (node (lf 7852564517) (lf 945830694713180168) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 118759873019964) (lf 3490079) (lf 3490079))) (node (node (lf 51129237020685) (lf 8855193845887406506012) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 1004413778718703654) (lf 680003) (lf 680003)) (node (lf 2072817) (lf 801722100888240148) (lf 2072817) (lf 2072817)) (lf 3539287)) (node (node (lf 11611185285) (lf 837765199745728558) (lf 11611185285) (lf 11611185285)) (node (lf 102158438002440724053245970) (lf 909834889686761540) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 846766896073637924) (lf 16712130803) (lf 16712130803)) (lf 15033983072))) (node (node (node (lf 13355901063) (lf 16643981336) (lf 13355901063) (lf 13355901063)) (node (lf 62125695688745) (lf 122608834625599) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057693) (lf 738665111853760520) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 1098986069003108400) (lf 8658067521) (lf 8658067521))) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393259) (lf 1004413777510744084) (lf 138001394393259) (lf 138001394393259)) (node (lf 6912794663) (lf 9002677717688710758412) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 1098986069003206724) (lf 3359023) (lf 3359023))) (node (node (lf 846764701413179532) (lf 9297978754052024352796) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 127007486173319) (lf 1004411579963850794) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943823) (lf 972880883537641492) (lf 16040943823) (lf 16040943823)) (lf 3285391)) (node (node (lf 6715398561535624495238) (lf 1080966176693944378) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327672045651) (lf 1004418178912763974) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554793) (lf 1044925280483508260) (lf 136905775554793) (lf 136905775554793)) (lf 878297595318222876)))) (node (node (node (node (lf 1597573) (lf 819747502097350696) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 1135030262943416416) (lf 15637749927) (lf 15637749927)) (node (lf 1098997070630109332) (lf 134155384815696) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980598971) (lf 118758396526630) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403029131) (lf 105564391079976) (lf 10403029131) (lf 10403029131)) (node (lf 1466517) (lf 105012487913480) (lf 1466517) (lf 1466517)) (node (lf 843877) (lf 8560090965708674318344) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 127557845188656) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 136355548954736) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 882810541331480612) (lf 12953559197) (lf 12953559197)) (node (lf 136905372803301) (lf 8560136003903971360780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440961) (lf 111056849076298) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 9150566931048665137180) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 14967046192) (lf 14698537163) (lf 14698537163)) (node (lf 16443662547) (lf 945837291782946836) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 981891933365026870) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 9298140900131284402234) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 134153237332060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050869) (lf 972885283060613162) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537246859) (lf 15033794656) (lf 10537246859) (lf 10537246859)) (node (lf 16443023509) (lf 860285394758287372) (lf 16443023509) (lf 16443023509)) (node (lf 1892515) (lf 7748524298456525225992) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 9002893916859104002108) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 1116994970222805016) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 1098983323445657636) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 1098955282677727244) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 1098993765584699474) (lf 3293515) (lf 3293515))) (node (node (lf 1368227) (lf 7084387486198430908456) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 1004410481660166204) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 882795691481890852) (lf 16980549875) (lf 16980549875)) (lf 11678277678))) (node (node (node (lf 2617368583) (lf 1135030264486920288) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 9298167937122211463254) (lf 26941189349415) (lf 26941189349415)) (node (lf 999919527894007962) (lf 7305577260705321746440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056383) (lf 909830483788398640) (lf 2056383) (lf 2056383))) (node (node (lf 3422724115) (lf 131953610063926) (lf 3422724115) (lf 3422724115)) (node (lf 16711606441) (lf 1004392886789505044) (lf 16711606441) (lf 16711606441)) (node (lf 15638241477) (lf 1098997065461956616) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 1098981670956793916) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736280084) (lf 837764099160358940) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 118760074952742) (lf 1728707) (lf 1728707)) (node (lf 16980418733) (lf 909808493555744788) (lf 16980418733) (lf 16980418733)) (lf 3539291)) (node (node (lf 56628540203047) (lf 1008901985586118702) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211795902611) (lf 945863686705791044) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 8560172045895129923620) (lf 16577880247) (lf 16577880247)) (lf 16912769148))) (node (node (node (lf 22541666164743) (lf 95667980976156) (lf 22541666164743) (lf 22541666164743)) (node (lf 1369155862660497448) (lf 1004379691844468744) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 778331) (lf 747672310303211528) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 108857825738800) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537312403) (lf 123159127523406) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 1004418175557320724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257831) (lf 765688905688498188) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 9002956971651933814852) (lf 3195187) (lf 3195187))) (node (node (lf 778267) (lf 8855274910680699322396) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 105014769713194) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040714415) (lf 882786896194338836) (lf 16040714415) (lf 16040714415)) (lf 3506545)) (node (node (lf 8486322024707295297670) (lf 954868685662224448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158293) (lf 1044943978019749958) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 6936741474914936373286) (lf 141303956283625) (lf 141303956283625)) (lf 878304192388087836))))) (node (node (node (node (node (lf 90117) (lf 963859940924637212) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 1116998272247857216) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307530437) (lf 122610043666506) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018089) (lf 118758396264486) (lf 17249018089) (lf 17249018089))) (node (node (lf 92368171745412) (lf 116558702215196) (lf 92368171745412) (lf 92368171745412)) (node (lf 11289920813158002606098) (lf 1004393985495842824) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827031) (lf 765686709618032648) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 1044946171204288560) (lf 17249050849) (lf 17249050849))) (node (node (lf 14295474325) (lf 123159530176596) (lf 14295474325) (lf 14295474325)) (node (lf 68723839311931) (lf 1044957719029415956) (lf 68723839311931) (lf 68723839311931)) (node (lf 15503777959) (lf 76971183046668) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 1098986069003305028) (lf 3359031) (lf 3359031))) (node (node (lf 1564833) (lf 8855301932278463594524) (lf 1564833) (lf 1564833)) (node (lf 7047094343) (lf 105015977410608) (lf 7047094343) (lf 7047094343)) (node (lf 111225898279995991730552880) (lf 9002893894868871446548) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3252619))) (node (node (node (lf 1204363) (lf 100067102187574) (lf 1204363) (lf 1204363)) (node (lf 15637749897) (lf 9297996782744185028662) (lf 15637749897) (lf 15637749897)) (node (lf 65426781003847) (lf 1044957723190165586) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846119099) (lf 1044926379995136038) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476885643) (lf 131952670539816) (lf 11476885643) (lf 11476885643)) (node (lf 16443138213) (lf 122604674056200) (lf 16443138213) (lf 16443138213)) (node (lf 942187) (lf 846751502910849032) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 846774591849726002) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527685128) (lf 864776894657298456) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16980091053) (lf 1004413778584485924) (lf 16980091053) (lf 16980091053)) (node (lf 1080992019110461608) (lf 891789698207891468) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178821) (lf 115454895603792) (lf 3178821) (lf 3178821))) (node (node (lf 6509830169) (lf 9150666010240467468316) (lf 6509830169) (lf 6509830169)) (node (lf 1663173) (lf 882810542271004722) (lf 1663173) (lf 1663173)) (node (lf 16846315699) (lf 1098997066267262996) (lf 16846315699) (lf 16846315699)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 1116994973108994106) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 9298113881832055013440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1117015867454570708) (lf 6051162634893771505672) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1007735) (lf 1098971775352045610) (lf 1007735) (lf 1007735))) (node (node (lf 3154239499) (lf 102266258800686) (lf 3154239499) (lf 3154239499)) (node (lf 65424633159703) (lf 1004411577950584844) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990819) (lf 8560199052099731406856) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 9002902924058358759484) (lf 3522841) (lf 3522841))) (node (node (lf 8043618171440365453450) (lf 1008926169741606936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705503264) (lf 1004400584578973734) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16175161517) (lf 7748371182666264117268) (lf 16175161517) (lf 16175161517)) (node (lf 3162451) (lf 1099005860212703324) (lf 3162451) (lf 3162451))) (node (node (lf 1315106069458231330) (lf 8265096200508301541416) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8781650092016033906830) (lf 118760075132988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549845) (lf 118758262046756) (lf 16980549845) (lf 16980549845)) (lf 12886237248))) (node (node (node (lf 9597689991) (lf 1409048) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 9298239996915272777818) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057755) (lf 9002677715489687502856) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 1044938474622779440) (lf 1958079) (lf 1958079))) (node (node (lf 12013707411) (lf 113262583201856) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 860285395295158292) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 666609713886167052) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 9002902928456405270596) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638221) (lf 1080958479038808092) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026937276495052932) (lf 1098983323579875366) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211023) (lf 1044916484390125588) (lf 7584211023) (lf 7584211023)) (lf 3473761)) (node (node (lf 88859811120682653817520134) (lf 963870387358842934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056162730178) (lf 1044942878508122180) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 90166128148516) (lf 2039929) (lf 2039929)) (lf 13087637528)))) (node (node (node (node (lf 155659) (lf 1008895937198424092) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 1008922876307046484) (lf 57727649128485) (lf 57727649128485)) (node (lf 117112149942421) (lf 115461539381328) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 7231970444888118886438) (lf 2056315) (lf 2056315))) (node (node (lf 2885787659) (lf 131951865233436) (lf 2885787659) (lf 2885787659)) (node (lf 12550824083) (lf 1004400582565707784) (lf 12550824083) (lf 12550824083)) (node (lf 106390194929471084095471648) (lf 891787497708060680) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018049) (lf 127550328799280) (lf 17249018049) (lf 17249018049))) (node (node (lf 3691192343) (lf 131955757547606) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 1004393987374891044) (lf 12953559227) (lf 12953559227)) (node (lf 7047274537) (lf 1044912086343614476) (lf 7047274537) (lf 7047274537)) (node (lf 3359035) (lf 108857825820742) (lf 3359035) (lf 3359035))) (node (node (lf 1564827) (lf 8265069172313467502620) (lf 1564827) (lf 1564827)) (node (lf 5436383241) (lf 122608834625584) (lf 5436383241) (lf 5436383241)) (node (lf 1990771) (lf 9002920916466635718676) (lf 1990771) (lf 1990771)) (lf 3473785))) (node (node (node (lf 872488965) (lf 119858311487578) (lf 872488965) (lf 872488965)) (node (lf 10994736881380318601250) (lf 7822284280641524072506) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311441748167) (lf 14967046236) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227619420) (lf 945849385739485226) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1155085) (lf 12215222326) (lf 1155085) (lf 1155085)) (node (lf 2007229) (lf 860268902083624972) (lf 2007229) (lf 2007229)) (node (lf 1925349) (lf 882780299124572168) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 118759201833010) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 1134992876326060056) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 1004418176631062564) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 76971988615180) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 127557845188688) (lf 3162439) (lf 3162439))) (node (node (lf 15101075617) (lf 819749701456150568) (lf 15101075617) (lf 15101075617)) (node (lf 13557596300) (lf 118760075051058) (lf 13557596300) (lf 13557596300)) (node (lf 68727597867109) (lf 747687701318516772) (lf 68727597867109) (lf 68727597867109)) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 1135024764781297750) (lf 13221601413) (lf 13221601413)) (node (lf 12684992683) (lf 9298276011418640646208) (lf 12684992683) (lf 12684992683)) (node (lf 136354476007638) (lf 630578719991365640) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105591) (lf 882803388063301680) (lf 2105591) (lf 2105591))) (node (node (lf 11745222795) (lf 117659421818926) (lf 11745222795) (lf 11745222795)) (node (lf 12282290327) (lf 118760074739724) (lf 12282290327) (lf 12282290327)) (node (lf 7047258181) (lf 1044909887320621064) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 118759872921660) (lf 3359007) (lf 3359007))) (node (node (lf 51129237069845) (lf 6862945485923151052828) (lf 51129237069845) (lf 51129237069845)) (node (lf 565315) (lf 1004410480183771174) (lf 565315) (lf 565315)) (node (lf 16980517093) (lf 9002758786880050085908) (lf 16980517093) (lf 16980517093)) (lf 3424599)) (node (node (lf 11611218085) (lf 9298239969427482083368) (lf 11611218085) (lf 11611218085)) (node (lf 7584096337) (lf 1044957721713770556) (lf 7584096337) (lf 7584096337)) (node (lf 8121147479) (lf 7231970443788607258660) (lf 8121147479) (lf 8121147479)) (lf 14362894422))) (node (node (node (lf 11208351879) (lf 14227767320) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 122606687084582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 7305649318299359805448) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 118760409694256) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161436819) (lf 123158187999296) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 882810540257738772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986815079) (lf 972858892767887372) (lf 7986815079) (lf 7986815079)) (node (lf 3244331) (lf 118760409792580) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228692) (lf 7822203199355556839452) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98531217821735768159698950) (lf 882810541734133802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194343) (lf 7453331363877431509012) (lf 16175194343) (lf 16175194343)) (lf 3162467)) (node (node (lf 100617059360903) (lf 927843789363068986) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 1004413780866187334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693419988264583272) (lf 9002956954059747770404) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 138549404860440)))) (node (node (node (node (lf 1138821) (lf 1134996726765027356) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 1135026964408533082) (lf 92919941079177) (lf 92919941079177)) (node (lf 134704738771093) (lf 14966030416) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980599027) (lf 846767995585265702) (lf 16980599027) (lf 16980599027))) (node (node (lf 2885902347) (lf 95668786282536) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 891817738707189768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709958062240) (lf 74772965097480) (lf 123709958062240) (lf 123709958062240)) (node (lf 9482761497348356702400) (lf 1044950569250865200) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14429642899) (lf 138553095848026) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 860285396368900132) (lf 12685107357) (lf 12685107357)) (node (lf 8121032745) (lf 846753701128798220) (lf 8121032745) (lf 8121032745)) (node (lf 3350935) (lf 1044953874094161990) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 9298113862040845713436) (lf 1564815) (lf 1564815)) (node (lf 1477237857751433224) (lf 115461539381296) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 7718199347) (lf 1044916484390387732) (lf 7718199347) (lf 7718199347)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 837769597188259894) (lf 1409392645) (lf 1409392645)) (node (lf 96218878664843) (lf 9298023806540972556346) (lf 96218878664843) (lf 96218878664843)) (node (lf 8191327264458147414166) (lf 134155385634932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025498824769596) (lf 846770193803214890) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1206980094170578948) (lf 14228488276) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12684927125) (lf 1004393985764278284) (lf 12684927125) (lf 12684927125)) (node (lf 1925351) (lf 8560172030501967134728) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 972885284268572732) (lf 3178773) (lf 3178773))) (node (node (lf 10537361547) (lf 131952938975256) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 122606553104420) (lf 1581247) (lf 1581247)) (node (lf 1925323) (lf 9002956940865608237068) (lf 1925323) (lf 1925323)) (node (lf 3162443) (lf 1099005860212703312) (lf 3162443) (lf 3162443))) (node (node (lf 352291) (lf 1080958479844114472) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 1044957721042681906) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724918087124272316500) (lf 8560036937906308562980) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1409187))) (node (node (node (lf 1105927) (lf 1135026963804553306) (lf 1105927) (lf 1105927)) (node (lf 12684992653) (lf 9298140914424935563348) (lf 12684992653) (lf 12684992653)) (node (lf 104576584825608357357961242) (lf 666607514862911496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 118759201587248) (lf 2056439) (lf 2056439))) (node (node (lf 13892968591) (lf 138550143057966) (lf 13892968591) (lf 13892968591)) (node (lf 1499305) (lf 1044940126306500620) (lf 1499305) (lf 1499305)) (node (lf 6778560549) (lf 8560235080896750436360) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 1044953873423073340) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569877) (lf 9150341751067296202780) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 122606687223846) (lf 1614019) (lf 1614019)) (node (lf 16980517037) (lf 846758097833033748) (lf 16980517037) (lf 16980517037)) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 864786797510000686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102158438020455122562727954) (lf 1004413780731969604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 7305793448880598712356) (lf 16712130791) (lf 16712130791)) (lf 16107462768))) (node (node (node (lf 13356032135) (lf 16912449560) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 14966030399) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718556701) (lf 8560027915313891016712) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 108857020432432) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182728842672787832836) (lf 116562057658446) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001260109995) (lf 105013293219860) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 738667307924226060) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 972892981386952772) (lf 3211569) (lf 3211569))) (node (node (lf 270359) (lf 7084387479601361141788) (lf 270359) (lf 270359)) (node (lf 1035945575865442498) (lf 105014769614890) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943791) (lf 846758099980615700) (lf 16040943791) (lf 16040943791)) (lf 3441009)) (node (node (lf 8486322024707362447522) (lf 1116994973712973882) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995624981) (lf 122610043633734) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456473) (lf 1098968476817260580) (lf 136905775456473) (lf 136905775456473)) (lf 819744752848519196)))) (node (node (node (node (lf 1138823) (lf 864783498371137576) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 1117024660526923888) (lf 128104447402121) (lf 128104447402121)) (node (lf 9002984002601856041108) (lf 118761350226002) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315739) (lf 91265639776294) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476770955) (lf 113260972589096) (lf 11476770955) (lf 11476770955)) (node (lf 2007219) (lf 122604673957896) (lf 2007219) (lf 2007219)) (node (lf 876645) (lf 7231970428395444469768) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 134154915053616) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 138554572243056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980123837) (lf 1004410480049553444) (lf 16980123837) (lf 16980123837)) (node (lf 132506789388457) (lf 882782498147827724) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473729) (lf 1044946171204337738) (lf 3473729) (lf 3473729))) (node (node (lf 2214830105) (lf 9298140883638609985564) (lf 2214830105) (lf 2214830105)) (node (lf 13893197963) (lf 12818546736) (lf 13893197963) (lf 13893197963)) (node (lf 16443662515) (lf 8560235087493820203028) (lf 16443662515) (lf 16443662515)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 1135007172595253302) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 9298167921729048674362) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709622509781) (lf 134155384815708) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249050813) (lf 891806190882308138) (lf 17249050813) (lf 17249050813))) (node (node (lf 10537246853) (lf 16107536496) (lf 10537246853) (lf 10537246853)) (node (lf 1098981675118133396) (lf 860290892316508172) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1990891) (lf 972886380290555912) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 7453376421863937851452) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 1135009369000722456) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1099000915631702052) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 9003056020057410568204) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 9003056058540317540434) (lf 3342667) (lf 3342667))) (node (node (lf 1400995) (lf 9297996775047603634216) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 1004411581171810364) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662549) (lf 891802890870849572) (lf 16443662549) (lf 16443662549)) (lf 13087653934))) (node (node (node (lf 4764852231) (lf 1135039058432458864) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 9150666042126304673878) (lf 25841409253391) (lf 25841409253391)) (node (lf 1126021967331868826) (lf 666607517010395144) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023663) (lf 103359462211632) (lf 2023663) (lf 2023663))) (node (node (lf 5570207763) (lf 138550679928886) (lf 5570207763) (lf 5570207763)) (node (lf 1581225) (lf 860278798225293332) (lf 1581225) (lf 1581225)) (node (lf 15638241445) (lf 1044909887320719368) (lf 15638241445) (lf 15638241445)) (node (lf 3260709) (lf 891820483728162884) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663781805736280076) (lf 927836091707932700) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 122610043371558) (lf 1613893) (lf 1613893)) (node (lf 1876141) (lf 81369229557780) (lf 1876141) (lf 1876141)) (lf 3318163)) (node (node (lf 56628540137479) (lf 1080959579624177710) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605361361107) (lf 1004418178778546244) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 891802891542118436) (lf 16577781975) (lf 16577781975)) (lf 16913031292))) (node (node (node (lf 2751668233) (lf 100066027552796) (lf 2751668233) (lf 2751668233)) (node (lf 1369155863667154984) (lf 1004384089891045384) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 778327) (lf 972868788104249352) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 1044943972181000240) (lf 8657969217) (lf 8657969217))) (node (node (lf 117108525670547) (lf 131955220676686) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150619963546) (lf 118760074805268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911047) (lf 8560054939110678544396) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 118760409890884) (lf 3227955) (lf 3227955))) (node (node (lf 86441664369572614215221262) (lf 9150422815860589019164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 122606955757610) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 7748515297854340235284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178869)) (node (node (lf 1384489) (lf 963875884916981824) (lf 1384489) (lf 1384489)) (node (lf 64327672045637) (lf 1099000917913403462) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238745) (lf 801731996492890150) (lf 136905641238745) (lf 136905641238745)) (lf 864780749122306076))))) (node (node (node (node (node (lf 155653) (lf 963877533110681628) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 1135012670757371968) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704738771155) (lf 122609103241290) (lf 134704738771155) (lf 134704738771155)) (node (lf 17249018073) (lf 1044926379994775590) (lf 17249018073) (lf 17249018073))) (node (node (lf 11275411590) (lf 117658213859356) (lf 11275411590) (lf 11275411590)) (node (lf 11289920815357025861650) (lf 860280996443275272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827023) (lf 8560054936911655288840) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 115454224498736) (lf 17249050817) (lf 17249050817))) (node (node (lf 14295408773) (lf 131955623329876) (lf 14295408773) (lf 14295408773)) (node (lf 68723570860061) (lf 1098983322371915796) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266164902) (lf 945832893065068556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 9003056050843736145988) (lf 3424567) (lf 3424567))) (node (node (lf 1826977) (lf 9150449837458353291292) (lf 1826977) (lf 1826977)) (node (lf 5436399625) (lf 107764957872176) (lf 5436399625) (lf 5436399625)) (node (lf 16175194345) (lf 891794095449096212) (lf 16175194345) (lf 16175194345)) (lf 3375481))) (node (node (node (lf 1597579) (lf 102266125443130) (lf 1597579) (lf 1597579)) (node (lf 1044928033423917192) (lf 9298023804341949300790) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 47834326425623) (lf 1098993770618060882) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 9003056034351061729318) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13624369291) (lf 136350717116456) (lf 13624369291) (lf 13624369291)) (node (lf 16443138197) (lf 1044940126038065160) (lf 16443138197) (lf 16443138197)) (node (lf 942147) (lf 8560136001704948105224) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 8560136024794692288562) (lf 3326211) (lf 3326211))) (node (node (lf 1261025489527668744) (lf 981870486713761816) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16980091037) (lf 105014366961700) (lf 16980091037) (lf 16980091037)) (node (lf 1117020816129425576) (lf 909804096717406220) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260741) (lf 1044950569250865232) (lf 3260741) (lf 3260741))) (node (node (lf 6510092321) (lf 9298239962830412316700) (lf 6510092321) (lf 6510092321)) (node (lf 13624713357) (lf 1004410480989077554) (lf 13624713357) (lf 13624713357)) (node (lf 16309182643) (lf 1044916484390486036) (lf 16309182643) (lf 16309182643)) (lf 1335320))) (node (node (node (lf 13221568645) (lf 1116999922454822970) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 8855446067257749012544) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159866687700) (lf 630578717843881992) (lf 123159866687700) (lf 123159866687700)) (node (lf 974959) (lf 118758665060394) (lf 974959) (lf 974959))) (node (node (lf 5301723147) (lf 105564793733166) (lf 5301723147) (lf 5301723147)) (node (lf 11437512784544503578646) (lf 909832137485139980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8929278100447367282850) (lf 945830694042075144) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 909830484191166524) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 1135026961187029016) (lf 1286173) (lf 1286173)) (node (lf 17248559293) (lf 860290894061338662) (lf 17248559293) (lf 17248559293)) (node (lf 2072811) (lf 738671708923527188) (lf 2072811) (lf 2072811)) (lf 3227987)) (node (node (lf 10773348921001831055364) (lf 9298113868637915480104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510223439) (lf 122610043551804) (lf 6510223439) (lf 6510223439)) (node (lf 16443547861) (lf 90166127886372) (lf 16443547861) (lf 16443547861)) (lf 13087801408))) (node (node (node (lf 10134560903) (lf 11677319192) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 9298276025712291807322) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555816989) (lf 6125057697579801018376) (lf 53332555816989) (lf 53332555816989)) (node (lf 1827007) (lf 891820483057057840) (lf 1827007) (lf 1827007))) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 1004400583371014164) (lf 33539064487979) (lf 33539064487979)) (node (lf 15369543845) (lf 7231790286609372577804) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 909834882237677636) (lf 3227943) (lf 3227943))) (node (node (lf 103914386137229) (lf 1116987276057837596) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 1099000915765919782) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 1098959680723877908) (lf 7584210991) (lf 7584210991)) (lf 3490145)) (node (node (lf 96218610196615) (lf 1080963977670688822) (lf 96218610196615) (lf 96218610196615)) (node (lf 8043744303020015894674) (lf 1044957722250641476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926621122665) (lf 1044925280483409956) (lf 70926621122665) (lf 70926621122665)) (lf 102265520603160)))) (node (node (node (node (lf 286739) (lf 1008913529384468508) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 1135023665873649748) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704470319253) (lf 122609640030288) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615723) (lf 7305757421183091310630) (lf 8389615723) (lf 8389615723))) (node (node (lf 5033271307) (lf 136349911810076) (lf 5033271307) (lf 5033271307)) (node (lf 16308986035) (lf 860290892048072712) (lf 16308986035) (lf 16308986035)) (node (lf 12987084341976450596896) (lf 909801896485978120) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17248952545) (lf 134148203872304) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838675991) (lf 123159932829786) (lf 5838675991) (lf 5838675991)) (node (lf 106115557187741) (lf 860280998322323492) (lf 106115557187741) (lf 106115557187741)) (node (lf 8121098345) (lf 1098955282677366796) (lf 8121098345) (lf 8121098345)) (node (lf 3391803) (lf 1044943972181082182) (lf 3391803) (lf 3391803))) (node (node (lf 1826971) (lf 9298086840443081441308) (lf 1826971) (lf 1826971)) (node (lf 7046995977) (lf 111063492804656) (lf 7046995977) (lf 7046995977)) (node (lf 7852679251) (lf 945837291111841812) (lf 7852679251) (lf 7852679251)) (lf 3506553))) (node (node (node (lf 1409359877) (lf 119859855065178) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 8265006138411358617658) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804250415303) (lf 127557845901416) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227619388) (lf 93464662769706) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1206980094170578948) (lf 12483657786) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1351829) (lf 1004384090159480844) (lf 1351829) (lf 1351829)) (node (lf 1990885) (lf 7748515291257270468616) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 1044932977064804402) (lf 3260685) (lf 3260685))) (node (node (lf 6107144219) (lf 1134999473395925016) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 118760074936356) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 1044912086343876620) (lf 7181262891) (lf 7181262891)) (node (lf 3375433) (lf 134154915053648) (lf 3375433) (lf 3375433))) (node (node (lf 123158188531868) (lf 837764099965665320) (lf 123158188531868) (lf 123158188531868)) (node (lf 1695823) (lf 122610043469874) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 747687703466000420) (lf 68727597867093) (lf 68727597867093)) (lf 11275624488))) (node (node (node (lf 13221666949) (lf 1008926174237950042) (lf 13221666949) (lf 13221666949)) (node (lf 11611234445) (lf 8265123242996786741326) (lf 11611234445) (lf 11611234445)) (node (lf 136354476007636) (lf 630578720796672008) (lf 136354476007636) (lf 136354476007636)) (node (lf 2105583) (lf 909824986230177840) (lf 2105583) (lf 2105583))) (node (node (lf 13892706443) (lf 123156980039726) (lf 13892706443) (lf 13892706443)) (node (lf 16577388711) (lf 122610043158540) (lf 16577388711) (lf 16577388711)) (node (lf 7047258149) (lf 1098953083654373384) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 103360267681852) (lf 3408159) (lf 3408159))) (node (node (lf 33537319477269) (lf 7084306414808068325404) (lf 33537319477269) (lf 33537319477269)) (node (lf 581699) (lf 1004411579695415334) (lf 581699) (lf 581699)) (node (lf 1974501) (lf 765693303735009300) (lf 1974501) (lf 1974501)) (lf 3473751)) (node (node (lf 95119098552453) (lf 9298275998224501112872) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728595) (lf 891820491177246788) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 846766895268331556) (lf 8121147447) (lf 8121147447)) (lf 14631067738))) (node (node (node (lf 13355835527) (lf 15033171992) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 12818571312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057749) (lf 738665111048454152) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067569) (lf 107758314094640) (lf 8658067569) (lf 8658067569))) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1004410478975811604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 666609716838957068) (lf 7047274567) (lf 7047274567)) (node (lf 3260715) (lf 107758314192964) (lf 3260715) (lf 3260715))) (node (node (lf 846764701413228684) (lf 6863008536317934354460) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127008023109831) (lf 1004410480452206634) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 846758099175309332) (lf 16175194319) (lf 16175194319)) (lf 3309923)) (node (node (lf 127005875364007) (lf 954865387127341114) (lf 127005875364007) (lf 127005875364007)) (node (lf 1744981) (lf 108864469598278) (lf 1744981) (lf 1744981)) (node (lf 1693423836756623464) (lf 118758262407204) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 756694358065217564)))) (node (node (node (node (lf 1204357) (lf 1135014318951071772) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 1080987067414872160) (lf 128104447402149) (lf 128104447402149)) (node (lf 134704470204565) (lf 127556167467088) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599019) (lf 8560136018197622521894) (lf 16980599019) (lf 16980599019))) (node (node (lf 5033517067) (lf 100066832859176) (lf 5033517067) (lf 5033517067)) (node (lf 1548467) (lf 1004411577682149384) (lf 1548467) (lf 1548467)) (node (lf 140752589668512) (lf 1044909887320358920) (lf 140752589668512) (lf 140752589668512)) (node (lf 3162371) (lf 1098993765584617520) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 131956428636256) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 1004400584444756004) (lf 16980091067) (lf 16980091067)) (node (lf 136905372803303) (lf 972880883000770572) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 9003056051943247773766) (lf 3375425) (lf 3375425))) (node (node (lf 1826959) (lf 8265123215508996046876) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 122609640030256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 1098959680724140052) (lf 16577896691) (lf 16577896691)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 864791194952532022) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 8265069188806141919290) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798002144061571222) (lf 127556167467100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599029) (lf 8560136020396645777450) (lf 16980599029) (lf 16980599029))) (node (node (lf 147336437276676) (lf 14362706006) (lf 147336437276676) (lf 147336437276676)) (node (lf 16443220133) (lf 105012756086796) (lf 16443220133) (lf 16443220133)) (node (lf 1990887) (lf 9002893888271801679880) (lf 1990887) (lf 1990887)) (node (lf 3227925) (lf 882808887232200764) (lf 3227925) (lf 3227925))) (node (node (lf 12550643867) (lf 136350985551896) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 1044940127917113380) (lf 1564859) (lf 1564859)) (node (lf 1925291) (lf 118756651794444) (lf 1925291) (lf 1925291)) (node (lf 3244363) (lf 1098997070428012626) (lf 3244363) (lf 3244363))) (node (node (lf 417827) (lf 1116987276863143976) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 1099000916571226162) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781798484) (lf 801730896981262372) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1409091))) (node (node (node (lf 2617319431) (lf 1135026965952036954) (lf 2617319431) (lf 2617319431)) (node (lf 846771849111306380) (lf 9298167936022699835476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 104576584825608357357895706) (lf 6936642379230459625480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 1044932977064558640) (lf 2056431) (lf 2056431))) (node (node (lf 927837190347636870) (lf 105565330604086) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 2039991) (lf 1044957718492545036) (lf 2039991) (lf 2039991)) (node (lf 1908965) (lf 9002956938666584981512) (lf 1908965) (lf 1908965)) (node (lf 3178789) (lf 1098997068951617596) (lf 3178789) (lf 3178789))) (node (node (lf 51131384569869) (lf 9297915703657241051164) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 945860936248999974) (lf 1630403) (lf 1630403)) (node (lf 1974445) (lf 882786895388868628) (lf 1974445) (lf 1974445)) (lf 3440987)) (node (node (lf 1368103) (lf 954858790057574446) (lf 1368103) (lf 1368103)) (node (lf 120410953392339) (lf 107764957970500) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130775) (lf 882795692287361060) (lf 16712130775) (lf 16712130775)) (lf 16107724912))) (node (node (node (lf 7305658333200028598407) (lf 92369446043676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446953) (lf 12818571356) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826911) (lf 747672308155727880) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 945864778902454320) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981044251920580612) (lf 117661569302606) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010609527555859234970) (lf 122605479264276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577798375) (lf 6936714439023520940044) (lf 16577798375) (lf 16577798375)) (node (lf 3244337) (lf 945863680062013508) (lf 3244337) (lf 3244337))) (node (node (lf 270351) (lf 7822257242551085383708) (lf 270351) (lf 270351)) (node (lf 963883583311200390) (lf 118760074985514) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911055) (lf 8560136008302017871892) (lf 16040911055) (lf 16040911055)) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 1135009372222488634) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135158341) (lf 108864469696582) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130793) (lf 9003056033251550101540) (lf 16712130793) (lf 16712130793)) (lf 878301993364799516)))) (node (node (node (node (lf 1204359) (lf 981877088682983464) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 1135039059036438640) (lf 11342749833) (lf 11342749833)) (node (lf 1098995421161226388) (lf 122610043732050) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315707) (lf 1044926379995037734) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624254603) (lf 116559507521576) (lf 13624254603) (lf 13624254603)) (node (lf 12685041813) (lf 1004418174752014344) (lf 12685041813) (lf 12685041813)) (node (lf 942181) (lf 7305757404690416893960) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 127550328897584) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 138555109113976) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557073053) (lf 891817740586237988) (lf 106115557073053) (lf 106115557073053)) (node (lf 136905372803241) (lf 972885281047347212) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 118760812544074) (lf 3506497) (lf 3506497))) (node (node (lf 4362346525) (lf 8855446047466539712540) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 14966030384) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 9002956945263654748180) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 864793393975787578) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 9298239979323086733370) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 136903762043093) (lf 1099005865245966440) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980549821) (lf 9002902914162754109482) (lf 16980549821) (lf 16980549821))) (node (node (lf 11611119757) (lf 16644407416) (lf 11611119757) (lf 11611119757)) (node (lf 1499191) (lf 882810539720867852) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 8560181037701221892104) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 891816085681651772) (lf 3375385) (lf 3375385))) (node (node (lf 12550627467) (lf 1008911876090232856) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601584) (lf 860280998456541222) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15772246187) (lf 738671705970737172) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 127557845188700) (lf 3359055) (lf 3359055))) (node (node (lf 1466531) (lf 9298023796645367906344) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 909832140706365500) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582645) (lf 909817289648767012) (lf 16980582645) (lf 16980582645)) (lf 12215148598))) (node (node (node (lf 2617434119) (lf 1135043456478969976) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122137102) (lf 8855446081551400173658) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1126021967331803290) (lf 7748299118475156291592) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023647) (lf 945859281344233520) (lf 2023647) (lf 2023647))) (node (node (lf 5570453523) (lf 105565599039546) (lf 5570453523) (lf 5570453523)) (node (lf 2040001) (lf 860280997248581652) (lf 2040001) (lf 2040001)) (node (lf 2007269) (lf 1098953083654471688) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 972886384317087812) (lf 3309861) (lf 3309861))) (node (node (lf 86322065875085) (lf 954857689472204828) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 105014501277734) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2072749) (lf 945837291111579668) (lf 2072749) (lf 2072749)) (lf 3375457)) (node (node (lf 88858040197222780681601030) (lf 1116988376643207214) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 133604958691475) (lf 122610043617348) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781943) (lf 8560181053094384680996) (lf 16577781943) (lf 16577781943)) (lf 89620666875928))) (node (node (node (lf 9740061028098481635332) (lf 102265050841116) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 860277697908342792) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 747672311108517896) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 1098987168514752560) (lf 8657838145) (lf 8657838145))) (node (node (lf 14295408787) (lf 136353267253326) (lf 14295408787) (lf 14295408787)) (node (lf 9224227823600260169882) (lf 122610043224084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 801717702841729036) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 1044953873959944260) (lf 3277107) (lf 3277107))) (node (node (lf 1319067) (lf 9297996768450533867548) (lf 1319067) (lf 1319067)) (node (lf 5436399685) (lf 1044940128319766570) (lf 5436399685) (lf 5436399685)) (node (lf 1974385) (lf 972885281584218132) (lf 1974385) (lf 1974385)) (lf 3277173)) (node (node (lf 26940786663461) (lf 981890283426496576) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132995510293) (lf 122609103142986) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114409) (lf 846767993437683750) (lf 16712114409) (lf 16712114409)) (lf 927831143905607708))))) (node (node (node (node (node (lf 286725) (lf 981874339434151964) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 1008919577772163150) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307530389) (lf 1044946177043005514) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712016089) (lf 1098969576328527910) (lf 16712016089) (lf 16712016089))) (node (node (lf 11275411588) (lf 119857237147676) (lf 11275411588) (lf 11275411588)) (node (lf 12550856883) (lf 105012487651336) (lf 12550856883) (lf 12550856883)) (node (lf 1843297) (lf 846751500763267080) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 14496170032) (lf 17249018097) (lf 17249018097))) (node (node (lf 954848892909928580) (lf 136353669906516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723839311901) (lf 1099000914557960212) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 118756651433996) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 945864778902536262) (lf 3506487) (lf 3506487))) (node (node (lf 1269911) (lf 9298023790048298139676) (lf 1269911) (lf 1269911)) (node (lf 7047012361) (lf 122608700391472) (lf 7047012361) (lf 7047012361)) (node (lf 17248952553) (lf 891794096254402580) (lf 17248952553) (lf 17248952553)) (lf 3424633))) (node (node (node (lf 7158066364012550996100) (lf 105564660326464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8855401025763917086774) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 1099000918718709842) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 909820588183650346) (lf 2072701) (lf 2072701))) (node (node (lf 13624500363) (lf 138549740404776) (lf 13624500363) (lf 13624500363)) (node (lf 1548453) (lf 1044909887320743944) (lf 1548453) (lf 1548453)) (node (lf 106994141370981130044981282) (lf 9002857859474782650376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 882803388868755506) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1008892084880637976) (lf 1269787) (lf 1269787)) (node (lf 9298023808194401632412) (lf 122606553006116) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1117024664621465768) (lf 9002920912068589207564) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3293509) (lf 1098993765584617552) (lf 3293509) (lf 3293509))) (node (node (lf 12953329821) (lf 9298275991627431346204) (lf 12953329821) (lf 12953329821)) (node (lf 1663117) (lf 1004411580500721714) (lf 1663117) (lf 1663117)) (node (lf 9224480056519836713138) (lf 1098959680724238356) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1597464))) (node (node (node (lf 10000375941) (lf 1135009371618508858) (lf 10000375941) (lf 10000375941)) (node (lf 11611234469) (lf 9298167925027583557696) (lf 11611234469) (lf 11611234469)) (node (lf 1117015867454570708) (lf 6936606350433440595976) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 115457138689183988937637950) (lf 1044928579018391594) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301723143) (lf 113261375242286) (lf 5301723143) (lf 5301723143)) (node (lf 11437512784544503480342) (lf 105012756348940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1876069) (lf 118756383260680) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 909830484996472892) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 1135030259721961496) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559265) (lf 1004406082137194534) (lf 17248559265) (lf 17248559265)) (node (lf 16980467885) (lf 9002749779680795328532) (lf 16980467885) (lf 16980467885)) (lf 3277139)) (node (node (lf 10773348921001831055364) (lf 8043744278822639026216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7583965263) (lf 122608163717180) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618513108) (lf 1044925280483147812) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 13825761358))) (node (node (node (lf 11208302727) (lf 12885426200) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 9298240000213807661152) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 738665108900970504) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 107757508788272) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 846758098034458644) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 666609716033650700) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 972888583340376132) (lf 3162411) (lf 3162411))) (node (node (lf 6936696433977169445004) (lf 1135001674567352348) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5839118407) (lf 105014769352746) (lf 5839118407) (lf 5839118407)) (node (lf 7449731119) (lf 8560090972305744085012) (lf 7449731119) (lf 7449731119)) (lf 3514795)) (node (node (lf 127005338443943) (lf 1116992774689718326) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929188018558074372242) (lf 1098986074036666436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515496) (lf 1098968476817162276) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107214866432024)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116982328255512604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 1008923975818674262) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704738771141) (lf 14967046224) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615707) (lf 846767994779959334) (lf 8389615707) (lf 8389615707))) (node (node (lf 2885804043) (lf 138548935098396) (lf 2885804043) (lf 2885804043)) (node (lf 16308920467) (lf 882810539452432392) (lf 16308920467) (lf 16308920467)) (node (lf 141302345441441) (lf 74772159791112) (lf 141302345441441) (lf 141302345441441)) (node (lf 17248952513) (lf 118761349333040) (lf 17248952513) (lf 17248952513))) (node (node (lf 5838921751) (lf 131956025983066) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472891) (lf 105014366699556) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642281) (lf 8560090967907697573900) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 1098987168514834502) (lf 3522875) (lf 3522875))) (node (node (lf 1237135) (lf 8043735265026314502172) (lf 1237135) (lf 1237135)) (node (lf 7047094281) (lf 12818448432) (lf 7047094281) (lf 7047094281)) (node (lf 7852679219) (lf 118757188567060) (lf 7852679219) (lf 7852679219)) (lf 3539321))) (node (node (node (lf 2483101701) (lf 136350985904248) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 8855301948771138011194) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311441649815) (lf 127558315868264) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 1098971775351783466) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 147335430619140) (lf 12886310976) (lf 147335430619140) (lf 147335430619140)) (node (lf 2007205) (lf 860277698176778252) (lf 2007205) (lf 2007205)) (node (lf 1876163) (lf 972885280778911752) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 7305793462074738245692) (lf 3293453) (lf 3293453))) (node (node (lf 6107127819) (lf 95669054717976) (lf 6107127819) (lf 6107127819)) (node (lf 516151) (lf 122610043355172) (lf 516151) (lf 516151)) (node (lf 1958123) (lf 1098955282677628940) (lf 1958123) (lf 1958123)) (node (lf 3424585) (lf 127550328897616) (lf 3424585) (lf 3424585))) (node (node (lf 303139) (lf 864785697729937448) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 105015306584114) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329300565) (lf 972868789983297572) (lf 68727329300565) (lf 68727329300565)) (lf 13087604776))) (node (node (node (lf 13221798021) (lf 1008926176385433690) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 9150566958536455831630) (lf 12684992677) (lf 12684992677)) (node (lf 1794139) (lf 8559919828922833928200) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 97861903990832) (lf 2105567) (lf 2105567))) (node (node (lf 11745222791) (lf 131953073193006) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 105012756447244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564549) (lf 972892977360420872) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 1044938474622943292) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 7822176177757792567324) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 909832139229970470) (lf 614467) (lf 614467)) (node (lf 16175112365) (lf 8560054943508725055508) (lf 16175112365) (lf 16175112365)) (lf 3490135)) (node (node (lf 11342749829) (lf 819750801236213806) (lf 11342749829) (lf 11342749829)) (node (lf 50033618231379) (lf 1004411581708681284) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 972880884611383332) (lf 7986667575) (lf 7986667575)) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 16107044888) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622121) (lf 107764958093380) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555767837) (lf 972867688592605192) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 1044942872669356080) (lf 8658067553) (lf 8658067553))) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1004411578487455764) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274535) (lf 8559955859918876213260) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 1044942872669454404) (lf 3309867) (lf 3309867))) (node (node (lf 846763051944411276) (lf 7084369465202851627036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 118211393151111) (lf 891817740988891178) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 7748479269057321205780) (lf 16175194287) (lf 16175194287)) (lf 3342691)) (node (node (lf 127005875298439) (lf 1008908582655885370) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132995625029) (lf 122608834707526) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756607080) (lf 1044953871812460580) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 94568940011548)))) (node (node (node (node (lf 1335429) (lf 94569275613224) (lf 1335429) (lf 1335429)) (node (lf 11342766217) (lf 1117015864433901664) (lf 11342766217) (lf 11342766217)) (node (lf 1098997070630109380) (lf 127558314950736) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980599003) (lf 972885282792177702) (lf 16980599003) (lf 16980599003))) (node (node (lf 9597722763) (lf 102265856147496) (lf 9597722763) (lf 9597722763)) (node (lf 1466533) (lf 909832137216704520) (lf 1466533) (lf 1466533)) (node (lf 1153045214564909216) (lf 1098953083654111240) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 14496268336) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (node (lf 12953559213) (lf 860290893927120932) (lf 12953559213) (lf 12953559213)) (node (lf 132506789404841) (lf 846753701934104588) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 118760812445770) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 8855419025868775440412) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 14497079344) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 972892978165727252) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 981884785264377910) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431499) (lf 9298113878533520130106) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798002144061472918) (lf 127558314950748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598973) (lf 882798990822244394) (lf 16980598973) (lf 16980598973))) (node (node (lf 95118293049483) (lf 14631141466) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443220117) (lf 122604942131212) (lf 16443220117) (lf 16443220117)) (node (lf 1892547) (lf 891787498379329544) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 8560172059089269456956) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 864793387331960856) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 1044957720103157796) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 1044912086343974924) (lf 16040943787) (lf 16040943787)) (node (lf 3260747) (lf 1044950569250947154) (lf 3260747) (lf 3260747))) (node (node (lf 1351843) (lf 1135001675372658728) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929432590) (lf 882810542942093372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 846766893926055972) (lf 139104664576213) (lf 139104664576213)) (lf 1597612))) (node (node (node (lf 4764803079) (lf 1135030262339436640) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 8265123247394833252438) (lf 1433647) (lf 1433647)) (node (lf 1126021967331868874) (lf 7231790284410349322248) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056415) (lf 891816085010481200) (lf 2056415) (lf 2056415))) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (node (lf 16711688375) (lf 860277698713649172) (lf 16711688375) (lf 16711688375)) (node (lf 16443580645) (lf 1044953869933412360) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 1044938474623041596) (lf 3195173) (lf 3195173))) (node (node (lf 85835946946058649289785356) (lf 783720903631814684) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 1004418176765280294) (lf 1663171) (lf 1663171)) (node (lf 2072805) (lf 891794094777827348) (lf 2072805) (lf 2072805)) (lf 3490139)) (node (node (lf 30239724216359) (lf 963865989312331822) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092925651) (lf 122608700489796) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 972885282657959972) (lf 16577880279) (lf 16577880279)) (lf 16644595832))) (node (node (node (lf 1122313) (lf 11544002588) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430824) (lf 127558314950719) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 794719) (lf 6936723444023752441864) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 118760543928368) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182981046450943836164) (lf 119860592590926) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029098) (lf 945860935041040404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257863) (lf 747674507178983436) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 8560235113882099269700) (lf 3162419) (lf 3162419))) (node (node (lf 221207) (lf 8264979100320919928860) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 122610043404330) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 7305793440084505690132) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 8486322021408760414342) (lf 927847087897952320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734814781461) (lf 122608834805830) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130777) (lf 765703199339659302) (lf 16712130777) (lf 16712130777)) (lf 837759151358033948)))) (node (node (node (node (lf 1335431) (lf 981891932425502760) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 9297996778346138517550) (lf 15637749925) (lf 15637749925)) (node (lf 1098997070629994644) (lf 115461539463250) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16846250203) (lf 118758396624934) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476787339) (lf 117659019165736) (lf 11476787339) (lf 11476787339)) (node (lf 16443220147) (lf 118760074706952) (lf 16443220147) (lf 16443220147)) (node (lf 876647) (lf 846751502105542664) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 134148203970608) (lf 3285391) (lf 3285391))) (node (node (lf 1261025489527685140) (lf 783712100156669976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 139101174472861) (lf 1004411579561197604) (lf 139101174472861) (lf 139101174472861)) (node (lf 1117024664621465828) (lf 882782498953134092) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522881) (lf 9003056054142271029322) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 9150593952646429409308) (lf 6509830173) (lf 6509830173)) (node (lf 129206509461643) (lf 127556167467056) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880243) (lf 118757188665364) (lf 16577880243) (lf 16577880243)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 963877535123947578) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 9298276008120105762874) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136904298930391) (lf 1099005867393450088) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153060609606975676) (lf 118758664962090) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 774704907278172292) (lf 16912842876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 30239992635415) (lf 1004410478438940684) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925283) (lf 9002902895471056437256) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 891816086486958140) (lf 3424537) (lf 3424537))) (node (node (lf 14698111115) (lf 1135012667535654936) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 105014500917286) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980517099) (lf 6936714443421567451156) (lf 16980517099) (lf 16980517099)) (node (lf 3440975) (lf 134154915053660) (lf 3440975) (lf 3440975))) (node (node (lf 1351717) (lf 8043708250025619996712) (lf 1351717) (lf 1351717)) (node (lf 1071978770998050958) (lf 122608163618876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114389) (lf 90165322580004) (lf 16712114389) (lf 16712114389)) (lf 13087719478))) (node (node (node (lf 4764917767) (lf 10469212184) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 9150593986731289870426) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956382669815962) (lf 666607517815701512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 118759872757808) (lf 2023615) (lf 2023615))) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (node (lf 2039977) (lf 1004396185324437524) (lf 2039977) (lf 2039977)) (node (lf 1876165) (lf 9003056017858387312648) (lf 1876165) (lf 1876165)) (node (lf 3326245) (lf 891820484533469252) (lf 3326245) (lf 3326245))) (node (node (lf 103914386186381) (lf 981879287236476956) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369674949) (lf 122606687322150) (lf 15369674949) (lf 15369674949)) (node (lf 1135039063198040236) (lf 118757188304916) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3408225)) (node (node (lf 88859811120685952419553314) (lf 864791195556511798) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 133605361377491) (lf 107764958068804) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 9002902910864219226148) (lf 16577650871) (lf 16577650871)) (lf 107212852920344))) (node (node (node (lf 92368171745412) (lf 105563585773596) (lf 92368171745412) (lf 92368171745412)) (node (lf 32439284424723) (lf 1004392885984198664) (lf 32439284424723) (lf 32439284424723)) (node (lf 1843423) (lf 8560036922513145774088) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 111056043720752) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537312389) (lf 138552290541646) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 105013293318164) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 846753699786522636) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 1098997069488488516) (lf 3309875) (lf 3309875))) (node (node (lf 1319063) (lf 7822284264148849655836) (lf 1319063) (lf 1319063)) (node (lf 7047012421) (lf 105015306240048) (lf 7047012421) (lf 7047012421)) (node (lf 62129454063665) (lf 882786896999645204) (lf 62129454063665) (lf 62129454063665)) (lf 3309941)) (node (node (lf 22542605918217) (lf 1008911881190768704) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045589) (lf 1004418179181199434) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114393) (lf 891803990382477350) (lf 16712114393) (lf 16712114393)) (lf 927848736091652124))))))
set_option maxRecDepth 524288 in
private def p25592 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd63c186f48d571e0c35546f38f261bca253c791094d1a563c886948e871e443a146478f46191a3b6c7a10c8d1dae3ce8646894f1dac25346d38ede129a368c76d094d05ee368817a8d9f1b4c0bd46cb8d9e05ea352c6cb02f5003e352800e8d431a84007469d8d3a003a34dc69b001d1a6634c800e8d2b1a5400742eb865a0baa176c32d05d9114e23c8452884f11ec213442988f610a21dbc47d076d0e5e1a7839687a70d441e9501588ee12227fdc1a51ff53fce10a8ff29fdb0cd47f6436386a60d8a7f1c2131fc53f5e0dc8fd69f9f0cd47e74fdf86b23f7a7c7c67d1f1d3ee62968fb89f3f16947cf4f7d86963df27cac4811f293dae19c8f6aa02713647ab4f5f866a3d7a133c33904cd09b619c826c878712141e1423b837608ea11fc1bb047d08f60dd823c88af120422b43a186ae0e821dec48507790eee24283ba878312141e042cf866e0b3a17ec33505f90bde19a82f685eb0cd417a41f7837207da0f9c1b903e507e60dc81f8848306ec12043eb86b20faa1f2c35907c907c60dc81f086f30d541bc4439890610e221bc483086d10d62418434861b0cd41864293837a0a4a121c1bb04850dee1aa837a86ef0d541bb437386aa0dca1bac35506e90fa61ac83e88863120c2184433890610ca22fc48108bd116e240845a88b3120422c445d89021172249c47f0925124623f8490892b11fc24a500186aa40027f2c4e11fc90f8e1ac83e29f8b06ec7e2431f834e0c7a7bac4831ee93d860dc8f60a02315bc2c4500f823e40363b086bf8f121afa134c1f103ee13f413446cd8d9a05ea805c7070e9f1d9c3a747058f121c12804c23105e9401e0d38348a00b1ae43bf50038a7e152c262500180e6140c1bd4fff837a186430982929ffb033c06580269ff711dc33e84889ff33584730814f1a11365e6cb83f907ea35f26cbcd9708023bca7fbc6170c7d0f9e1ac83e69feb12a40e94ff3836e13e47ce801103ed3bd61fc8ef49fe310041fc8ef69fdf135429246c98e421b227f6c61905ed123623b848c86c701141b14feb89f214927f4c56b0ad213127f3c7610f0f1e243c34fb588ee067c2378488988f311c620cfb502a605546204fb598be053c6264f3989f21482623cc55188e05446514f0389ca3ed24f9cda71e060fdc79c43e78b4a0f9a4b2c9f312c902de09980b702cd3a567388d6507ee3a521f3c0eb07cd27ce501830113e53f96024825103a50be619a82f89fc7010c7f0c06700fd3f7e07283e89fbb0064010807e9fb7007403f4fd9890611fc2234fd780ce07da1f1c48109060f8a7eac50109fa199a7e9c23105ed0a0e0da82829fa30d6407283e69f9f186417c4fcd86b20f9a7e5c35509ee0dda7e4c1b909f207ca17dc33505f53f1e09a816c9f8b14f4053824084d70ce41354fc39126226413988a29f83099c7dfc5770ae613127dec1b3011608ba7ddcfbb1dfa0e1c76e4fbb871a0e04789491192222234235891c9eb70d3c2968f5b1f7306cc04a822e8e4f1d6c39346b98eb61ae27dbc34b02a23df47c687290d771c4c35d4fb5809e074a668ccd107fe0fcc66a4cd199a20fe466e4fb3896612d43124f4f8a063d3a7d8c69109293ebe34881ab06910c7e18f868506913eb6338833e9f571b9c36a4fa98dee1aca7d3c6150cfe199a7d2c355090a120c1bd44978d22125a301c5f50c06199a7d1c09504591bde3c886f69f4309c413a88c4892f11fc0d584969f3f03ac1f542c5865e0b127cec4db03a53e3e1958f8e8de31e7c37846c58f321b1230ac6150c2613127cdcdbf1c0207fc64741d3836e074a0fac1b903e93d3e0dc8f4e9f33135c2fe85209f2f15941388582877f121406983be9f2b186c1ed845a9f271c743b2c7670ec93e461978f8f834a0d0a0b8c3350c4215a4333416f82de05f40b84f8d8802036407b41c7899a071a7c5c0a3097212dc25982430272009a353c6d70f261a9a7c4c7490f3e1af27c3c20d03893e1610581c4839306bc01a81c89f0706bc0e44f8182c602fa34fc69f0efa16d2399c7330f221c8a7bfc01b002602027bec4cf007610041ae4f7b8b0e16143334f7987f2036c07b4f7789a207227bac5df023210d27b9c19f02f61224365879f0eb93dc607b86b78db617e63b886b68be317c42fc86669edf04342e581230bda3db636087670f193dae2b7826a9ed30cbc08585cd058e17b47b3c7030f3e1e12043c09b017d0216043801101093d9623f84969ec717cc30086669ec313e410c82cb00de07da7afc62105ed037e07080df032d0efe2bc83be9ebb0ce41344747890a15e41e1472b890a0efa34bc7910e65001e34b872a8003001c00084ef03c11cd600380050e691b9e3c886e68e8b1a7c3a3473585ca163c14246fd8d3e1bf237cc7350f061d12371c6e30f261be27adc3950d461bba39cc7930dc5099619c82648d471a8c39c4f598dc61e4c3744f5788223d52370c7910dc13d561a983629ea71bec375c7830dd504560898117004d044608a8111004d0d2619983489ea313542c44f4f80e607da186c30d034e0d223cac70b0f3e1e521a0c32b06813d360c0818902d93d2e1bf838d197507160d781c49e9306e425a829103f13d1e3288649026a0be2670c7c50faa09cc3dd4c5184e62342621cc4318a200ac0178ce098a3310c62880351881310e01680330072310a7a2c1a5067d) (q (ReplayFast.packedGroup 6 0x445c2da50e1a21e2cfc5848039224a2a0436e86b9222203da540ca81167e2c2487090d0a24b2cfc5848039224a2d2426991290dba3e0a894cb3f1612134c01c91278e4e0d72892c4e306c6103c5ac511182a6444288bc627222d448e0a28627064d448638386c1023d447e36e911d8d5e02ca88dc6db0ede16c288cc5e305c1445e0a28335066605440a98ab1168a094c1935115875205a2889c5990b8d44461558b44a213163c8848b40a21f036c06c8b551682443619a8337221703ac2d28292a2130cd419b858b0b1a0a4c0758b54a02701348095107967e2c247c184d1220b0ac45b151038382440687e80aea1f30cd419c90f889cb013c2728f54967f0a5c5a082a7168a2cfc19a90ff167a0b9445650ff866a0ce48224b3f83963f9459f82ad15b62ac419a818303160ccc1538297168a059c5a0814f21fe25cc1728247167943fe5a281cb066a0ce41238b3d05ca252c1378968a1fb1aac36c506f809a41ba876d0ed038943ee26c8f54a1f3026c11d46b781ea1adc0e350f7807203d435b81c49fa310ac7e850f5885613dc1bc50f38b2603741e850f189c6103c1b1506f89c641ba877cf8321db16cc875c76f0db543a620a90e7809a3d52872c4e306c5438e2c785b2a1c3082459f500ba01610a286fc4d906c543762cc8fdea1b70cdc19c806703e1436619686110ed5435e3818714a0bb12d41bb905ca1ab06ec0dc8266a0bb0f8421c45a38b464172869c6110c6141ee0138ffd20f5434601c81c0846b3d74135823503ce1312867c64b086d43363468f64a197060439546a78d4e0712864c1410c46116a7d6c66f1f59431e341849485d704ac30882ea8f2706ac3c950c58bba0b3a861c31d069143062e7810f058d0c3613590310c9a0c3285fc10d0b96109a85ec27d0b520aea3cdc3050f3542ee3b087630f0e1dd42f686450b011c2624690b70e121da285cc46b08d2295285bc10b0b9a0b1a85acd1902a235d2675c15302aa33aa4b3d0b5142611944b350b588c611c44af50b3823210e2858c463125542be0d18122a15b172c2f450a9821642a2855c045010542a633a900d83464032853c2190a49429609a831302cd428e09a82fa91fb24641e388fc9ea3192430e86211ea21312850c57901a60f02840c10f2101427e04d85298a6a08fa293c527095214a20f5c0cf03d609aa84ec03f017d426e1ea8434a13301540f150838af2420a84bc265031e0b3a84ac53b0481424e3078630a123048c3608706a11f0104040508d826203ec0b4508b88da068c7d6d0151f5a18ba844c3eb0839421e7fe826aa10b0d641ab8458a107034c13550818b9e0b1283fc3bf1f8a3f0281ac39d027e1172364c3990d911cfe81a873e8d931924326845d03121caa0adc6c902b51e6e09586110f36056a83ec047017d41ee1198f5ca0f3062422e50778a0601cc1bc4fc181a63f0283ac04109ae41ba82fc33520bd41ce7d69014a0e31afc38c8342a0df10547aa506d826e05b2835c74b0ec141a66658c6d040231e2833c683204541962cf85e085db04ac1764133826204cc01342ed860a0bb2831c10b024541862eb8666a0bf187417c905d8b3e199a82dc1a720b31a3c1a450578c9a09aa3b2c71d0eca123282ac0690101414e31082faa0a31a5436a8f82a09f0c1c3388340891711c4337848aa09b08c4324864d05f60624815504b8caa0bea824c12b05db184417650478d1a1252822c5350479410e2718f54a0831a34811503f8ce240ea81ec68f0b1140ee1a090398c621dc438b50378eda40d63a58428a01b12348068122a06701dc0ea8224a0630994135857304813f4e19f8fd3024540be311845ea05b153c262502b84623d723cdc6310d931b243cd5029874e1caa813c4f903e940960868122a04706a424a5021826e117280fc3f91dd140763078454a0370504311845ca03305446b1501789ae1492390c67d0e4140262b18367076d1de63bc848c9fa71b0438e47798eca1de27e0c5791eb93ede2b3825c9f63136427b85249f5b1dc43af4fa3840e371a7c8c06300ca065a7c6c4d50a413e160bd86469f03135479c4f779b72133c6e44f738cde3d6e23890149e8b0fd46aa47a38ade099a3d0c4771ee509a60dc82688f3f0ce47e044898cea12223cec33520111e6604a8f5a8f2f0ce47e9479388fe3ec2195c32b1f591e4601d8fb68f1314b47d1478380723dda3bec4d11f05071e0d781c68eef19f47c84767807e3e023adc03b1f191d5e2668f84850306d414041c1835e07021a1c32b068508ae0d9822a845f06cc117422d836608b2245c47709150b1e19782c683c706c40f141df8362077a0f0c1b103c107760d881dc84bb0cc412e4395869e0e520e1c1af038508a60d98228850b06d4142472186563d1219fc32b067d0cf6195833c86bb0d2c1ae43d186a20f421b5c34d06d5115623c84548d9f1c84367471f8e421c7a387c7210e1d1c2639087088d871c84361417b8ece05ea363c7670d8d1c4e3b387568d831d9c360400f8e26003a36fc7130dbd1ac638986b08e031c4c38046a18eb61a82357c75b0d5d1dd63bb87748e831ddc3a047318eee1cc23a5c7890e951cbe3c4872e8ee31e643cb47538f321d4a386c7990e191dae3cf876a8d4b1e7c35247498f3e1d2239ec79f0e791c2e3cf870a8e071e7c381476f8ee21df2388c7710e21) (ReplayFast.packedGroup 6 0x2c8249ccb130306062c077816b15ed1c0614287010da50ca611d833506520ccc15f817b0e3a24dc49c8677068527d618389f495ef2c5c11d833506722a2458682e5161e096457b8968811f024458c8b1317b20cd419982a905562b5c59c80d90076163c5f68c0b0efe1ae407b8145011e0c9a605c4cf00760cd419985b50c4e0c9c0a28bf981ee17e4392835c97db094c557408f9672163c267803b0c4e01662da91270efd003e0d8808f00b2003a5ecc2a905562b5c2008b3897ab03940834bcd87f62cc25b7c4bb0b8d2ca622883d28df3077c25082828123024414b86f905362ce257bc15316611be60488297155e1be4563ca8916191be6048829716322abc5638335066e0a4c06b910d16520fd42c686f8958f443459483f50b1a12ec5638b0d15ee1be259fc6950d651be61d38b3116420254296845107a61be41cb4af7a2660a6456b4245848a43e2560c6e103c12a162d9900501ed024604884d309a22a12048c09105322b0411d8af716de2f3459f81fd173d2cfe01e8b3e979b0a6c61e4b6f96de178c01e910d04762f342008f7d0e521c9436f876f038a16cc0fe858d17252f3601e910d04762f341ae87290dbe0a6c0e281fd17412f361fb8c1b0bf630925b7d10d16de0fdc200829b18492b1601e8ac496df0cdc19982e1007a2dba5b9c1ff03892dbe0fd8ac495ef443457b829b160a0fd4570803d047607f45624b5d81ae44d259fc1c50dba1c9c7be4b1d84462c2619b833314df181c170409185322b04886823b14de2f645758039150a02440e28af383fa2e12048c58d07f2036c1a8823b03620ca436a86dd0db61d0c35c876f07a20f4c7bc80f50b6616d42e5810d0c1e11ac096819b0cd617b47b7878d00aa1c4c0bd869501221152563c3350672443a562cac503892b0614c8ac1158e0e245794ac7958200f411d8201038e4434563838918152b1e36e872707ee0d72562d1270db92b0611d820103862af436a86e115822a3c01f8a8916d62e1411d84ef040209640f0805301012b0636a86e1157a08ec277820100aa07845448aa596d62a5e12c8b8495130cd419c8535221d2a1614d8be695030234228839684772b041d48ac1227a2a0458483a304762b14563423b954a2a2411d84cd15020cdc19c8a8521b6019c0fd81f9038a12cc36e86af152e442411d8a8116122dbc1c18b72952f2a9419a83390486022604480ae950b198c89e8651158216241d18aa5151208ec2668a8116120cd419c8a97041a071436e86af221202bc54280891fe92a1611d8a8116122dbc1c38a84958308ec5408b09158208ec5408b0907120dfc5f64aa5950208ec544803d16122a94560cbcd07062f52552ca8104762a2401a8b0907522b041c18ac6951b2e241c18b8e847708ec544913d007a00d45f183a915a508ee5408a8d21b607ec89e8b0917f22a240e0823b15a60ea45f1837d182908ee89e823b16fa022c5448035220108ee540833706722a3403381f9096644f486d81fb15120cd411d8243049a0224569803522052a3689e8aa5227a2a045848a8d17f12ac61d48b8495132a24558821115012ac689e8b3515022c2458e838316492a5e0c9866307822a4c5438a99167e2a5a544d12b227a2a0458490db15122cd458e838714f92a26544833506722a0419b81f3096607c400d8243227a2df455890db150a155489c8b6695132a0486d913d16122a245fc8aa5151b0e1460a4a89a28e2a045588b5d21b62c242aa824f22922a4c5478a89151a0e8c8a25149866a060c0c5913916fe2e0c55a82e502da2e6c0aa887ca28f2a041288ab0a28b0b9454c8a97075e1e6289cc3390666083c7e1512ba27a2a04584913922562cd41bf8b1ca27344e454051438b323f328a0c4d7081e3d5289fc335067244ba89eca81066e0ce410c8fc8a2732c2489c8a81161244ee1c0838b17d944e6549837d153144de2fd851ea26b036c19a8337221a0a4c2cd8c24a267036406d8b13221a2ca2898c08b011a2dac8838bd0a25f09547fac53504852ac619b833903e2004419b83391fea07ca11dc335066e0ce411e8ab1047544b612390fea257084c86d5129a25213342658b18a2532f8c2698b34a24b037434a51179eda047a888c7250b1e1dbc2d94b5d866a0cdc19c81f103e600745ae510f8136090a884c08b015d441e19a8339220b14f40538242a1c300bc0e34b638a5a0e525aec4b505252d2632883370cbe0ccc5a44b4f88fa03240bd4b4985c216fc30446b781b21ada562c6630ca216240c983c115a62b045628ab5167f0ebc2bf88fa96130cdc19c8adb8a0601cc0fc4ab18966006c0fc4a8196ba2d2459f8b09150200d41d48ab095032d745a483a907462ac45a7808d22022a048838ada96bb2d745408adb16c60fec8824b63967e2c245acc03d09a62cf61ae87290dbe3e0a540d0e115022d8c1ff8b5c950343841f6910f167e2c2401c86590ca2060c0c58b3d16ba0ff45a484e306c62a0436e86b901e60544237846915620e9422e849512852d562158b4580d20de259ecb3d16b12d0604680b2967b0aac5a2829b1682438407883ed167e2c2419b83330bfe0b840fd90d10db61c445ae83fd07e62d245aa84e30b32171c313830905ca2cf42ae90fea1c32d7459f8b09035e43845b1878321c22d8c8848b3f1612134488780390dba1b6c35c876f01ee))) (q (ReplayFast.packedGroup 6 0x11b42ae899a8297003c0a58b0105722bc2194c03504962aac56f42b9811a0fb415c8743055e2b64266803503921b74357872701660d740aa8aed15d2102414f8af9029a2b9215cc6d503920abc56c41c9899a07220a6c4510299052e206841507da003c0a582b916362ccc5958b23099600dc1ae84510e461d0c0a682a51629052e00783ed082a104c5ee8035099a0d7426687290dbe0ca2007c00f128a30bc23f84830b7e112a063c58d12863de2007c00f17ca0ea40078be5185e250461b8ad508fe06140c6848508222c0c0b48151182e22041e28888818b1d1434e400f987e003c1f680c6801f003c01d803d16060ab459b400f987e133c1ae87250ede003c2c680c50b6503ce0d18675202a3f9c2f640c588fe120c2f18b68801f031461f84cf06ba1c943b787230dee1ca40798a77090611d42408c2306b23e7c5d9800f16063ea4617400f8b1e1aec267834b0eb603642da85b3033604b42c88285050611ac229830502161d543ac87050e1e1b3c85b800f2091031661f84cf06ba1c943b787290d761c8c37b834b01e629dc24184811ede308c1ac8f9f176606d42c78c37185e3ea4581875b01b216cc0cd814b0506031423885b4818b11fc24184750902121452b8a4d021e42fc062874b0d953ea62038b129f4b163c2da4f7d821a068c337900f20293dbe61f84cf06ba1c8c3a1858d07a6036c581814d05322eca624c7250ede30f623f8483184b16cc2f1844a982b01a47d240c788020fd40638b0298170f941f18bed802a12b47aa4bd988122c5a5e6c5ff1fb12f2e241848516192ef62058b12975f100c1b14a7588fe12044c98a5308ca2952212c481090a108e053853d07410ed601d8a751ef90ece2128423076a0ecc7c24b79803602fa4a2cc2f128311fc2418444818f2c4c61140c5818a031c34a40f381e630dc23f8481128a24940c2818d12820ac40b54941855603ce0798b03187e30dc23f8481128a249408182a916262f2c611862907e22502079cc3f186e11fc2408945124a05140c2818d01de0ffc0b58295054e0c645d98b3701b2163c01c84d101e61acc2fc86b90dee1b6c3bf8283038a16cc15e81fb2231251e24184811585251661b86570c9e25145bc863e928b189c14a863d05520a9c5d98c3f16062cdc06c858f07fe134401c80f5128740142da4925924a251c4a184711289251e232846b128d2de623f84830b8616f42238c2e96d3112c6174a7594ea1ca259ecac308391a6e355869a967319843278588966330bc550838f181d2c8607283ea9627120c2408b12962f16641f14b1381ca0f92561c3591f3d2ace561900115652c3603483748c6719bc3194b058b96043433b83430e321afc3a58787024610a41c385ec95ff264c57bc463131d2bce311814105f524de1838305126d2b8e338860f207516462c8861105092b7623b846d0b5a12247f385e895af0c547e74925924a42c44934acf81b2163c07a8fa905092b1e1718240957701840f04ab98c0e1492557c4a307a51ab607b85f90d592aae296808b072e1cec35880ae954b18a44c94a97829e3dc47c14a89859207da34cc7390d3129d635d80f494730f442d984210bc611224eac5df216525f601a802f1891127611b813d05e908be01c82e501b208bc37686e70dfa1b54142849d1f051b960f082790dea1b9237cc03d09a60d72115c259172d024e002822b0df2024a4b5c08f0bd11be61f68b588457024c1f6800501222e8c55e8aeb0456036411d825305562f9c2c78af312f908ae5d1823b15d61be406c8039176e25ac7c1849b093a2a245b582e521a20a140eb86fb0dd608aa4b5cbb717462bac06c803912d51be611d8af300721be45db81c101b225ae1f686dd0d7203dc0a98bde8df300e406c823b12d6077a049c0931472275457546e389a2163c0e282830dee1b520efc6f90daa071424e849905061b8c0ef46f98dc21bdc37c49d593aa29d41ff8bde92d725ac55249d5957a2a5c55e82530672275254bc96b16d62a5c11d497d807213444be81c494eb0aac5f34a39812600145ac8a3907fa29d251ccb5914722bfa53ac3fb05562c1251cc401055630e24bec33506661b7436d86b90ede03dc89185b492d7092487c414d81ba0532323c4d3065300f47c1414d8b260f4a049c00501262edc0a68aba85032d3c323414d807a134c0a686d515122da4373823b03622e0c12c8789074e2ef20a6c23b038a07f45c14093800a02440498abd15722aac01e84d31f061b7435c80d9029a03dc1fe8ace829b054c5674093800a02440498ba315d608ec19a818303160ce45448b6b17be05ac1728153152e25a2049c2bb01262b8c0a6828107fa2eba140cae30476060c0c58339175e05ac0a9896b04b22dfa0a6c03d09a63e0c36e872714720d72049c03d09a63e0c36a86f70dce2d64049814d15122b720a6c2e5029a08ac11484a304b7002c142414d92fa08ea049c03d09a63e0c36d87110daa1bdc373823b01b20ff451c82e505020a14251858b045608bc12c825b012613740a685ff172d05362e38627061203c40a68a75065128e654483fd16f125f612c8ae0927300f459e408f8e3e1e3a002c09116322abc047800480b328e451d846512f90016589893915ae2b1c1588b39179a163c2678b1715ee001402c862916612bde172858f050a1bec3758fb9074e) (q (ReplayFast.packedGroup 6 0x295e52b898f162e101456c4a57890612041ac8f9f0652295c53583ed08020f941f18bed0ef529ae0448a83041a438436d876f15b2163c2668c3c94af141c3688fa915b11dee241848514ed1d161f6850992822b62275c59305060f4486085cf201513a606d80d909d22a542d283288493120c2428b4681132f2c1248089055e2c7a044cbcb09d62eec0448ab3149e0ea45e744eb85560922044cbcb0492142425a8507099a02242748039152e0fb458b8a9507ee2d5c5e744e98906120406b80db07d62a52124c509096e263c2748bcb049113a624184810b1a163c54a8f9f065109265a88b1f035e2d34033898f0992142425c84b7096a12cc150850709d21d1401586d109d62acc020870f155a2a545f58351094e14b45b8809b004e035c071824906511d165a88b1f131e00e45a684c91716082c0e286db0ede2b642298a57179e178c20085b289d32d3426486d50ef613a401c81c508a62f3c20085130b6514262848a89065117961fc85b2849310945f5834f04fa06d404d85e504921bdc0da84a7050a14ac56345e5813610945f5834f0cae063417c81c30daa129c295824d0481142660a8b4d164614245a88b1e8a1313a45a6821700ce120c24084cd00722e2c10581c50daa1bdc5b2858b0b262a541f58015010513ae1058b8a89d32d342838ad50da10ca6241848516850a8627684ef09ce141c56c850916062cdc5a6845315060ca415086d088a70114555432989da13bc5b4898f15b214245818a6b09d613a424c84a1090611d4240802d06521d147c386d50dba1b6c3a186b90ede17942298a948bcb036c1fc83d101ea0f4c2d985b5021a17943079036865313b42778b69131e139c56c850916062cdc5a68b87152a0fe41944b87842211fc241848108060f9400e81f705aa111a194c4ef09da139c59b8a7116d2263c24c8329018f054c31480c696d3142458184ed09de2d5e56c850b881e2f32284c4ed09de142c28483ed08020fdc4c78b171529142627684ef15b214244c785ff16ad2d9615e82c9174e03641414b5789da13bc52b8ad88a13142c01d84ed09de139c24184850a121d141c6837315062d467f18b4c94e30a9c5dd4a6b89061214538900114d5142e27684ef15b2141c02c86d10e8a3ea4572803d152a263c1fa850989321284284850b21d92d2e87581c495132f2c5a6821700ce2a225a3cbbb20022d1a5a1cba720022d0a54ac483090a2d5c8008bf09507120c2428a9520022a0a59bc483090a0dca595c20d21c12ace241848515652c8e10b8fd695d308041068a828567189c1594745890612143a24ae58bfe104c7ec4adf80ce42aa556c481090a02741d04a6386fe2f72399ca631349016601582ad155a1ccc1578297160e2b7c5808657031a2b9417e8059054e2ba202cc6570c9e11fc0c2818d09020bfc31482e502d618fc02c473384a2012427087330a6a026c12086610c9e0c541594733830a06340b58086856716242af402b801e00ac04483a30e660e8c00782b31643293c5eb42b38746003c52780ab030a063458d8be105662ee40b68155001e21dc2aa8b870afe222a58ac1550165298e531846514cd02260078a4f00560e8c5c38035001e00ac240848516161b74357853301120e82585c0350ead2a7606e828494f714d41204a4f871a0dfc1c48bef17962a6a3a2c4ef09da1cde5859001163d00ae01586d08e672bb43998aef17960e3453d473386fe2bb2368c00f15ea0e0c5778bcb071e29ea351c4830902114e2018c0a829700547aa402b8296114c01586a30da20a845de864f0cba182423f8481090a30742288a5f149e0f1460746d180561b440078b3117962fcc36fc383181d1b462f1847f0906104422146a398060a8620889408057114c0a5800f0dbe3ea4015834b099600dc35186d117fe30241f7858d06ba1c8c39984a7035e06d459182a117511cce241848509de13b45a8900117d51b4600784cb0e660e343684733806e0fbc540873306b91b460078fa9153a2f2c1bf8bf08d47114c0a586df005600dc00784cb1f521a8c61383fb06ba1c943b78fa9184e128c61e46a382961b4460484530dbe00ac00784a3006e132c1f786a28da3114c0a586df005600dc00784cb07de0d743918743029a1b4414c8bb48da3128c0a584530dbe00ac1f78037001e132c351cc4906b900ae0158bd2801b11441a78a810e6e1a8c3a286d1001a0f4a581c483090a13bc2768a77969640045e7402b97d23ea45ed83f1001e02340158bcf070e2a4456a8b4b0362018414c8ba5018a00d41568b1a80573ea45ed808d0906121480083751696014c03481b1152200ac0628299174903161a7814d01ba031236fcbdd0296114c00784cb006e29dc1ae87290dbe2c0c1568b2f0402071a581c00f15b22d6c56a838715412b66241848516b640045f94ad580822aae10b8fe094ef0fec619498f890612145b2900117f51c3e24184811641114e387898f08a5295e23f84830895263e2088c2a92bf2a8c5e58bf6928b01343adc4df1ea90ca6241848509de13b415ccb5f20022fda0a5c14b05720ca4229470f928230aa34ec3ef12822f722c8c5350abd114e05583aa8653138c87342b9962e02ac0c2818d16022bc40b48af908a211fc24082b91412257c2378a108573114415c815515d2093c1948ad8857311fc240898f132a) (ReplayFast.packedGroup 6 0x22ac45a817510c51b0e4578cb70cf615e42b0908b0a1a16043b9878705a602c445544298ce630ba0bac10b06ce173c214874d0ea21d043618bbb02ea048a3b1cfbb00ee1d8c1398931079627642bc83c7140d24c616f893093cf2a247784935952a3752498cfbb00ee1d8c33d8931126a285c806810b13cd24c67dd856109ba135403b876309be13842ab9119143214346f28eef21723cca3b1c56113fe24c433c83cb03461d8c2868a0305b23e7c4ef4fbb9f76312289ac43b1ec944260869108a247448c107820b18d944ce0c382cea257042c162512784fa0b12891cde50412332a88cc50d034a1d8a887c6750e1144261b390fd8b9610a2384c1a30e1143e62868762a1db03bc13e82ba9f77135426f90eb09c208940f28579150629da7a5cfbb1e9542ae28690aaa1d732dc45d50e198da37541c68de481bf037c08d47638cf21d8c24650dd8cfa403286dc64d0929435e1e383cb140d279e16989e6a1a319e41e5900ca18711341ea844a8e7b048c7b685e88e5b0edc39e872ca17316b45ac50b3879622e2858cabb1c3942ae3398f68a13f00f40e24ac195821b52849c01d01012aee2788abaa1170f1c458507b833a41b6183832a8ea71d4c38b4cd3806a334c884505d806a000c669d0fd0389056e096815b2125122e303852682e7334c245412585ba0b4443188bd115619cc19785cd176a42dc45c87051f5e1db4185831b115a184445f4121824a05cc090417782ee0562827c319200d41262008b589fa33f4445d4c49989222ea81dc377019e099281bc6770f15402e16f844c9fa702647e94dd780ca10e2637cc6f1bc20e2c6eb500980e607d2632cc65040a31ca6d7cc6f040636ba7a8c0cb1ea13dbe33b81a11edd40160d08ff59fea0cfa7b8cc6d1ee237527fac08f0bd93f9e16d85269fc7173456e4f4b99ae3d2c6574fd98cea068c2464b7980222de27e9c15f017d3f46448827111513e7e085900c9eb33d640f04f9d80f622427c9c8911f0f01ec4314f718702376a7b7d0b721ae0cfa61bc673186d1e2e0d08fd28e6317b4398878a997b068465e4f5181360992788c1a519793b8628989b29db73fec669cf930e4132f633e87650e4132e601180be996f22a413988ae816b17fc22640b18b9a17b2001c0b5000602c2659c29902cd32a60348fca989322bc13a8890987f0b742934c3d826a0be261bc5cd185f16042f68c258f0e1dca3b1c7630eea1602611c2610af526d64da89b2935b26bc4db83031359031604680c4967f2cfc07b4c1780d20dda4dac50d1369305614b82f8981703dc005c00b0165302606c828297ff3bc41c68ccc97f7006c11f4bf1814608fa5f7c877115a0c1445f407d805e01f2062c1b501892fb686a907a846b3efc11a4beb8caa3d425f2c08b16292a5e01a8a9695bb19ac56e4bdb8cde422a563c4f3158d2f3e01c81c48a170fcc2854037806e0d725a7c331169d2f3623290b897770f1c804448988ee12225dac6751ed125f601e897c85d70c141754bb3880e3f425d4c19d209d2d860d4906c8917067c245478983661e223c1c1af0f052d460218b50908f093484f440d881a4372275c4eb16c120f616d83268fef20f43fb88470602204a3fbc303060e1fda41ec83d10920c143fd4ba787060e246e94b8b904e09bc40b493989a60ff449c4b8789e613d43334b71835e2da634a8b658daa07025abc1a721850b162e682c496a7026c04b8f5c969b0f545a64b5184423e725a6c13708b52d1e0d48492968724341e288f6966f01140404b298cb619542d38fe8964712dc257851e963f2c7c1c7838319712c7e788838519a52c0e038837495ff2bfc1c583851db92bfe65d837d195d2b960c3817f02d12abe00e811320b923e655788f9078e2452563c52f09aa1312557c3cb078a23ea556c22301092a0e27d8376950301b40cb4a77955a29dc5418387150129de5568a7719560e0c6594aad955a2aba559c21d01092ab65418aad15012abe53b8ca8955b2a0c1c78eda955737941c28ddc95032a047774a8387162a0a54ac37f0712376a544ca8906fe0df47994a899e2a0e247874a83871a0e047864a81871e0e147704a7794ee332c1bf8cb694ef0e241be8cbc8d4f0a6414a816a80fb07fc353807c94e308ec0ff81fd150d29ae0d0811e94af06740d0885e8d9315c4262439987321b2424a817d030211744c7c6550e551dee04d82408e8b19d485642838b1e0a0a124c2490dbe0222285c0db16510ca601c8f7103890926124850b06511cde57f89908d6f1d243c2450988a22abc54044eb81120e0c5a944e9843a020a1f1c1af0f063eac3c440c781120dfc063832981120e0c5eb424986fe0222063c24907da12b41f184e3018d09261f6836301120fb41c389411541031e0638c3b07f23082063c3ff07e6309a044c32909d20224265877b009e131c7aa80890992263c26586b70ef502260448a830a0e0ca42748059005a120c242850907da13ac39b898f15b2100c54a874520022d7c06382a704911d165fb80c714e11cde5ab84ea8d6f103c56c44eb81122a0c1c6877a89d3120c24287368653142452b8a950652263c2c68089150600bc10684cd08fe120c1f68ad9038a1b6c3b78c248653141c19486d115ca2b62194c74509d2295c54a8089150600bc10684cd05360ca435b81c5023a1b5437b874309d5)))) (q (q (ReplayFast.packedGroup 6 0x21944858c5111da21fc46a913911e1230613988c0949319ac5244c51923e09cc16c888a923f234c139891a9217231446788791182234c48f85cd060e32ea473c58513b5232e47388ca919b233448a48e791ce09cc485486f98a22462432c86f10ce09cc43248cd919a09cc4754c5198a223ba8a6c5cd1975445e0728416a12f14344684bb58afe2ed2818c1cb04492a762c78a9ca00b0c1c3c5470188e21c027fac311050e1272659c13519660be2665c0a315fd291e01e80391af928b633b833e930326045168305148d160628686730b010dee27d837a948b19d433b8a44997719dc7fa491f84e606840ce891e98f319dc8024a2f945e31e41c78383197531e666b83851e25289e2e585cd144d30f60d2819f0346248a617cac308312bfe29b824295132bfc6638eeb07023c22517ccc71e560e1c78449fd998e3bac1c68f2a93f7135c88c49e789b244624f0c4fb06e5260e5248983060a28ba49ec93d033626024efc4f309fa08924edc4d5223120a633186550cc2193441449d78132025c0cb49cf91420f1444d49b380da0dda4d5c537047d20a67ea81f88f6f008c08347958f2a434a3dac07702451ec600d80cf20611db6335819b01e21b2e2d690f88ad30c4c1468c3c88f70a342d343df8b72169a092c1bb037206f484b410f824a0b7c0874125821e049416e8c24876f31e41048dac865b13cc291430b81920f141db42c59512279a0ecc3df0b4d05d61048c7a821f218c45e87b7021e41041854129896a12ec2bd410f83b20cb418588770aa204946128175117e19ac23d819b0cd60c1c19f87190f0e1c542b4858b0ada04942b082d3021e1ec43da88b1115611f406485cd016243642f484c90251043e38289cf0216043c162915113ad11ee0cd856d13a6209c41489f706623fa4064847b0ada27dc23e82d313f6277c08586ca88f7049c0968f9513f90cb6196855106150cb643b812503b2066c61282d3117e19ac45980f10b5a05dc87c89de8617445c45d417781e20684183847306561c6438e86bf0d8e05da0ecc7b71f5e0c6c4d587b71f5e445c092856105b60b4418581d910ee22fc0cd866b115a0cb430889b3116a11ec2e589e10ed926ce2b5856d0cb6332c2b441d993b628744d989e50cd6075c2f78f688253173408583310cd6066c38186a50ed642dc162812903b126ae3db81ab0f6e45342b58faf024a0b6c16882ab05520a9c0f98877116622fc0cd80f10cd616b461789ab21f3042c2e68dd48ad315ac2b4817521f1453609282db1fa13e267c490bea24f170c31f4bf185ee2fc417c50ad827a08fa617cd4703fa352a3dbc8bd10c604948a688b9184a445c0ba88bb0f6e1ecc457856d1fd20b4c45585cd22a622cc86e810b034630bc8568761116a1c148938ee0a2a7068c56e8551117d27ee38288271052277c7f4810b021e0b144fd915184fa3b828a6c8bd11721934827886305b621dc0d1867508ee04940ba8fd10ada0b448a688a9115622b445889e10662042c09580c90d954536326830b229a453e0be834893c322444f088aaa29b15a432a82f905f606f4146823f004a3fa28a5c1a315b944e60d185cd0ce611c480a87610f0e44e28a4c52f0abd451e09a8313050e0be28a2c561140544f632a864d0c7d05de0bb811ea27314342f6511989e6147a364c5750d91445e092857d1fa20b6c65b50ad834a19f4246810f0ec1332e21d8cca824b15bc09288ba9f6b0a3417c4125824a0b7c7da50819eda29aa7dac8bd0af2422c092856105a6281c4554f9d826a2b5a320c6412211043e3c3810f0b5242b2770c6550cb60f5c2dd85a6982b0a9c60a4ccb87ae1f8e21a8431022e0dda3f0c1bd06b2169426244278fc21f8c26241258ade0494624410f8b9e043c32a865b0e961c142134aa7834603c48078fb48c83172c3a487850bd904962b781750aee148c2b0864105ba3ebc4318f9d117a17bc042889111762a9c09282a703fa31ca320c56f10c63e7404281750aee148c2bc88f91996278c2f7c50d1dc1109e2139081079a09f42d345eb8bde19042f550f98f6e1ecc26250dd878a22c2839c09f047d31fe7958eeb06fe3c221dbc10f076d1c0683990d2876f0d9c2e783b68c1b082c0fe8c7e83b318340ec8700a173036c194500d880610e27ddc30712c12a265448f0507063b8a6d9cdb31bca07f470e4f9f8de61b5a6d9c20b040a36b25edc20f040608246d9469b83462b742d6864317b502ce34d80b29bab445c2f44c3785de08f2617c6750919309644888af04de22a25ddc119059d06ae0d590c682eb15340ba4a9585a222aa50bc31920b518ce0cd866b08e241cc319417582ea218a4f0c10b0d7e1e1c091820f0161276681990a88ee701dc1124393834622820bac8bb02ea19342b089d91fa215e43b989e103560e4c7b24a078a1a30da1c9cf9d21160e4c4f1c2dd117927864ec8fd10af2021427084d511f2448c44845818b0230942f7477385a205d2397c069077910a61be8dd887271434339858108521dcc2e685cb0d7e1cbc3c38121072617bc20089e10876278a501c3cb21f1276616d817492630a1c15d473f82fa116a1dbc73f076d1d8e08590dc8e9b24d46f2417582ea22ea3a0c10d22121b0e7c4812285b311c41838eda82eb31247dd807709aa1374326865b0ec632dc2bc88b10d8622f416c8609087e) (q (ReplayFast.packedGroup 6 0x465e25484b30abd46561b9806d86f201b43954e7588a239d28c9ce931cde0fdc6b14e919cda3a441fb8d60a32314c42af518f817a05ba8c6c1a50ec9146e28b851b0c29462e124800ea31314748c3c6870b11461627b852296d306bc0ff805516d1460e2799136a3030c0c4a5517f82a205546a95019a032342a6ddcdc71b7e0e0c6dd49b9929a26f418289b8958f0c0c4d24981958e2602533ca5d14ce11ac4ce4c238a6e308a806c619201929163398a44a2fb185c22e4aaf8bae2aba2b4c61d0ad140262819008876711f41d94dd780d2375a8b5c58522d53f6e00a8fdaa2f7010c0e951799cd63a1c1be8e769b6713cc26c8522998b36cc6624e119da608147085177802e007c041517596b23bf28b9c069150539168028e448af713cc2bd50ad846609527a2cfc507553c461be83891d813c1e74e83831cf10ee627d83b9182d3a560c3845a9c473cec1fb8da89be705446054df1a15a3d1474a41d389c2074a6d8cdb11aca0fec6aa4db187fe0ff47384cc59b7e3a2c1008e00963f2c7c7928f07070e331263ec297059d31d663e8db1041a07fc71144fd89fa07ca5edcbdb18e9308e27e8c229bd30a6c16749ef93de27fa66dc9af1e2226c2582c1a116092d8e2e185bd0899280604a8b6293f30b944ac496392c628024f6c9f912ba0c044f64c7d98fa31c41008cda9b6337c41038db098cb37a46a283f91be52f6e5ed860d18c93e8e16482ba9eef13f40fa4cd59eee13442698e70995b32b462b8c5d07ea318a656ccad08020fdc66a4cad996a0fe46564e059d3610046af4c759c0a325463a8c669c0b38147d18daa9c0b08340ff8e04a15b3a541fc84011cd131d6106820118e939962c685b49917322c7338e651911322e8568e6506fa322a856d0ad191d39961c2838b1cc945c66488e0303fe370a8b7ce7719220e1c74c516d99223a641038e02a2d713cc8b4c4d50a4545868b09167991e3a2c8b2c38d1ccd45868b08389071e32228b0cc95071639ba8adc2cf05c101f602a807ca0d30b8414a8bba9b5b36b48344e1d9b020e2c6304dad9c3a081c1068dac9c3b37940ff8e1ca2af455c6528c9b0712327a8abd157071e0e3475851579d6e0e2c76751459d0e32441c78e98a2073a1c648838b1cd537fe02b80551bfd16962d2915aa1f3022c88150ad870239ca670c3f516b124f649e8ce11cde0df473d493d9cce39cc1bf8e8a924f249c49e41cf836e073c013500d862a0bea4f8c44d201a112a49ecc3d1279023e33b808f0685258e4f889629b3336641fa8d7ea0670d5453b5005899a334a1efc6550cb60f7a7f1ce991d0e0e247354f698cf60d0a7adc0d90dc53d167a28d5c99c30e0c1c48e648ecb1d947c749ef93de25824f8c30113e127be18089ee99972f542d34cb39fda42b47e74927987a06840ce8926958f2b1c181830712ed2b1e51d830113410f6622683d9089528fe14982ba8e431c7c39049df93be0c0c183897a93bf269c1808a3e93b72d6477749d98e1223c23cdc6630cc214dc1218ccb013e065a047c08f0bd51a6e0dd81b704a9078e03081e281c3043c2aa810f0aba1934070810f16ae21bc432879b0d36233419081a9039609544ec8ccb02d9276632a8cb28d3719345ab891f064219544ec914713be23b446f83030d36276a4efc1a3228927660d1891f11823f8c4ec89db921624124ecc1a3123e23047f190331217040c0b747958cd63d6a070c2d301c11c264ef887f060a2372070c2db01c10bb612c82ec8aff1e5417640e1821e038417f81cb10ca314443788c113b223b4437915313b614343da40e1821e1e6c0e5825503761c247d7886f01c240142bf886518a2454c460810b19c21ed40588ac70f1a1e143608703023e44ac077827d05763da42dd91571215038644587091f5e23b44328c5110de454c08781cb1182042c32a89d9060e0c0448f88df22ca24140788a6b21f21af436085a90e061e3489590b7016209f40ea850701c127662e68cbb0a0e2762819d03311c940163848faf10de23042b08a0681c30aec17c90310082038408349d9821640dc7b7807703aa40c2384c10f03960b6c4ed810f10de23344328c3d118219d438487b50afe23342ae89d89ed316e415d49df86060c1c43e479b821e155408780bd05b6043c2ae8865021e45843cd88e718a2454c48f81cb05a6230408587b50afe222c4769005060e277a3dac10b1ed202c40ea878d0f6a08923cdc10f017a043c2ae879aa2cb1954326912698a306840cd887e8f370b6c0878c5122c21e6c466516391ca2414819c2731191277e8198f6e8f37219416988c10216072c48f91530ac21e6c297857b13be01dc5039004a2af09cc8ab479b85a6230448f91530156195432685610732093424a819902fa458c503888b11be243c235879aa00b222c80288eca2c70c4417d516185b621ba246c1a509193146087855518a1457e1bb8438923f247c4784c5185b6314289cc5590989314608780bd021e239c8af855d05a621944ec91391182072c2bf870893b323b462888ce8e1319d44ec8708a2bf0b6c437810f0aa60b6c47780bd111a0b6448e515d84e621e28adc0eb07d145667788f0f0702333246cc9b308711ed636087b491ab00fc04048c191aa230446c515791aa23c4472876d10fd45560be8494a2a719dc33988eca2a31f4c13987c2a273) (ReplayFast.packedGroup 6 0x1abc02e815517bd017658c803506720cd41b4910516822f42004cb851632000419a833900ba2dac8828535049a2f441218abd069e02340048035047607f417f833503060ce457580b7029e0704116896880132af401a8b85047607f414c8ba3045207040ef86d500121b840ee4229957a08a411d803504fe2da47bf8a8e845b1b6437a86dd0d5e09dc18080ac84530cd419c88c280bb2e1411d8b1903fa0bfc1138255015602440498ba305ca0ac45f384d10b1e070c36a86e70dee096c1144001970a08ec0008a8f040601545db86a106d22dac1538b19005e0aa424c809280032e145db86a106d208ec19c800100ba2d4458c81fd044626a202ec6a106d22dac11d8253049e2af458c8475006a07f45e887890dce2d92000cbb717c6000402e8253157a2e143508369049e2c6458586d90dea0b7c11d82050672425c13c405d80ee2edc24f82a7170a2edc350836906720ccc4e99131000208ec58c8035045a017416f892f206e277224fc2a70552024a000cb8504762f8c1028bb70d420da45b58339093e2f443c489a90dd21b9c12787390daa2c6400087568d43092c87f449f970a08ec5f182050672441c1b4889288eb441c58c823b06722e141b481fd0446224a116cb6b04760da40fe822c8327198c0c9872a86d308ec12c8b6a85d717ec80b41b3834221b20a3d17f19c6054c67f405b9826016c599847f090a051c007805f17ee0e145518b5102f7155447c414798260e0c1c7895e818f091c0e940af8366022c34a405f890612148fe405ba40a2f841d48ad100b62f843548b5880b712140578aa300b6480c6548bf70746304c60283af08fe121447c85551161016e5ce8be100b60e8c602405b815e2a8c5ce8be100b6134461d90f11855016e568808d015e2a8c5ce8be117962fdc1a68035035e071436e805f093e1a8403080c716be016c61d40c787da031c86f800e80bf2c0401590131855016e7ac8035038a1b6c3b786dd0d721b543a186e7011a0d340d78a7308fe11d4242849f0d422a5c87b80f70b6a43bc030805f00b62f1c0cd81470d4a1b340bd875d0e1a1c1c3ca90b70dc62ec417589471f7230845bd83d105de0da451a4b5f8dba2f2c5fb834d1f52127c350806123162d7c10d8ade9f532c0483a802a973b2b4401a84d3038a1b74393835d0d5311fc1f686a918762c5c61083f7005647e461546a988020fd46158b011f523082057cad1015e30ec2688b9d180a1aa42128cd316f52e760578c3b09a22b4415c86a984122e7215cc08d006a44040e240af95a200d40d78b9d041240b45fb834d070e003c26b91f1180a02349038be1015e0ae43548695093e43a458051f1884a2dec66984d307462f82816c209057200d4241848520022d7c8168c05084a2dec12c8498a05b40b49038be0a05b02341a78485090640045af835504120ae401a81af17b2308405786a90dce1a54816849f01ba2dec580802b176214d420a84f70b3647c215cc483090a015402b82b8a40f120c242838d0702003c8fe8bf6a40b12146098a4f06fa0e2c0078bf719522a8a5a5c4d11696399224fc0db01b2127a901c00f04162e727acc58f0b1a127e5d889471841126e06d83f90b1a0f4a24cc08b045b127c24d84991eb208b224fc1c515821b5424f86e704592b0656081c4a403034c7d551ff88e2067c7d645d58baa10c27f4cfe90b1147f627b8372a3f7166420485c6827704fc09d51f98bf611328fbc04d020d47968f283c0a3eb13742e351f3830212528f8c4e31eaa005c26251ef89ae171a81cc57506da0f024c7c183092913a61ab84dd09d104ee09d802688bf061c0c7898f08bd0cfe81c833ea3db192c24851eb8d0612428f4c1810925479e1dd83bd0cb647960c78438a0f30eec1de865520f140be0a0902e9ecf02c47b3912aa2ab1a0c8aa917c8c37186c30f84c4a3c715b439551e189a20fc43148e64a3bf0fb42265119a232147c27b83c08f6f004c3db51dd89ea175c26251db809a102c7aa51d9809202fa8ebc04120a9012e0258f54a3ab061c21a51d38d121242274c5330989010e02184e8a3a3007408351cf80d223528e6c097013a1caa8e5c68d092147261238528a38f0fbc5ac502d8116334c12c849b0459150e2a1902ca38b15bc8c44fab80e63eaa8e1c5190a2a13127d5c50306ed313e6398cc3189e321426880350f123eac7c144378bb610da84ac2f1212947062b78f6b237746ec13350ef89a243ba8dfc5a10b3a199a8dec5d70cce168421c51bb819609028dccfcb09ee26cc0398f6aa36f13e40fb45978b2e165433351b5842e02128d9c2191fd53ede07c80ff1ff91d960648fb68cf7135428f45d38cf606941e587648ba3174c2e884c4a273151c89c51b18b9617b287ec68d0b111d2e08685cb0cee0d0c38c86bf0e961e1c53590bf07f217a27cbc10d21f91de63bc8f96a1a301ec86846458156059a2c1c6450b0546be0b480ab0125428e18990a2a35b012c87d40bb81fe02ec0b751ab8a660e824f0c37313c246a627f8666a34f2e1c28f51a58eb60eaa8d1c89904e6224a8d0d07704d615e44f04f3b87de0fec79d519fa1aa009c7fe806704d546760dc826c96df13745b7855ea337399c74483fd1ab5466625a851e8ed715943b54e239c463c12702ce051cd53a7e25a89b29b6336c47368e9f08023582734c3fd1cd1))) (q (q (ReplayFast.packedGroup 6 0x190e0d1860f0c5740543af87710c55179e1aa8d8706a635fc33785a9033e40543b0875f0f0e1dc431586430c1e21441bf85e6908b2d646a247e78cde0d541ab8359205e421422b81870ca610e43f383050fbe204456388048fcf19bc42287e7107e2b1e2e5810d03463752547c593151d2af61dd88f88c5f183c338862e954706343334a9f89a6427a547c0dd14fb0b941428f531f7126a64d48a7d151e1f2c1aa837d0712088c7894a8f8f960d54784837f03b529f67ee87ca943f31fc1be83891e2526a61a983551dba1f2c01080190106088c77e83831dd521660d78035011a4142427c4d31589205618b83488f970d4c1aa8a8882eb36bc0fe817483c713c40f147bf9b2e3bfc6d183f71e691a9e1c08d208d4b20344278814859b0b340fb430d8f7e27543e541a79646287a012c7c513520b6c01084b70d4a2164012830d0312069c25e904f06321a9c3268f470482099a42cc2db017a2d5c326831d004212dc7a686a504d5213e427885893531f144d48025003202fc16d8555095e0d4c25b83551fba148c53b4a738fea275440248558c920d223bac3050ee9213e2328854861f1a14187914f1f9d2036406846b08e2213a406c80d08c6202251ec103083928ee820802506a600641ab83ab0aaa02fa51ac18702fe05aa50fc35506a6287c53b4a3386aa0d5c2b683c2943f008400c808093bb15b41dd49cb826e42124dbcebf0702328a3a3c0d30e8d26a61a983570755260e09880f902d525ee2e590bf0d6e17a24bcc1a7063205aa4bbcf4f210525ce83b9083161925b616a852692d7420c541826a92d345d46f7457f860a15fa4afd1bf07d125662c484f71fdd0a1e14382ce92af10ac20e494b9dd63cb42008d8e9293426c116492f8ada45ca467c1211395232629785310ccd230e08590ae91270b6443a470d8e1a0d22436c55b0a9213123cac27511c91e267df84c50a6a3d723bfc32102dd1dee15682a904a91de632485a68eeb19bc238857e8ebb26c44d7894905b226da3abc9830eae25e41838a3c8eaf0c04563474b8b320fa21cfc0cd073d1ce60c08f5c8e37229448c827511dd1c46464826f11c91b3e29a86ce8e0f3e8438388ce8e1b0604135470784de23b2374c56f01c11b8e325865b0b111b3e53d823d013e09aa1cfc39f0e551b360a78d0e8d8704343618f9686f715b41bd46a18a6a09343bd46958a2219e41e58778881b177c5dd43098a32174215bc4b5095a147a151c1f71f9201ac7ae429f84b201720adc46b02b508ae2b6836f0781076e1118f2a8243229c13a88f0801300245d5812105322bea090c121178630a40048bab221a306c32c86510306062c077815307e605ac0ed8b2d054630c431f84191549076e0048bab221a306c61483f302422f0c0a980db007203dc35c877f23c20a6c618412180120a545d5400980122cb41568009165a076c5e1818303162bec614816b02a604848968b74824308ec19a8339172e0b9412c89688013048461481830ca23d940ed8bc304562dd417281bf04fa08ec19a818b066e0ce41998afb057605ac0a985a912e625b44bb896900120b040d2867d04b20b7c1a1896b12f50486158829f005e03bc61481830ca23d940ed8bc304562dd4172823b0cb20cd419c8333186218fc3148a1f146628ec49d82590cfa048214fcc29030619447b281db178608ac5ba82e50cb20cd41588c310c7e163c3be84d10c521b6c51d876f0e2216d42378308845708ac14f8035049a2b2a14fc339066a441460081db178608ec4238acb172e07f40e086dd0d5e30a40468b14845708ac87f8b748457076c5e1823b066a0ce4172822b13a1076e154829f0002076c1a7840c83b70adc56582a7165a1a845ba808b053e000457d803904760aac618878309a21b540ed852d081b0e8c60042b7853e0ea4000429f853e0a9c34a8bab081a2bec15b80ab053e44b45ba83350306062c19c8bc302ce053c172895912d2072c0044695852e0a7a206c2ad053d0ade14f8acb1fca087c10e8c2d071a2a7a14fc40d165a0a7c6148939056e2bea206cbc3081a0a7c1ad82b1012510366148b2d053e00f4269865903163e0c8e389390dba306c57d86af081a2f9422e910716e90a7e5968c31053e134c01e877d0dba1c9c61483fb006d0a7e596835b1596024c14f82a917850a7e19c884716ea0a7c5d5803d0efa0b9436a86e71f720e9c600429fa21a306c14f8ce118610a7e8868c1b06b6024426985a9054a2bec5ae83f7053e2a5c5e14245848a024a0edc6f70362163c06c84a70d2a076c14146a989064182352c2d103ed1a6625a84ad0a49191618290d28b070f5486445218b460a4a24fc6730e321c6c3c387750b0617b224cc32f02161b3a23ac23b14fa080c5874369840e17b213fc61d1f69048609081a120e109de0d0874a84b73adc75883831d5d037e06f8196845b46ac1d54229897212c429041e1896612ac28f41df837646720eec3390d1a15bc33340b78cee043484091b080bb1a640f0400984760cd419b894b03ae25b2000cb85066a060c0c583390666000417f800921fe2dac1b489d313a20b941808ba312ae0a643228090801300045c28009048e09445b5836900ba0a5c5d1405d957a0bfc19a818303160ce417282ad15d6059c0a78968801300045c2800906d2093455e8b19006a08ec0fe81c10dba) (ReplayFast.packedGroup 6 0x6dc0dd869b0156030419881bd033a41ec38e87150e2e1b1c3b8815b0c5a16a415d80ef02ae05e4093812b05ea20cc42185550b9a1dac420415b837a06ec305861105ee1f0200bc01700ff007c3e140178f5a01fc3d980c104de007c34d8017017a1fda092c6b7104d01fe00f80c1037a06ec0a082f705ea01fc3058649024e05f409a81251092208441d8853102609bc0ce81d702b605cc22a8465092a215a0b9c7550eb21c1438f90c11f1e0d0c7b4884b10ae19dc42d90cd087e21720adc125104201fc41d82e30182075c00f884904de06f40db81b9037608a46fe4125837a06ec17a813502fa049c17b864900fe0b8c00f80c1036e06e4092815b02e6075c0ef87fb04de0afc114cdab1bee37ec7dc852d012a08bc37686e71a921bf436a82b10452381a15fc0c104de050440384951016118c3bb8753203908a639a877c83bf007c09283070f8505ce41a83070fe5056e40d83070fd9049600f80c102e604940eb815b102d05ce0de81bb05ea04d417b860b00fe05040608835106e20643f9826f033a11ac81f4125837a06ec17a81350282007c092817302b706f40dd82f5026a050440d881d0fda19c40ce815a82e7007c1718141037a06ec17b82f5026a06e46fc817d024e192406081730ff6201c1378671067a1c6438e87150e0a1c4c37890c10eca200c0ef87992039077e2318467101644d440041738372384c0de81bb05ea05f417b8649028211c42358495109904960608b8b104e20ac3f7846b033a2b8a03fc1bd037206ec17b82f50ca644ca00fc2db0f6645dc3d68555036e06e416e822917b5005e00f81b70372005c6db8dfd00fe07fc64340c18f7203040ef87070fa5030631786bd0f7206f40dc81bb21aa1e8c13287ad0cb6158432a87d30182062409282fd05b619e43d987c3034a1f043de847705820afc19187d902e60c843d442bf865e06f40dc81bb1d4638cc15f8e0e85830bfc31586c4857f0b9c17482bf05823e12383c1b903761e8a35ec7b9037206ec3d186bd03be1f4a35ec4b1097207ec0db81b90a463312317c62f0f9d077e31787b903be1af43e746c58f861f0418087a88d7b0f243e346b786062092352c40d0891190e6278cde8c67110424841df81a615e40ef46318302436a317c7b921aa19340dd81b923e609920adc1b703760954055815a8c5702f434d43b385ea05f442a82f6828305041d945e98b9a042c35f87050f0e047c89585e901de42f210dc4f904363f5a310c42b20ed183e8d886b71f2d179e26984cb1b8d143e32d864d0c11130600c861d0c42470a25ec46908e611bc53044b7828e3fe2257cd131d9a05446b643b3837a06ec31182fc876306743e1435988e218c2096c7071f85020e48287951139009663b8e0d0702382a00cc02505be0062010d02b03121e7200cc0210032020c096430b8ace0c2a096c7cb004a181c096411d862a18fa012c11d00490d5e2b18a0286ab403c24443538b9a452a186c5cd0bd10ad6329863e834f0e046534025804a11344d441598cfa4632012c1a70aa200920a4c31b0c7d04b61a99032804b00943e8811d9476069a012c7a70fb6052408e802505b21f14096885108e219bc0cf90150ec21e1c38286bf05a220e485b88c30162081c16d881e825b11c4337819f202a1d7c362835306aa0d5c1ac902f083a421422b80ef024e061c329815908720c147be883e804b009416c87c4804b04b419d80250f7611c4337819f202a1da423b8331056a1e8424c810d06aa0d6418642b5819203041aa8357077a1f220a4c11d06a60d640a48a3d0fbd052608e835306b2052451e88108293068c3ed866f023a121c23b835306aa0d5c1ac81490d7a1afc3a487611fb2405420e8103097a2034817908508ae41e43fc81870ca61ffc86c843907623e5c4024149823a0d4c1aa83590292275451e8487100a0434857807708961f2a0a4c1a306a60d6420e80ef0206047c08587f4823b1f6c1d9811d004a0b643d5411d856a0ecc33785a9090e0d5c1ac84b708ae1a9408e87c5187a3fec3b0875f0ed21e1c3b8871f0292204442883070c5d052683684c0823b0fb42d4866f0f4e068c80a87610f0e179c2d484af0f4e19bc0a482db0f5e1eec19881a3202a1d843c385a91fba04743d080c101921f5c3e485eb1466143c3ea411d86a6047465882af16b231c225bc487096e421435287a70c1619bc2d481a30c55179e40884c18bd212f61aa83590b96173453944b78caa182c329866f08ee0d541ab8359024e061c0c48439078612dc23887df10221fc440287ff03460cc408685cb050112de1aa865306b2061c21c817d0c1616a42f384b70f8a3fec1838761102220143c38744896f0bfc01084b7055e0b4416d81f920b23f747cc8c750f5d0a062b38280895f0d5c1ac85e70c16183c22b8851101218cc3f443b3856a16a40778acb076603bc56343b3939619bc26084af097a12dc213864310590ad61f683b31396040c4228acb1ae60c8415a87e69597272c231882d158f02f43bf48459396211415787e6908b0bfc8c747e786a620b423188451afd0ece4d4841305560eca2f3d1ff1f5a068c3ef43b38cde121c1aa835706b2179c6b58d6915ce35bc6b98471101a1f7c84284570346049c0c381890ca6182c32a8439078620141d987fe8bcf19bc2d484870fce1a942f387df1012)) (q (ReplayFast.packedGroup 6 0x9ac09688f917210a0e32e8191052e0b3c17081458c9e0614153834881c70a0c071835908fe120c2de844281c7038c59880e3001e0514531831997962fca071c0e3063207ec14183590b7a149a234c5fd0a4d0c662a88358854b00448e8414585060d64271894108d2038c0fd8145154217f41578b2f03fe2d6c2a88f38828b003c8c582af0631038e15289410506038c1ac8145031a0a6c1558ad705b62f142ae89ec88d3439414142a581c6051423f848105490c660ea8ae9040e29fa152c94f138611944e040e385062c5c1ac847f090a154407188f91819038e1ac85450aa21574141863d028a159432b818d07e60fbc1528469002a008c18c80e305f209042378bb917a62e945478b6c88df0ea41e7802b00be45046018c0f075e2fca234c3f307de0a941ac8551028a159434e83a9079e00ac02f91f715ea2bc41d78aee879f11fc24288f915910a961ac855d050618f40a28657031a10941d383a305f62db45dc8aed157e0a940aa89f917490d660a283cf06b229d21e7c47f090212f41e7846108ce26821e7c48108fe12f44cd846d13290a0e0a2847f09020f3c14186a30aca11a436884bd08de154452e46d188fe12041e2899488d311842338469134215444ce45658aca11a423f8481090a26242378a4c8d470f3c141847f09021214351846908de0f1c52646a3879e0a0c0a283c70acb11fc2408485131611844c442838aca30345898c1907fe0a0a2b2c3f118310f3e0a2835914ea15744ae814506b229d42ae8481079e119450443cf828a0d6453a847f0aba282a1acc14508fe12041ac8af713210d6623f848108e211ac528428385062bf218cc6d107e20fbc5838afd22822bb20a2c14505560f3a0a2c94102890a0e58383f107f62be43518aec828b0f3c1538295050615941ac85e3028a30cc5978bad07fe134401c80d90b1e2a12141c3cf052a0a9c18c8565028a30cc57e8b2f175a0ffc268803901b203dc19486b303f61bdc17082bd0505159615483cf830a0634240816d017a15941e7866d141a118c504466d88da118450943cf831a06140b680bd0cda11fc2418481141e28441e78a0a8cdb19b40c2818d02d62c4c606466d8aca06140c6816b162611fc33686ed17821c0437886fd14a91c0623f848114c21bf631482b1184d1bc623f8467122d1bb62b2866d08fe240c33686ed08fe1204242846716851bb623f84830902296453083cf14a919b633686e788c2118c484466d89021916480846d122515960c2818d02d62c4c0b680bd08fe12141d38551075223e42408bfd17ae303422883ef141111f632b864f224d0ec65618b9486b31b443038afc8683040c4bc433b8e620e42198c41f0e1e105a191c4c9099a2cea161c1a11ede453408581d50a0e1dcc81b425d926e24841818922837b15042a6842682570ccc34791be824f087c78140c181b60fdc1e8407f802e01fc3ec83230f6501fe03f87b3002e0c5c2aa812680ff005c37387d30cda1ecc198832106221ea403f87c10e2e1dc430880c1002e0bfc1ac86450f9e11ac1cc87cc82130de453b40c181821bf43d440c181821bb42be85650e021f1c3e087b30e0e1f64336833b024e04ac06080c908fa005c17f81bd03720ec43e183410e3a1c545a786f121b2042412e85c905860b3c3de47078aba1eca380c7b30622005a19dc33b06611bf600b83210f651bb63e986e78aaa1eca364c0d916e11b1e0c58183235d1b1626a855e80e301c454041498d0a170c0a446bd826605a229ec0a70a7a08fa35bc5bd08911a6e0ea8fd509f2462a34ac0d1004d19f680483bf1f550f4e06d83d28cf3386463d838b1c2d19be21d8f6502fe426a319c4fb2351006600c87888c5f0064436462d803244e2315c019210d0c2600c83088c37006430d46158032477209dc0190275183600c8fe88c1700648cf4133803204ca28dc0190a35174600c85d08bd300647db45718032470a2a1c0190a85073e00c81ce898b006436444bf80322ca225cc01917d908d600c8234896300647df448d80322faa23cc019200511de00c879e88eb00647d3445580321852088c0190221045600c8114804f00640134427803213121cfc039067b163c8774331802e0c5c3e1432f955631ca174c40d05c10b9e22d822c858319542c442bf83162a8a0b9c19f02e50a060d1869484df135c8c1422f9f42468a115c6890c6508a633e848c841329c423a41b381a208aa0d2c1a50365077623f81dc83bf15c41cf41d78032095c0608ffc82f300cc6f941738cde1c020adc03521f1055e5d389348283082430641358cee02c2093d151018104967ec85e90ec1005e3d9855d002d01fe5d487a8803f00bc5b44017803e06f40dd807f024e20c400b8125060e0bd409a87ee802f049c418807f002e130c25884bf0972109c169882305be20bc33881b7034205cc1954127802e01fc0dd869b003e030419881bd05a60b7c0ab87d90ce20c1c0ad862b0fee1f7440787f302820bdc17a810b0b9a0e9c403860b0caa049c0c4847905021cac3fe4157836e055c41d87eb10ba068433b8a2d02e717a438c41578ce2056c19587190e2e05cc3b881570c5905ce0de81b70376182c30882f70fca20cc2f4884282af055c0adc1a10f49055e0ab815b0c561fca0adc32b0e321afc0de81b70b520aec077862b0fba042c53541578ce2) (ReplayFast.packedGroup 6 0x1cbe2fb860503211ace359872f193a0df464d472f870a0e2c75747259fd60b547f9472380aa03122b9c573096215a4120409f813e035238ec71d1a251c7e4ab844a84b7096c7888ecf06fe3af238bc94301ed1c5638a8ca50e2e327a38ac7151d820e1476747158e2e1c5238ececd1d8a35b40158ec88e2f0e0c1c78c9c8e2b0e1c75e46ed8e561bb2389c18120ad1c3e44588df122a05cc48d4099813202fa383c34d069e3aea280c4e10b210b3628082cc8e03007430546fd831206040b546f1a1c21bc4634838f1bb11bc61c4838b18e51bb67d58a768dbf06044c1426f8caa09bc31f46d186160a7c15d46b39d7a327c1c08eb0837317440dc46ad8c720c2a34dc0170d3510be21783748d47011482a46678b0a199a34ecf7f21391a6e24682fa8ccf005c28b84d50b0e0a0c213466580c61cba284c61b0a1119866de8dc51b8200ac679403382a200cc36e465d8152009a32bc5170379193e30d84568c67007446a403380661ae43578c0a8237039c08d4603a23e07022f8d0dd117117162fe852505c213d46f445bf8cb21172241c43b0905168e2688bce8b2f08ac47c4433822a10ca221c53508850e867ca83a08acb036c29cc14f0a4700cc35680028a4300d406245098a720e82275c61b08b9132e19a84c1032100ae06d8151006600ac35980f6873b0e7422c413d827a129e09c8026890b15b41964483892612440bf90ce890324f48b9916088ff08e409e904b1eb9006626f801888fb13548c2406f80de01ac0c640c18b1a030223ac15d031911be23784751b3a0fec6bd447587de0fc46c1446f9b32369a229c56d0e560efc83944518cea02c47b688c28887092c61b442584c22bfa095d1990b8d002e005812a80e3002c0384415801618ca1e7c00b11910f16005895e81bf002c06f43b180163d8a1afc00b0a410d2e00591bc8663002c8d343238016275a18cc00b237d0c2e00585968567002c4f042a180162e1a14fc00b0b450a0e005905e8493002c7c8421b80163f520e4c00b0c0506e60058474832f002c2f8419580163dea0b8c00b02e106460058666831b002c0cb4185801606e431a86390a8a3f5421340e3a2020722059c4b5095a148a02fc34f0362025414f405b8c0e46ca005c00b00b50166011824080571a5c3a18508801f02f4875400b801607540158ad90056002c071805900be0d7c8d986df001d017e071800b00be00ac24184852002107c1988ad5095a46cc7a5405f83aa199432b864f0d36462c2e290a680b3002c015864f01c616fc32e860905aa086c059800b0056193c07185bf0cba182427c82df0372195c1af852300b20a645de85a70379016607185bf00be0162044c4f90a45017e16f80e3055200ac155841f06c2002c0c88c0e80b301640df802b01c6120c2408c2f057501660c68059030a002c044805f01c60d84108802b03aa2b640c8c3851fc22a820c6c02b181d06160158b2e8113016401580e306b6107c1568b2e80b3002c0ea86650cae193c02c405f8056038c58d82ad083d016634d918b09ae17f4853402b8016038c23f848309020164015821708a6019c56a844b1fb610741f584b505aa07da015c00b03aa00ac0078089070e002c0ea808907062a6a02cc1d50cca195c327869b23160864175400b88fe120c005828300b22cbc02f818d001e00ac5ad8bdd09a6038c1f68195158902ce0c28bd707022a6a02fc00b031a003c0d780e3081e10545ec805f16b62bf460e8bf300c200e41a880db0322300c21283a516ee2b3404581510165064602f8bf308a206541248223032109262418481090a26fc1b389c6832b07f45cc418d8016038c0ca840f181e0e3c1c1818c832b002c124820108fe120c0ca82838bfe112a0cac4cd01c60fb45628bdc831b0c64550418586fa0e14548400b831a0614005802b03232a841c28c0e831b2ab400541858016017c0158bf2828b13447d2402b88fe120c303844a80172ce4275800f00b2002c23f848511f22c82005c3a9001e0c8c07183ed090612040058b11156e080401581510652036406d83b11701002e59c800f064608141e7800b08fe121447c8b268017003c07183ed005600d40a88b0b0dba0ca4357800a80b319840ca8145043e087427582ad00b209ac0d882af05060a84159800f00b20ab40c6818502d2195c327838d03220b5e153863e8567051410f8059055e0ab40ca866104d60a0c15680e3083a1984327858905660a9c23e42b38092120c0c2818d0902138412882a70abe05ac25d80bf00460faa150c2ad01c610744a3800f054201641f686610c9e2aa45488a8b09920d2c22187910b1e1c8c3928a79094e1dbc29585b509c209441594283801e2ce41d4847f090606140c6848502d223e45648b9102a2220444288791112222c185850d04e621ec44682d710fd064623f8481157e0544447888708c622220a2c2af054e0514141829703210d66286851112a5064632b818d0c9e18fc0c282ad02d619740c882cf00b213ac007847f090224941ac8657031a0be41e28bbf07122ee21e2c6570c9e18fc23f84851302054c527846f17d20f14314898c88df195c327863f08fe2ee45f4898102a618a44aa8971130e081c3b14443899600ec1ae43599e0619840ca847f090a0d62141c14501c619840ca847f090a0ab415782830c0e107c09383598aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x23ae329865b0cbe0f823facdd11a7e054467a453b8b4a1fd41f4435f9c463fc46cd83f51b01016629d82f300b20d7a46fc01b14f51f7e00a8cb88efb1df43ef8c688efb0df41c58c6a82870de43be801b0285234e1be8c589133229c44c8303112d05664d88159135d23461be8cbe9193068c0924173914221d44538173112d224e44c88a11126229a054c18f015121e618c81bc90db194c282443788d6297a21ac437084e185421a485d89b23faa3e0c4d921cd01b603691fc84bb09743e0893f060224ea402c9df100914462888a1a90b715b48e6907c90b30de48d08bfa90af0a84213485589b23ce2429c9fd10a6335c1c48cae90a70e3c1c58efc854713e41514851832210542f047a18036050c037426d831209b2082c1050f41212630c8190894f13141dd423985ee0be411c84a688c312f42368460900b212451883051495144e7fa84a705e912ee25d8512860f054c6774281860e201452183051455058e0b18378821b4344140810d144121367ff863e860f20141838301146d212e18889308ba3151c2e846098c12347c0a98ce49093277c4c2460982aa053c6bf41639f6610520afc65f0ca21822074c16302be0632073c02701ce03a23b5c1bd0ad715ac282476998923dac612446f8ed211bc1ff876a908b0c740b7484389ba0f3c31a855e8ce719cc7ec48418392149a41fc7650b4d0cf619e8e4e90671a2c5ab479b877a0eec8508181031e1e6a1cfccd5073d00f601e883290773b34695814f1b21191e3238833038117462ac85d0907325dc85048379a6a053c6cf48359dfa36842008f40906700d401c8ce4873f0e7c5ac835d1b9244446da48318f76396a417cd5b07fe3a32416c6530c921822411c65b104520ae32d86550b4e13121edc3db0c9d209e12582ba904b10ac49e467f84ea23aa071c08d01c5174633f85d0904719542d340eb837603ac8858237004d208638488fe900b25d44c9830312fd144e256855e86b30d644d1851312a11ff641088a489d316ec27442058ffa0814314880484e3246c13888d2840b3d041028e209043246413888d0903f363c6948f171e5200ac790481d898a0f0240dc4b104d520660308ac0902f067449442b58c960ad2274c4e90755204e4ab844c90230364403480f9daa35c41ff8ed0901b38fc0ad8d28901702347404809a28e1d723c8cdc31cd638145ac4701821e1e42365c4870e01006603f80188ce300bc5b941858aae061232bc66b0d9518ae03f8656861b19dc186461d8cee25ea280d0d50c5508d603f823488ef01fc23b447f8c3a19c20cfc19f1ee50e761238500827f04fc1ce421b819611fa0dec07f037906c60ea821a80bb06c402e4807869e2162339c6732175142628482e6900b387c1028f3c90073bec77f83ff1af920065798ac28e231c4444e439f9ce2392c6dc839f1aa91fa64278eea8b37166c3f4476b87e61dac77c47ff994639841078ed6886b0c6421a40e981d206323fece111cbd1fee3fd89b9060e0c044dd47fb92aa46044a64671851a0bda19fc671067d1d363a682ba8ff30c6432742438146090a3b4c9f30ed23bd4237454ba2160aea23cc54b0d0211e422a86a887c30f840c847f784f23e7c0e04173860a05ca0ffce0f1b9a07fc64f47e98b3203b23ccc7e913fd17462e887990c6a06423fac59905750e861d0842682eb05d48b847f39b9e2d6475947f19cd62d646e147ef9b7e2d6473347ed860a27a23f5c30113e91fa67dd8a188fcf03e407f80268fcb0e0c65f47e399423b4c1c78eca8fbf0e146e945df8896177c4f840e3806a038a0f9c1d503e6086e11d821a8fbb2c0c80490c506e51f6e2338a108fb306e47f747d7870e31b2143c5dd050d16fe0c585be80570fcc01540a9830e02a408847d5890216223e8c7d11d3909de4e6892d137a271413b89c88fa70c2c2e347d199260e1c73c47cf98fe287c76e83831df9176e2ed8504890315b424044cb8ba2132a3e6cd4f1c920ffc723446188c2266a3e5c4a9096a171a3e4c38f18d51f1e1c1838518e51f16640838b1c711a9e68d86a718951f0e29d823c885f01c4217818c8f83097449547bd80022a1c1c68b9e8f77398c1c18e568f73198469e465d85e60d7a0a2c6810a96183208bcb4b028a3942089c187031e044c08b83610cb91ece3f1818f0e551ec60859121216d1ebe778901f1af11eb63038fee80170ccc005830b08391eae0c78f6104d51ea620184e48f4f177416743b588020ed23afc30b0ebd1e961ea822c8e6713543ca45ed8ce617b217ec76505f9106e1858319083518ee26a867b232e18ec31b83308e031ccc2388463132d10de27b843682e30cd40c881710e011e8607e80268f3f187417e479d87b203b23ccc5d10c111e561e7855e85e314ec178474da2161072214c2db21d5055e0ab874d085237723c8d03d18490bc6178823c87370e6c3954789864e0a5417e42c18c920b023bec07106f11b9e00d86e68eef0a541674773809a3d5a0fbc21b03ed1dc683590be8ed70ff4237476988de10044f947658a621c0630e84268dcf004438043e18d52176c21343dd87ba0f8422346458dce19123b1c1a310cd1d7e18c841c83b3186c0ec47598f6202023aac40107fe3bea2eec5dd0bb2109a09dc13b08b91d4e36782668e9314d4213474581da075a39acbb5221d1cc631b863b0321) (q (ReplayFast.packedGroup 6 0x26cc27f89490f95174e206841f0f2221bc48f91630b5a252c41a83891dfd10364b590831d3e10322d7c2df010915963f884fd90ca21bc4608c510b9a042c8a9873c88a325a449687f2881b0984118824b147d0df6126832b807e021446a8217003a075a190c4cd152d0bb67d5903084e3098456d4125900a1d5c12e89810a1a19ca012c125004a322c88184f70c0e19ea012c12509fa0b7c0928993024a009447384d50a3e13d427b832b0e62092c0d384fd026b093c437850705fe0c4419082d310ca230416185cd026a1e14381870b216e23c4462887f05da2372121c3fb109d08ce10c8088834f135447391b304cd0496012824b14ee09848b08125004a092c53b826105d1049618b812c824709c445340cf881a1f72012c12509fa0b7c2ae812509fa087c26a850703c2147c47384b509ee1acc645837d1f5e090c012886f05a6050443288c10b5247bc628810b0bd60fb4241878d1196069c3a786c1077642fc7cb811f02460e9c2b283850d4d009609284d50a3e12d42ae81e109fa087c1be82431f5e13dc3598a8909ce239c10c908304ce09ac1268233046206240c080cf0eae0b4c24a822d0c92116c20b8025080a47ba20bc3c710410df60928993024a15741be84d50a3e13dc64584f511ce13f4466886f0d662a2410f850705a6402c20b844b10ca23041f688f90efa0f2c8f284510b9a2d6448d8405070a03cc3148ee286fb135428f84f7151213d447384fd0432420c13387ab049a08cc2258439218608b2195c00106560df41c58a9289fb13f4293441790de291410f82d312690cae000913b1531097e20b898907d5069e4378865119617ac3c6874f221209ca0a0c86f10ca23042e68c51021604d43c687850d821c0c08f90ed2255009612a82312216095c03f862d05762f540778029004a0a0443588d712123144085811f0d7e1c6419588e4804b07ec0a08025034e231c48e85af04be372c40c8eae84bf0fec4db41a79d72069c761414184ba1d5c4028c510282281c32b856311fd04960928faf04be458453b82e90259151e3449022860b253c2e983890716337a174c49d2061097e53b825f04c33f04182425f824a3ebc8b08a7722ae214c13080d30876020c2ae843f05c210ac12682310242097c7d582e9081a0a6c3d7425f8af20dbc12f426181a610fc7d781cb05a640c40ea81e51f563f0412682310a8e09841c945478d06151a069d1a1019e034c1ba43938eae201412e90ab02831c244b84125a2c204944aa8393048e049411881411066455c53b855d05be0b547a78bdb113104964af885314ee04948b0495f82820e4c1268853121611320a0c85314ee45840a0839312aa0496226844b0856049415782ad0839049624e9031024a255616f82dd025923ee6bc8d93071a316a1c9cfc114ee0c164aa8fab095240ea0a0c30502820b7416f8392860b0504123830505b6458453b849d024b2f6c09288db92a62282182c141048e0c141c9c12d22c10c16112849d14ed0506118855d02820b7416f88da828308c42ae824707260b6c168916114ee455c3788f4f02820c121c9c8530462157403f86930726236e8b0812122ad0e4e11882330672091c112900b03ca079c212895e824b1274112812d11420b4443083930249231e2d685ed90e6236c16188f0848702f40d482551e9a08d41214273918e23ec13988e2826b02c42f681351491265e21d9088902f32ec63c8816932b087c293499385ba3f9a0fec20303fa31b24c8c2ab052a111c0ec822c83a3091c63e81d1015126360a9815519cd262e31a86390661262688b841e930b33641fa8cce926b2334437886511922302486c15102aa35d20ebc1d704c9081e7008e8b040e323a481c90d120510de21b8a688fff1ffc62384b7041e24d24bfc28d225d245e3a6901b128d243648b8467121925ee4aa9008868f0d1c0c84125914a19d44308125112925e63cb85010f4212e2134c26904c925de7b788da919f16b446749758352090e0b68fc704850986126826104bd18b61188233020a1d322acc3f31cd1151e19c80170a8e1564112825503ca079c119897704c21154316897507c211224b8ca23144a0c044b849778376079c13081b892eb0414368495f820a1b44317425f82de03e407f84b881cf075411d81bb04be079411980e6893b1274804495da0ee3dd456d4957877a0eec0688f7682431d5c384812092ab3f047d584771d3e099224ec2d315b5044624e81108e8b0f5c317467784ca06240c78744893f448c6df8e8b041a323a1a1c1d71eb9023e33b808f068618a424f89a48ba732d41c78f0489fb181c1e4c47d15110f0e1e488e2821b1fec3ab825d1302174c08641f1a01207c427e806b0785254e1e588a28d2b033434a495180d60f024a7cbff1e65253620382990b4d251e59e82ba860b0c1443a45cf944e28a42e78a5a92870db42ed47af995a0d7c1c7838d0f5d1a9635282e085d30a64174494187be12c249fc2a11f1924ee7948f2d07f63baa49bc4550c7d044608882ce926b36940a78d3692631434482492d8eae1434402492b841a327a494cf3b1dee0fc478249259e863c041fa8f36922b192c48a49219e463cc41fa8eec92332684233899484db005c23f82f5096209b248ac6530cb60f82182c8a7060a225a489ce371d4e3b945478ee890030aec20e88010e99) (ReplayFast.packedGroup 6 0x3ac20c80e710ca21bc46090ab0eae0a2c11b828d004e07a421340e7804a137c2a483a90422095416980b3057603ac8c783a300fe039c0f382530c5d09360ea871504aa463c2a4855d234a00541c982312036093448f886f22c6050429d838f0b5a033a174c219042e3eac1df82e880af323c73980570235123e04a834d0d91117e7508e7d070e325a08dce8b1ab63a3473f8d031b7e393c2648810813f07a404f8f8b023611640c6848f03620bcc7d9412588a205dc4848883120211ac0924177818a16b40bb887088a334bc721815b1bcd094e0ea823b096a0a3c146864f0f36308c3688253091e1e82219cc531ac60e1c6ab440b9b863a64648820d1d36357c6e18f5b1ca503ae07581e90fc10e866a68e2719f238ac0158e2c86bf1a0c49b4235931a12ba073c1cb01661dfc0d682bb01ce0952088c0cf1e460fe46c840f199ba0e3c7a140cf9b2a3c9c1f98f30818b24744398c5112ee261c51280f10f6102ce1af8103004a013408880cf046a02141af840b07da0ab403f84df053203f41d183a9016645ac044847d094e14042cb812d01890446012835f08161044067882d00fe143c11a8b490ba20e8c22b8085055a0134154829905aa03f41d4822b035a25e40968111073f2f6c44941119e9e07c42cb837c819f00941d4802506be08d41708299055202143bd852709be01fc29a85dd081610447ba80fd009a0e8c2ae80cf073e08dc08283a103de04421d0c83f0c5d0e7e8b7814382421c52067c3370cfa034c06782cf02221a540bf845f028613ec395437d84e603121afc94500490d4e0f284b886573eac1df895c85cf19144814253897207e211ac02509be0ab416f8299046a404c10c825307521f0428f83a3081613dc1734253846a086428382a905a60b7c1568025009a1f04473855d020603f42808140846b0a641568025009a08d41d4875b074610442058253042e423c03482e684a70ab403f822504a625748b742e79d36394c7018e771b863a5c7478d071d0201841f88520854b323c73983871d1505de477888d02ee2472062cc8f1b7e39cc7448e4f1cfe340c742802f00ae0312139ce8d1d120fc4742423585320b7c012804d00fe137c1d4875b0746104408180fd08160a9403b8f7f211e01a421980630cca08d4432886f119631443a08272846b182c4118234854b0ab403f822504a625745174253855a079432b424d90ca230443791630ab2247c1a98975119900f62488713092500960128aad004a00f404240438462048201ec2db049a0ac4155918f049a0aac16982b1004a16bc2d48217043a07ec021855d00ee24f427e837d2106095c12d815704aa00f411881c1100a1d5c36a850d082e1b848588f0c849b009402185af054a0e7c126855b0496094c152852f0c9a196c01285af042e010c03f85770af212c41328f7f031206041d58495074226443e7424d854a193401285af0086093405e890b204611343e74281802a424a126c2a5004a16bc0218281049a0cac1cf4281854a14bc16d82d3004a16bc10e80430aba156c173839f057609542bb82310fc21d3412d88050eae0a04286835e85cf0b6c2d7821d00820b9c1cfc0e112790b9e14c80170caa196c258867307da253432a879708a10a961528ac70aba010c01282170b5e0b4c16d82a505ce092c133807700fe0e7c20e83cd0d4e1c0a1cfc55912790b9e2a4855b054a0b4c01285af042e087402180170576142417388d5074e1d142ed87e10c5e167c6eb42e7804a087412a8509054a0aec00b82db05a616bc10b804300ee3dfc173839f0c5e176c224841d079a1c0e381893c85cf3dfc2ad826b214208c40c4910b05cd1d1648b84488e172304432886f021644ac62890908e07219443788cb18a23e2481242a585b60b4c01285af043a07ec021855d05520a9428442c59d6a213c6e842a58a92010404086e7054a02f4485825512ea1132152c2a507da096c49e8157058a247c0a0884f0c523b7c1c18eec8d4f176c3a2450980861f3a173c3ab05ce21b428445658d2a0f022acc86f123e458c2d6866b0d4d010e0218025077201a4206c8d507550e7e14a897e824b34ac6f1815b1c81010e012808505be04941cf85a90ab6009403485650102010446a8f7f010a085c0fd80430aba01dc16982db055644fc206842b08761f2c3e983770cd2420c8c786a7096e1c0c4418e91232615641c48d548e071b0c74485591ab51a9e4378865118231442cac5cd02161cf2206c3650892034c485840d096e160e442887f10be2c14446440d919621bc2ca8864824b00942b2844d07da0e7c22580690102010446a8f7f00fe021410b81fb0086157416d82ab09d21dfc4a188f9045a18b42c18124873f159401280690102005402086a7085600a446a8085042e07ec02182d305b61034409843b0e0637c43bf870b110612dc14a839f0e9f24c480c470b9b8a213c736470388de458a361ce670d83213c6df46a7889611245868b45073212d484446738caa196c14c8cca8caf0aa485681048c5b3ac44278dcc8bd71fa46f0439b804e1a541cd45d389fe41922b2c025010a0b7c2b2459598a21b0a2b2c025010a085c10e80690aba01dc16982db1efe235404080150082174c2d484dd055617ac897859507da242c2b245958b8e1f2c889859504fe47541bc45eb80d225cc4b59083031e))) (q (q (ReplayFast.packedGroup 6 0x313206bc9411eb9033e0a88ed6818b276438488e10602223a054c0a91b1d02ce1dd8631077902a679080db1bc234a41908f2a811f12d42df87f881131cac1de857506f1020e06783ff07e23632010c01f0bc602cc01284df05be16bc1d183a90aba2b1c04186070c0a0084044824f06220a54621808f024a110421f84951eaa06040c1801101520dd43e8843308be0ffc0bb40a98732058c1de408f9b7e3a3402b833c8113008400f80830c0a181c01280b3158e0ea41d185af05aa0b7c26f84b70112110424a8f5509ca060c0088015057609540478bdb10e9023e0548c230cba07da044c021004a0ea405984b7003e020c3038ac70aba0e8c2d782d505be01fc26f814111262f6c0278247052e1ea427280f10cee10f410388f902360432010c01f01061814303802501662b1c2ae83a90b5e0b5416f84df025a0ce441c8021049e092c1888089088212547aa8181002209a2044c8f9224605ca010c2d505be04b441c86070b5e01fc0108121011e039c21f80ea810700941d1801f05be474c06b80831d0e36cc23e8abc8107035c012801f05be137c096808304960222041c01f05be04b406b802501662b1c2ae83a905aa01fc26f80210242020c06280899b66022413340838832203c04140d7804a007c8e980b3158e15741d185af05be143c09a8e8711f2027c06b41419e9e02a447c8831012a223a09ac02509be15741d485af05aa0b7c09681350496099c7a78a2e826b0b5416f812d1072474c03f8ac70b5e008409088f9011d049647c809f073d046e23f82f5027200ca078ccff1aa63964730802b1cb90086118847f04aa12c414b802081d7034c0a140e7824205cc3878275078619fa06bd16d1125031612382310a9502a67a7874703e1015e4178e88803f02cc03f802509be0e8c1d48549003e021417082bd0bba035c127824b052a310c02b877720d2063c054826506c204b429384490815015e00f8085016600941d480d7049e310c14a824b05c20af456383a310aa0b2c04f867d018a015c22f84330fa20ffc2058177080619843c186d50dee30247288cfd00563932062c3a30cfa027c42a855d075201fc096871b04ae07b43178a2f0bbe0314201808301ce03ac0a084730b5a03c2075c359111e190c2d683851e29039e89188cf08a1035e01284df0a9201fc00f82e10bba02cc56380850aba0ea41d1852701ae074412a884b17b6089c3fd88a522a621d44538897114615fc28690b481af007c293802501662b1c17080850a9215741d483a300fe137c33e82c91f46027c027824709ca039c0a180d681cf11fc28981ef084d027e1df900912ad023e7678c9f095e083c43a405380563a12019c695098a1caa00fc08f03f6157401283a9074602cc26f82d3158e072c00f8077008a088c140808106c6014c031866500d20fb404f80d705fe092c14a811b11fa23e46dd8f0701d613341c181c31a0200cc6ab40d7896e223c418809511f2120c2c1409f8396027c17f824b03ae247c432886f118219ac62887b505861434476409f87da072c0fd807f04aa0aec13e870b046209ac40d910b0aee0f6c06b871d11fa027c073814108d6243c1e388f681af20143ab84170a1a3c946c98f2f1a5a00ac78d401f839600940598ac705a6023c0fd85490aba0ea41d184df044a310c283851f11ce13dc1dd801f05fe092c14a81a7026a035c47e88f901d707ec07380eb024a05dc24181d9078e173c40b88ec83b323d44348b0511c505de48283c711e5050647f83c71235049623985ec81d73424716815b1b89039e42f887f058621ea06bcd5b191e39cc73f8dbf1c9e38a46ff848e803f147c27b83bb003e12dc44780d71cae396c72c83af1101035e04a88fd01ae18a42d58d0920ba371206bce7d070a325a04ace8d0c523a2200fc2bb0a0e050412a851f09ee0eec27a84b50a0e0ce411887ab04d6442c14981890872005406b84591eaa18941f683310cd20254383871d11fa039c07587f5188e0e1400f8d11011a3aea075c88510be190444040e798ee0e14706409f9ba2345c76c8ec709a20ae204ac757082e02544c68709111d025669585391b21023e04f808f0496084405980250752085c621821903f60e8c1698ac7052a09c402b845f08661f441ff80eb01ce45bc20183a10cc2070436a8697024a14b404a8a01072e0ebc73a4125991a0e3c74140e7a34a004441483bb01ce23f2075c271075201fc85081e711fa23e431780c501ce100c51740e78e9e220a04fc08f04960bfc1088219042e0754059802505a60a5404f886510de23048558f6f11d9027e1388ac703aa07ec2ae83a900fe137c85081e703ca18bc04f8361145e100c062844b1dc22abc25c40c581ce169c32486550189039e325865b018b1ce424a409fa14201fc51784490bae076409288fd013e031443588d721563dbc52040c582ee031423980f0813f220c0bb80c501e2119c443408f816600941d1855d231e039c1d484b705d2084412a8219042e152426f82d305761c5404781e906c203ac20c809f0876479c47c82a4813f03ac0ea823b00fe112c1298427094e027a0f4c4b7231e117c21987d107fe2a92047c1d5214208c4402825d0eae1f4462890ab082e1434047896e81cf02cc01283a305d20ea41088255231e086410b81d50a92157403f84df05a60aec38a824d06c2) (ReplayFast.packedGroup 6 0x170c35b433ba08243aa196d095021a0642187c4d12236071216bc57110590a3e25b887684db05a4154816c846f05bc27e8876842b1a0426b86350a7e161435688568427420c8dc41fd83fa3e6a103c021232104ce07684e10422051c8bd8f031f823eac53b82110e4903b6270807f01da1d4c326865509620cb42dc82d681db0a9c2708297028e09b204dc4e100fe3f9402480ed061e1a8429a809b0c320c5409991d9046e0d0a099c1e503ce081c21340ed80923f94270807f065a2d4c19d83a923b241048e28343042608540f281e70266009c0de80f9051e15a43508f5d031e03b41ee885286871d4c280826b06261b7a19dc4e11fca12ec2c8821108ed0cb62b79148861f0ea47f284e100fe0c3c08784b10b7244f419291d91ea2084c10a9160861f01245a98f5d068647640c0832513050b360ea9082857b163c06c8716856b10fc8e9426783460d52132c001109e001212dc80d1bc104ae26b812a81bf06b406f41b989aa06e433d424d821e0d0c61241dd87aa19bc7b286530e7d076e2e583670675051e123853503b6074c0098a7b04b613841568fe522f60a5c0e9824d0ade004481e82cd0b120b042a881dd1e8e21dc0a3875c849b15bc00b824d0b0e14948d9870d0f564314170425b848e076c0e9801314f60a5c8bd8f0309c20ce42c8861904b60cb4420425b94f616441878c4922c1076e12384e104b6076c2c8425b8422087c29a82471ed647040c482c11829076e10884e1055e0a5c0e88162834b043c53b86ed24022b6a014c1d9005206948b082db00fe043c0ed90eb14ee098412d8225054e0a5c1ce425b85be214c2268a771f5601cc28183bf09d2029c08284ca83b71b8c16082df05a601fc4298a77089a112c21581db044a0ab415784ca83b72b6c7d5850320fe06f4274847a834b00a48b081d90052069416d82df21d6043c45e885314ee034c216843b085622cc0ed8fab044a0ab4157846e83b741fc0ed86831091076e5b78305057a16b42868a1c834b120487e415795b625440fc402983b20b6c10b802902ae069484190eb127a01a484782db210643ac12d893c834b2acc16f82d311f201dc0fd88bd072614340ed8eef1bca11341f6884e82af00a4559807703b20b6c16f82d30aa2055c49785890cd2069212dc2df00fe3f8c226844b08560994274841c834b22f445c88ab034a144c43188bf0586173408586290e79055e2a886e30582085c7bf828100ee01fc02c856d210614141e085650a5206240c0804102d21e2434d8bef04b501662f885188053085c1408ab303b20b6c169852f00b200a43418537075624f403483b9211e1cc40c886350a2100a610b82db05be465c014908321d624f47f18069168a2d54847843b16de37c445940299566465c60b82171efe0a0416d82df05a607ec49e815721d6043c09a86e704ce09ac305908f0b2206040148647098e429436e83070e4e0fb41ae82c30c1221da02cc2d305be0b6c0ec852f042e2acc03f864b0cb614e486391eb0aae15140c080eb04d6112487585c3056a0aa402c893c8a7314bc0ec919705be0b4c25d85e10c96408c8f6843b060d14de09a8619066114be0ec82c10dc61a340c88481821e1202290d0eb0f79146645e88b9115642a44314513917a22e424487610d7e22ac46188628a23213415d42c3915e22ac45e82c310c50e7e0c4839e873b058c1ce42cd8ca60b34135875303120be2287cf9307d63252284c64b0ef10e061c08f0a89fb13f4675883689fb35c468a81511da113ee226885289d7137c01244cb897229da264c4c9071e1f92264cf15070a337a088cccd1e660e1c78740838106044225cc2df0e3e402a257cc8f091f0e1c739447f88761692239ca1108d62862233d17d232e13aa1dbc7ed1409017e02a805e83fb07f41db4461882a0de222cc3a7227a1caa22bd11d0ddd11464fb895b060227aa21bc0eb0871105e767892b1b990e867af83a088170e046c24125824a16421f5c9b50bde14421e1c6530c92210a1d7d0c91f8a090430f8456874311fc21341f792ce07da0d2c1a50ec50e7e0c780ed0d29051e0a387fe81e722ac45e85cd10c622e407988bc8727285450d8933215227921bdc5e71b721334737433d8d0e0c42198c10f21d60ce40c8405980b218dc3af885080b3170c15d85d300b22002190c8ab117a218c88788b886230dec2c440d5812e0352098c13108390c1e4598877115622fc45e876d10c50ba652b892280a7340c73f8d5b00a63a220ecc5550049017612c805c828f07640a342cb8aaa008215ec929124902a60548eca849b14641264237837608da152c77d1ee10a4e05e884484eb1a0c31f426f80fe206a134c4d10ce109962ba8942821b14dc086426385a6021212ec1bb0e91094e8b587d8849f135c2e2424d8d0e132a005c68f001508e6326826e846f15cc4d542358e6e118448c4207851a08e20fbca19142211ac4b041f1927617aa0f7c08d0201050e0a1899f134e118c4cc41e9a1ae22ea0eccc47041e24341838d1883a344f48a441a799da34e41fc8d3082c709ac3a981891f9d040601a860281f7040407d8026828710dc238846514c9050611a883a826305ac098813707d504d6087875321d5049629a8cb32089016602c81908243043c13390ea82371a0c7fb410d84c641ca075c64b11d5039e6918d37070e)) (q (ReplayFast.packedGroup 6 0x2742aa808920260ea40938d911a56224416d82d301e60b0c820814f10ed02260538607155a33242c285871dda02244ac8380811330442c28587043e18ac04483190616248204ec203155a3322044c0dd1bc5021e0438089020641f47bf8b7910b610ec1ba809d08220aa43594087813a040c208907d011215342a8885b008e0014203813f012e2de40438099082601fc7bf82a9053212fc17a86b302870ddc21784ff1f660d1c0d6409d8206104483e80890a9a15042a8885b008e1f7c0028407027e025c5bc808701320ab404e80df88220fb47bf807f0be2037c34781431f962a0c160838c82870a945ac8cab05b63e4a06fc5f1035a1e642178967054a03765ac8eec813b0bfc21d879306ea3dfc53b8c8b049a199c06240898206104483e8047012e021c04c8413080e0fb4156807f01ba40340ff808905fe44f404e879308a2258c7ae83c7196e1fba04ec10320fa104c208809d01123dfc06e807f080e07fc0238099010e403406f83ed055a23e414c814305b6149c3788b591225050e493896508a227bc1ab8962811301fc2038413020641f40028411013a03740ff80470132037c04b8b7907da0ab40448f7f028507fe2ab809708b20a74132414391f2050c18d862d03f6105c7c081fe828706b42178142811310ec0448f7f06ea050e53b863b0d650376081841120fa027404b800516f2465c06e843b01120ddc7bf836481bb001410980df008e040c3ef840720fa04fc5bc8087013210441f682ad1efe0dfc1de80dd06aa050c378850d13b50ef617f807f11f20e6c32a82fb17dd0dfe081907d1efe1044154915686cb084c53b40df82062de483e843d012e001422080470132037a1aac6cb14cd0b5e4b3847281bf0b7416a80de836b06d4892426590564732121c7b720f9024605c8026800b0d54055836500020ac41bf82ad000a02445d082431735024615482b1012230e415680ab06ca0dfc000826507da0fd40048c1f089a1114215860705ad0246199833901220d94000837f01560ab400286510562196431f88cd123e11b442743af8ca2196431f833517422dfc5cd8b67170618a417288e086ff0ab41bec1fb010a08221b2c09106720ccc1b2812d06b62ac21b2c35505be0024208844c86ab19444c740918cc619442c4809106132c2405340918a3a0ac432c86510306197c05580090752024424a844d080e169c31542d797ea0dfc61a42a38cda1f6c50c427b85521044042900b08220d8c256808505020104083808100ca41540d482a31fbe0b7c224827b08710a8e09b8b6104920e942df427b8c96408a01dc0d902a60ff401d8bf884f3137410a898a84d3103c8d6421389aa465c109851e84bb198c326865b0b0a1cca12dc68d2021034e06990a0821b0eec08683bc842718042f9873281bb0d5479740b78b1a1792053c55500fb084c2c285870012030428b84d500fa0974185829f0632086405b821f044607ec2be80a70746472c03689dd01ba095c2f8837d1e12386403084f10dc9037606085170b0a029c1d180090b0e135403e825d06320864367821300fe1234185829f0a6a14a45f88013234a0aa420c40a7842616142c380090182145c26a807d04ba0c6405b82230432037429e80a7075e420c1164213818201f405b82230752211c0698a8880fb472c05b80c1043e088c28b81fb0b0a01f41d1821300da0eea06ec06d151102de06082230012161c2c284d500fe18ac2a083190bae02dc06e4213875217c412d41db86360b8206ec9150861030604280dd01822a2206ec175239603720e0c58709aa01fc0ca82a1061214920bac5551e0503762aa8aad01820d6c26a8507038203747f581750746227c45088a513ba273c33a81db1135037655680090b0a01fc0e484c101ba0b548db88df0545070655680c10012161c2c284d50382145443c85d483833fac06ec1751121030600484f709aa14942fa85fd0b0e161403f81c9079e0b5c2d080b7816e0e8c03e40b789ee01b43d9843480fb02dc1568009151213dc2c3858509aa01fc060825d06320c2c14f807d0426034c19586a90eca15547e2407d98de2a24423895d02ea19e403e80dd0716261442740dd92fa3bcc7548caf1dfe34740e080dd00aa134436a88070dee3b9c54e82e322090306637800922062a2427b85870b0a01fc2be826104f605d433c807d0f8a096413c88a90de6150c36b830b153e32bc1348efe816f440c544836518de02dc13d81750cf2030403e40b79512440c1b2800909ee161c2c284d5016d0d9610f8365018e0a9c1dc4365843e13dc26a85250012161c2c2807f04c217f42fa81c9079e0b5c20f83190f7e0b7438840c18012214c2c385852206135454484f7037e291c05b87c504f605d433c8259018109ee26a821912f503062be87f6816f097418c841b06160a7c3df8827116501f600488530b0e16142be8c6f220613542838a8909ee0d947758cc70062134c54f86d50db61b643a186f500fa363c13c82591c7e097418c830b1e423cb44a580f5018101f6663857d01de2a7c36c86f50daa1d0c2698031001209ec03e827904b238fc12e858b06320c2c14f8f211e5a3aac1fa90ef016e43ca1eec4d7226d03d62c680db0bf21dbc73280f50b6619ac30743b980260e760a391c88727136c10f84f715710e361f0846086ab3bb41c68cc88687) (ReplayFast.packedGroup 6 0x11c05f8161000a11d206bc07f01ad064625683da823b002c2c440eb8372047487f85350aae06ec07586830c6a0644101843b0b7212c411f41b9823a0d0c10141ad88fe2b0a0cec19b033a219a08ec1b90d06080c0f6863f04721a0c10181b903da431c0c087930aae14d40dd820f0cb603ac2ee844907da18fc87f811d0d423f140d6872b0822100c1598627163e0a0c0df8c4305c207ec5a5811189920442141c2a7065e0a0c3e387c885071f5c6ed420f8d06080c0dc81ed0c7e0a0c107423f8a6a211c11f82058a7a0812141c683040606e40f690ff032218fc18a85570a6a06ec11e81ad0962100c14a83de83db1e4c2ab85350376194c32a861908aa08f47e28a7b04160efc00d822b08760dd428281e703da0b820d3c1a70506023c1f98d3285070fc41ff8ce884cb0fc462e425398ca094c6a383f31bd5094e1f883ff1a8506e610190ff037218ec11cc441041f0c54105c6a11f8a29ec102c013234906e686381810d06155c87f8535037608e40dc84b509ee13e4150881d0c321d4c1024203a3d6080a102d0ff0a6a06ec822857b0c320a840dc42038a6a1b142c884df10a5074e1dc81d2835b1a847a241998a6a06ec26a85530016161487f8253038213e430c87530f8504fe27b800b027d064e2ab845507c105ce1d4802482e331841c48c56824700bc01c8c5a819b048c2ba80cd077613dc8a241238aea0eec1b88b37081903362ba83bb09ee0efc09180cd085203ca066c3bf0aea0eec27b812301e61cac066818f03120db41b88193067a0c443468171055a0a9c37e887723b2073c14b879d09f905c627b80f30a06089446a8081008a00a2091c5750e5606041dd83bf02e2048c2aa850309ee02145ed812d05ba04b440a87fd025a19a434883451142254c09682d1112a232443041718aaa15d41dd837109ee140c8188081008a0092091c5750e5606040c483bb06da13dc28180df0aaa3f940968317025a3ebc1a482ad0c921a14345816702460abc60a844b040a05ca079c7011fa1037e84185032141023e6ca808f01e6360a047cda31b2a023c5568c6309b2037c303851f09ee0e146c4408f9b2a36a41c18d89011e1a8c631410583f6021206fcd65020a07ec06f8c630406083c6a58da902d313e409fc7ad014d04162aa80df18c60414047c08f1b510416005889081bf037c09f810519e2360c5568da91566351c26682b90746362a09fc1050752360a082c0f31b29037e5568da91566037c6a340f387160e246318aad1b51037e1058d6481bb05541ac408f871e3652044c00b005201b632886630b11008e0b7828e8017029c28e84d50b0a161c03f81990016004c00d80230aaa1544315839b1f9601b480983a90746023c06e85f110ee0b5c04440dd8036004c35e8ae503060d2c22540a582de17c4050c14110ed01b6053800b003601fc01180130b0a0e6c7e5862b0aa215042aa81990a3a13542c381fb043e01b418c813f23be113414e875f07560294050844b069605fc06e816d0be2037c31640dd814e161c2c2851d0332002c31581fb043e01b422682a90ebd01b603f80230036004c2c2839b0aa2155432c8001206a17c40448b250546213a005c1990a3a029c226862b00da15540cc851d0a2e037410f85510a8213542c28587014e01fc0058087020a0eac22591ab0c2a03ca005c5bb0b0a161c005875f083a0cdc19a90ff07ae0c9c400410580fe05a408240dd80fe029c1b085410aaa066428e844b022a05c40d980dc80db145c31581ad0b0e16142aa8103053e0e8c03680dd833217c406e41698366112a07dc189030205a2036c5850b0e029c03f89dd03261cac036842b06de0c2c0c4818101f6445420e417180fe145c26a8427033214742c28587014e05c405583a9043e099483e80930ebe1132132c3a9015601fc213844d053a03ec049417183321474053844d02e201fc28b84d5084e16142c380fb04ca0f5c21b837705060a7e10f86c70ebd0a0e1b083a321961af2132c1990a3a112c053417184ca066428e80a7089601fc28b84d50b0a161c30a81710aa220f2132c07f0a2e135421381ad0b7606b428b81990a3a13542c3807f084e161405382652026100c1b083a310ee05042f881930e560a7c1cf426580fe109c22583d7020a10720d6c1990a3a113405341998a3a145c2c28587014e01fc24a90410306066422484790aaa0b4c18341998aa2066428e85170aaa0bfc2c38793208213542c2850700fe0c9c0b885c9035907fe1c28c92835b22f44318c79115d06660cc80a707da161c24a818302fa410428b84d50b0a07ec03f862b06160a7c141835f04ca404c10f855517de0b120ccc07f0a3a161c24a818303fe194c0cc82bf02fa1e4c82085850aaa18ac2ec8283043e06b215fc27904e9066628b85550332029c21d8587092a060c0c0817d0f26410426a858500fe14cc2138f95053e1544193879f0a7a108c42c90a0833306640ff429d8752021c3af41998b0e1254329817d08ba06643c990410a3a141c2a882ff0b92244465d887f11e211ac47442658616087c15d41ff89aa161c24a807f05a6087c0c185850322146c28b81710f26410428e8555035b031416140f38c360afc7ca40dd814e16148c4808920260ea406e821f05b60b4c16140dd85fe263404ec16f10ed022605384d50a0e3a2430391b31c36)))) (q (q (ReplayFast.packedGroup 6 0x141c04985a30daa1b6c37087430ede013c5bf910d1726163406d83f9169602dc1e890f70cd603d47b381e2809f2c3c0028ae10126168c36d876f0dba1ae436a87430dee1b8411d8009163a2a1c02a850709a200e453680d90b1e302404d8b9307f22d2c0da83d321e63de405b90f70cd604bc07a819b009e030c55d409b8476002458e8a8700aa2c3c0028ae10126168c36a800109b2134401c83350672100c8d68f55156a004440390f5171a2e24882834d015e2d9a049caad0411001604980050012000411d81d5066e0ccc170827b0449024e002800120de057c2088944800b0004809800880030274000800507122e3a002c0930136028c5be800515a60ce419a9105180e02ac1be8b3522520ae2055c0930136028c8968b7c814702b405140058156001412240ad81320092051c339066602b4612409b81260cd419c8b6703b24112024c04910ed024e00180a3044e026c11d83350306062c19c8333012602ac0b3825510ee012412c8c2513a2274c1808bc9015b002c87540a3844e026c000800500060df412a80a3161e2ad42698cd28147001411d83350306062c19c833304b227444e980a3060205b443b40a386720ccc5e4809921d501260248ae08137026c04ec1d90cc6194419c8333184a0474875409b85522b840008003161e24e45cd409980160c22045c42b228501762ae831f1891013e24c878f016100b6401875507fa3cfa001c02d000608748bd4003805a013c00182a7055a0ea40b78c4710ed013e01684e1054e0a5c15782ad036e013c16d8211043e022c02e9161021e29dc42990fd09710176079813522c1013e01682a7026602641538fe500060ab4623802d054e04cc02780c10726322c43b8a171849013e3809160805b091c0e58003009e0a9c14b82af03b2074c0ba82dd010a0e8c293805d198632146528c99037e337a001c00303b200b203ad18700bf181c053402d800600b403b82a7055e0ab437e805f1fca026c05c82db05be084410f8a35013a107c20e80a309720f6403a81ce8147107c820843b0352419c25d8130813b01dc27d833b22c100b6001802d03b2017e02f8f9281333f4404bd16108fa322a02fc00300ee0b6c108821f01da00a404485208093053c5c1402d800601dc1538297055e06dc1288fe500920e9c04d82db043e022c8ec809916f2025c17a802d00be0b048f185510276458408790fd10a6050c53b405f80ee43ac8b0402d8cbe194432c806d06620eba001c3a900be084416d802d044e000c1538297055a05bc0e580ed0a0e0a3c08790eb10ee1624160819d0d021a3417b88bf17de22e445788ad0c2211c419f405f800601dc02e402d800601dc016805d9e063f9415382af055a074c0ba82dd05260a0a016c0030a0e0a9c14b82ad03960b6c108808b075203b402e82c105ee00b408785890d021a3445c88ad117e1dd404e405da1d600b61c78e2880070abc156805d00be087c04587cd0752013c14b821f011638c406c82a71c6a00b467d814f000603da045c21f039613841538297073a051c0518125208a0b0417c40038d6a1aac10f800319f5017e02e804f054e0a5c15782ad1fca05c411c8cfb1c6238d40a780d90f9a148a02ec04f00be033c11c80ad052e0abc02e8f030116343c0a7829c8117128c016858f05ca34ec7de814f0116115a02ec05f0472013c05682af03f6072c10880c70b1e017475040c7809e017c0678239052e1b34142405d8942129401680d90b1e34ec712808b00aa017202fc04f005a02b425082af04a23f9411f83a7024e07ec10880d90b1e389478f805f1d4102b615380ad019e09447f2809b024e084473180c71c29033e02782a7052e08e475280d91a3213941f680cf0a4502b60278297015a08fc11c8d0f029e0a1414ec1cb054e0a5c15782ad03a63ab40ba8faf108a222c1e58888850b0a9c156809c847f0a5c1288fe50136049c1088e551c12031e12c88a8815b013c01682af01b20b9414286ff0df61ae43758fb9015a031c07b8153075234dc11cc2af043e05d461f81d2818f0ea41d18d2507fe349a056c6af005a053c04580ac809f013c16f808504720ab4063804f05be0b7415781d3847e3c0a0b8c24703a503ce7f691970741013e5598239054e0ab402781cb01e613941d4890b02e202841c78c55188221da0b8ccef1b4a243443b40f384720ab4063c8fb01e63872027cab3009e076406340f391f60e3c0b840c784720a9c09980f322c1013e7f28ab304720abc15682a7052e013c78184e502ea031c485802107660a0c6ba8cef1ace353c6d282e5121a21f2141c359188e05061c78140847f05d40104239847208fc0538994847f08e4053821f055e0b74042823f014e0f2211fc021024d08e611c83930c0e2ab410f82ad0a4e08fc141838502ea315a141c1751aed08fe0ba8d7884730e4c55682ad04720e2c205423991a6316a091c1231a8200b4636420f802644fa101c09f11f10036042800d043a34f2006c105001a2ab46b1400da1e2023c2688baf1aba0d8c6b083ed0752338c01a81c516961b5431487431aa60e8c8da8d59001a05346a8400d9a9213bc268858d008a0e8c6ac800d0a5a3534177844304961d620f6cbaf09522d520eec3cf084d06fe06c858f14f906d61a881b4832312d40c8409b84a2026a0ddc43b03b906e62a784ea817f) (q (ReplayFast.packedGroup 6 0x1d840a5c7050f0e029209cc2d910ee068c2e68add116604dc0a5845b169a04e41e688b50ee23fea0a5c10b0cea068c31188ad060632f43c5838f229904e616c8877026e116c5a683cd116a187485f86290e421d42099c487117643ac0f482cd0e69049608780a7207904461d4811081d303a4193411781a240a2088c05f0d0e15548c3810f0fa903ce16481f28117101404540ed813618d409240e78376192c32480f281af00bc22640cb801605b2060c0030449026e31e801702e9023e2ae809a810736ac6e08cf31b7a36d43918c66805f15742a891eb001a103c2ff80c7089200542dc802e80ab02cc011402f801a103c2ab807f0d0612540be817f005e15141d1843708ce1d2a017c42d02f6055409c400d801a0fb4272800d07da155c87383a900aa003412983ed0aae1a0c2488363011e00bc041855d00fe189c0d385450aa203ac1c2838f1eaa004400a80c10f9a06342888637028604a42f1843f084e45a40b5858b03f60c3c71e40c19f0e056a059c10f1eba43aa02ac55d001a0fb4833868307460ea42a8849122aa035c1f28133087e043c47380c1016607ec02a40c18d060e8c8aa800d07da035c24883e5085615742ab90e706c60ea4099843f11ce043c219811107fe039a059c6830746455400683ed01ae12441f2842b026610fc473855721ce15740878363016610cc1ff811081671a0c2a883a322aa00341f680d707d212441f2842b0166032c12b855d0aae439c1b180eb026610fc47380c1022e03b462f411781da337466083e3190503b60ad87cd070e38ea060c68309220e8c8aa800d07da035c1f28133087e239c215855721ce13942ae810f06c6319c0608d4481af00341f685570295030600683ed0aae0d8c0608df5070e377a060c3ff0fa100d60f380c0801b0034115818a801b000c3418495030215442ae81ab001a043c8758c491eba09ac0f28b3701d500360c283a90aba008c0cb80ed0d0612441d183a922aa061431385570aa2125401a85450302157403f83150c6e0a540ed81fb001a03ac11281b1084e162c06b84031165035e62181fb0c4e1ee406b84cd038e060c36d869f08bd00360068baf1efe198453d84cd0072071436d876f022e34348028e2e830b1a0c24885570ee500d66e38ea11d3a342c74184d1006a1dcc6858d63203200ac15e8e93035a3952076c5510d0603b40c2419ba3e620720c2c3a9155a1a0c2ab851f0aba06ac0a180eb092212548098181030a43ac0114197831a0b542a8855d03560b4c0cacc4903270214287418d8aa20b4c4b6418b8aba22ca0c2c5771eb9023e668808f04ca317a0c1c49d04490006000819282f700040ee41798002084a0bac00104f105c6000821482db00040e04029800200a20b5c00108c1059e000893e82bf00043ca415580020f0a074c00101d105460008730828f00043e94143800218ea09dc0010e5d01be000806e8273000420a413580020f3a099c001078904c600083b0825f0004191412d80020c2a094c0010541049e0008248824b00040cb410d8002063207bc5fb080a04aa07ac0010d02185c15040f3a1360f5474a40ed8c0e1242038c00102ba1f9c0b0807081b31a648f740cf846a2f3425e8a5308e2294203cc3fd00f1032e00081290631031e20790428187063c46c40c1a37609ba05bc001030902be0d09062815b21dc3f583b6815700040e440a5a2560c3413e85a90125028e1a98500813b0004347856f1ed61c34065832c813741bc1558236813307ec042800317b5024e00182ba811b428429e810c80f30fec047405382f6029201bd0b3117500266818d5b1d1213440498729006e399c1d180530012100c743400989ca36fc6ad85a909be0ea43ad83631a060e8c0088013002a3a2402b8c8f1cfe014c0a8808d01261cec00484a30b160e5c22783e880131e041a784d10b5200e40d785b50b6602542f18e5b001214ac2968e290496090417182ef1c9e0364567832900f22cfa004c0010e760d3c3698395072e139c1d6844f06ee0fa400485a10b3a065415b40938d761ac40bc406d8b1a0fe406d8a3880ab3c0c042805500da32541c28e7b0cfa2f6c448406d86b20e3c6228c9302a2055462982a9190d01561f58e8a809f02148b0404b802e08c410d82fb04aa04e40e6802703ca075a024c5fd13f5002674584ed1ce500160ce8c5105d1000600283330672198c0258651023a43ac02480010012103c010404b86660ce40028c250aaa04b2024c00506720ccc024812d0ca2060c0048495201501260368099000213640018005066a0ce41998f550096004c875912f05560082002c00304762c3c002820101262e7a002c04f1742000400290f10011001602a80050bc608ec0ea83370666089417040058012013c5d08001228209a400982ab156a001419a818303160ce40b5912f00910156002804f1742000419a818303160ccc02a85fd05562e0c0b5896500124504134820e80ab002411d804f174200040ea90f10bfe0894452404f961e00145708039047613440278b9f0402071c36d876f00aa2e4c8868b7f0b1e026c2d983ff1735026e2f18009000201545c9823b009e2e7c0ea833706660b8411281ed1519015611d8b0f009e2e7c100800515c200e40e386dd0d721b543a1858d07f22d2c1e98f7908d62e6a027cb0f000a2b8426880390476) (ReplayFast.packedGroup 6 0x45943a18e8500d20a647278e8904e6053406bc3a31cfd023e00180691d0a3a348098e6707ea1fba02dc4d500b501a60348e850562356c1f98e8880d3008c034800303fa023c24f406980d2356c837804080d33a142ff80691cce03dc745807501ae1f2a07bc0691cce13946df829b1c9e164c0118c8f1656133436a90b90e8604a41d28e890a1639fa034c35b0083008c8b380a51915008e08280230256008c73380411ab60fb42008e8d0bfe11240208d5b155a008c73383f7104a3a12011c04121e2015c01184df175d008e0828041010a087487880231d110106020808104f60214034813d028a36fc020801d020e00b474481fb1cce213c49e83ef07f6002c74280f71d19051611084e5127904f6034808507da1044733813d044224f209ec08503f61b02095ce6700061b02094cd03029e0aac72d40db955a322a03dce851d1a000c7338aad00f6399c1fb86c280f7036c647807b0769017631c86350aae151403f90a100ba43ac2dc8427094e04a41d1893c80bb18f431c807f0692060402e83c081db17fc20791f48073009400184d5046603f455684f309ea465c27b815101da2a2435982a50072122c26881fb05b600b464590eb024221dc0e1908302c603ac36e88f90532402c39383ed0df23bb40a98d788217199446a40fda2d20b7c33d40d58132080c24f40c989aa007a049c665166d023e27c807480f3014403c4061896612ac00f403982164562003c00b000e00d42078d06800f34340038d0703f6404c2018ce31a0a342401c821f19e5001e68684d9003e13dc68084f919ee0184273800b03f613943e0836319e6338c62285a30daa001c3708d0721322aec224842106d60e142b38905140e241a01ac12b005e113404740239d0a3a346df80391ab5007e292800b0a3d003600f85550019007e006801f0a4d00361d484d90046149c28f8035232e0d84026800d089a08da011c3a90016029c0289013004500d600589e709b2147c27c83a903c20adc27b84f5006a140403f856506b6141c049901323b610c445888a9117622d42b180c921160352049c00b13ce136428f84f90752078415b84f7006a140403f85651eaa242c07e8793012503f67aa890b11f2028201acf55003e00d407e890b05b6024e875828e803f0b6c00f4035806a140407e828b0125047e24283ba81a7181c05380d281bf3e4c64340d38ade461a052c4f700eb0f7400582ea80a301d402880d31172029454a40d393c6014203ac79300a101ce042885280a3309402880df023e17c402884b309523124612807f021e43f434680a709f204a43d187530f560bcc3d38a6e80a301d408f8c49184a01fc0878fef04b616242f88085214220e483f9083077e034c03983a3074e04640de8853052210ac2848003056201441cd813d0b3501d6624810f00e9047e08f81451891047e6128c490aa2043c8c3825b0582021417080032246202408f4145821e01d4612854109aa043c7f7816d1fd613d43b487a30ea6063c179915a813b02743d141398f2623e2085c10b0716234209bc789004504ce0058224824f0a343cf40d586ce1cb41c8406b80d6035208fc9ad19b5047605288aa81233dfc048908f00c602fa085cef11dc60e1465a40398072168c36e86b90daa1d0c5a5849b08d63de207fc087048503be346811c8163375c46a40af80fe00fc7bf8fd30ece049c3198026811b06c40fa407987d600dc745402d80f21574016807f063e16e42de808d028a0652046c6350c7205c40b34079815e01e4046802d09ba18e42ae831f20ce16e405880b316c600dc74340b180fe002c30640af805a18f415886fc80f300b431e8078811b00b4350829b1f3901e6158816e80bb16e42e084c4805b0c94016807902dd00b62a883a9005a01741698325000602bc03c831f20ce1bf489e801f01621d3420f8619214612e4423808d074e09ac47c8217043206948b340b1803e22ca016c079015e419c1f683a9089a00b2057c2df00b90246032908e80f3040c1928551015e000c048805d03f6419c03c845911f2402c0f840798aae15440578003012201740fd906705be00a4805911900f102be0818944812302440c08189075209b2048c05d03f601fc833800305be03e408180ff089a1a542a8807991f207c202ec09101f2040c07f855d00f201742a880850f82025a02ec31f00ba066412640798aba0c7c03c8551189101e62ae808500060c7c83380af0aa20c9489e80791e9a157483381e90e560e8c02740af9b7e323c745820d02b1024603c832502dd01e603c831f010a15741d482e10222312404b407980f201fc04880b90fcd024603c832501260a2405d807f012101e6192831f20ce004400e913d03d6211c13182d50aba09341d481170aa223e42939166805b200c01680791b3d029633a88630346042c05280af0ec2122405888bf063e21dc5538465116622dc30b8148816312242e68add033e118c4598877116e04dc1a040af814a173408586750d7e1c143c390af058e0da416d8890814b042c33a81a3115e04e445f814b01de1afc3c380a5015e047c058887702a60e3c65e40ef915e04e445f87190ec23e3c11485510265029608586bf0e0a1e1c08f80ef064a02920a5c10b1db63fec13382ff0ec203bc0a541398b9a068c56e82d9116621dc0818139116e118c76d8ffb05fe))) (q (q (ReplayFast.packedGroup 6 0xfc0ec802b03b2125c01e403f80920ea426f803f108a0c7448590e6809300fc0ec83a302e6125c16d80850a4e000c06a88db00d23b2c7958d2901ba3ca201fc497005600f616d80788057029c362825d0a6202ac03040078a0e001c10c85fd09ae002c15582b105b600fc02482b70056026c03683a9074647ec1dd80ed158e01bc01e84fd004d01be47c881e807f00942fe802a804f009c43f403ba11622ea013d15d1115008e49e8a770b5e00ec0118025021d008e0118a771efe021403f8281004e00fc014403b8046428403f8a770f9e02148da86e90dc6096c2b58f6b05023dfc013844d0896030c01f87a480471f3c53b808501c2008c077844b089a1b8c8da802901620f5c3b5402394ee02140128428803f014404280de801b01f4303806d00162ab4028800d0752322a006c60700da002c0288aad001a21dc7c98c87188a053c0118c52801b002c028807d001241042f88aad0c0e416c00f8003089a0b842258f93020604640d98c6718a6409c127800d192e4124644401f81a6002c0288009003e3ec442e90a11ed617c40c09046803f034c556806d001601446454007800e007c2fe806d01b5007e155829b0006001c158801e8057018404d86c4803f3a747378e631caa358c1bd803a800f01bc003801f0bfe3a6200fc3a900de001c8379019003e15740168876803f0e8c741906f1ac60ea468584dd23f600ac749400789ba17f455682af003e46cc04d83a320de0ea425a87cb23f60a6c62180ed05560fb405384b7010611a40fd800710160402037ce9d0bfa01b473c8009155a07fa035c6a313e1005e00b8936808f13d4064400f808e003c224800f0c0a011c0b084950889011e05e8086801f02f40438165008e005c05180f9001e01bc05e809102ca3ebc05082ad002e05740b08047021a04bc34a807100d60cec11291ad191501be0b28faf087e0a6400b815d02c20b84352811900de04bc3f3400f82ca011c0ae80a1002e05842268605200e02e408a810d0222003c02d80d10fcd028e05c81148143011c0b2801702ba058405c81150bd20432013c02703ca140204ac1a92119023e2618190811710ec073407b932e107a000c545000101d600b83a080c7423c03180650036076405f406980d2229428688a280d302142938069192a0c5c0284069862e3e4a033d1970b220e8202dc8f90011015e16d805080a715540284041874e0efa01ac051006a22e402882d3023900d616f88bc806300c41d18092806300d42aa83a9008a005c5568031008223e42498491166e02143518f7f050205f4325864d00ce1414051862f039609fc89740419d9600c601883ed07520e8c20884030e3a00d487885550272008201ac3a909be00c4020841100ae2ab4029803511f21e4c21d802f161a164459b806702421eea029c057155a0ea401880410822016c01a90fd00a5016e08791730f7600d202bc04121e2137c02b856d03a1015e1d186a3077501061d1809300ae010455684df0f2647ac2c891b50d4604844184057808223e4765404d80a20022020c041075208da020cecb23960e8c8eb89dd0be100d60b780a0806301143ad401f89ae007a004c0091d0d008e8098c8a8013000c0048e8d0082002474685ff00621014026805b001646b401a4009806201d420180751b7e008c0348e8900ae356c1ff8008804701d474480571ab60ffc6df804d0062008c3108225001346b4004407580ae356c74483ff009a07ec361405780ae00c4203805b09ca01ea02dc04d0062008c112862100d1015e8098031080e008c30384490856322a026c03100b60fb4026808f00ea022c8098056811700c402d83ed009a022c0118c8a80eb17ec03a80d90e9603d4293408f8062016c1f6804d002a039487d919a811713dc21590f506e600747e684ad0b421a642428130809b016c026806900ae008c018808b002a031c8b3404d8046023c0269160811f0ac47468e8b011e36fc2668023093e00c4072805b07da323c1548299020e396c727802d1656163c36d876f00d210ac05280950b6102961f685e30b5a111c7d78276811f00c401187a922c101a67458023095d016e018806900f61ea40348023093e016c6ad806900f60134018840701ca0ac415481071cb600b404a89c480f7008c8b340698046016c6ad90130062181c64586991765016e02d860700d201b627b80c880d3000c011805b0c0e00c4645840310ba07f444e405b8046323c7458003091e01a4727803108563a2c0118dbf00b613343b79167080611242f185ff21c63a32034c0310856008c1f3840322cd016e36d80310046323c6df805b1d1a10142cc804109c62cac74585fb2282149c2e3801500ea03d43a5405b9b7e1b6c01180310b46127c0fe860710ba188464540318006008c03480311d1a103c1f6805b093e04aa02dc06900623a3420780a501b500c603480230062000c6df805b0822356c2d181fb093e07f4303885c80b7000c018802322ce008c6df8e67153e016c0fe40319d0a163403486d50e8600c42088d5b1d12142c06b40318dba1c9c03483ed0046323c7338031099e0d72034ce8500d23a340018dbf09a2023c6ad807b0daa1b6c3a1876f00d901ee0478d5b000636fc0348e8d0046168c0fd849f03fa181c42e807a811f008c64780031b7e023c7458b2b011e3a2c0118c8f0daa) (ReplayFast.packedGroup 6 0x401a805b002a02dc02e85b70b3202d41954019808223e200bc00d002a001c0604015803e0084002400f801a088c01483a7021500160008035006d0006000800f02e60094837877f0002003426e8007001e05cc012855d0f260e8c155829b05a60b7c0e5854904aa0014248849501da43c4063817d025a40c4009827f084900168fd81cb20de16a403f8649000a03c4062804b05f205f40c3849321e2103c2248183086d001633481cb000a41341df80c500620bb438a4005800a2194460802710de16540a087b4801f003c017800120ce16e40068007016e0abc01e8224801f0034000800709ba157c8a4919709760b7c29985c7001e00545a3843b232a008a00ac4dd001a465c2c882ab053601d416d8007015a00f48ab400f8002137400682df0976171c15882ab05b616441d4840f23d20152000c00d0002137c01783a30f260b2c10380030abe45248cb801706c63d54008802b001e005409d91d2802b01842248a2e801f003400083a9005e0e8c3c982cb0006137c2af8591232e005c4a283631eaa004410391490976005400e802b056a018411282d303f200640c48789001e1c52015c37906ee0ad41df8061030500762a38b472046408457280fb0892192c1f4872b22bd005e000802f09be1e4c16584bb0b220e8c1d4807f06c2005c5a38095082200cc07d80b30039005e000802f09be1e4c16591490b22081c1d180170f120624059872b003b00ec0044017801a000426f802f0f260b2c2af822b00c2000c1d4800f0062089438a907708761f8a007c5910abe01fc056806720a60a640c480548003003416d801d001e419c2ab804323d6431c0c0802501d6003400b80470d06189c01f807f05be000c2248039005640e47e08001005208945bc88288073000c00681fb02ee00e401181230de20c142158b4b109e3ba200bd0c7030247ac83386830f6e0aa407f82df002e046c22490390459011e01280b31b61010e0079067004a0034111803c801f0074012800d232e0b7c00180fd00520e9c0238b472046003c224864b0c9240840218281015e14ec0584043801a00948cb80fd0086000c1128fab0045011e0068025232e03f4014804316f20ddc0114043804a465c07e804320461934001800d00520e9c08b88d5077e060c1dd4043804a465c07e8003001a00f401180290082060a01ec03d001900fe169800c805713540bc806d056e1a0c0cd401d807e0aa401f822b004a00ac8cb80c909761e4c20f843b008e02bc1d38049092a1924021902100f60074084404380860c9a024c17f030206a407480438fbe406c03d403f8086000c01f4043845600ac01280490abe14cc1d584bb232e040c043907d00862de412f81df06ee120a024c22b004a00ac8cb80c909c200fc023808700c6214a023c025045600ac8cb80c900520032021c22b004a00ac8cb80c90732022c021403f8456009401591970192107c21d803f0732010e1b98022807f107c21d8946807b3dfc84e8028805700bc00f80210056050c31b90670d0600340148003015e2de48f58225087606c4084402b803e008408d82750c2600bc015800d007200a2015c02f20ce1f7c8f5808700f5007e16d800d803e1574006801f00a200bc024804e803f00ac01e801f00a200343448085007e17dc0af84df012d00fe248800c807b00ac006803d0bfe474a015c01f001a00fc26e802b004a0e8c8fd8043081e0a6c22487930d4a0b8433e89d4808700fc26e801f005600948fd8527010a003424b82e105363dd424884930c9605fc1679077145d00f600f803d001900fe00f800d005600f63c980208057014400f85270325007e2aa800d208215342a8868d00fe1e4c823817d005605a4160901101e606c4046801b0a520bf43c4801e805700343c98555208215440158327003f02b400f402b801a411c0c08f6b02fe05f434691cb0f2615342a0855500fe00ac30384410222183409382050a5100ae14382e0801b014c01e8025005601bc01f8053007a00940068047000605cc56f802b03721dcc1d1855d093e015c010402b80a600fc01e802515be011c001800d093e228c00481730aba0e8c015805f0cfa010a01fc085001a014c00180471b5a00fc0048051037205cc012855d07461dcc0268057908a015c43a88a108e2229a02bcde31e5e3c640718d2a809b157402980250372228c00682cb0b52103c2ff8693114a051c2b08580807f00340298003008e36b401f804d075200f42ae88a300ae017c0158043804241bc15582550e2a05bc021404d801a0764026403f80a600340238dad1146224442980710aba0ea4029804700560984010824b046241bc01f87e280e3002402fc02b045d014e006805280af00340044047801a011c029c0530011011e01e8469187e008201ec04d001b00f400680710be100360068071013e0264448403d80e200341d18051009d003603884d5001a23e4245803d0746015a006c05100fe150409f80a702d2017c065800d008e112c2269069013a0bc402483a90746044c4f84071837207642aa83a311f2236c04f803d013101be20780b480d33cf46f68e451a69015e03981d900a20126024847d091645e2024c085027e322a01fc16f0ff500f623e811e80570b74015868f014e16242b68555024a002424b85f08057125c015855d00ae00de01b80088057)) (q (ReplayFast.packedGroup 4 0x1e2aa800080070034000800b000600148e78182800b0014006800105be0b4c044800f0022001c82083a30aaa01dc0498058801f00042aa8001001a022459b8005005a000400680890746001c00582c100060b7c0fd904106c202ec810844d0626082c1738068800f000400680030266022426f800b0dc60b7c0028f5520820e8c08180fb15ca478c7d589f1145d00160008555000215440068001000a0224000800d00061a7409983a7000a002c00382d30349001e0008005001a002c8b040058002003400586e3058201fc26f83a90006001434680ef04b6183409a810f0f261254248817d0ee604dc4d5823d0026006c7bf8f55018e04cc2018f490b4d00161d184df0002003400586e305be001410b8363008a024c04086a300ca1dac035808f03ee17c479440058002150400682d305be0e8c001813303aa001c22982d30009001e0ea827113ba00162f883208003001400a800f20de0ea426e807f000200340fd80070aba139405a83a305be1dfc15591130f9613f432780cf1bda34d40f78f1c800f00540078409081e0fb483783a9001a001c03f800100060aac2dd83a3015223e4066862e801f00040128035002e003c02d4017802e00940068015000e00a40008035001a002402d801509ba00641d3801d232e45241698156803b) (ReplayFast.packedGroup 1 0x50002003400580070006008a003c005001a00040448041000e0034000800b04b617c4004400587520012004c0350011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25592 : (runProg 6 (evenMask 217) (s25592,get4 s25592 0) p25592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h8 h22 h36 h44 h72 h76 h88 h90 h92 h100 h102 h104 h110 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4162,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,(R Z5370 u22 22),Z974,Z974⟩,⟨Z2156,(R Z6610 u44 44),Z2156,Z2156⟩,⟨Z3114,(R (R Z7313 u88 88) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4760 u8 8) u72 72),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1256 u26 26),Z5966,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6788 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7541 u44 44) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z503,(R (R Z4884 u8 8) u72 72),Z503,Z503⟩,⟨Z1503,(R Z6156 u110 110),Z1503,Z1503⟩,⟨(R u113 Z2635 113),(R Z6950 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,(R Z7763 u110 110),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z744 79),Z5144,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1822 36),(R Z6352 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2880 u54 54),Z7134,(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1012,Z5458,Z1012,Z1012⟩,⟨Z2189,(R Z6660 u110 110),Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z7391 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4780 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1322 90),(R Z6012 u44 44),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2515 49),(R Z6834 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z7565 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4909 u76 76),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u90 Z1543 90),Z6202,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2695,(R Z7002 u104 104),Z2695,Z2695⟩,⟨Z3620,(R (R Z7818 u44 44) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z764 15),Z5189,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,(R Z6398 u88 88),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z7164 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4502,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1074,Z5735,Z1074,Z1074⟩,⟨Z2280,Z6713,Z2280,Z2280⟩,⟨(R u63 Z3233 63),(R (R Z7470 u104 104) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z300,(R (R Z4800 u8 8) u72 72),Z300,Z300⟩,⟨Z1356,Z6066,Z1356,Z1356⟩,⟨(R u113 Z2537 113),(R Z6859 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,Z7702,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z660 79),(R Z5041 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1630,Z6242,Z1630,Z1630⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z7046 u104 104),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3684,(R Z7847 u44 44),Z3684,Z3684⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5293,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),Z6512,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3009 90),(R Z7209 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4734 u8 8) u72 72) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,Z5865,Z1168,Z1168⟩,⟨Z2349,Z6745,Z2349,Z2349⟩,⟨(R u127 Z3260 127),(R (R Z7518 u88 88) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4848 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z6114 u88 88),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6884,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3498,Z7738,Z3498,Z3498⟩⟩,⟨⟨Z708,(R Z5084 u22 22),Z708,Z708⟩,⟨(R u102 Z1756 102),Z6284,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2806,(R (R Z7091 u88 88) u110 110),Z2806,Z2806⟩,Z3760⟩,⟨⟨Z940,(R Z5345 u22 22),Z940,Z940⟩,⟨Z2125,(R Z6556 u110 110),Z2125,Z2125⟩,⟨Z3068,(R (R Z7273 u44 44) u104 104),Z3068,Z3068⟩,(R (R Z4058 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4172,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z982,(R Z5398 u22 22),Z982,Z982⟩,⟨Z2170,Z6628,Z2170,Z2170⟩,⟨Z3118,Z7329,Z3118,Z3118⟩⟩,⟨⟨Z194,(R (R Z4764 u8 8) u72 72),Z194,Z194⟩,⟨(R u90 Z1264 90),Z5978,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2477 u44 44),(R Z6796 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3296 127),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z512,(R (R Z4888 u8 8) u72 72),Z512,Z512⟩,⟨(R (R Z1525 u22 22) u26 26),Z6170,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u36 Z2655 36),(R (R Z6955 u88 88) u110 110),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3579,(R (R Z7777 u44 44) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z748 79),Z5167,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1830 36),(R Z6366 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7144,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4272 u22 22),Z35,Z35⟩,⟨(R Z1044 u22 22),Z5650,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2214 u44 44),(R (R Z6674 u44 44) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3196,(R (R Z7404 u88 88) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z244,(R (R (R Z4784 u8 8) u22 22) u72 72),Z244,Z244⟩,⟨(R u92 (R u90 Z1326 90) 92),Z6028,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u113 Z2525 113),Z6839,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z7592 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z619 15),(R Z4918 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1553,Z6210,Z1553,Z1553⟩,⟨(R Z2699 u100 100),(R (R Z7017 u44 44) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3641,(R (R (R Z7823 u44 44) u104 104) u110 110),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z788 79),(R Z5193 u22 22),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6420,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨Z2965,Z7171,Z2965,Z2965⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4550,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,Z5751,Z1110,Z1110⟩,⟨(R (R Z2292 u76 76) u100 100),Z6721,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3248 127),Z7487,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4806 u8 8) u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 Z1369 92),(R Z6076 u104 104),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2543 49),(R (R Z6865 u104 104) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z7712 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z677,(R Z5057 u22 22),Z677,Z677⟩,⟨(R Z1656 u88 88),Z6254,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z7054 u88 88),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3716⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5302,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2038,Z6522,Z2038,Z2038⟩,⟨Z3018,(R Z7214 u88 88),Z3018,Z3018⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4743 u8 8) u72 72) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1179 u88 88),Z5871,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,Z6754,Z2355,Z2355⟩,⟨Z3264,(R Z7525 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4854 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z6128,Z1465,Z1465⟩,⟨(R u49 Z2595 49),Z6895,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3519,(R Z7748 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z719 u110 110),Z5090,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1783,Z6306,Z1783,Z1783⟩,⟨(R u127 Z2834 127),Z7119,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩,⟨⟨Z953,(R Z5352 u22 22),Z953,Z953⟩,⟨Z2134,Z6568,Z2134,Z2134⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7279 u110 110),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4184,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z998 92),(R Z5408 u22 22),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2177,(R (R Z6638 u104 104) u110 110),Z2177,Z2177⟩,⟨(R u63 Z3128 63),(R Z7348 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4768 u8 8) u22 22) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1274,Z5992,Z1274,Z1274⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6801 u44 44) u88 88),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3300 127),(R (R Z7553 u88 88) u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4896 u8 8) u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1531 90),(R Z6180 u88 88),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u36 Z2666 36),Z6983,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3602,Z7784,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z753 79),Z5174,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u36 Z1839 36) u44 44),(R (R Z6376 u88 88) u104 104),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u49 Z2930 49),(R (R Z7154 u104 104) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4310 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,Z5661,Z1051,Z1051⟩,⟨Z2236,(R Z6686 u44 44),Z2236,Z2236⟩,⟨(R Z3201 u54 54),Z7420,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z4791 u8 8) u22 22) u72 72),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z6038,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2529 113),(R Z6844 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z7690 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4941 u22 22) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6218 u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7023 u110 110),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3656,(R (R Z7829 u104 104) u110 110),Z3656,Z3656⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5204 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1983,(R Z6436 u110 110),Z1983,Z1983⟩,⟨(R Z2987 u26 26),(R Z7184 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R (R Z3985 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨Z87,Z4704,Z87,Z87⟩,⟨(R u118 Z1121 118),Z5843,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2300,Z6731,Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R Z7495 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4811 u8 8) u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z6088 u110 110),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2550 49),(R Z6870 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,(R (R Z7723 u44 44) u110 110),Z3465,Z3465⟩⟩,⟨⟨Z689,Z5070,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6264,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z7082 u88 88),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3724⟩,⟨⟨(R u90 Z907 90),(R Z5315 u22 22),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2107,Z6538,Z2107,Z2107⟩,⟨(R u127 Z3045 127),(R Z7244 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4749 u8 8) u72 72) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1189,Z5918,Z1189,Z1189⟩,⟨Z2364,(R Z6760 u110 110),Z2364,Z2364⟩,⟨(R u63 Z3268 63),(R Z7530 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z472,(R (R Z4858 u8 8) u72 72),Z472,Z472⟩,⟨Z1482,Z6140,Z1482,Z1482⟩,⟨(R u49 Z2610 49),Z6900,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R Z7753 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R Z723 u110 110),Z5126,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1810,Z6316,Z1810,Z1810⟩,⟨(R u127 Z2846 127),(R Z7123 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩,⟨⟨Z964,(R Z5360 u22 22),Z964,Z964⟩,⟨Z2142,Z6580,Z2142,Z2142⟩,⟨Z3099,(R Z7287 u110 110),Z3099,Z3099⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4202,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1005 92),(R Z5414 u22 22),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R Z2185 u110 110),(R Z6652 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3154 127),(R (R Z7378 u44 44) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4773 u8 8) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z6002 u104 104),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u49 Z2509 49),Z6815,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R (R Z7558 u44 44) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4901 u8 8) u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1538 90),Z6194,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2684,Z6989,Z2684,Z2684⟩,⟨Z3616,(R (R Z7799 u104 104) u110 110),Z3616,Z3616⟩⟩,⟨⟨Z758,Z5185,Z758,Z758⟩,⟨(R u102 Z1899 102),(R (R Z6384 u44 44) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2946 113),(R Z7159 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4452,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,Z5701,Z1063,Z1063⟩,⟨Z2241,(R Z6698 u110 110),Z2241,Z2241⟩,⟨(R u118 Z3214 118),(R Z7448 u44 44),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4795 u8 8) u22 22) u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1334 90),Z6050,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2533 113),Z6850,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z7696,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),(R Z5000 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6230,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7033 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,(R Z7839 u110 110),Z3668,Z3668⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5247,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z6496,Z2015,Z2015⟩,⟨(R u90 Z2998 90),(R Z7205 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4720,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1130,Z5859,Z1130,Z1130⟩,⟨(R Z2343 u110 110),Z6739,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3256 127),(R Z7514 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4835 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1429 92),Z6104,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2570 113),(R Z6877 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,(R Z7729 u110 110),Z3491,Z3491⟩⟩,⟨⟨Z694,(R Z5076 u22 22),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6274 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2797 118),(R Z7087 u88 88),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3741⟩,⟨⟨Z935,(R Z5323 u22 22),Z935,Z935⟩,⟨Z2113,Z6546,Z2113,Z2113⟩,⟨(R u127 Z3057 127),Z7254,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,(R (R Z4753 u8 8) u72 72),Z149,Z149⟩,⟨(R (R Z1205 u8 8) u22 22),Z5956,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6772 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7535 u88 88) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4879 u8 8) u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1496,Z6148,Z1496,Z1496⟩,⟨(R u113 Z2624 113),(R Z6932 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3555,Z7758,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z734 15),Z5135,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),(R Z6334 u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2852 127),(R Z7130 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3831⟩,⟨⟨Z969,(R Z5366 u22 22),Z969,Z969⟩,⟨Z2146,Z6590,Z2146,Z2146⟩,⟨Z3108,Z7296,Z3108,Z3108⟩,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4166,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,(R Z5371 u22 22),Z976,Z976⟩,⟨Z2164,(R Z6612 u44 44),Z2164,Z2164⟩,⟨(R u92 Z3115 92),(R (R Z7315 u44 44) u88 88),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4761 u8 8) u72 72),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1259 u26 26),Z5968,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6789 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7543 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4885 u8 8) u72 72),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1504,Z6160,Z1504,Z1504⟩,⟨(R u113 Z2636 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,(R Z7765 u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z745 79),Z5145,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1824 36),(R Z6358 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2884,Z7136,Z2884,Z2884⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4262 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1016 92),Z5597,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2203,Z6664,Z2203,Z2203⟩,⟨(R u127 Z3166 127),(R Z7392 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4781 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1323 90),(R Z6016 u110 110),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2518 49),(R Z6835 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z7581 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4910 u76 76),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u90 Z1544 90),Z6204,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2696 u100 100),(R Z7005 u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3632,(R (R Z7819 u104 104) u110 110),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z765 15),Z5190,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6410,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u113 Z2956 113),(R Z7166 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,Z5737,Z1075,Z1075⟩,⟨(R Z2289 u100 100),Z6714,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3237 63),(R Z7473 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4801 u8 8) u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1361,Z6068,Z1361,Z1361⟩,⟨(R u113 Z2538 113),Z6860,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,Z7704,Z3439,Z3439⟩⟩,⟨⟨Z669,(R Z5047 u76 76),Z669,Z669⟩,⟨(R Z1631 u28 28),Z6244,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u118 Z2783 118),Z7047,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3697,(R Z7850 u110 110),Z3697,Z3697⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5294,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2029,(R Z6514 u44 44),Z2029,Z2029⟩,⟨(R u90 Z3010 90),(R (R Z7210 u44 44) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z4735 u8 8) u22 22) u72 72) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1171,Z5867,Z1171,Z1171⟩,⟨Z2351,Z6747,Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R Z7519 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4851 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z6118,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R Z6887 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z7740,Z3500,Z3500⟩⟩,⟨⟨Z711,(R Z5085 u22 22),Z711,Z711⟩,⟨(R Z1762 u100 100),Z6290,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7092 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩,⟨⟨Z941,(R Z5346 u22 22),Z941,Z941⟩,⟨Z2130,Z6558,Z2130,Z2130⟩,⟨Z3071,(R (R Z7274 u104 104) u110 110),Z3071,Z3071⟩,(R (R Z4060 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4174,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,(R Z5399 u22 22),Z983,Z983⟩,⟨Z2171,(R Z6630 u104 104),Z2171,Z2171⟩,⟨Z3124,Z7343,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4765 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1267 90),Z5980,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2478,(R Z6797 u88 88),Z2478,Z2478⟩,⟨(R u127 Z3297 127),(R (R Z7549 u88 88) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4891 u8 8) u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1527 90),Z6172,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u36 Z2657 36),(R Z6956 u88 88),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3589,(R (R Z7778 u104 104) u110 110),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z749 79),Z5168,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1831 36),(R Z6368 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2912,Z7151,Z2912,Z2912⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4294 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),Z5656,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2217,(R (R Z6676 u44 44) u110 110),Z2217,Z2217⟩,⟨(R Z3198 u54 54),(R Z7405 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z247,(R (R (R Z4786 u8 8) u22 22) u72 72),Z247,Z247⟩,⟨(R u92 (R u90 Z1327 90) 92),Z6030,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u113 Z2526 113),(R Z6841 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R (R Z7613 u44 44) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),(R Z4920 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6212,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R (R Z7018 u104 104) u110 110),Z2700,Z2700⟩,⟨Z3642,(R (R Z7824 u44 44) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z794 79),(R Z5195 u22 22),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6430 u44 44),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2976,(R Z7174 u88 88),Z2976,Z2976⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u118 Z1111 118),Z5752,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6724 u104 104),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3249 127),(R Z7491 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4807 u8 8) u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1375 92),(R Z6082 u44 44),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2544 49),(R Z6866 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R (R Z7713 u44 44) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z678,Z5061,Z678,Z678⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6256,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 Z2790 118),Z7067,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3719⟩,⟨⟨(R u90 Z901 90),Z5311,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u36 Z2047 36),Z6524,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3024 63),Z7238,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4744 u8 8) u72 72) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),Z5890,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,Z6755,Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R (R Z7526 u44 44) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4855 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z6130,Z1470,Z1470⟩,⟨(R u49 Z2596 49),(R Z6896 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3521,(R (R Z7749 u44 44) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z720 u110 110),Z5095,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1791,Z6310,Z1791,Z1791⟩,⟨(R u127 Z2837 127),Z7120,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩,⟨⟨Z960,(R Z5355 u22 22),Z960,Z960⟩,⟨Z2135,Z6572,Z2135,Z2135⟩,⟨(R (R Z3095 u28 28) u44 44),Z7282,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4186,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R Z5411 u22 22),Z999,Z999⟩,⟨Z2178,(R (R Z6640 u104 104) u110 110),Z2178,Z2178⟩,⟨(R u127 Z3151 127),(R Z7349 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4769 u8 8) u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1287,Z5994,Z1287,Z1287⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6802 u88 88) u110 110),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3316,(R Z7554 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4897 u8 8) u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1532 90),Z6182,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u36 Z2667 36),(R Z6985 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3613,(R Z7788 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),Z5177,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6378 u88 88),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u49 Z2932 49),(R Z7155 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4422,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1052,Z5662,Z1052,Z1052⟩,⟨Z2237,(R Z6688 u44 44),Z2237,Z2237⟩,⟨(R Z3203 u54 54),(R Z7437 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4792 u8 8) u22 22) u72 72),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1331 90),Z6040,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u113 Z2530 113),Z6845,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z7692 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4949 u22 22) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6220 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7026,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3661,(R Z7831 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5205 u22 22),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,Z6440,Z1989,Z1989⟩,⟨(R Z2989 u26 26),Z7185,(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R (R Z3986 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨Z88,Z4706,Z88,Z88⟩,⟨(R u118 Z1122 118),Z5846,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2318,(R Z6734 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R (R Z7496 u44 44) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4812 u8 8) u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z6090,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2551 49),Z6871,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R Z7724 u44 44),Z3467,Z3467⟩⟩,⟨⟨Z690,Z5071,Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6268 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 Z2794 118),(R Z7084 u88 88),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3735⟩,⟨⟨Z913,(R Z5316 u22 22),Z913,Z913⟩,⟨Z2108,Z6540,Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z7248,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4750 u8 8) u72 72) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R Z5938 u110 110),Z1191,Z1191⟩,⟨Z2367,Z6761,Z2367,Z2367⟩,⟨(R u63 Z3269 63),(R (R Z7532 u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4876 u8 8) u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1491,(R Z6142 u104 104),Z1491,Z1491⟩,⟨(R u113 Z2621 113),(R Z6903 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3546,(R Z7754 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z727 15),Z5127,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1812 u100 100),(R Z6322 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2847 127),(R Z7124 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3828⟩,⟨⟨Z965,(R Z5361 u22 22),Z965,Z965⟩,⟨Z2143,(R Z6584 u44 44),Z2143,Z2143⟩,⟨Z3105,(R Z7289 u110 110),Z3105,Z3105⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4210,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1006,(R Z5415 u22 22),Z1006,Z1006⟩,⟨Z2186,(R Z6654 u44 44),Z2186,Z2186⟩,⟨(R u127 Z3162 127),(R (R Z7379 u104 104) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4776 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z6004 u104 104),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u49 Z2510 49),Z6829,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R (R Z7560 u44 44) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4902 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1539 90),Z6196,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2686,(R Z6994 u104 104),Z2686,Z2686⟩,⟨Z3617,(R Z7800 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z759 15),Z5186,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),(R (R Z6386 u88 88) u110 110),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2947 113),Z7160,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4466,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,Z5704,Z1070,Z1070⟩,⟨Z2269,(R Z6700 u110 110),Z2269,Z2269⟩,⟨(R u118 Z3218 118),(R Z7457 u110 110),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4796 u8 8) u22 22) u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1339 90),Z6058,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2534 113),(R Z6851 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z7697,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),(R Z5001 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z6232,Z1606,Z1606⟩,⟨(R u113 Z2744 113),Z7035,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,Z7841,Z3670,Z3670⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5257,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),Z6500,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z3001 90),(R Z7206 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4726,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1141,Z5860,Z1141,Z1141⟩,⟨(R Z2344 u110 110),(R Z6741 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3257 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4837 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z6106,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2571 113),(R Z6878 u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3493,(R Z7734 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z695,(R Z5080 u22 22),Z695,Z695⟩,⟨Z1712,(R Z6276 u44 44),Z1712,Z1712⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R Z7088 u88 88) u104 104),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3756⟩,⟨⟨Z937,(R Z5324 u22 22),Z937,Z937⟩,⟨Z2115,Z6548,Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R Z7258 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4755 u8 8) u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1208 u8 8) u22 22),Z5960,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6774 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7536 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z492,(R (R Z4880 u8 8) u72 72),Z492,Z492⟩,⟨Z1497,(R Z6150 u44 44),Z1497,Z1497⟩,⟨(R u113 Z2632 113),Z6943,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3557,(R (R Z7759 u44 44) u110 110),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z741 15),Z5136,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z6336 u110 110),Z1817,Z1817⟩,⟨Z2855,Z7131,Z2855,Z2855⟩,Z3842⟩,⟨⟨Z970,(R Z5367 u22 22),Z970,Z970⟩,⟨Z2153,Z6600,Z2153,Z2153⟩,⟨Z3111,(R Z7307 u88 88),Z3111,Z3111⟩,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4168,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R Z5372 u22 22),Z977,Z977⟩,⟨Z2165,(R Z6616 u110 110),Z2165,Z2165⟩,⟨(R u92 Z3116 92),(R Z7317 u88 88),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z4762 u8 8) u72 72),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R Z1260 u26 26),Z5970,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6790,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4886 u8 8) u72 72),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1510,Z6166,Z1510,Z1510⟩,⟨Z2645,(R Z6953 u88 88),Z2645,Z2645⟩,⟨Z3575,Z7767,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z746 79),Z5146,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1825 36),(R Z6362 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 Z2886 118),(R Z7138 u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4266 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1019 u88 88),Z5607,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2204,Z6670,Z2204,Z2204⟩,⟨Z3175,Z7396,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4782 u8 8) u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1324 90),Z6018,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2521 49),Z6836,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3327,Z7585,Z3327,Z3327⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4916 u76 76),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u90 Z1545 90),(R Z6206 u104 104),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2697 u100 100),(R Z7012 u110 110),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3637,(R Z7820 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z768 15),Z5191,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1957 102),Z6412,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2958 113),(R Z7167 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R (R Z3974 u8 8) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4508,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5747,Z1108,Z1108⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6717 u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3241 63),(R (R Z7479 u44 44) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4802 u8 8) u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1364 u28 28),Z6070,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2540 113),(R Z6863 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R Z7705 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z671,(R Z5050 u76 76),Z671,Z671⟩,⟨(R u92 Z1645 92),Z6250,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z7049 u110 110),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3701⟩,⟨⟨(R Z887 u22 22),Z5297,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z2035 36),(R Z6516 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u90 Z3011 90),(R (R Z7211 u88 88) u110 110),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4736 u8 8) u72 72) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1176 u88 88),Z5868,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2352,Z6748,Z2352,Z2352⟩,⟨(R u127 Z3262 127),(R Z7522 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4852 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z6120,Z1452,Z1452⟩,⟨(R u113 Z2577 113),Z6891,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3501,(R Z7741 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z714,(R Z5086 u22 22),Z714,Z714⟩,⟨Z1765,Z6292,Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z7094 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩,⟨⟨Z949,(R Z5349 u22 22),Z949,Z949⟩,⟨Z2131,Z6560,Z2131,Z2131⟩,⟨Z3082,(R Z7275 u104 104),Z3082,Z3082⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4176,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,(R Z5402 u22 22),Z986,Z986⟩,⟨Z2172,(R Z6632 u104 104),Z2172,Z2172⟩,⟨(R u63 Z3126 63),Z7344,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4766 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1268 90),Z5986,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2479 u44 44),(R Z6798 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3298 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4894 u8 8) u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1529,Z6174,Z1529,Z1529⟩,⟨(R u36 Z2664 36),(R Z6958 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3591,(R Z7779 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z750 79),Z5171,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1834 36),(R Z6370 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2920 49),(R Z7152 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4296 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),Z5659,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2223,(R Z6678 u44 44),Z2223,Z2223⟩,⟨(R Z3199 u54 54),(R (R Z7407 u88 88) u110 110),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R (R (R Z4787 u8 8) u22 22) u72 72),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z6032,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u113 Z2527 113),Z6842,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,(R Z7615 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z622 15),(R Z4936 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6214 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7019 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3652,(R (R Z7826 u44 44) u104 104),Z3652,Z3652⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5196 u22 22),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1977,(R Z6432 u44 44),Z1977,Z1977⟩,⟨Z2977,(R Z7181 u104 104),Z2977,Z2977⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4694,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u118 Z1112 118),Z5828,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6727 u110 110),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3250 127),(R Z7493 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4809 u8 8) u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1376 92),(R Z6084 u44 44),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2545 49),(R Z6868 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,(R (R Z7714 u104 104) u110 110),Z3462,Z3462⟩⟩,⟨⟨Z683,Z5062,Z683,Z683⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6260,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z7068 u88 88),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3721⟩,⟨⟨Z902,Z5312,Z902,Z902⟩,⟨Z2083,Z6534,Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z7241 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4747 u8 8) u72 72) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z5899 u88 88),Z1181,Z1181⟩,⟨Z2360,(R Z6757 u104 104),Z2360,Z2360⟩,⟨(R u63 Z3266 63),(R (R Z7527 u88 88) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z455,(R (R Z4856 u8 8) u72 72),Z455,Z455⟩,⟨Z1471,Z6132,Z1471,Z1471⟩,⟨(R u49 Z2597 49),(R Z6897 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3522,(R (R Z7750 u104 104) u110 110),Z3522,Z3522⟩⟩,⟨⟨(R Z721 u110 110),Z5115,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1808,Z6312,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R Z7121 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3773⟩,⟨⟨Z961,(R Z5356 u22 22),Z961,Z961⟩,⟨Z2136,(R Z6574 u104 104),Z2136,Z2136⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7283 u44 44) u110 110),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R Z5412 u22 22),Z1000,Z1000⟩,⟨Z2182,(R Z6642 u104 104),Z2182,Z2182⟩,⟨(R u127 Z3152 127),Z7350,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4771 u8 8) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5996,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6803 u88 88),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3317,(R Z7556 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4898 u8 8) u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1533 90),Z6184,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2678,(R Z6987 u44 44),Z2678,Z2678⟩,⟨Z3614,Z7795,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z755 79),Z5183,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R Z6380 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),(R Z7157 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4426,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,Z5683,Z1053,Z1053⟩,⟨Z2238,(R Z6690 u110 110),Z2238,Z2238⟩,⟨(R u118 Z3208 118),Z7441,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z4793 u8 8) u22 22) u72 72),(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨(R u90 Z1332 90),(R Z6046 u88 88),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2531 113),Z6847,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3415,(R Z7693 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4950 u22 22) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6222,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7027 u44 44) u110 110),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3665,(R Z7836 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5206 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,Z6448,Z1990,Z1990⟩,⟨(R Z2990 u26 26),(R Z7202 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R (R Z3987 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1123 u88 88),Z5849,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2319,Z6737,Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R Z7498 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4827 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z6092,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6873,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3488,(R Z7726 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z691,Z5072,Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6270,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z7085 u88 88),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,Z3737⟩,⟨⟨Z917,(R Z5320 u22 22),Z917,Z917⟩,⟨Z2110,(R Z6542 u104 104),Z2110,Z2110⟩,⟨(R u127 Z3050 127),(R Z7250 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4751 u8 8) u72 72),Z139,Z139⟩,⟨Z1200,(R Z5939 u110 110),Z1200,Z1200⟩,⟨Z2401,(R Z6765 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z7533 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4877 u8 8) u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1494,(R Z6144 u104 104),Z1494,Z1494⟩,⟨(R u113 Z2622 113),Z6906,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3547,(R Z7755 u110 110),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z728 15),Z5131,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),(R Z6330 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2849 127),Z7125,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3829⟩,⟨⟨Z966,(R Z5362 u22 22),Z966,Z966⟩,⟨Z2144,(R Z6586 u110 110),Z2144,Z2144⟩,⟨(R u92 Z3106 92),Z7291,(R u92 Z3106 92),(R u92 Z3106 92)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1010 92),(R Z5416 u22 22),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨(R Z2187 u110 110),(R Z6656 u44 44),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3163 127),(R Z7380 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4777 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1320 90),Z6008,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2511 49),Z6830,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,(R (R Z7561 u88 88) u110 110),Z3323,Z3323⟩⟩,⟨⟨Z567,(R (R Z4903 u8 8) u72 72),Z567,Z567⟩,⟨Z1540,Z6198,Z1540,Z1540⟩,⟨Z2691,(R Z6996 u44 44),Z2691,Z2691⟩,⟨Z3618,(R (R Z7808 u44 44) u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z761 15),Z5187,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),(R (R Z6388 u88 88) u110 110),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),Z7162,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4470,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1071,Z5706,Z1071,Z1071⟩,⟨Z2271,Z6706,Z2271,Z2271⟩,⟨(R u118 Z3221 118),Z7460,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z4797 u8 8) u22 22) u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1341,Z6062,Z1341,Z1341⟩,⟨(R u113 Z2535 113),Z6853,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,(R Z7698 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z658 79),(R Z5008 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1628 u28 28),Z6234,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 Z2745 113),(R Z7039 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,(R (R Z7843 u44 44) u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5267,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),Z6502,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z3004 90),(R Z7207 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4730,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1154,Z5863,Z1154,Z1154⟩,⟨(R Z2345 u110 110),Z6742,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3258 127),(R Z7516 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4838 u8 8) u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z6110,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6880 u110 110),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3495,(R Z7736 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z702,(R Z5081 u22 22),Z702,Z702⟩,⟨(R Z1737 u38 38),(R Z6278 u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z7089 u88 88),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3758⟩,⟨⟨Z938,(R Z5325 u22 22),Z938,Z938⟩,⟨Z2119,(R Z6552 u44 44),Z2119,Z2119⟩,⟨(R u127 Z3062 127),Z7262,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4756 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1235,Z5962,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6775 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7538 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4881 u8 8) u72 72),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1499,(R Z6152 u44 44),Z1499,Z1499⟩,⟨(R u113 Z2633 113),(R Z6946 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,(R Z7760 u44 44),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z742 79),Z5137,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1819 36),Z6338,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2859,(R Z7132 u44 44),Z2859,Z2859⟩,Z3847⟩,⟨⟨Z971,(R Z5368 u22 22),Z971,Z971⟩,⟨Z2154,(R Z6604 u104 104),Z2154,Z2154⟩,⟨(R u92 Z3112 92),(R Z7309 u88 88),(R u92 Z3112 92),(R u92 Z3112 92)⟩,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4170,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5393 u22 22),Z980,Z980⟩,⟨Z2166,Z6618,Z2166,Z2166⟩,⟨(R u92 Z3117 92),(R Z7319 u88 88),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4763 u8 8) u72 72),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u90 Z1262 90),(R Z5974 u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2454,(R Z6795 u88 88),Z2454,Z2454⟩,⟨(R u127 Z3295 127),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4887 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1516,Z6168,Z1516,Z1516⟩,⟨Z2647,(R (R Z6954 u44 44) u88 88),Z2647,Z2647⟩,⟨Z3578,(R Z7776 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z747 79),Z5147,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1828 36),(R Z6364 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 Z2896 118),(R Z7141 u110 110),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4270 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5640,Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z6672,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,(R Z7403 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4783 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z6019,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u49 Z2524 49),Z6838,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R Z7590 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4917 u76 76),Z618,Z618⟩,⟨Z1550,(R Z6208 u104 104),Z1550,Z1550⟩,⟨(R Z2698 u100 100),Z7015,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3639,(R Z7822 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z787 79),Z5192,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6416,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z2961,(R Z7169 u110 110),Z2961,Z2961⟩,(R (R (R Z3976 u8 8) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4510,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u118 Z1109 118),Z5749,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R Z2291 u76 76),Z6720,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u63 Z3247 63),(R Z7483 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4805 u8 8) u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1366 u28 28),(R Z6074 u104 104),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2541,(R (R Z6864 u44 44) u104 104),Z2541,Z2541⟩,⟨Z3456,(R Z7708 u110 110),Z3456,Z3456⟩⟩,⟨⟨Z676,(R Z5053 u76 76),Z676,Z676⟩,⟨(R u92 Z1651 92),Z6252,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u118 Z2788 118),Z7052,(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3703⟩,⟨⟨(R Z888 u26 26),Z5298,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z2036 36),(R Z6520 u110 110),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3012,(R Z7212 u88 88),Z3012,Z3012⟩,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4740 u8 8) u72 72) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1177 u88 88),Z5870,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,(R Z6750 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4853 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,Z6125,Z1464,Z1464⟩,⟨Z2594,(R Z6894 u104 104),Z2594,Z2594⟩,⟨Z3517,(R Z7743 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z718,(R Z5087 u22 22),Z718,Z718⟩,⟨(R u36 Z1770 36),(R Z6294 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2826 63),Z7104,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩,⟨⟨Z950,(R Z5350 u22 22),Z950,Z950⟩,⟨Z2133,Z6566,Z2133,Z2133⟩,⟨(R Z3092 u44 44),(R Z7277 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4182,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z5404 u22 22),Z989,Z989⟩,⟨Z2176,(R (R Z6636 u44 44) u104 104),Z2176,Z2176⟩,⟨(R u63 Z3127 63),(R Z7346 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4767 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1271 90),Z5990,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2499,(R (R Z6799 u88 88) u104 104),Z2499,Z2499⟩,⟨(R u127 Z3299 127),(R (R Z7552 u44 44) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4895 u8 8) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1530,(R Z6178 u88 88),Z1530,Z1530⟩,⟨Z2665,Z6968,Z2665,Z2665⟩,⟨Z3596,(R Z7781 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z751 79),Z5173,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1837 36),(R (R Z6374 u88 88) u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2921 49),(R (R Z7153 u44 44) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),Z5660,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2224,(R Z6680 u44 44),Z2224,Z2224⟩,⟨Z3200,(R Z7410 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z4788 u8 8) u22 22) u72 72),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z6034,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u113 Z2528 113),(R Z6843 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z7688,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4937 u22 22) u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6216 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7021 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3654,(R (R Z7827 u104 104) u110 110),Z3654,Z3654⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5197 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R Z6434 u110 110),Z1978,Z1978⟩,⟨Z2982,(R Z7183 u44 44),Z2982,Z2982⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u118 Z1120 118),Z5830,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2295,Z6728,Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4810 u8 8) u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R Z6086 u110 110),Z1393,Z1393⟩,⟨(R u49 Z2549 49),(R Z6869 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z7715 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z688,Z5066,Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6262,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 Z2792 118),Z7079,(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3722⟩,⟨⟨(R u90 Z904 90),(R Z5314 u22 22),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2084,Z6536,Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z7243 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4748 u8 8) u72 72) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,Z5915,Z1187,Z1187⟩,⟨Z2361,(R Z6759 u44 44),Z2361,Z2361⟩,⟨(R u63 Z3267 63),(R Z7528 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z459,(R (R Z4857 u8 8) u72 72),Z459,Z459⟩,⟨Z1478,Z6136,Z1478,Z1478⟩,⟨(R u49 Z2598 49),Z6898,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3524,(R Z7751 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R Z722 u110 110),Z5116,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1809,Z6314,Z1809,Z1809⟩,⟨(R u127 Z2841 127),Z7122,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3774⟩,⟨⟨Z963,(R Z5359 u22 22),Z963,Z963⟩,⟨Z2141,(R Z6576 u104 104),Z2141,Z2141⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7284 u44 44),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4126 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4190 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1004 92),(R Z5413 u22 22),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R Z2183 u110 110),(R Z6644 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3153 127),(R Z7357 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4772 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5998,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R Z2505 u104 104),(R Z6805 u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,(R (R (R Z7557 u44 44) u88 88) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4900 u8 8) u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1537 90),Z6190,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2680,(R Z6988 u110 110),Z2680,Z2680⟩,⟨Z3615,(R (R Z7798 u44 44) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),Z5184,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),(R (R Z6382 u44 44) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),(R Z7158 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4450,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1057,Z5692,Z1057,Z1057⟩,⟨Z2240,(R Z6692 u110 110),Z2240,Z2240⟩,⟨(R u118 Z3212 118),(R Z7446 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z281,(R (R (R Z4794 u8 8) u22 22) u72 72),Z281,Z281⟩,⟨(R u90 Z1333 90),(R Z6048 u88 88),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2532 113),(R Z6849 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z7694,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),(R Z4991 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6224,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),(R Z7031 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3666,(R Z7837 u110 110),Z3666,Z3666⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5207 u22 22),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2002,Z6494,Z2002,Z2002⟩,⟨Z2997,(R Z7204 u88 88),Z2997,Z2997⟩,(R (R (R Z3988 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4718,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,Z5853,Z1129,Z1129⟩,⟨(R Z2342 u110 110),Z6738,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3255 127),(R Z7513 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z406,(R (R Z4831 u8 8) u72 72),Z406,Z406⟩,⟨(R u92 Z1427 92),Z6102,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2569 113),(R Z6875 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,(R Z7727 u110 110),Z3489,Z3489⟩⟩,⟨⟨Z692,(R Z5073 u22 22),Z692,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6272,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z7086 u88 88),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3739⟩,⟨⟨Z922,(R Z5321 u22 22),Z922,Z922⟩,⟨Z2112,(R Z6544 u104 104),Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R Z7252 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4752 u8 8) u22 22) u72 72),Z141,Z141⟩,⟨(R (R Z1203 u8 8) u22 22),Z5942,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6768,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7534 u44 44) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4878 u8 8) u72 72),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1495,Z6146,Z1495,Z1495⟩,⟨(R u113 Z2623 113),(R Z6918 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7756,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z731 15),Z5134,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),(R Z6332 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2850 127),Z7128,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3830⟩,⟨⟨Z967,(R Z5365 u22 22),Z967,Z967⟩,⟨Z2145,(R Z6588 u110 110),Z2145,Z2145⟩,⟨(R u92 Z3107 92),(R Z7293 u88 88),(R u92 Z3107 92),(R u92 Z3107 92)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4236,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1011 92),Z5453,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R Z2188 u110 110),(R Z6658 u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3164 127),(R (R Z7388 u44 44) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4778 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1321 90),(R Z6010 u44 44),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2514 49),(R Z6832 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R (R Z7563 u88 88) u110 110),Z3324,Z3324⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4906 u76 76),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1542,Z6200,Z1542,Z1542⟩,⟨(R Z2694 u100 100),(R Z6997 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3619,Z7816,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z762 15),Z5188,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1913,(R Z6390 u88 88),Z1913,Z1913⟩,⟨(R u113 Z2953 113),(R (R Z7163 u44 44) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4492,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,Z5707,Z1072,Z1072⟩,⟨Z2274,Z6708,Z2274,Z2274⟩,⟨(R Z3226 u110 110),(R (R Z7469 u44 44) u104 104),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4798 u8 8) u22 22) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1355,Z6064,Z1355,Z1355⟩,⟨(R u113 Z2536 113),Z6855,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R Z7701 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z659 79),(R Z5011 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1629 u28 28),(R Z6238 u88 88),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u118 Z2781 118),Z7042,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3683,(R (R Z7845 u44 44) u110 110),Z3683,Z3683⟩⟩,⟨⟨Z864,Z5287,Z864,Z864⟩,⟨(R Z2027 u104 104),(R Z6508 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u90 Z3007 90),(R (R Z7208 u88 88) u104 104),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4733 u8 8) u72 72) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z5864,Z1167,Z1167⟩,⟨Z2347,(R Z6744 u110 110),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R (R Z7517 u44 44) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4846 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z6112,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6882,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3496,(R Z7737 u110 110),Z3496,Z3496⟩⟩,⟨⟨Z705,(R Z5083 u22 22),Z705,Z705⟩,⟨(R u102 Z1755 102),(R Z6280 u110 110),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u118 Z2801 118),(R (R Z7090 u44 44) u88 88),(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3759⟩,⟨⟨Z939,(R Z5341 u22 22),Z939,Z939⟩,⟨Z2121,(R Z6554 u110 110),Z2121,Z2121⟩,⟨(R u127 Z3063 127),Z7264,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4757 u8 8) u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1247,Z5964,Z1247,Z1247⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6776,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4882 u8 8) u72 72),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1500,(R Z6154 u110 110),Z1500,Z1500⟩,⟨(R u113 Z2634 113),(R Z6948 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,(R Z7762 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z743 79),Z5141,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1821 36),(R Z6350 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2878,(R Z7133 u110 110),Z2878,Z2878⟩,Z3848⟩,⟨⟨Z973,(R Z5369 u22 22),Z973,Z973⟩,⟨Z2155,Z6608,Z2155,Z2155⟩,⟨(R u92 Z3113 92),(R Z7311 u88 88),(R u92 Z3113 92),(R u92 Z3113 92)⟩,Z4160⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25592 ok25592)
