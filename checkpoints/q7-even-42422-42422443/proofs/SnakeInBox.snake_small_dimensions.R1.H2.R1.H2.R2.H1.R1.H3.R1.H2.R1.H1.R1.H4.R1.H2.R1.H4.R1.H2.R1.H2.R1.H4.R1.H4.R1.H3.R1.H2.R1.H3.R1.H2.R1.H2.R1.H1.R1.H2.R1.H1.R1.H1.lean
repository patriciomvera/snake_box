import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s34104 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178821) (lf 6567779561946705330196) (lf 155653)) (node (lf 100617059360903) (lf 1135024766928781398) (lf 8707854095871248138296) (lf 100617059360903)) (node (lf 50033483997203) (lf 5637668916) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194287) (lf 1044940129259290680) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731907719) (lf 3408241) (lf 9003074038853966594068) (lf 9731907719)) (node (lf 131403384971407) (lf 1008892084880736284) (lf 945864779305205830) (lf 131403384971407)) (node (lf 104576584825608357357961290) (lf 5637734464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136355885498596) (lf 1099008064269221996) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1220629) (lf 1134996726765027356) (lf 8117513238520078680100) (lf 1220629)) (node (lf 35737953558569) (lf 95661806960680) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450662432) (lf 1135039055815114836) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020102025499227553884) (lf 8117396129536604045320) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 87971467575444) (lf 963877534855512118) (lf 8560181056392919564330) (lf 87971467575444)) (node (lf 48933166964805) (lf 1117024657037197352) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 1004418175557320724) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 828753594659684364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3440973) (lf 6789203541226405904404) (lf 1335435)) (node (lf 57727112224777) (lf 8855139796094808195088) (lf 115462277578826) (lf 57727112224777)) (node (lf 64327672045651) (lf 1117005965339246644) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107241) (lf 15570821224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946296333) (lf 3473785) (lf 7305676355290286866468) (lf 1946296333)) (node (lf 32439150206995) (lf 819740897712701468) (lf 1098989367538155594) (lf 32439150206995)) (node (lf 9224371956933029609626) (lf 1080981565829988416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577650871) (lf 1098953083653816328) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 131952334995496) (lf 8707664934791293583398) (lf 5838921751)) (node (lf 138001260109979) (lf 138546787024936) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 12818907144) (lf 1892515) (lf 1892515)) (node (lf 1056891) (lf 882780299661443080) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 10939334720) (lf 7305793456577180106802) (lf 1826977)) (node (lf 7181393995) (lf 94563637657644) (lf 7181393995) (lf 7181393995)) (node (lf 131957033582820) (lf 1004411579561197604) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293461) (lf 909828284765110284) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 111060607123476) (lf 10000343173)) (node (lf 102816082649227) (lf 783705505637187600) (lf 129757136912476) (lf 102816082649227)) (node (lf 102762089264516544363790356) (lf 837769591886659638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679251) (lf 108864469663814) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 774708755769425936) (lf 7453313358275015016484) (lf 13892706443)) (node (lf 64324987412517) (lf 85767544700956) (lf 1062977062656868440) (lf 64324987412517)) (node (lf 8389402717) (lf 119852807913544) (lf 8389402717) (lf 8389402717)) (node (lf 141303956283625) (lf 7453223270889304653832) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416458889) (lf 1008900885470511148) (lf 7453367402570055188518) (lf 12416458889)) (node (lf 11806492703664705568800) (lf 123151745286184) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 1099000913752653832) (lf 7852564517) (lf 7852564517)) (node (lf 2023663) (lf 8117513223126915891208) (lf 2023663) (lf 2023663))) (node (node (lf 1319069) (lf 5637734435) (lf 9003056040948131495986) (lf 1319069)) (node (lf 7315628101) (lf 1116987273641623596) (lf 7315628101) (lf 7315628101)) (node (lf 16846250155) (lf 1004410480183771174) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 891820483057057804) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 8560181044298291658772) (lf 11208351879)) (node (lf 15906218155) (lf 963849490866438160) (lf 9002920942854914785348) (lf 15906218155)) (node (lf 53332287348821) (lf 1116992771199762486) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056519836713138) (lf 1044950575089516626) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319057) (lf 783715955829489692) (lf 7453367401470543560740) (lf 1319057)) (node (lf 101717107957927) (lf 9298167905236374257692) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553499295900) (lf 1135030259721961544) (lf 138553499295900) (lf 138553499295900)) (node (lf 8255135803) (lf 7231889363602151653384) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 1080959579020197934) (lf 1062940778773020710) (lf 14698127515)) (node (lf 125357547602052) (lf 117653516222504) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986798631) (lf 127556167467020) (lf 7986798631) (lf 7986798631)) (node (lf 8657969217) (lf 81369766199308) (lf 8657969217) (lf 8657969217))) (node (node (lf 29140078370853) (lf 117660831105108) (lf 9002893914660080746552) (lf 29140078370853)) (node (lf 16040714383) (lf 1008901980485648430) (lf 16040714383) (lf 16040714383)) (node (lf 139104127639725) (lf 14966734898) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277107) (lf 1044946171204288524) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 7305649324896429572116) (lf 548883)) (node (lf 1035927981531652258) (lf 1080987066810892384) (lf 111063828348996) (lf 1035927981531652258)) (node (lf 102158438002440724053245970) (lf 131948912050228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 1099000916973879352) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885902347) (lf 3506545) (lf 91270471270436) (lf 2885902347)) (node (lf 16174669969) (lf 6420241642551826022428) (lf 1062958370959065158) (lf 16174669969)) (node (lf 138003542139091) (lf 131948912115776) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147479) (lf 747672307484426248) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 10939170856) (lf 1044925280483475492) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 1116988373152940072) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 9150666047623862812768) (lf 843877) (lf 843877)) (node (lf 139105067245789) (lf 107761266884616) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120956816408724) (lf 1080963977066709046) (lf 1044928579018358826) (lf 120956816408724)) (node (lf 48933166964745) (lf 819749693805723692) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129453998121) (lf 1062954525352886292) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326217) (lf 1044926379994693644) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7453286327881157722132) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 79169132494864) (lf 129755928952906) (lf 10920940896786378440712)) (node (lf 64327135158293) (lf 131948912214068) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194345) (lf 891820491177246788) (lf 16175194345) (lf 16175194345))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 97867541135396) (lf 80999653353768227677749252)) (node (lf 92487031319406406267060242) (lf 1008892084880834588) (lf 9003056054142271029322) (lf 92487031319406406267060242)) (node (lf 6510321755) (lf 1080987063388209216) (lf 6510321755) (lf 6510321755)) (node (lf 66528306077753) (lf 7231790284410349322248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1761431) (lf 94568939159596) (lf 8560118003799113007142) (lf 1761431)) (node (lf 1126004372998078618) (lf 963870381587218472) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 891817738707189768) (lf 1990851) (lf 1990851)) (node (lf 1007727) (lf 9002893888271801679880) (lf 1007727) (lf 1007727))) (node (node (lf 1826971) (lf 113262784528448) (lf 909824987169898546) (lf 1826971)) (node (lf 129206509461643) (lf 1116987273641459756) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 1004418176631062564) (lf 1925227) (lf 1925227)) (node (lf 3473693) (lf 1044936275599491084) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 127553281785876) (lf 13221666949)) (node (lf 8633913991695816810658) (lf 1080943082922737680) (lf 134156257230956) (lf 8633913991695816810658)) (node (lf 1761367) (lf 963870381587300406) (lf 1761367) (lf 1761367)) (node (lf 8255332435) (lf 1098987173548294214) (lf 8255332435) (lf 8255332435))) (node (node (lf 7600842263877932630150) (lf 89619861930000) (lf 8707691955289546227748) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 1080949679992668188) (lf 9003074085033454960744) (lf 64325255864341)) (node (lf 6241820701) (lf 138546787287112) (lf 6241820701) (lf 6241820701)) (node (lf 1153058410315284712) (lf 8560027915313891016712) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101165137297544) (lf 95668450787374) (lf 9002893904764476096550) (lf 101165137297544)) (node (lf 581699) (lf 113254932742184) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 122606686879756) (lf 15638241477) (lf 15638241477)) (node (lf 1958079) (lf 990866690986934280) (lf 1958079) (lf 1958079))) (node (node (lf 1843361) (lf 123151745351715) (lf 12348751928) (lf 1843361)) (node (lf 1495254456089526340) (lf 9150593961442522431532) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 68727060930667) (lf 1099000915765919782) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326247) (lf 990899676335603724) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 8707773011286746021908) (lf 13356032135)) (node (lf 25841409253391) (lf 1134986279256653840) (lf 9002956971651933814852) (lf 25841409253391)) (node (lf 66526963769431) (lf 9150666024534118629430) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867061) (lf 122610311200856) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 89620667170844) (lf 8560172045895129923620) (lf 5570453523)) (node (lf 135802102669479) (lf 837764092583575592) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 1008919572671791182) (lf 778327) (lf 778327)) (node (lf 16980598971) (lf 97865662087176) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 10939269172) (lf 97867943788586) (lf 14698111115)) (node (lf 47834058006599) (lf 136347495596072) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 860277698713649172) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 747687700647411724) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274414894044026257412) (lf 123156241842260) (lf 8707755016679445807160) (lf 88255274414894044026257412)) (node (lf 16174932113) (lf 1080959575597416494) (lf 16174932113) (lf 16174932113)) (node (lf 9298240007368016167084) (lf 1004413779524010034) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359035) (lf 990907372917112844) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 8560027921910960783380) (lf 1204357)) (node (lf 31338833174565) (lf 1135043458626453624) (lf 127556503011396) (lf 31338833174565)) (node (lf 1089988771729391762) (lf 5637734452) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856946281) (lf 14966898758) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 3309941) (lf 747687704002871332) (lf 11476885643)) (node (lf 131953073684624) (lf 774704903452196892) (lf 9003056051943247773766) (lf 131953073684624)) (node (lf 138003542139035) (lf 117653516222528) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130803) (lf 9126903816) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371454885892) (lf 10939269160) (lf 8707854084876131860516) (lf 83418980840616371454885892)) (node (lf 16644513974) (lf 4832264232) (lf 16644513974) (lf 16644513974)) (node (lf 1892581) (lf 122604673400840) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 9127526408) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221207) (lf 927843788759089210) (lf 8707691962986127622194) (lf 221207)) (node (lf 57729259970569) (lf 94563637559340) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 860285396368900132) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375377) (lf 891806189405683724) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 8560090972305744085012) (lf 2483101701)) (node (lf 32438747488267) (lf 1080943082922639376) (lf 127557442535506) (lf 32438747488267)) (node (lf 64327403610181) (lf 1117010363385823284) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175177961) (lf 122608700555332) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154255887) (lf 3506557) (lf 7748434241857140441124) (lf 3154255887)) (node (lf 1089973376620322978) (lf 819740899725983772) (lf 1062964968028831826) (lf 1089973376620322978)) (node (lf 68725718605909) (lf 1135039055815114816) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950943320) (lf 9002677715489687502856) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 107213926957100) (lf 111061815083046) (lf 14429642887)) (node (lf 516155) (lf 102258876825640) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 945860934235734024) (lf 7315726437) (lf 7315726437)) (node (lf 2105591) (lf 8560181037701221892104) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 119857706909760) (lf 8560235103986494619698) (lf 1564815)) (node (lf 1053962173196812426) (lf 963864884029227052) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 1044940127917113380) (lf 7181262891) (lf 7181262891)) (node (lf 3408159) (lf 13288128524) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 7453367392674450538516) (lf 2617319431)) (node (lf 1417261) (lf 79169669562384) (lf 8560181070686570725444) (lf 1417261)) (node (lf 135804116164807) (lf 100061195862070) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846332147) (lf 1004423676739420234) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 963877532305375248) (lf 111061680865316) (lf 10035172900632860393480)) (node (lf 11363716797751741415444) (lf 981870486714220572) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709890977949) (lf 1117010363385823304) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315186360) (lf 91268592222216) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3959660571) (lf 107214061174830) (lf 9002902911963730853926) (lf 3959660571)) (node (lf 1630403) (lf 123151745351720) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 105015708942348) (lf 15906676901) (lf 15906676901)) (node (lf 8658067577) (lf 8560280116893024223240) (lf 8658067577) (lf 8658067577))) (node (node (lf 319523) (lf 113262784577614) (lf 134152767569976) (lf 319523)) (node (lf 1695823) (lf 1116988373152989230) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 14966669354) (lf 7584194661) (lf 7584194661)) (node (lf 3326251) (lf 909835981346619404) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133315338247) (lf 3342691) (lf 8707809040083765051412) (lf 40133315338247)) (node (lf 11142328850567594819598) (lf 9150666003643397701648) (lf 1098986069003272260) (lf 11142328850567594819598)) (node (lf 66526426865737) (lf 963872580610555962) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434676557187077582389332) (lf 134155384815704) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013707411) (lf 927848736091652124) (lf 8560181053094384680996) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 94563637493800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 1135024762163740756) (lf 1827031) (lf 1827031)) (node (lf 16846250171) (lf 7748434226463977652232) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 123158389325876) (lf 107763548586026) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 1080981565829988392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 801722101760671764) (lf 16577781959) (lf 16577781959)) (node (lf 1157563659344281824) (lf 891802890870751244) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1026915284114751620) (lf 131954482479188) (lf 9002920936257845018680) (lf 1026915284114751620)) (node (lf 16107815056) (lf 100061195714612) (lf 16107815056) (lf 16107815056)) (node (lf 1135039063399366828) (lf 1062954527366152242) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3350935) (lf 129749620555788) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 7231871355800711905300) (lf 1204359)) (node (lf 57728185999399) (lf 702640711002193936) (lf 13288276038) (lf 57728185999399)) (node (lf 48933972369477) (lf 136347495497780) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792662171752) (lf 1564760) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944059559947) (lf 3375481) (lf 9002758795676143108132) (lf 15944059559947)) (node (lf 1466419) (lf 8855211860285916020764) (lf 9002956974950468698186) (lf 1466419)) (node (lf 138003407790235) (lf 136347495596096) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577880279) (lf 74772696367112) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 117660831105064) (lf 93469628776486) (lf 85771907383428)) (node (lf 11585104751532957909018) (lf 119852807651368) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876131) (lf 1004393985495842824) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975708) (lf 134149546344456) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319067) (lf 1008908582051905594) (lf 120958225186866) (lf 1319067)) (node (lf 12101532535098123517960) (lf 819749694476828716) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136905372803303) (lf 14966620196) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522833) (lf 990889780730806284) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 8707691946493453205524) (lf 4630618117)) (node (lf 96218878664843) (lf 774698305577123856) (lf 15570108504) (lf 96218878664843)) (node (lf 51132995510293) (lf 1135030259721961524) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952553) (lf 1062972120760156228) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956871) (lf 3473791) (lf 8707664933691781955620) (lf 9731956871)) (node (lf 31339638579237) (lf 981870486714056732) (lf 9003074072938827055186) (lf 31339638579237)) (node (lf 68725718605853) (lf 1008919572671742024) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955257345633878072) (lf 6789140484234552836104) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416376969) (lf 94568939421740) (lf 127554489745446) (lf 12416376969)) (node (lf 1564855) (lf 4832362536) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1044940126038065160) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 8117477194329896861704) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 131952334995520) (lf 8560280139982768406578) (lf 6509830173)) (node (lf 5033730061) (lf 7896134299634698403884) (lf 5033730061) (lf 5033730061)) (node (lf 15906726059) (lf 1099000915631702052) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 14764703756) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 8560172037099036901396) (lf 9597689991)) (node (lf 59926403915789) (lf 1080943082922835984) (lf 909834882774548548) (lf 59926403915789)) (node (lf 999917328870719638) (lf 1116992771199664182) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880243) (lf 1062972121162809418) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 1116982327450206224) (lf 127554355527716) (lf 1224996691971784712)) (node (lf 65424767508519) (lf 1134992876326518812) (lf 65424767508519) (lf 65424767508519)) (node (lf 123160135155868) (lf 1117012562409111624) (lf 123160135155868) (lf 123160135155868)) (node (lf 8389615723) (lf 8117315064743311228936) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107389979) (lf 107214061338670) (lf 8560235097389424853030) (lf 6107389979)) (node (lf 5704851525) (lf 113255335444520) (lf 5704851525) (lf 5704851525)) (node (lf 9003074085041038983332) (lf 108864469516300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658034801) (lf 738671705165299724) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368227) (lf 1080977171206242382) (lf 882806687940509752) (lf 1368227)) (node (lf 16040714443) (lf 95663149285422) (lf 16040714443) (lf 16040714443)) (node (lf 8389501029) (lf 1044940128319766570) (lf 8389501029) (lf 8389501029)) (node (lf 3457327) (lf 1062958370958917644) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205138888510980100) (lf 3342697) (lf 1098959680724205588) (lf 9740205138888510980100)) (node (lf 11745419407) (lf 85766202261532) (lf 8707908145663846449220) (lf 11745419407)) (node (lf 12691900403601495457864) (lf 1008908577555415098) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104933028069) (lf 1099000919389798492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 8560199067492894195748) (lf 12013756563)) (node (lf 1515577) (lf 1080958476085461032) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695256) (lf 1080987063388209236) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727329366109) (lf 101164197019656) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164980977407000588) (lf 100066497396790) (lf 129753781469226) (lf 10478164980977407000588)) (node (lf 963883583311200390) (lf 1117012562409111592) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 14966489108) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 1044925280483049484) (lf 3219847) (lf 3219847))) (node (node (lf 30239321546759) (lf 1008923975214694486) (lf 1044936275599753272) (lf 30239321546759)) (node (lf 1728595) (lf 102258876825652) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 14966784056) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 1062977062656868364) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 6789140490831622602772) (lf 155655)) (node (lf 127005875364007) (lf 1008926176385433690) (lf 8707908139066776682552) (lf 127005875364007)) (node (lf 63228026216531) (lf 117653516058676) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943823) (lf 1062954527768805432) (lf 16040943823) (lf 16040943823))) (node (node (lf 79174032212100) (lf 3441009) (lf 6272640672762163413028) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 1080949679992406044) (lf 8560235114981610897478) (lf 8781505959233624260750)) (node (lf 104576584825608357357961242) (lf 117653516124224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 138554908754148) (lf 1099008066416705644) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 29139004465171) (lf 94568939094056) (lf 8560235096289913225252) (lf 29139004465171)) (node (lf 66524816023607) (lf 95662343831592) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821469) (lf 1135043453861691476) (lf 17248821469) (lf 17248821469)) (node (lf 14020088513050675347548) (lf 8560117987306438590472) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 990879889489084564) (lf 981884785264377910) (lf 8707755008982864412714) (lf 990879889489084564)) (node (lf 57729259987013) (lf 1135039055815114792) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738601) (lf 122605479329812) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178761) (lf 11140382732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3457357) (lf 97866467393556) (lf 1597579)) (node (lf 57728185999369) (lf 9150287701274697891856) (lf 13556711498) (lf 57728185999369)) (node (lf 51132995624981) (lf 117653516222516) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194349) (lf 15839256684) (lf 16175194349) (lf 16175194349))) (node (node (lf 3020038157) (lf 3506553) (lf 765702102512386084) (lf 3020038157)) (node (lf 63225878454323) (lf 85766202359836) (lf 8560280153176907939914) (lf 63225878454323)) (node (lf 9224371956382669815962) (lf 1117010363385823296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9150697582724241866934) (lf 6051198663690790535176) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237139) (lf 136350381572136) (lf 101166210285606) (lf 1237139)) (node (lf 138001260044443) (lf 100059853537320) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 14966390792) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 8117450172732132589576) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 4832387136) (lf 8707746006181656166450) (lf 1269911)) (node (lf 58829174300683) (lf 963864884029161516) (lf 58829174300683) (lf 58829174300683)) (node (lf 136355080093924) (lf 909832139095752740) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326229) (lf 945857082320945164) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 115458653700116) (lf 11074084997)) (node (lf 129205167055019) (lf 79169132593168) (lf 134155183489116) (lf 129205167055019)) (node (lf 102762974726248130400632852) (lf 8043618185729653817398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 1044943978019749958) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 828752497295687716) (lf 11745222791)) (node (lf 64324987412501) (lf 963856087936204828) (lf 1099005860212703320) (lf 64324987412501)) (node (lf 6510321693) (lf 123151745450056) (lf 6510321693) (lf 6510321693)) (node (lf 141303956283577) (lf 7748371176069194350600) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 828750302433935496) (lf 1080958479508570156) (lf 7748515307749944885286) (lf 828750302433935496)) (node (lf 1441222253865320480) (lf 131948912050216) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6778560549) (lf 105013292728332) (lf 6778560549) (lf 6778560549)) (node (lf 2023647) (lf 8560235080896750436360) (lf 2023647) (lf 2023647))) (node (node (lf 10805813393) (lf 10939433032) (lf 107764488110136) (lf 10805813393)) (node (lf 6241689613) (lf 1135001672419541036) (lf 6241689613) (lf 6241689613)) (node (lf 15772246187) (lf 1004418176765280294) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 909834881834975244) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 9002902902068126203924) (lf 13355835527)) (node (lf 15906218149) (lf 1008885487811231760) (lf 945863679793578052) (lf 15906218149)) (node (lf 48934106603593) (lf 1135007169977679926) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007157) (lf 1062964973599031378) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 89620667072540) (lf 7748515306650433257508) (lf 1204243)) (node (lf 101717107957911) (lf 9150666010240467468316) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1117024657037197384) (lf 1826911) (lf 1826911)) (node (lf 16980599027) (lf 7305676339897124077576) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 1116988376039227438) (lf 1098969576328855590) (lf 12550627475)) (node (lf 125357547602052) (lf 119852807913512) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 127558314950668) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 990873288056143884) (lf 8657838145) (lf 8657838145))) (node (node (lf 29139809902597) (lf 119857706909780) (lf 891813887195267128) (lf 29139809902597)) (node (lf 8781650092016033906830) (lf 927837186387722286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 882810542271004722) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424565) (lf 1062960569982205964) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 7453223277486374420500) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1117015865977405536) (lf 115461874925636) (lf 1035923583015338118)) (node (lf 102158438020455122562727954) (lf 136347495432244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 13154902084) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 3539313) (lf 7231871364596804927524) (lf 5033517067)) (node (lf 16174653585) (lf 774704902110019612) (lf 1098987168514900038) (lf 16174653585)) (node (lf 121510733439131) (lf 136347495497792) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147447) (lf 765686706262343688) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 4496719912) (lf 1062939679261392932) (lf 10182981046450943836164)) (node (lf 66524279119913) (lf 100059182432296) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 9298276037806919712880) (lf 942183) (lf 942183)) (node (lf 139105067180253) (lf 108860778528776) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120957017759892) (lf 1135007172595253302) (lf 1062942977796276266) (lf 120957017759892)) (node (lf 57729259986953) (lf 94562295382060) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1062972117538930708) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178765) (lf 828755793682972684) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3440975) (lf 7748434233061047418900) (lf 1089541)) (node (lf 10920940896786378424328) (lf 79169669365776) (lf 134153975529546) (lf 10920940896786378424328)) (node (lf 51133264076869) (lf 136347495596084) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974511) (lf 1004411581708681284) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 3391869) (lf 7231925407792333471780) (lf 1171471)) (node (lf 133603213631667) (lf 1080949679992504348) (lf 9003074068540780544074) (lf 133603213631667)) (node (lf 68725987057755) (lf 1117015860944044096) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528305946681) (lf 7748299118475156291592) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 819749701120606252) (lf 8707691956389057855526) (lf 12282159251)) (node (lf 1126004372998013082) (lf 1008906378532012072) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990819) (lf 1004411577682149384) (lf 1990819) (lf 1990819)) (node (lf 974959) (lf 7453376393276635529224) (lf 974959) (lf 974959))) (node (node (lf 1237135) (lf 10939433024) (lf 8560199075189475590194) (lf 1237135)) (node (lf 1053962173398212802) (lf 1135001672419377196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449976939) (lf 105014367027236) (lf 7449976939) (lf 7449976939)) (node (lf 3490077) (lf 1062950674377408524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3178841) (lf 129752305074196) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1116971880478572560) (lf 7453376426261984362564) (lf 8633859947400709554314)) (node (lf 48934106587207) (lf 1080963973643763766) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332403) (lf 1004418179181199434) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187857) (lf 927831143100301328) (lf 9002839860469435924516) (lf 1187857)) (node (lf 64324987297813) (lf 1116978477548503068) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718556701) (lf 981902372551442504) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 8707601867903835865096) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165808402568) (lf 819750800632234030) (lf 8117459196424061763622) (lf 101165808402568)) (node (lf 614467) (lf 5637734440) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 105014769303564) (lf 15638241445) (lf 15638241445)) (node (lf 1827007) (lf 1044909887320686600) (lf 1827007) (lf 1827007))) (node (node (lf 15100813457) (lf 123156241842248) (lf 120958627840056) (lf 15100813457)) (node (lf 1495245658788495372) (lf 9298167914032467279916) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7584194667) (lf 860285396771553322) (lf 7584194667) (lf 7584194667)) (node (lf 3424553) (lf 1044942872669356044) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 9002920916466635718676) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 1008885487811330064) (lf 990899676335767620) (lf 61026049810471)) (node (lf 66526426882121) (lf 9298276005921082507318) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305913909) (lf 127556167467096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82814444134824463330082835) (lf 107212853215260) (lf 8707745998485074772004) (lf 82814444134824463330082835)) (node (lf 135802102669463) (lf 94562295316520) (lf 135802102669463) (lf 135802102669463)) (node (lf 778319) (lf 981902372551442516) (lf 778319) (lf 778319)) (node (lf 16846315739) (lf 7231925392399170682888) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 13086752820) (lf 101166478721066) (lf 14698373275)) (node (lf 56630151028807) (lf 138546787287080) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257831) (lf 1004392886789505044) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 828752495148040204) (lf 17249018097) (lf 17249018097))) (node (node (lf 94569074278532) (lf 123151745450051) (lf 9002902921859335503928) (lf 94569074278532)) (node (lf 16175079569) (lf 1116988373153251374) (lf 16175079569) (lf 16175079569)) (node (lf 1080994218402152620) (lf 1004418177570586674) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3391803) (lf 1098993765584617484) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 8707601874500905631764) (lf 1335429)) (node (lf 22542605918217) (lf 702640709391581200) (lf 129755526299716) (lf 22542605918217)) (node (lf 1089990970752647314) (lf 117653516124212) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926084186217) (lf 14966931530) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624369291) (lf 3342709) (lf 8117315080136474017828) (lf 13624369291)) (node (lf 131953073684624) (lf 7895981168451274506268) (lf 945866978328461386) (lf 131953073684624)) (node (lf 138003407855819) (lf 119852807913536) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130791) (lf 882780298318807048) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981059645553156100) (lf 13086752808) (lf 8707908128071660404772) (lf 10182981059645553156100)) (node (lf 1531963) (lf 113254932578344) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1004384089891045384) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 120955406614536) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 107214866645050) (lf 107764085456946) (lf 221199)) (node (lf 57730333745161) (lf 963864884029063212) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751456828358694338600) (lf 1004400584444756004) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408145) (lf 93464394285068) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 8707664924895688933396) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1116971880478474256) (lf 129756465823826) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 1008926169741606964) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952557) (lf 1004423676336767044) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301739535) (lf 3539325) (lf 801730899531415588) (lf 5301739535)) (node (lf 1089971177395601554) (lf 837755297430192156) (lf 1098993765584666706) (lf 1089971177395601554)) (node (lf 51133398294557) (lf 1135043453861691456) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955258445950943288) (lf 6125057697579801018376) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 94568939323436) (lf 115459861659686) (lf 14429905047)) (node (lf 516151) (lf 102259413696552) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 1004418174752014344) (lf 7852597349) (lf 7852597349)) (node (lf 2105583) (lf 8707754990291166740488) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 119859854393408) (lf 9002956961756329164850) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 1008900880974020652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 1062954526426628132) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 13556596748) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 7748515297854340235284) (lf 4764803079)) (node (lf 24741897609229) (lf 79170474868752) (lf 8707755023276515573828) (lf 24741897609229)) (node (lf 118211661586583) (lf 963870381587365942) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 1044946177043005514) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 981874338628845584) (lf 115459727441956) (lf 10035172900632860393480)) (node (lf 1499191) (lf 1008892084881096732) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 1135024762163740744) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410180968632) (lf 7231871349203642138632) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6107144219) (lf 95668450951214) (lf 8707773021182350671910) (lf 6107144219)) (node (lf 1663171) (lf 131948912115752) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1564684) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 8707854069482969071624) (lf 8658067569) (lf 8658067569))) (node (node (lf 352291) (lf 963883583041880142) (lf 7305793459875714990136) (lf 352291)) (node (lf 12322920488879339945998) (lf 819750795330633774) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389533805) (lf 1004410480452206634) (lf 8389533805) (lf 8389533805)) (node (lf 3375405) (lf 108857557303308) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133315338245) (lf 3178857) (lf 990873288056700948) (lf 40133315338245)) (node (lf 11745452199) (lf 774704900767809564) (lf 8560280149878373056580) (lf 11745452199)) (node (lf 66526963769417) (lf 927843783054786618) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434528969722038816768052) (lf 1044957723861254236) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 89620667334684) (lf 8707755005684329529380) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 963864884028997672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 1008926169741606996) (lf 1827023) (lf 1827023)) (node (lf 16846119099) (lf 801715506368626696) (lf 16846119099) (lf 16846119099))) (node (node (lf 10477894764999764770828) (lf 136347495333923) (lf 11409227818) (lf 10477894764999764770828)) (node (lf 127008023109831) (lf 1117010363385823272) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 801722103908155412) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 909817289648668684) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 136352529055828) (lf 945857082723811384) (lf 1368103)) (node (lf 131956429406352) (lf 1080963973643681844) (lf 131956429406352) (lf 131956429406352)) (node (lf 1957999) (lf 1062972119552196658) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 134148203937804) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 7748380189865518874644) (lf 1335431)) (node (lf 57727112241161) (lf 702640711539064848) (lf 120959567364166) (lf 57727112241161)) (node (lf 64327403610195) (lf 138546787188788) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200723052) (lf 1826904) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140957195) (lf 3408249) (lf 6789167521225479897124) (lf 1140957195)) (node (lf 32439284441139) (lf 9150359765465805717532) (lf 990902974870650954) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 138546787287104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880247) (lf 990866690986311688) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 119857706909736) (lf 8560054953404329705510) (lf 1237015)) (node (lf 11585104751532957843482) (lf 123151745187880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 860280996443275272) (lf 1925351) (lf 1925351)) (node (lf 1153060609606910172) (lf 7305793433487435923464) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319063) (lf 1080966176089964602) (lf 127555295051826) (lf 1319063)) (node (lf 1663051) (lf 819749695013699628) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 882810541331480612) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391763) (lf 12348489740) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 102815948431499) (lf 774698306382430224) (lf 15838576728) (lf 102815948431499)) (node (lf 64327672045589) (lf 1117024657037197364) (lf 64327672045589) (lf 64327672045589)) (node (lf 1974505) (lf 1099000917779185732) (lf 1974505) (lf 1974505))) (node (node (lf 11745239183) (lf 13086752803) (lf 101166076067876) (lf 11745239183)) (node (lf 31339638579221) (lf 1008892084880932892) (lf 1044956066809086040) (lf 31339638579221)) (node (lf 6510321749) (lf 1117005965339246664) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 90169080578056) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805747849) (lf 107213927120940) (lf 129753513033766) (lf 10805747849)) (node (lf 1564847) (lf 113254932676648) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1062954524547579912) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 8560199052099731406856) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 131954482479168) (lf 8707854092572713254962) (lf 4362346513)) (node (lf 7315628107) (lf 8043708252224643252268) (lf 7315628107) (lf 7315628107)) (node (lf 16040943819) (lf 1004400584578973734) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 15570108428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 8707745989688981749780) (lf 10134560903)) (node (lf 1351139264859291660) (lf 1116971880478670864) (lf 8117477227315245695044) (lf 1351139264859291660)) (node (lf 1108007568553951382) (lf 1135007169977581622) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315731) (lf 1099000918181838922) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971768328) (lf 1134996725959720976) (lf 129753378816036) (lf 1224996691971768328)) (node (lf 65424633258023) (lf 8265123215508996046876) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 1135026961187029064) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615707) (lf 8560036922513145774088) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 963865988708352046) (lf 9002956955159259398182) (lf 10537361555)) (node (lf 97926681115941660810297348) (lf 1008919572671741992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 122608834625548) (lf 1892455) (lf 1892455)) (node (lf 8658034785) (lf 9932275724) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400995) (lf 1117005968225271886) (lf 8117450199120411656248) (lf 1400995)) (node (lf 13893197967) (lf 927837185985019950) (lf 13893197967) (lf 13893197967)) (node (lf 8389500973) (lf 1062972119015325738) (lf 8389500973) (lf 8389500973)) (node (lf 3506479) (lf 945866977925742604) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 8707854076080038838292) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 85766739132444) (lf 9003056050843736145988) (lf 16040452263)) (node (lf 12691900407449987481672) (lf 1008908577555513402) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1135043461982863588) (lf 1062977068226936936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 8707773020082839044132) (lf 14161240211)) (node (lf 35737953558581) (lf 1116987273641295912) (lf 35737953558581) (lf 35737953558581)) (node (lf 12986944728738600517664) (lf 1117015860944044116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 114852675792889672658419804) (lf 7231952413996934955016) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164982626875768844) (lf 107214598045750) (lf 134151828045866) (lf 10478164982626875768844)) (node (lf 1035941177349128326) (lf 1080987063388209192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243881) (lf 1004410478975811604) (lf 62129454243881) (lf 62129454243881)) (node (lf 3285391) (lf 1062939679260966924) (lf 3285391) (lf 3285391))) (node (node (lf 56628540153895) (lf 1008923977362178134) (lf 1062950674377670712) (lf 56628540153895)) (node (lf 50033618231379) (lf 1116994970222805044) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 1004410481391730744) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 1099005860212703244) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 90169885884436) (lf 155659)) (node (lf 127005338427527) (lf 1080983768276009050) (lf 9003074058645175894072) (lf 127005338427527)) (node (lf 102158438020456222141603906) (lf 119852807749684) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 1062972119954849848) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 3457393) (lf 6567788577942053109796) (lf 2885787659)) (node (lf 11745468561) (lf 1116978477548240924) (lf 990900775847395398) (lf 11745468561)) (node (lf 104576584825608357357895706) (lf 119852807815232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 138555110105316) (lf 666607512983797768) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 46732801122323) (lf 95668450738216) (lf 9002956954059747770404) (lf 46732801122323)) (node (lf 66524279136297) (lf 95663149137960) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101304993) (lf 9150593984532266614870) (lf 15101304993) (lf 15101304993)) (node (lf 14020102025498824900700) (lf 8707691939896383438856) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 990879889489084564) (lf 1008906383028650038) (lf 8560199070791429079082) (lf 990879889489084564)) (node (lf 40136939708425) (lf 1135043453861691432) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1004423673115541524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211529) (lf 882796790993436684) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3539277) (lf 7231925398996240449556) (lf 1335443)) (node (lf 10920940896786378440740) (lf 774698303698042896) (lf 120959835799626) (lf 10920940896786378440740)) (node (lf 64327135158341) (lf 119852807913524) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194349) (lf 15839518828) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946263557) (lf 3539321) (lf 8560054952304818077732) (lf 1946263557)) (node (lf 92487031301390908245950482) (lf 85766739230748) (lf 8707854105766852788298) (lf 92487031301390908245950482)) (node (lf 1810525) (lf 1135024762163740736) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 6567707497755597504520) (lf 2039929) (lf 2039929))) (node (node (lf 1237127) (lf 138549404860456) (lf 7231952430489609371686) (lf 1237127)) (node (lf 855786745484361882) (lf 100060390408232) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925315) (lf 882810539452432392) (lf 1925315) (lf 1925315)) (node (lf 1056879) (lf 8560172030501967134728) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 13086818368) (lf 9002893911361545863218) (lf 1269903)) (node (lf 129207314800843) (lf 1008900880973955116) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880550) (lf 1004413778584485924) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375389) (lf 101160975794188) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 9932832788) (lf 13221568645)) (node (lf 129204361715851) (lf 79169669464080) (lf 129757942218856) (lf 129204361715851)) (node (lf 102762974726246480931749908) (lf 100060390490166) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986896979) (lf 1062958376529264710) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706439) (lf 89619861864464) (lf 8117396144929766834212) (lf 13892706439)) (node (lf 31339638464533) (lf 981870486714122268) (lf 1099008059235991640) (lf 31339638464533)) (node (lf 68725987057693) (lf 131948912214088) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238713) (lf 738665111585325064) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87970997764232) (lf 1116987276527599660) (lf 8560172046994641551398) (lf 87970997764232)) (node (lf 1597507) (lf 136347495432232) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 122605478772748) (lf 15906709733) (lf 15906709733)) (node (lf 2023615) (lf 8707809033486695284744) (lf 2023615) (lf 2023615))) (node (node (lf 15100813469) (lf 13086916680) (lf 108863999754296) (lf 15100813469)) (node (lf 7315431437) (lf 8265105209906579554348) (lf 7315431437) (lf 7315431437)) (node (lf 9224444023324234301610) (lf 122606687289382) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 945863679390810124) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 909808494495481876) (lf 11208417415)) (node (lf 129753983303844) (lf 1080943082922901520) (lf 8117513256112264724548) (lf 129753983303844)) (node (lf 66526426882133) (lf 9150548930943806783542) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306159701) (lf 1062972121699680338) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3422724115) (lf 819744752848519196) (lf 882795692824231972) (lf 3422724115)) (node (lf 135802102669491) (lf 94561490010152) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 1135039055815114824) (lf 794719) (lf 794719)) (node (lf 16980599019) (lf 8560054936911655288840) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 1135002774548742190) (lf 8560280133385698639910) (lf 14698111123)) (node (lf 125357547602052) (lf 123151745450024) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 129755190755340) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 1062930883167813644) (lf 17249050873) (lf 17249050873))) (node (node (lf 88255274378863047984037892) (lf 119859854393428) (lf 8117459206319666413624) (lf 88255274378863047984037892)) (node (lf 16175079631) (lf 963865983540953134) (lf 16175079631) (lf 16175079631)) (node (lf 139104127590573) (lf 1004410480989077554) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359031) (lf 1098989367538040844) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 7748371182666264117268) (lf 1106053)) (node (lf 1035927981061849222) (lf 1135030264486920288) (lf 13154058308) (lf 1035927981061849222)) (node (lf 1089990970954113218) (lf 138546787123252) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8855513644349823500462) (lf 14966882372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3178869) (lf 7453232293481722200100) (lf 11476787339)) (node (lf 11678351504) (lf 774704902646890524) (lf 8707854103567829532742) (lf 11678351504)) (node (lf 138003542139083) (lf 138546787188800) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986667575) (lf 801715503818178568) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645553156114) (lf 100066497314856) (lf 1098968476817227812) (lf 10182981059645553156114)) (node (lf 66524816023593) (lf 102258474123304) (lf 66524816023593) (lf 66524816023593)) (node (lf 942115) (lf 122605479125012) (lf 942115) (lf 942115)) (node (lf 141304224719085) (lf 111059801817096) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 102265520652346) (lf 8707908131370195288106) (lf 270363)) (node (lf 57730333745221) (lf 94562832252972) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820872) (lf 1099000914557960212) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244301) (lf 11408850956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3457359) (lf 801722103438393364) (lf 872488965)) (node (lf 1400875) (lf 79170474672144) (lf 14093582418) (lf 1400875)) (node (lf 64327672078421) (lf 138546787287092) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303419347177) (lf 1004413780731969604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140973579) (lf 3416479) (lf 7305712384087305895972) (lf 1140973579)) (node (lf 133603213598867) (lf 1116978477548339228) (lf 990907372917162066) (lf 133603213598867)) (node (lf 53332555816989) (lf 1135030259721961536) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621024345) (lf 666607517547266056) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429642899) (lf 837764099630121004) (lf 107763280150566) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 1080963973643681832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 909832137216704520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457138689183988937637950) (lf 7748524298456525225992) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 13086916672) (lf 9002920932959310135346) (lf 1564823)) (node (lf 981897982089117834) (lf 927836086473392172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742795) (lf 122606553071652) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 1098979471933243404) (lf 3522845) (lf 3522845)))) (node (node (node (lf 882795696851320965) (lf 3211609) (lf 134150351650836) (lf 882795696851320965)) (node (lf 8633913990596238000266) (lf 1134986279256490000) (lf 891820484265033796) (lf 8633913990596238000266)) (node (lf 103367511432038939215151126) (lf 1116992771199598646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7718199347) (lf 122609103208522) (lf 7718199347) (lf 7718199347))) (node (node (lf 9346855575561) (lf 89619862028304) (lf 107763145932836) (lf 9346855575561)) (node (lf 11363716797751741530148) (lf 1134992876326420508) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8389369885) (lf 1008923970718318664) (lf 8389369885) (lf 8389369885)) (node (lf 1153058410315284664) (lf 9002749773083725561864) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101165808386184) (lf 837765199141748782) (lf 8560181054193896308774) (lf 101165808386184)) (node (lf 680003) (lf 117653516124200) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 105015306240012) (lf 16443613413) (lf 16443613413)) (node (lf 9445859000902036996286) (lf 1062924286098604040) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1335331) (lf 123151745351747) (lf 127555697705016) (lf 1335331)) (node (lf 1495254456089526284) (lf 9150666019036560490540) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 8389501035) (lf 12819185706) (lf 8389501035) (lf 8389501035)) (node (lf 3162411) (lf 1062957271447273484) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3260771) (lf 945837291514511380) (lf 1122313)) (node (lf 11142328850567594852390) (lf 1080943082922999824) (lf 1044942872669519940) (lf 11142328850567594852390)) (node (lf 53332287332425) (lf 102259413745722) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329300565) (lf 129757338239064) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10134659219) (lf 107212853280796) (lf 9002893903664964468772) (lf 10134659219)) (node (lf 135801968320663) (lf 94562832187432) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 1008923970718318676) (lf 1843423) (lf 1843423)) (node (lf 16846315707) (lf 7305712368694143107080) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 13086916660) (lf 8117396148228301717546) (lf 8043618171440365453450)) (node (lf 43435608825863) (lf 981902372551442472) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040911047) (lf 1004393986301149204) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 11006148620) (lf 17249018081) (lf 17249018081))) (node (node (lf 125355869642914) (lf 123158389325908) (lf 8117477220718175928376) (lf 125355869642914)) (node (lf 16107962574) (lf 1135002771931168814) (lf 16107962574) (lf 16107962574)) (node (lf 1135039063399415980) (lf 122607492595762) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3440955) (lf 120952453791756) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 9002749779680795328532) (lf 1597573)) (node (lf 57727112241189) (lf 6346382602065745772560) (lf 134153572876356) (lf 57727112241189)) (node (lf 8929206034056095482002) (lf 123151745351732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 14094426194) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3252619) (lf 8560036937906308562980) (lf 13624500363)) (node (lf 16107552912) (lf 8043555121041219354652) (lf 8117513259410799607882) (lf 16107552912)) (node (lf 120410684874907) (lf 123151745450048) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130775) (lf 891787497707765768) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 10939334696) (lf 9003056033251550101540) (lf 10537312403)) (node (lf 67623924949035) (lf 5637570600) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 860277697908342792) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 127552476479496) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 188431) (lf 963877535123947578) (lf 111062620389426) (lf 188431)) (node (lf 12101532535098123534404) (lf 1008900880973856812) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 108807751488355205487591464) (lf 860288694903832612) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457297) (lf 11945787404) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 101165002326036) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 774698304234946576) (lf 134154512400466) (lf 90068884532266470469812234)) (node (lf 64327403610133) (lf 1117012562409111604) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248952557) (lf 1044942878508122180) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 3359103) (lf 8117369123332002562084) (lf 5301985295)) (node (lf 1089973376418857106) (lf 85766739329052) (lf 8560280157574954451026) (lf 1089973376418857106)) (node (lf 8389369947) (lf 113255335444552) (lf 8389369947) (lf 8389369947)) (node (lf 113643749955258445950812216) (lf 6272631650169745866760) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659209) (lf 107213927022636) (lf 11140792358) (lf 10134659209)) (node (lf 516143) (lf 1080966172666970152) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 122604674023432) (lf 7047258181) (lf 7047258181)) (node (lf 2105567) (lf 9002902895471056437256) (lf 2105567) (lf 2105567))) (node (node (lf 2214830097) (lf 123156241842240) (lf 990889780731117618) (lf 2214830097)) (node (lf 6241738821) (lf 1080958476085690412) (lf 6241738821) (lf 6241738821)) (node (lf 16846266603) (lf 1062972118612672548) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 14093533196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3473755) (lf 882786896731209748) (lf 4764852231)) (node (lf 59926403964965) (lf 963849490866372624) (lf 9002902928456405270596) (lf 59926403964965)) (node (lf 135804116066455) (lf 1008906378532159542) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 1044957722653294666) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224988445433233416) (lf 1008895936393117712) (lf 11006574628) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 1080949679992766492) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 1008926169741606984) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 7748380183268449107976) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 95668451049518) (lf 9002920926362240368678) (lf 3959644179)) (node (lf 1728707) (lf 136347495497768) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1826828) (lf 16443547813) (lf 16443547813)) (node (lf 8658067553) (lf 8707908112678497615880) (lf 8658067553) (lf 8658067553))) (node (node (lf 417827) (lf 981897979403911246) (lf 7453367412465659838520) (lf 417827)) (node (lf 12322920488879339913230) (lf 837765193840148526) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930605) (lf 891817740988891178) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 990900775847247884) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926016521) (lf 3211625) (lf 1044916484390453268) (lf 40134926016521)) (node (lf 11745452175) (lf 783712100156768284) (lf 8707854102468317904964) (lf 11745452175)) (node (lf 103972048137830297584173128) (lf 102260219117626) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676543674628493180980) (lf 1062970471157170268) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013723795) (lf 107212853379100) (lf 9002902910864219226148) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 981879282806915112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1080983764853276756) (lf 1843297) (lf 1843297)) (node (lf 9298289549712696230074) (lf 8117369107938839773192) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164982626875818004) (lf 136347495456820) (lf 120957688315946) (lf 10478164982626875818004)) (node (lf 127007486173319) (lf 1008926169741606952) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 1004400583371014164) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 90165859352588) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 138551552344148) (lf 8117513249515194957880) (lf 30239724216359)) (node (lf 131956429406352) (lf 1116992771199516724) (lf 131956429406352) (lf 131956429406352)) (node (lf 7584211023) (lf 1099000916571226162) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 1044956066809085964) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 9002758786880050085908) (lf 1597575)) (node (lf 31338833158153) (lf 702640712344371216) (lf 127556637229126) (lf 31338833158153)) (node (lf 48933972369429) (lf 113255335444532) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723048) (lf 14765514844) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1946263563) (lf 3424633) (lf 93469494558756) (lf 1946263563)) (node (lf 30240126951443) (lf 783712101901647900) (lf 1044946171204403274) (lf 30240126951443)) (node (lf 8191345281055680184474) (lf 981902372551442496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781975) (lf 1044909887320064008) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 123156241842216) (lf 97867675353126) (lf 3691175955)) (node (lf 102816351084699) (lf 131948911951912) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 860285394489851912) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703836) (lf 7453367386077380771848) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319055) (lf 1116994973108994106) (lf 129754318340146) (lf 1319055)) (node (lf 6107553867) (lf 9150404810258172526636) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664621465828) (lf 1004410480049553444) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178773) (lf 882806686598234124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 107762072190996) (lf 4630683653)) (node (lf 129205167038635) (lf 8264916043329066860560) (lf 16375513176) (lf 129205167038635)) (node (lf 64327135043605) (lf 1135039055815114804) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105585) (lf 909835989198389318) (lf 2105585) (lf 2105585))) (node (node (lf 13892722831) (lf 734172510832263184) (lf 7231952429390097743908) (lf 13892722831)) (node (lf 64325255864371) (lf 1080949679992602652) (lf 1062970465587003480) (lf 64325255864371)) (node (lf 68725987057749) (lf 1135020364117164104) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554745) (lf 7231862342004387381256) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416458901) (lf 963864889196724268) (lf 134151559610406) (lf 12416458901)) (node (lf 1441187619047669792) (lf 5637668904) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693605) (lf 1062972116733624328) (lf 7315693605) (lf 7315693605)) (node (lf 2056415) (lf 8707773004689676255240) (lf 2056415) (lf 2056415))) (node (node (lf 6509830161) (lf 136352529055808) (lf 9003001997752602951730) (lf 6509830161)) (node (lf 6241738765) (lf 963864884029325356) (lf 6241738765) (lf 6241738765)) (node (lf 16040943787) (lf 12819152934) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 15838576652) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 9002893894868871446548) (lf 11208302727)) (node (lf 1351139264859242508) (lf 1134986279256588304) (lf 8560199085085080240196) (lf 1351139264859242508)) (node (lf 1108007568553853078) (lf 981884780365381686) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315699) (lf 122609640079442) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187983) (lf 89620666974236) (lf 134151425392676) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 9298140883638609985564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 1080987063388209224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615675) (lf 8707610875103090622472) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 981880387217866798) (lf 990883183661350950) (lf 10537361547)) (node (lf 15302435010) (lf 1080977167783411752) (lf 15302435010) (lf 15302435010)) (node (lf 7047274567) (lf 111063492804620) (lf 7047274567) (lf 7047274567)) (node (lf 8658034753) (lf 882786895388639244) (lf 8658034753) (lf 8658034753))) (node (node (lf 1466531) (lf 1135020366734786638) (lf 8560172056890246201400) (lf 1466531)) (node (lf 16040714439) (lf 95663149350958) (lf 16040714439) (lf 16040714439)) (node (lf 110016824881924623630630956) (lf 860288695843356722) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522863) (lf 111056580591628) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205152082650513412) (lf 3285391) (lf 9003001981259928535060) (lf 9740205152082650513412)) (node (lf 16040452239) (lf 85767544438812) (lf 9003074065242245660740) (lf 16040452239)) (node (lf 1794139) (lf 1135009369000935482) (lf 1794139) (lf 1794139)) (node (lf 1135043461982863588) (lf 1062977070374420584) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 1080953531236483100) (lf 9002920925262728740900) (lf 14161436819)) (node (lf 31339772813353) (lf 1135001672419213352) (lf 31339772813353) (lf 31339772813353)) (node (lf 106390194929471084095537184) (lf 1135030259721961556) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020102025499227619436) (lf 7305739390291907379208) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 121506572230805) (lf 927841589735833654) (lf 7305793452179133595690) (lf 121506572230805)) (node (lf 1035945575395639430) (lf 1117015860944044072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755017) (lf 1004411578487455764) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293443) (lf 765703198936973324) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 1080981571400237142) (lf 1098979471933505592) (lf 88859811084653856798556166)) (node (lf 63227757764691) (lf 4832362548) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194343) (lf 1004413779926663224) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 1099008059235991564) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286739) (lf 3293509) (lf 7231862348601457147924) (lf 286739)) (node (lf 819750800901554310) (lf 1117012567442522202) (lf 108864805060676) (lf 819750800901554310)) (node (lf 102157552558725185994768402) (lf 123151745286196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 1098983324787834936) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 3482023) (lf 6789149506826970382372) (lf 5033271307)) (node (lf 16174669997) (lf 1134992876326158364) (lf 1044943972181147718) (lf 16174669997)) (node (lf 121510733439179) (lf 123151745351744) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023543) (lf 738665108095467528) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 3489988643) (lf 990882084149723172) (lf 46732801187861)) (node (lf 35737953542185) (lf 1008901980485435432) (lf 35737953542185) (lf 35737953542185)) (node (lf 1153045214564941984) (lf 9298167939321234718810) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245805) (lf 9002839845076273135624) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120957017759898) (lf 1008913531129298998) (lf 8707773023381373927466) (lf 120957017759898)) (node (lf 57730333745223) (lf 783720897994670124) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 1044940126843371540) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293449) (lf 891803990382395404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3359055) (lf 7305712375291212873748) (lf 1597587)) (node (lf 10920940888539839889416) (lf 79168327188496) (lf 127556905664586) (lf 10920940888539839889416)) (node (lf 46734814781461) (lf 123151745450036) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194345) (lf 16376389748) (lf 16175194345) (lf 16175194345))) (node (node (lf 3020136461) (lf 3187075) (lf 6789203550022498926628) (lf 3020136461)) (node (lf 92487031319405306755432466) (lf 85767544537116) (lf 8707908148962381332554) (lf 92487031319405306755432466)) (node (lf 53332555817045) (lf 1080983764853276736) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077785) (lf 81372987424776) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1499287) (lf 783720904101576748) (lf 828753596807315494) (lf 1499287)) (node (lf 1126004372998078634) (lf 100061195714600) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925283) (lf 1004410478170505224) (lf 1925283) (lf 1925283)) (node (lf 1007735) (lf 8707745983091911983112) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 113260637044800) (lf 9002902918560800620594) (lf 1564827)) (node (lf 120410416439435) (lf 1080958476085624876) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549880548) (lf 945860936114782244) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391773) (lf 990893079265738764) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 120956211920916) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 79170474770448) (lf 134155988795496) (lf 6862972516324592599178)) (node (lf 102762974726248130400518164) (lf 100061195796534) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896947) (lf 1062972120894373958) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892968591) (lf 107212047908880) (lf 8560118002699601379364) (lf 13892968591)) (node (lf 64325255864357) (lf 1008892084880998428) (lf 8707908158857985982556) (lf 64325255864357)) (node (lf 8389369941) (lf 136347495596104) (lf 8389369941) (lf 8389369941)) (node (lf 141303956185273) (lf 8117306057544056471560) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165808402580) (lf 1135001675037114412) (lf 8707745999584586399782) (lf 101165808402580)) (node (lf 565315) (lf 138546787123240) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 105014366601228) (lf 16443580645) (lf 16443580645)) (node (lf 1958111) (lf 9002956938666584981512) (lf 1958111) (lf 1958111))) (node (node (lf 1319057) (lf 117660831105096) (lf 115461069619256) (lf 1319057)) (node (lf 7315628045) (lf 9150548925446248644652) (lf 7315628045) (lf 7315628045)) (node (lf 1941613) (lf 1062972118746890278) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 107758045659148) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 8560199058696801173524) (lf 13355901063)) (node (lf 1433647) (lf 1116971880478736400) (lf 8707809066472044118084) (lf 1433647)) (node (lf 53332287348809) (lf 9150593966940080570422) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867093) (lf 1099000918718709842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570207763) (lf 837759151358033948) (lf 8117450188125295378468) (lf 5570207763)) (node (lf 101717107859607) (lf 819749693805658152) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 1135043453861691464) (lf 778331) (lf 778331)) (node (lf 16980599003) (lf 8707628889501600137224) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 100066497314868) (lf 8707908129171172032550) (lf 12550627467)) (node (lf 1630279) (lf 131948912214056) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 129757338238988) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 1098959680723648524) (lf 17249050865) (lf 17249050865))) (node (node (lf 88255274414891845003001860) (lf 123151745450019) (lf 8560181064089500958776) (lf 88255274414891845003001860)) (node (lf 15101190289) (lf 1008901980485746734) (lf 15101190289) (lf 15101190289)) (node (lf 1135039063399416036) (lf 891817741525762098) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424567) (lf 115454627168268) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 738671708655091732) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1135039058432458864) (lf 120959433146436) (lf 8486322024707295297670)) (node (lf 981902380672499858) (lf 113254932742196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 13289119814) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3277173) (lf 7748380198661611896868) (lf 13624270987)) (node (lf 16107552940) (lf 7600833263271384809500) (lf 8707908146763358076998) (lf 16107552940)) (node (lf 121510733373595) (lf 113255335444544) (lf 121510733373595) (lf 121510733373595)) (node (lf 113038991888536552793096246) (lf 828737101985054728) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10182981059645083369476) (lf 102265520603176) (lf 8560280132286187012132) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 4295393320) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 105012487356424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719069) (lf 115457848393736) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270351) (lf 107214866481210) (lf 101167015591986) (lf 270351)) (node (lf 48933166948361) (lf 927836086473228332) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487820840) (lf 860280998322323492) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293453) (lf 882798990016725004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 8117369114535909539860) (lf 1409359877)) (node (lf 32438747504683) (lf 1008885487810969616) (lf 120960372670546) (lf 32438747504683)) (node (lf 51133264076821) (lf 1008923970718318644) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175177961) (lf 1004418178778546244) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973575) (lf 3473789) (lf 7453286336677250744356) (lf 1140973575)) (node (lf 837769598262853778) (lf 1134992876326256668) (lf 1044950569250914386) (lf 837769598262853778)) (node (lf 6241869909) (lf 1117024657037197376) (lf 6241869909) (lf 6241869909)) (node (lf 66527500640313) (lf 8559955857719852957704) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 94568939257900) (lf 108862791794726) (lf 12282159239)) (node (lf 532543) (lf 1116992771199516712) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1004413776705437704) (lf 1876069) (lf 1876069)) (node (lf 2105595) (lf 891787498916200456) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 117660831105088) (lf 945853784188928050) (lf 1826967)) (node (lf 1053955576127045770) (lf 94563637723180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 990896932388569124) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 13153894412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3277145) (lf 7305793440084505690132) (lf 1105927)) (node (lf 8633913991695749628042) (lf 819734302656217104) (lf 8117459212916736180292) (lf 8633913991695749628042)) (node (lf 103367511432038939215052822) (lf 1135007169977516086) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 990902981514461258) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082815497) (lf 107212048072720) (lf 108862657576996) (lf 18143082815497)) (node (lf 11363716797751741530132) (lf 927827290783072284) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103322218715) (lf 1080981565829988424) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 6789149491433807593480) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 95668450885678) (lf 8707755006783841157158) (lf 1269787)) (node (lf 1614019) (lf 119852807815208) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 122607492284428) (lf 15906676933) (lf 15906676933)) (node (lf 2105473) (lf 1098953083654438920) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 136352529055816) (lf 129754720993336) (lf 303139)) (node (lf 1495254456089477132) (lf 95663149187118) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 68726792478765) (lf 11409285162) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309867) (lf 1098986069003108364) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541129293831) (lf 3309923) (lf 8117513229723985657876) (lf 22541129293831)) (node (lf 11142328850567594852366) (lf 9150593946049359642640) (lf 1062957271447437380) (lf 11142328850567594852366)) (node (lf 66526963769429) (lf 102260219052090) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329169461) (lf 134153237332056) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403094675) (lf 927831143905607708) (lf 891802892078989348) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 927836086473162792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1117010363385823316) (lf 1827035) (lf 1827035)) (node (lf 16846250203) (lf 7453286321284087955464) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 117660831105076) (lf 8707691958588081111082) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 1008923970718318632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1004396185324437524) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 882795691481792524) (lf 17248952545) (lf 17248952545))) (node (node (lf 125355399856260) (lf 131952334995540) (lf 8707773031077955321912) (lf 125355399856260)) (node (lf 15034073232) (lf 100059853537332) (lf 15034073232) (lf 15034073232)) (node (lf 1135037413930598572) (lf 1044940128856637490) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506491) (lf 127550328864780) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 91269397528596) (lf 1138823)) (node (lf 31338833174537) (lf 702640710196887568) (lf 111063962566726) (lf 31338833174537)) (node (lf 51133264076883) (lf 131948912115764) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323242088) (lf 14966997074) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 909820593553129611) (lf 3277175) (lf 8707610890496253411364) (lf 909820593553129611)) (node (lf 16107536528) (lf 8264916049926136627228) (lf 8560235117180634153034) (lf 16107536528)) (node (lf 138003407855771) (lf 131948912214080) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130743) (lf 909801896485683208) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 117658683621416) (lf 9003074047650059616292) (lf 10537312389)) (node (lf 11584834533905444192282) (lf 117653515960360) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876163) (lf 1004392885984198664) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975724) (lf 129751499767816) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86441664369572614215221262) (lf 981886984287633466) (lf 11946098738) (lf 86441664369572614215221262)) (node (lf 12101460469257547055112) (lf 1116987273641361452) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807751488355205353373736) (lf 12819136548) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490065) (lf 882803388063301644) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 7231952420594004721684) (lf 2483134469)) (node (lf 102816082665643) (lf 774698305040252944) (lf 14764703832) (lf 102816082665643)) (node (lf 64327672045637) (lf 1117015860944044084) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974509) (lf 1044957722250641476) (lf 1974509) (lf 1974509))) (node (node (lf 9731956875) (lf 3383707) (lf 8560090981101837107236) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 85767544635420) (lf 9003002015344788996178) (lf 8929061901273685835922)) (node (lf 6241869853) (lf 963883575726948424) (lf 6241869853) (lf 6241869853)) (node (lf 113643749955258445145505848) (lf 6567779555349635563528) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376981) (lf 927836092177694764) (lf 120957419880486) (lf 12416376981)) (node (lf 1564859) (lf 1116994970222805032) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 990896930509520904) (lf 7047258149) (lf 7047258149)) (node (lf 2105535) (lf 909801897425715208) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 123158389325888) (lf 1098976173398622258) (lf 4362346525)) (node (lf 7315480645) (lf 1116987273641525292) (lf 7315480645) (lf 7315480645)) (node (lf 15906726091) (lf 1098983323445657636) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 720908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 8117450179329202356244) (lf 4765048839)) (node (lf 59926403964941) (lf 1008885487811166224) (lf 7748542345840383574084) (lf 59926403964941)) (node (lf 1108007568553951430) (lf 1080963973643829302) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 1062960575552520266) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784716) (lf 1080953530431176720) (lf 120957285662756) (lf 1224996691971784716)) (node (lf 31339772796951) (lf 1116978477548601372) (lf 31339772796951) (lf 31339772796951)) (node (lf 138553499295962) (lf 1080983764853276744) (lf 138553499295962) (lf 138553499295962)) (node (lf 8389615731) (lf 747672310840082440) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107127819) (lf 95663149309998) (lf 8117513239619590307878) (lf 6107127819)) (node (lf 1613893) (lf 138546787188776) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 122608700391436) (lf 15369543845) (lf 15369543845)) (node (lf 8658067521) (lf 9003056017858387312648) (lf 8658067521) (lf 8658067521))) (node (node (lf 1351843) (lf 1008919577168183374) (lf 7748515317645549535288) (lf 1351843)) (node (lf 13893198023) (lf 95662343979054) (lf 13893198023) (lf 13893198023)) (node (lf 7584194605) (lf 909832139498405930) (lf 7584194605) (lf 7584194605)) (node (lf 3359023) (lf 1044943972181000204) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 1062930883168370708) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 85765396955164) (lf 9003002007648207601732) (lf 16040452267)) (node (lf 12691792317210438565960) (lf 963872580610621498) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104933028083) (lf 1062972122370768988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 909817290588504100) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1008900880973791272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800609) (lf 1117012562409111636) (lf 53332555800609) (lf 53332555800609)) (node (lf 2072701) (lf 9002812823478508863496) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875817996) (lf 138551552344116) (lf 127554758180906) (lf 10478164982626875817996)) (node (lf 1035945575865442498) (lf 1080983764853276712) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 12819005460) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195139) (lf 990882084149297164) (lf 3195139) (lf 3195139))) (node (node (lf 25841275035655) (lf 981902379597906006) (lf 9002956965054864048184) (lf 25841275035655)) (node (lf 16107962512) (lf 1135007169977434164) (lf 16107962512) (lf 16107962512)) (node (lf 7584210991) (lf 12819300408) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 1062970465587003404) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 6567806583544469602324) (lf 1204363)) (node (lf 57728185999397) (lf 8264843985735028801552) (lf 134153707094086) (lf 57728185999397)) (node (lf 51132995625029) (lf 981897974504865844) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200706664) (lf 14967079004) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 24740957921293) (lf 3449251) (lf 7231889378995314442276) (lf 24740957921293)) (node (lf 63225610018867) (lf 783712102706954268) (lf 1062960569982320714) (lf 63225610018867)) (node (lf 9224371956933029675162) (lf 1008923970718318656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781943) (lf 1062924286097981448) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 123158389325864) (lf 7231925408891845099558) (lf 5838659603)) (node (lf 138001260109995) (lf 136347495333928) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 860288693024784392) (lf 1892547) (lf 1892547)) (node (lf 1153060609204256988) (lf 7748515291257270468616) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564833) (lf 4832362531) (lf 134152364916786) (lf 1564833)) (node (lf 7181295691) (lf 94562832351276) (lf 7181295691) (lf 7181295691)) (node (lf 1117024664621465828) (lf 891817740586237988) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277077) (lf 891813885987192844) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 108861583835156) (lf 4630814725)) (node (lf 129204227498123) (lf 9150359758868735950864) (lf 127558113624156) (lf 129204227498123)) (node (lf 102762974726248130400632900) (lf 1135043453861691444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 1004413780866187334) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 89619861667856) (lf 7305739405685070168100) (lf 11745222795)) (node (lf 29140480991253) (lf 927827290380369948) (lf 1098999263142838360) (lf 29140480991253)) (node (lf 53332555767837) (lf 117653516222536) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775456441) (lf 7305649318299359805448) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416360585) (lf 981879287706239020) (lf 7305793449980110340134) (lf 12416360585)) (node (lf 1441222253865320504) (lf 117653516058664) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852564549) (lf 1098983321566609416) (lf 7852564549) (lf 7852564549)) (node (lf 2056383) (lf 945830694444744712) (lf 2056383) (lf 2056383))) (node (node (lf 6510092321) (lf 138551552344128) (lf 8707908135768241799218) (lf 6510092321)) (node (lf 7315480589) (lf 1008900880974118956) (lf 7315480589) (lf 7315480589)) (node (lf 16846250187) (lf 14966636582) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 16375513100) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 891794095985967124) (lf 13355786375)) (node (lf 11611234469) (lf 79170474934288) (lf 8707773037675025088580) (lf 11611234469)) (node (lf 9076798001593970114710) (lf 1008906378532257846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16309182643) (lf 1004423677276291154) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187977) (lf 774708756574732316) (lf 7305793448880598712356) (lf 1187977)) (node (lf 93696104730989123407757334) (lf 9150593952646429409308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 1117015860944044104) (lf 138553297944732) (lf 138553297944732)) (node (lf 8255266875) (lf 93467615510536) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550643867) (lf 1008901984982138926) (lf 1044926379995103270) (lf 12550643867)) (node (lf 13222035588) (lf 1117005965339246632) (lf 13222035588) (lf 13222035588)) (node (lf 7047274535) (lf 122609103093772) (lf 7047274535) (lf 7047274535)) (node (lf 8657969249) (lf 909808493555515404) (lf 8657969249) (lf 8657969249))) (node (node (lf 1351717) (lf 117658683621460) (lf 8707746009480191049784) (lf 1351717)) (node (lf 13893165199) (lf 963865983540854830) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091627) (lf 12819251250) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162419) (lf 990902974870536204) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205152083120300036) (lf 3375473) (lf 9003056024455457079316) (lf 9740205152083120300036)) (node (lf 96218744414351) (lf 963856087935942684) (lf 909835982286176326) (lf 96218744414351)) (node (lf 51133398278219) (lf 113254932742208) (lf 51133398278219) (lf 51133398278219)) (node (lf 138555110105330) (lf 1099005865245966440) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7748434236364146507923) (lf 1116982328255512604) (lf 945846087607533604) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 95661001654312) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 1117024657037197396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020102025499227619420) (lf 828737104132898824) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121506840682645) (lf 107214598209590) (lf 8560172049193664806954) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 1135030259721961512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 909832138022010900) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326211) (lf 801731996492808204) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120682653817520134) (lf 1117010368419266646) (lf 8560280143281303289912) (lf 88859811120682653817520134)) (node (lf 63228026200147) (lf 113254932676660) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194319) (lf 105015709204536) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 6125057704176870785044) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15142d1540b8372219c0ba87ad8ffe1eb29f5c1bf27d550260ac86e107f6120aa03c6e9064d14062728500a80b11bc2328b6e86c701141b154038bfa17ec29654018672049c17753ff90be227644f889ca7fb15ac2cf53fb84e609229cbc55104c64bda7f2c3b7078a3f922abc557272d4fe67f58f67083a3fca9fbc7310e721c529fac347007a043c9cc835a8823197c20853f38ece178c38b501da03a456c2139148a7e3363473384271c754fbe8269235084e48529f6c1c9028d104607e8410a7d713943b184fd268a0d0a9f4c3530b8614b29f3c4ed03921da42834329866e0ca29f2c1990346050a9f1c1c90a0d4f862d780850a1e08cc43887d18fe21f429efc1c1034606129eec0f308254f6e9e993d6a7b34f6420f841721c94f6687f842b21c54f5e02e820ca7ab13bc278840ca7a715cc2b7874ca7a308dc19342a583aa0a929e7c41d084e3c829e6c1c102854f2e1aa80f308214f263748328a67f1d9c99f53c786aa10429e2c55d00a6164c03e93c390ee1e1e42c8786a783049c17a531183b215ac10447d7a6221f5a9dfc0b104e10cae19b832aa77b0cdc374832aa777057c0c353b98b86025412653b789aa0fda9dac7510cd21bfa0f8c1d70aaa07c29d9c5350b254ec630486050a594eb622584789fef074c04282349fbf3f7c936838b24993f7e1c88385250d3f367ef8fcd1f920edc7fb4fcd9fbe4eb41da8fcca75f0e4429a835aa75b0eec7efcfe31fbe0f047e153ab8e721cbc36853a98252116a9d3c3bd077249d29d2c19903460512403c859100d4e8e0cc81a302954e862ab804b03dd4e7e073803b059610a498c939da62a043a3d0c8590f414e6e31c86290e994e6640487a38fe21e8a9cbc04b25ed4e561e083c31d3d4e4e28d851d0de94b9e2ba92e6a723041c0ba538f8a8a15ac9ad538d8e7e1cec1028282a71711bc27e53898bee0cd4058826ea70f1d4c36d85d3096a1c049c2c61b115622b444053838eae0d029c0c4e50ebe13fa9bfc53d0b5e074c042932704664df63e687b8a6f7190c21a80e5021e0a943ef879ca6f34d6c3b2874ca6ef0d4427984f106fd4dd635f86c70e994dce21a810e8117022c11947df914e1f7a9b8c1d7008e07ba9b7d36f043a085c845536fa24a084c85e414d829a150429e927c829b43ac29c90ec829305240cd814ca6db03f420a42dd86660b729b5c78510054b2e19792ca84170764034827b04154da617092e6a6cf05840ae83aca6cb1fcc9b1c8b70fad4d8642e87a7915a1e9a9afc12902954d769888826a6b71b94371852ca6b3076410552e783b24b9a9abc5470d8a167a9aac48109060efc9a9c19301ad4d4637384d30e354d3e0a98484a69b17dc30e534b8bee07d413853498a8a16dc2f5534789ca06fc96584ff268b1fec431c86510c54d0e199830125954d06370815906314cfe2fd874ca67b13bc19b86f30e990d8602483608317197c07e82b2831306240cc818aa67714dc0f353398ac6015c1b85337838e052a99ac21325a24cce03d93318f761e164548784a63f4c7c861532f80a601f2996c1cf0f72200443981e706b619ac2c946d38dd21d32367c6d30e621b3a995c22125a14ca63ba88008df31be421d8674a64f073c01b825903d14c960e0814690f7225443d5323a3b20f147d2532181be020a98fc2591f490d7e011800f06bd4c7600b800f0105079601c81d304a6150c0f2531b827604d40d941118852039c08853198a820b2c0f453178d4204cc22d53158f7e1e7e43e879ea6271aec360874ca61f1b9c24f530b8a9607b2077c35301dd4c2609e8137036503be2e18095075d03b607780ed03651f1698787c4a5c70d3c985471f89e6182c1f1471d8e3a1cbc38f47c983ba4b8a3c0c7810f91204642c88109017202c9845311916e21fa405c02b06ca4c423bac77510154c46019802d1f5d0d961a7855706c94c3e45388729047221c41147cd914e1f32986c01f02314c2e2a78364a61300c401680331ede0d3c015835ea60f0d3c1af4837825206ca3bdc77b106d21d62ae836e8ef31de443a47e18ef61f82406c77910194c162a592f6a607075c0f75301869e0d8297fc34f0aa60d9297ec63b0b4107ae0eb81eaa5f703c408c52f9914e1f1297bc1d703e14bd62af8592a5e703cc08c52f181b61e5643085f1910e1e522f6c5f10a2617b2097c12f025600a2977c125024600a2976c6e702c2127a975c0b101b14ba62ed80a307994b9e034820c86870cbc1a14c4d811a09d4127468581e20aca33fc6850a2a19fa597cc4d06120bec1838b2e989b4b9c62682fd16894b9e17f830b16454b9697284170856475a972d1d9083e47ca971c0f10caa0aca8f6c19b0346061a8ead1d523b60ee48f651d5877a0f0c8ea52e18382049c0a552df82ba05841d851efa5be47bc1e291d4a5bf0efc1dc91dea5b70d4c1a792db24524b761e29208a5b70efc1dc9212a5b31cdc39a817d02fe06ca96bc19d034a061a96ad2d51f7a0f0c92052d5878a0f047dc4f2f87060e441c68f2ea5a3073c0f252cfa5a24b3a969cf951eda0b047df52d1a5a2437415c919ea5a30af416390a8a59f42ec8c782c123a14b360308065036541be20c842b20dd3a169668e85005a00c47ac4e85a59a3a8c01b8e84a59b00bc01a803b1d0d4af69668ff107864af2966c3c507823fb2965c1bf0681) (ReplayFast.packedGroup 6 0x3643c885f126c6209c3fc833d06860c04108872517ea225c1e983d506722f441ce83690c0230d461886e7290b1a843a654838ad64d62a40c54f06b951fea338342a8fb1d5c1a1547b8aa207b2a3cc161094151de2fa83d2a8eb01d406c54738aea0df2a38c7f1116151be05985f501b2088430e546183725182a36c16b0de6128230fc74108b9186630f87250c3151ae0db94698ec20d0aa33c7970ff509761a1825d0faa1fe2a32c7630685518e0219302a8c350c4a2fd36102ed4fee3b193faa8bb0524a2dc1270621516605983d2a8af17c406c545582a205daa29c17726c20dc2a28c5f506d20f52a27c1b5099e30d4050815302ee1ea42f88c1900ea036aa26c7fd1115512e2648c2aa893010c9e85447a782020aa22c3eb07ce30ec61085890bea1872a21c3712883218c444543f904e1e42a1ec28b050a30ec5e88589269950ee2fc8270a87303649cf861ca86f17c43d454358356052aa13c701284721bc42e540990de1c029fdc34327c31fec43183708fa31f443da53db808e4f462a59302a78b058461a52f1837a028c9788370a783016402d81b2a77f1df43d95353a6a605da9d7d2f128614e9e06b861b273f1e64445538f8a7e508a9c5c6db10e94e0e05980d8a6ff010c0f5537b81fa197c15a5373801a006408c535590de1c129a7c4e726a94cb629f932ca68f074c9f0534386724f0299fc38b27894cee0ec93daa66b07549bd531980624cd2975c02f26e522e63ad938a8df314e437c48b7865e4d1a45ac337284d22b6273940891570efc9d348a980664eba453c6e5267d227e0ec93fa912f0cd49df489586764f42447c1d9271d221e1979382910b073c9cf487d84b24dfa045c5b1011521d6273934e90cb0d2443a485980764c6242bc1cf26751ffe3b1934284df0cd4137423583a608d2119c1d3046513fe0dd92ea86e3139427f433386920dc216fc33305bd07fe0e881fe83fb07440fe4271866a09c2136c33504d9079e0e781e683d3073c0f442a983aa0aa2153c1d5054d0d061978340867f0cbc19f433d865e0cf2204c34d08110dbe1a4836e880b0d342024407869a101a242c4e709090f4e27583d28903139c240479b8ffe1e6a3fec7ff0ff91f763ff87dc8f331ffc3cc419790ca065a421c86510851eae43287aa905f219441747f190ca215a3cbc8650f2d002e3f8800a8f871fc43e147898fe21e223bec8590ef91e3e42c878e9073216441c4871910e2212416c8871059206644388188fb3221c3ec47d5910e1f52420c89f10811f8e44f87e29093227c4244817913e205a075c8ad01d521be45688aa90a722b4429483f915a20fa40fc8ad103d1fae45687ea90d722dc435477f916e1dfa428c8b710a1211645b8844904f22dc41347e9916e1fa23f2c8b70fc91a3e43e868e90db21f4447484f90fa213a3c6c8950f192136454884c8f6f229c3db4773914e1dca419c8a710651cb645c872c90d722d4396468f912e1a3a287c86d0a1d21a6435850e8f6f21a428747b590e2143a3d9c86f0a1d065e3da81968f5f1ecc0cb479b8f6e065a3bfc7af032d03ae3cd80ea80171dfc005477d8efa002a3bbc77700151dce3b9800aa8670f5c1d9431786620c5a18cc33106310c6e198831a8907139c241444d89d21132227c4e9089d0f5627583d488170d3420544fd89ca13f227cc4e509f113ee27284faa0df10cc837541f83b6507aa09c1bf2825501e19b940686c70d3c1b1530f89de4c3a9f1c4ed27c54f5e0ec93d6a75313c49d453e983b64fa29e4c33727914f761aa93dca6d315d49b45431837a4e02965c76325954e36061938ca6cf0d4c9b3536d8cbe4db2993c53d264d4d061989340a617075c985533986924ce21b0c34f06c14bb626992eca85f011c0f5428386760a0a0f6c1d703d90f8e27983e2848f076c123424b83b6092a124c1db0491126e277849a86bb0d3c1ae43b386a60eca1d6c35307590eae1a983aa8d0b077434242f186720bc217ac33905e90bde19c82f6881b0d54206432d866e0cb2193c337064d0c9619b8324841b0764106420983b20822107c1d9041d09360ed824c989b076c62642af83ba0aba159c1dd056510561aa8414881f0d54207420783b2081a1bec35106f9117e278845e88bb13c422e445b89e2116a177c33905dd0bce19c82f2856f077415b42b183ba0ac215ac1dd0569093e0ed824e86ff0d441bf437b86a20dea1bbc35106ed0de61a88378875f0d4c1d743b186a60ec2209c3550825115e278845688b313c422c450789da141a251c4ef0945127e277849e893b13bc24e44a189de128296fc35325bd506e1a8941aa82b0c3ca0a53d586aa4f529dcc1db277150b62aa9370a743075c9d0531789e24c5a0c5c1dd031550ae02492fe841715d410547b18f62065aa14c03d06b519f628e867c8f97227c3e547e7913e1f9aa13c237064950960af818083df081c104800d0a2207baa11c67306b650864038890a03b03949fa5019a0324072a0fc275011a092aa0ec7a11121506e034857506fd02fe06180bf00510d6e1a3835aa833005428b92f6a82f147c00e9358a82b0ce434b812705e5504e272876309f95046a08841b086a10c48295411a82210a42129054a82341b421e9262a0371b9c269871888230d542085019a032406c21e9142a03310a42129018a81f06dc0a88174a81b)) (q (ReplayFast.packedGroup 6 0x1f499881e6aa6705ac379849ea8a31d54a2855318eda1b32a97c0b7017200a2a96c76d2a4554aea338340aa530544a93c6dd0631549634f82f6aa47071428355218ec65472a8fc1bd110554760de8500aa371a3409082deaa331f9c3f648b3899a22caa8bc54306b554562fa861aa8bf517c27e55138e521852a88d51124061aac96455118d4e1abc902550f8b0a2deaa86d3b903b6128c0488165049a1494014550b8b0a2e12a84c13308bd541e34486b4a54b056c0c0525b9f9a22ac92d83c52549541607d80f703654a7e94f8ff1077249baa81c1872776057412652bda57a49aaa80c4c1098612ec56c54bb8eae1b6c25a94baa9ff0cdc0af81b2a9fb057c1955421a84219c2a04c12128115196a6692ce8fd706fc11786e102b2519418d87eb0fe953ee2dc824aa9234d9413747d5837e51923e9c6e12921096e117825b0fa61f549b187f904de1c941a153c982be4f22a7cc6550d0153de26a81c5277530ae0a984b327210b660da875301420b622d3c86b185516962d285110b4d4d4e0da87970f564d4aa61d4c329eb1e5406b54f382be30faa78c23706551ebe3d780d6a9d753ac0b282aea9df01440ff54eb831653ac15854ed8372530aa75c65d093d53a6177869b0569539e14d9340a9cb0a6c18c54cd81e20abaa64c13308b95226094845ca8a313f4a1186fea88b1d54a44543d86aa0d4c24e54098d1a0b72227c44f105522ce0a886dd116605da9e2c77d0f9d4e9e02093c100514d2e91e9045087a483261dc045260d30de2b8837c986b1e9c0bb426da6c609b2618c127028d308628985230d0130662aa81ec981707ac0f6800f0a26092a5fad4cd07a52f462a38680972f07040c34b1f90a62172556c343149705dc4b9c7ab0ff5220e05980d690ff183c14a4561a95a0d6a16cc5d3274d089e16c822707d630dc60581bf05b2089c1f58c3714962ab416c81c3044e0fac61b856127f5089e16c8c3b12e630646058761044e30d4413887f288a2c7a113c2d91876302c3b0897307ce30842fa8227172e175c30d888b0ffa51a2113cc3b18161d8419782d912e60f9c61085f518320a145e88b1f016a1624a228883111221fc44587cb105e4d8c3fe945104e24d2c1a08c31042e08445fa86a1044d30d660581b7155a063c61d82d912e60f9c61085f528a20f541e98c3106ce0e6c1ce8129186a11740b084d10e72128261fc237277925ce61b8973037e302a4b9cc3b186e1d7c16c94c9155a070c2b0837110c221c44b98b970bae539430c497392e60b625fdc15b02ba00a2525c4c327f525ce58f943d1831158625284a927890b66525940912e62fec31e83e518323084a7381c50a0e02cc16c8b970146158406b879910490b6626a8c3f050e302c16c8bd097f7292c5fd94e78376302aa72cc190b122c7a5fdc97317f61d3ca0481c518761d4c61f84d50a0d538e32993caa9bf162403a8619273e036a5fdcbfb181630eca048973094a134426a8c35187e174ca6ec6db29751ebe2f887ae97f725cca0481c51876302c9dd8bfb29be30fc3b48506a873214c4144c2b90fe186a4bac58900ea50e24b9d409149630dc1fb863d0c6e25d45cb8c2b18162c7c3b1897325e14d3e0af93bc985713042548c3f26a230d24bac3f7149630dc0de9409050e302c58f8bd10ec602c4a6e837110c217c406c897380ea30623eec5530d011a3e39887390e35176612782648b9b1d5ca5a4561894a134426a8c35187e0e7497442d98eae17e405984eb065e25d44b984a509a230d461586db29b20e741ac8829106220b440f88530f321f743fe872d07924d3c44b834105b2158432285cd0bb20fec34754e1904e0f4aa6fc7610ba61b74a5d84a5096a4f12a6ec4c1095230fc61a87670bc64d42a6dc6990e9953661ce94d78bf20f4aa6ac6590e99534e2fc826ea9a3011c97b54cb8b26521e3bc87baa89f4b7c1f148638ff6218c28053c5a78a061aa04ca4b155a06d405094cb281218f431b83e51832308405980d70be21fe4a278bd1050e302c58f947d00ea30fca438e9126fe3db2a27c1b5014202cc06b85f10ff21e4441385f907a60e7461a8c0b28fa30fca25c6e7099e1c6aa04caad2896502461f94cb14962ab40508b1f289e3ee2a67c7730f7207a2a04cc3b14962ab40da87530ba6302ca04947ca74f02c42fb93a6a99b50fc06b54cb94962ab40da8c372993130c9fd8c0aa8c3130c05081b528c1531e05880d6a98b1d0414154c3898a53063aa8370a97f16e4124483789e220da347c68f0a1d52f63ab94bb868652e638094b790de1fd2a5ac1bb01465262a59c117022a00a2227c849089d51461f38c1928a23082a58c1bf27f5525e3b09496a95f064ca4c548589e25212a56c7c3101152ae9b18790828706ac0a154a98dc20e7424254a7825e0bd2a52c0b507a9528e0db84c527f5528637984a2a8c350c4a308861032617c406b549f824e0bcaa2cc5f528b1527605983d507161872a4dc0b129330d0ca3380d6a813525c3fa87292811525ea359495a89a186aa38c5d30ea613340a986db073a1c04a388484a92721443d248b38e021eb63d688b29f273e4c12c918aa86f50dc06b549182b21212a47c19d03560512113c227045607cc17c830126862fd2a46c56b291701749ac5489a84e0dc2a43c76f09da0fac1f28a4b1832308403a81bb0166) (q (ReplayFast.packedGroup 6 0x16426f1c5af0b5a3764ad68e529bbf15742c84dbd8ca64f1a107cdbd2b26083a6e5c03f006634526d3c523049d364607280e71b22560c6d34d9ba6d60d6a107cdbd1b36083a6d5c2492b1e091a6cdc1d906720cec0f7420fab2a083c6c3cd870a6e14d46cd4d879c6a150c6d84d618c6e0a3a107cdbd2b2a083a696c51b0bcd34962a6867b1a43148c2f3466586023182107c6651a42083c6968d9b035a067caa68d25028934b66d88db72aaa089c3538daa841f19946908e6f0e6e1d141078d2d1c8639243648e6f044e1a9c7204d2d86720cec6b08d2d1cfe5554103954d0622013c69c8e01070a54da6aec43d203934b639b87451a5a1b2419c83109a5b0e0c01f87370e8a1b2c113954d1a5a014c6ae4d2d9a7e1aa468f420f841e0404aa69556841f19946908e6f1b96083c69683851bbe361c0d6874508ba39ac609844b29c639826efc38500a600fc6aec2212a6934b67378e0e841f39bc696820f2b7134b6aa68d38841f372c6ae83832b7600fc1a3854d039e1cfc0d383390676079c3dc87bb0eea1de49d986a50cfe1a04389851d0c7e148c329820f0f6e127c027801700ba0dbc1d8839f1a59372e7378e291ac338d4ada822100620e2c02995349a43382c6908d969a631dcc3c580a89a4b15347378d9f2a9a345402980331b620e0c2ae81ad0e8a11746d58ddf0e2636bc215835b10021dd4199844b29c6369a690cd251a620ae46ae8d610a9a372c6904ddf86720cecae286829a4300fc7378e211c1e0e0c70c954d1a4256cc1ad84190d06194c70a4dcb807e39bc3898e211c1e38741c18e1908560d6cad9954d1a41358643f8e069abb553469bce2104423482698d5c11bbd3496ae0866305820b1c6ee887f86725592332cd310cca570443f8d251b620b046f74d25ab82198c19c8d251b220af4ab28d949a4b5704737833906760b046e58de690ff366c1608de28ccb39bc19d86651c5238d46cd855d2a9a3494029838b044200c40f387c10f761e1c3bc807b10fe16422c7d4870b1d19966988e6f265a56dc6b086651b6634dc01f83830aba190c0ea834700a60884ad795b30eea1edc1ad836f086e10941e8839f1cea398c72b84872b2119966b083830aba190c0ea8347066e0ce419d86652a9a345402982070412005c28d824f1b1e16bc1db87b31b4620446ae83ae8ccb190c19b833906761994110820704125534ade80170a3616bc1278d1aa65b4cb4ae08deea65b5704ad845618ac2079a332c03f039e0e0c2ae834703ce4cb43e087bb100e1de41ad93b30b2219942e587b69a630cdc19c833b1a6256fcad895c300320adcae2c51d0411570e19c833b040d56c673783390676378c6f38d911b9737c410395c30a3600fc19b833b002e01741278d1d1b960884ad8825525a1570e19c833b0411570619b833906760ac4157851d0032083aadfc337067239fcabf8dee9a6334c471a8d619cf60f146b04d5d87a20dba698cd5d1a6256d6aa68d249a6334c469bd54d1a7534c61db8d372b5a34c42d795b49a630edc69b95bd0c9a34c269bd54d1a5934c619c833b040e0824aa680170a3634c41d88487078234daadec3b7068e56ec0ea8869101a39bc19c833b040e0824aa6804f002e146c6948d2d075e0e0c1e88864ab7739bc19c833b0ab61574107805d1a5156e6aa68d28ab6b553468d4d5d9aba0884ada4d5d9cde357471495b79c8a39bc1e28d589abb3574adacd9b1b660f146a355b1806656c26aecd5d1c1556ce018855d0716014c19d880910061e243e1877900f64b442c880cb04a2183c1494d5d8062357471195b125a209546e655b18716014c99855af80620e2c029878300f935766ae95ad1cae0ee46b255ad866e0cecad5c5c3012a093a6aec3c5076e56ac04a8d5cab570cdc19d824f0b863572ad4d33125a156566de8339067656542888208ab4f521c2c855a580224c02ad1c51b075d5656aca8dbca83b03941619599283a4baaaccc53305865662ad0c4092b3f1dec407559d8a6e532c42b5331a66201f2acdd33125a156663219586ab2f20e43e0559586720cec980800d040d39be19c833b0aea01a41074dff9bfe565473786a91cd5565635786ab1cfd37fe6ff8e010d4e381aac9c33906764c4298ac03b058a4c52ac8c33906760eac1d6958f8a36005c107558d8c760fb2ac5c3d701dd562602f837cab0f1a9c21a8672ab0b15241ae5583866e0ce407e865f056d56062db85e6a97f098419b833b297d55fe32a82b0aafb097c97b478d8f1a1ef298ac10f262a215aabdc38b0aba55e60298332aaef00ecabac10f262a079a9d9c3830aba4ecaab9c56906f955c632680e9081155be0f486732adb21b43df556b8f42043aab4c5152acf00449815565aaaa0c42ab1c55306c555862a4836090ff032c43f555f962a0c04600555d8a920d8aaadc63b0529556632993dcaaaf06b40cf8144aaab1cdc3a286c8aaa71554981804302895546021954f8aaa4c0aaa6c3390676552e02e8206aa930cc436e886a8fcb0484346829b05f60b7444387e50fe5551e3b0949983765262a56d4ad25a14a561aa89a9135e26cc4d683fb073a12bc94a54d58cba5352380c6dd0e01551605081b502ed550e0e481290a0e1cc422e55418d1211ac358553f816a535aa9ec129028954ee0c980d8aa730e349d95537806208742a082c72a6b) (ReplayFast.packedGroup 6 0x6840a255c5a73a358c1e28e7cab87510430e55c18ec20cfaadfc1bf0ec61b6c25588872b7b52dc37f407fab3601faaddc00d0a224c02ad9c0f3082956c627884ef2ad556562a8826329a1561e32993d4aaeb060426c556b81e6103aa7dc55104c607b2a6ec35526d952be0219396a8e70b2c0f34d5b9ab6506c6a453f98aa253429cec4ef09e64c562db83aaa5d7017c1bc521f8ed21354a914aad899a02840da8753295e2ab256ccad909562b428f5c6f302d60caa8a8c75729b943f603494729173139425e866711724ffc35a50bf8ed61b42369c7670da542361c685350d5e08642c950818a66561a835c05703f941962b591549dcf096442c4eb784a63b9a752cea505820b0c7514ea59d4a0b2c75b500b8c5e179c28d85b50b664dd4a064f678ad20dea70ac6e7093527062dc85ea907309cca7d47cf8f724b423dac6370bd51e7e087835c8f0319c42e9858c8ef7092c28d93588df3170c1d84111a90e4b42087c04500960124015800f0aa6153c2a4809b021e10742148f4f001e00ac087842907f204449fc440584e64d62088c00f0056043c20e8429221a003c015810f022210a420e92c48223003c015810f0852491c08883bf24550446110802b0a5e096496887b90eea10a420e8513001e0ebc1e888912b224a2a087c10f2b2a41d2087c10f1d62106c756410f8a2614bc08781112096101480a906b044209641d792d107a21ee43ba889107ae418a202c5130a5e106c8078405083641922e7c4d702c2138223fc4d709c2102e0b084a2880b0ebc110825925a21ee43ba83d11122106c1eb905e83ab07040c04111877e420420d9076821f3d9c20d8f60813700ac007800d0df2026c7538f5b2096144c2978511021e405408890092b220efc80541118c820efc80583b1075e11f41e88891101e1dec202844b201d043e110825925a21ee43ba810f077e41ac1d783d707a22244831410f821e0efc820410f8c82088412c92d10f7220cc3ba83b1075e11f41e8840b080a000c224837d2b662d2c1c9905e8137144c297851100560044007800d0136043c75d864101ce0d340e782cb03aa3a7c2e784090816112423e837d07623a5474b855d0b5a11fc2878e9b10da1e7c33a81110dee05bc26f45cf8596073c41d877b10661f0c446885710b219d4339857f0b9e143a0eac2cb039e075441d87a30f860444053885883ab56c432080e7081211241be8f3308963d32087c0e70a5e43f43c091eb0c82039c289852f0a220d3408787cf03aa0b0c3da87a110724bac088957500a602743be47cf8a261f3c41a880d077e42bc1d783d707a242b4448c55d0716014c1b747cf881611f41d883bf215d1ed644886412b0e38543ce88332629043e32080e721720b0c3da8891021d1ed6073956a8f0314bc288921f0f02088c10d87b52192455484b47b58436088c32080e70a2614444e087b521120b849ac90bf04ce09cc1be95912136112486081d304ae022c20488390f9d2706288820d21111ed61c58053077e1ed41d883af08fa0f44205959f10c91ed686082e121191e06288852f243e190407385150a260d349ce82c905661e04409883b10f21024205844908fa0df41d890cf0aba0e2c029836f0b2227041ce87b50b9643ea3c0c2d30f02454484482e1217556e62d782571fed55d6204844906fa43ba9cec5110a5e487c32080e7273a2234419840908922d2c1be838b219d4e76297921f0c82039c289810fab0e043c98ac64101ce102c23e83b1221643de1df90f6a43f039c8f5c2cb23d547c61c59288a1fb039c87e8f6d23d70884aba515585c208328a8c55f29dd43f61658f6c8137026c7df44078aba0e2c2c9409ba4923c6407385150a2614bc288802b001e0d3404d83bf21fa0ebcac883d121ea15741c5805306de270440987a300160274085409b81ce00ac008800f001a073c12c822125a24c543dc87c110661e1c9ce82bf01360144029915106fa1124203847d07620efc8aa5151a3d6469c0ff9150a2ab47c48d6915503ff0b84159409b90664be43ba802b0022003c006834d0ee6021cadc82b305a6026c1c5921f06fa112420484070a1611f40ff83b122aa0b848f8409b813601eaadcc00f001a46b41d883af08fa0f44203844906fa469cad9c38b10c9565e2e98cc48df31454288802b002200348249597248e039c297802b0c824b048848fef039e096416595b310b2102c3e087bf08fa1e8443681110cea1be40b786f72b6b137c95d55b38596043e41d87a3021d565e1fc959706fa112498b95b92b6a56cc96455b9ab663feaadac0e72b664454ada95b7a73a4c9aadac2bf05664702ad9c0e70c82102441d87a3021e0b0c16582b3216d565eacb8fd721e24a3c94895b184b22212acbc0e7089656c41c48f551eae3b2474e8641039e0964204959710b156c622583f9197e56be0948458ab2b107420d907eaa131a84a8455918a2614441eb837b2b1f005c1d75565806e00c474955378476059c1925535841e0ce410a8213062204fc3628d3883f71d741a088a50d6907e60e881f903f64efa996c1b7155940763898e758a9a1a0a737c7c10f420422452c7fd114939ae3ae83409cc34be40fe4e498a3a14542d14e4385161682720c339066e533271ac63b07ed38a621286a90ce53856073810e9c1f0cec14a4def84b24b426f3c07b2786)))) (q (q (ReplayFast.packedGroup 6 0x146c9bb8e2b070e112c99c93591b8116362e4858c8c230f141b744e3abba0f14ad8873d035238bc320864d1c76379419595ee88070f14718436f86de358c6c58db5080614cc30844039ac60a9c6c5836f1b6a56c473295dd1bb6100c30984ef09e60eac2d485132baa38e401c84e310020d6c2128611a85a3a0a271c1d309c60944a68436f854e358c67b8d6f06de362c30986112b623992309c4f109e6157c2ae8da48c231844aee8dfb0a6e073c27784f309c616a41d54611abba37ec01b85370f724b443e7821f1a7a04fc70244e3869a1f343db8ff70c9a19041898df32bde3a0a201d5cf1c8e0e1c736436f9ade0a9caee8cf71bf6358c6978dfd1c660dbc6c295cf1af657946be436f89e613c41cd8d0d1b0636042018d6d283635f4042803709da138c1b782211c96344a1b7c34d0b5e14dc0e792d10f721eec3e687750f6e1de411986490c8a164430886130e5a1f6441682712a7e01541b74403869a16bc04280370a6e073c27884e309de13cc10a92d10f721eec3e687b70ef208cc32486450b2209a413586130e5a20b4a6b8bbb08062ee2719d5dd03be0992714c051263137f6af082a69b0b36141c18d7c9a5f35bc15395dd19ee37ec6b184ef09e657841d683ab002e146c2899377078a0d8401b8537039e38ac73b8e2f069237f43dc8def0f9e087c6974dfd8b5e1f343db95b90c9a19041898de52bde38ea6b7c2a72bba33dc6b78ddb2bba13bc27983ab0a260d841e28dd29bf709641298dda99ef4e74153478fabe2200a153ce33054e33dc3c783bf1c2534be693813f1bf507f62af8051043607f21b2c04706c91e3e3c78039006e38e49d08db48f1f38a469e8e591ac61e3c40487c30f9e36d49d08dfc8f9f14dc995478f9c5234f472c95b11ac634bc6da82210a6e1e3c3e74d2fa85a4e846978e389b8f55f4195478f9b8e021c1a581cf0a6e1dcc96880e30f821e3c73980491bf939ce27684f3023205bc05480cb07dd393629b92d09c53358c0d787350e86382402e813f0da239b470282f5165e1abc1134e0980824c826fec3b91c71371e27884f300a601446d2ce472836371a67bc2a719ee38926b0c2c7044d33de12c8251054e38cc67b8d990e7a1cd427684ef008e07c4aeb42a79c6633dcaf482a71b4a00dc6b04da5ab2a36647398e092bd256c46978e27100a21b46b182511b4a200c3bc84f109e637f40f08e2927663844a0d8dbf0abe54e470d4e298d4e386a6fec8090f86215c110813f1a4536966b195e91b4a56c470b8dfd1bf13826af48e0c9b4b14dc29a85331b3a573471d4d61805600e49cb8d9c854f33dc71982a72b2a57a46d2489f8b720932153d5b109da13bc73e80371ac614dcaf482a71c7634bc40487c325a2087c1108e09027e3502153cd631ac257a41538d2f10121f0c72895f2854f358c29b81cf1ac257a439a87431c5a38bc73b8de5069603a432682c12be61ee43ef87b7054e16a42d883131ba6098444f8dc1042a39326b0d5e91ac61cf40d495d101e257ec6b0826304c20cac6d281cf0a6e38a43dc87c1100e34bc7168e3b1c5e39dc6e9834b0c8216c43db4d2f9ac613b427983b91a5e392e06f83ee9c5300dc29b92d1043e08541578df905c236fa6b0d5e91ac24fe46d2cd9d077236926fec641058e38a2697ce4b1c5a34bc72d834d084a22a26b0cd632bd235846fe95f5042a088409f8d18abeb57ecaf495f4abf7195480e55f58e6a1d0c726c6c91c99504e0df876306824d14a094e4d89e22bcc2768af715f611a471883b91c9937f66b181af0e6a1d0c17a87c90d9637f410f8e3f95ce2bec1818aea9ac35744af484f109e6506c6b08e3f043e57d46fecdfb077237f2afac73d03520b8419594cc9c7f00dc29b84f109de4b4457a8af30f82201cafa8e4b1c5a38fc1fd838306b557d62778af509e60e745774d6184e63582af2c38b1876344a719d5e519ed361627884f307220de402f8d1299ef06840d495f51c6636140c18cf69b0713c4279855f0aba35b4a0d8d7c99ef36346b1873509da1d0c6c186c90d4e10b467b8cfb095a2b5aafccacb095a337aafbc777101a2242719ce332bea0ef46b18e5b2bf257dc3538e4cabf31cd43a186c8abef396cad88e4b0842358c7268cc707260e1c6978e371c7d39de27884f30abe15746e0941b1c5533de2778cf69ca30b046f04e339ca239dcaf48e329cef0efc73b55f59af250acafa95f71c670ee471955f7877a57d672883c31c5957ce29b803703d157c63bc858cabdf1954ae4c0f105691e6e3cd886709f5571602b856306dd39569ff86b69ac7571472a95c91ac557b6289824cabd7017c9bb55e38e7a1cd427684ef2baf1c5c26b4e3789e213cc9754d639c6e358a73ec71309ad39ce38995d69c6f39f4af18e732bca57a471b95c507723952af4c54f06c1579e2348cf6abcb13b40d081a909de55d2af1d5c5077a3952af0c4f109de13cc1d683ab003e148c20a55df8a264c0aae2d39d2b89577627784f32bb702542e183b2abb3195415a55d789da13bc26b55c59cfa571471b95d52b923952aeac4ef09e60eb41d595d3801e144c98055c5ab8a0edc72a55d189e213bca6e55cf89e213bc279837706f2146c00b83b2a9a702d4a6955cd808e07c2ae5c1b92b860dc29ccd399021521364268802a92302d42fc9490ab930efc6b155c7835e) (ReplayFast.packedGroup 6 0x397a730ce610f711ae623886670d714f567aa9279070a4a3a835c56320d54ece9538ff9077249e29d7c1b7110d3bde9608fef078a49b2758d50508253a960c68f4d1e660e04793418d831a494c1c4926e831b0e141c7928882f7077c7528eb1057e3bda0bcc179031a05ea9b0c03b25a143d626294ed26c205ea856c0650419402687a9009058642b29ced37b05ed3dee8758f7b077243ea976c75b25d94e5e0b5832ca6ef01a49ac42e780ca0b9a3e2c55f03fa1f142c8536d9d4a3b329a3c341114a1ada797cf4b1e5e3c827ffcfff05864212173c2e704194cc699893471d7a0e0475f534787120e3c86f532b837e4caa99dc7f70fce546a998cec521ca0e148774aef95de4cc45765335805e3af2998c36915e54cbe1c5839124a54cae3b1886325954c6635492c4a5db11cc72ace550a014b3634586b69ecf017c7b352aba7fe1402870cfb3076e3eba7b9cf7321c20efc7b74f73878a0edc7b9525587723ef27fed27d25560ee47fe407b80660e4402881fd0c9201ea8e0c1c30301469e57c85db1705468602f837aa29b005c1254077806201da846c0372b6d2fc62538bf091731d4445c507f8376526a831d54d26753fde16193349cbb10c472e4e2d8aca38b26d2c0f91b4935260de8d489bdf00dc6f746d3866e1b4a773c1cf1dcd3a0e2af908c9cfb02d4a6c4e7982b252a273bc1bb298d39ce0de93fa83df075c0f74e5f84ae397a3e7c0310f9d39c601f95649cdb06dca3e48a983924d7a1a3c3471151022e0e9808a90b3073c42c4e698202100a732c4ef25d9397e04285af0465397629f838f06b5396e24383b09c9703b408c4e478d42532271dc5650ace1d32202c56b080922e623788b89c6f08dc8f54e3382c2127a717c06706f138b62d985450a5938162b6837a9bfb1d243a084f1026211746fdc063036537ae6f582c1057e418a6f5d0270596469a6edcddb23820b2c8184ddb85820afc83f4dd3a4aa0b048d04dc987220e148a64dc5841e08541088e009b872c6c588846d162901de109959b00ed37069e992cd041936960d481a71b0b535415a4d8389e602f40d94d7d83b20d442ba935a88ef11a423b4d6f9ade0f041db92249adf483c1dd9208859f0a6c1674d6d8bea02cc3fd87f90f2e20bc438949d01b1356e301852c9a9302c4a7a9430916f1d8c45b4d358baa1d4c30d4d2f816617d41ea4cf78126123c1d84c1f8eca1b225f8c461115a2c7c27d4bbb836e027c05986ada86e515223bc75b2a0d0e8e16582c31b25015602a82a78aa650ac0d781a106c6051202ac5790806015470d40e389da13cc7254055854e33dc0368e0d01c61f642e48535007a0d6c402884f10121e8c40087750202037c02a844b08ee55441d195871b5237ac23cc0e5057e4fd223bc1af0342051a02ac0e30fb22ee4199847908ee000c02a86ad0d5e042c0dc84c309e222dc1b888610be2036452a4ad996c211a45b248a395b22b4a3c1cde1057e36621d1c73d0352195417082b3056200641d14423858a37e2153c2a71b890ff6aaf8bf0854f06bc0d0857908463704153810107fa0512211c57908460a9e1538d48884715e43c185350fb20e1c27880e306b6201443684231b86210e2258cbe884713c427784228f0700f4201442386aa4db4ac38dbb2b3237221fec04501c61f641c387350e8615e497f86c9198e37243538dc48747081c1cfc2730655038e3c18423007614dc0e783fd0fb20d245dc84f109de13cc1cf8dc11c760b2c2148e2f06aa4db420793d51bca038c00f80190a3a18fc29183b31c5a0e8c69393d705a64d6415287e10a1e09cc2d88dd2873f108c29b81cf07fa04043ec8349177213c427784f3087a4fc46e4835526da103c9ea8df501c6007c00c851d0c7e148c15f83b31cb60e7c15282d304190e8e29b81cf0692014c60f87b90eea1dcc3db83a311210e7e3f0839f0a1d108e1fe84230f06210c6ce843d1b71210e08084f109de228c21e884327e1228e27884ef1c5e210e207956927a91e0e21183fd2b0e38bcac384331cb9108e1fe8427083a38c21fec3fd0a2a4f542a984230a9e578a1fec3630fb213c427793a117760ff4ad2840e87fb0ff4699841d1a690ff60808e852baa0d5c1fe8da9083a36b21fec053071612941a48bb9039e14dc110932f267e1e0c3c487850eea21e43dd88910666164460f84650d121d6416582c5020a1ad43b988a3108610fc1fe87b70746384a211c4231cf210a472f44238876108c733481190221f025ddcbbb2b0e34bc73c84351cd134be21d842f1ce12eee5dd842f084639725ddce5f083a39a23ecc57917761f6268cc2e106212eee5dd8cf78202571a5ddce371c212ee62ad855f0aba2ee45dd95eb19ed2ee603681af03422ee408081449a1b0b84159801922a92ee62bc8bb899ef15747084c1f8442079a3ecc2a70fb12eee27884f31a56506c68c4bb9854e358c2af855d0fb120b6194824c8fb313c42798d5a8e5b00c49984649a5f21e0a322c215044234622b0c03f0ac1184e6fc82b91bc1184617082b0873f13bc27983a1073e307a2e4c387070638c2271c1bd275d100e1538d5486df03c415a851526050a9e153939d054e0dbc20195d5078a35ea201cd6306de14c415395dd09de13ccaea95b10806138c3088dd31cee38bc0e982570b5e0d344349347101a099c1d683ab002e)) (q (ReplayFast.packedGroup 6 0x2c92b45d68b2cb95a8e9d291c09efb15942a585a09d6b3a2c7be8eb521055a865cf88b717655a7e59c88b716a15a7674e82191d115a6e252871a9dbb3b74864969b1d953b76b4e969b04223b72b4ecf05042644aab4dc21d042e425a8b7d0c91f56094c8b74f7d84b23df2b4ccf4b1dae085476250a384ae427275ac257218d3a2e75a8e8a9efb084c7be4f939f26428c12b8f749d6b095c12c8eb4a317462c7f8825322153b6e76d91672226084c7aa4edb9db63b2c10a8edc9db7088476d56978ada0f743065695ac6658c2b49d68b28d15a465a08b2b06062df2b47c1bf037229e2b46ce9507063a7267fc58b0b1233fab45d44d2cb55a2620e842f256d185e3af94430c2d5a1e7db90d504a645cab42d0cd0772434276cced91d8e08547a856839ef2084c7c456819d12085474e50c79ef2086c7b45093a21e086c849509588324412843c8851e853b6e84b821b22253b3e186830517313ae629b92c89d67421c7678ec91d66086475c4ecf9d9e087c1088eda9d9f3b3c7815087a10e088c10b821d2129421eb4090870436431ab40c221042644a2b3fc53b0a6a444ab3ec5370a7a150c93c567b8ade4d62767c2151d9d59e610a959c80f7086c03d5677884e441233ac6430ce959d6b3a8f151d7608547685675acea436410d9088aceb084c1109138ace711ac23889e0ace31594b37c5450b4159b62328ccc80ef014403b51279dfe430c1099126a03340646225619ac3211ac2398b6ea2372d54a028b4aa14b2d545a5846f16a1420e852821b0442420a852d0a50426446a745ce8b04aa3a1a7bec2551ef94636129918c9d6f3a7c75b8eca9f2709547c9526d8a6214ec936566ba5de052a95cc41908623d1a93ed2b924de49f420d9266a57359ac20c8431257159ae9628425256103f632f80fcacd300ec75456678a760532b32c73b0e661c6ab31c151265959867dd825921b145e67de917904a6436ab2fd505081d570e3449346a02340442c295c2acbb1d841a04c4382a60544621565b8ec2186aa20d4410c3159661c28fd6a68b06fc3b18501268a1f52b2bc7610c2d591e11b94fca6ab1d04b2352aba6aa5812167c7e3059d11de3ad8469255611dab2ac2b30a524bbab1dc10705a1514e0d181ab012e4bba3a4c5bb07b20eaa3a3c7490e8e16f4127963b011a06ca0c8c191063151460de9452a4b7199c23784bd28a13f367f983bf254122ae7e6925b11560f1c1e1925ea847508c9da54538142130ca295355899a4d52a83c5d30e0122964529506aca716cc2f34c4f981a0bfc6275651a06a463c15f90baac9f179429653e18ec64f8272ac75b0d1211a472a40fd81fa104ab26c4cf0e29592e3458303268d59261c2928aac8f0f74a4456459fa60e2c7f756438706377ab20c3b507863f82b1fc23b012d58f69018fa9078a4772b1dc0912c5d58e67db922307724832b1bc3b920b558d632a82b299531d6c3ae8ca8a68f1d749a35633ac660e341c98f08ac6748441c78f14ac6348e490683911e2158be2de824eac5b12b425f8cc0ac5715b41bb56298396141ab13c5112c4d4aee8e890350586463a942d28525760e2c7a456158eba1d846715613ac2658542358465190143d60dc90f4ac4f144c3065625820e415ab11c1b714965812b10c5bb075d587e006800f01915876031837aac3716f4125561996fa119c5b95617812206ca6fec7330e8252246fe8506ac2b322c2318c98ac27328c6418471192137f62b68dfcac230e4474c560f802e0deab06c11b05ed24d62c292c0926724d4499852cac1739f441787faac1315942d0560780360deaa4dc1c90bfa17fc39987412912141c6fed49b1bf958160db8340ac071474291860ca72305449c8560183b2077417855ff8e761ccc38b55fd8b6617aa6adc6071ab549563a886670d6948a69149255242541c6838841920b557d6a4491a111514c8e99191faabe7116c22b813106f557c61aa835108ad57ae093830f266d42ce16190b2978f1b840ac8482978b2f145e48467178d2f16239846b17892ef65de846b08c62f025decbbd08e22f1aaf2d0f1070a43a21eac0b307a92be62c2858b15f137f68d0837706f654f400c8dfd02fa0462af1c161082557860b08182abaf1b7433386feab9f06e450c53e1837e4f82221c66f020e110aadbc66b0cd22daa80cc1f5203156961e38fc6a9931174a648456ab370234125559999ce33243358c1aa87339e4a1c8e7caafb02d41eac12107a91eb636d81530dfe1eb40ba55698cde089aab2c6690cce2c521eac3690d1a0f52aafcdc9228955362c58398aa73131c1e7c359079d51e62699478aa371d6c28054d981422a32a6bc01f00320322a05c13305ed4db62278deb071605ea85bc1210899402639987410d91376ea058370889f376c804844f222905ee0bd936c889f0b0c16590b687ab113c1ea54c9825a104aa63c35909923f22a54d05520be0e0c83a549d83460bdaa4dc00d06f54f8626193e1259540463af8500a013376c8084deb9bd64022a1bc4cf09413cbe7ef8f2ea8370e441c590dea7ff1d243a3874105ee0c740d94bc389822f0a03fc03100fd4d569aa87f4a3df47bc7d58f9d076e3e829fad3f51e4d4fee7aa8f3b077e3a729facf3d07723a7a999c16b02c6104a97cc0310f9e0e2c0299332a0d721cc97c906aa7e304cc17a4e5f8f9a) (q (ReplayFast.packedGroup 6 0x4d769ae8e7c9d63031c32b8eb0ac2f091c0469616aeeb0c3496557738d2e1b42ab2d56516415dc62c38228854b03a4152576f8b6e0ec22f7c5270a3217babb6c1db03ae0992bb5c5d522a146960ef9025234a0afc82e4feb883210c47f5478d806e07a43c680a8aed3151492685e6aecf144c9b8524d8a36144c2cf4e619cc24932bb2c5210a32167abb1c5250a2e179ab6ec1db2db95d86723929526ed5d7e19d876f0c021d32baec5490ad2168abadcbfb03013e3e7c79212a4cf157c2c850778082392c0be931aa0e341c483b926f084e4ac2838d071086610749335757824e0ce4bab5759824e0ce435097578e9a0bdc1908da4aafb17e4abe5755ac9e1c5a982c04726095d4e0e980850ee5521e225957aa517151431885e89cc34a2c2129280880f14dc11087cf290e101a3f6ce6125a10b3e16787ecaea305840e284d103095d3e25888ac8e471a5422b444d8e461c841fd844d0906211e42988468c130cec304874cae9b070c0c3545f8372517aba5c56906ed5d2632993a882d3133c987416582d20592ba3c08f075d5d16094974383820512ba0c6ff296e39aab9fc54d0bcd5cf60b586f306515cee2b49588ae73154c1ae57378a8e19eaacbd597199105960b28028ae6b17fcb0454b9a9720d024b9c97306815bd6b7a852cae67174ca5e5731834a128ab97c6e7094552860b594a0ae5b1bac377852cae5709cc94a46258c4a1d32b94c51b0bd5212e3b587cd8d2a1b2223ac35b109a11d211ac83310950556079802881131f34044823502aa1dca152c64d0549103e2458413081e1a64a44408181024cdab92c7b92e495c9e40987750f865c9643987cf0bae377ab91c6a50cce19fc96157218eda4f8aa48c0b52921022e0e9808aae3f010c02e8082ae3b19dc33c8d5aae330ce434b874caddf1d84b7746f9812a1be22bac0690ae945fe2cd85990a5945f634a86caa04b5c6416582c120493b868be917f07163b82af2cfc71fa60e0c7f754d981465362a0dd71d283657922bac57506f54df69be81e8ae3b3b2475e83831d7d5c6e34e845cae33401c16190aaae2f146c28985a2ae2b53541585493a9265512accd5992ad230443348cc6aadf1504ab74ef39de63bb41c08eea92ef5c544fa8a110cd625dab8ad56913e619a44b655698cce55a2b89c1532a89195e32d86570e995c4634c874d0cb6117ab87c56b04195c36328864f0e9922960dd875d114a0d02b85c5550d055c26374832ca8eb06eca3a543b816a50eab83c5f903ea225ab82c7a70fea0cf2b81c6930d2214b2b27c5e12c9d5c0626893e2aa5706eca9551f3a3e647f421291d8adff049c0e48697282a0c3c0a395ef2a615bf61879342aa5754ac06c429d853a0b72b7dc75f2a395be61d383e28e2b1d9438a46b18eb2547442f8861113a21c435896f78e561872b7ac02107615bce33b8c1e88a7114c033837cade31a5422e56ef8bee02c44ba55f38a221454af994c9082600641bd56ed8cd6199c60d56c7ad8e2d2ab75c3772c565ba62b8874cadc356dcb7056e7a74a060ab24d2712c923d3ab72c76d0a0d5b8e08b8115067602fc0d9815d29655b861138b690cde2e12b6fc58516395b760ec8282adb706ecb4954c5a98a0bdab6cc06306f15b5e0dd83429adb06ec3b08d6d06851f5e2fb861b0fae09c2a48c5f92a7e5244138547f89620fec95b4e6faa56035a0f3c03b1cde079a068c1bb28fe03422cec51d0b39581e2909606adab118c4f956d38bea5a4ab68c5f502195b3e7178144ad9b144428d85e887ab17d41ea565583ba048c0939654ad9706940c256c980be020ab63cb690b0a2d9ab62c049260d5b0e2df83aa83231fdc3f987e70fd2064416e50118eb240429cec1331c8e4c5c94a939cad831ce43848c1e90c71d740df92cb08e6218aa4ac59b0b324d6aa48c82f0fb5044ea4887d480ab01546b1410d8ec2525419f40018226000408656bf8ad21682b5ec5450a3616d49ba859eab971d7cae556bb873a17d43a985d3096a1b6c30a88890fe220bc242819307a55ae6961838b251547062e791c109c14a6e1a8929aacff1d7c3aa8cb0957312fc2538ab8ace3162430c566d96d2118c5b956678a8659faa52c5c72ccd32a63ac8ca8a86f1b9ca1b54798bf2529272ec0331cb937be29e8deea7e31b9ca3c53778d424fc294ac57526ed402e2a2900aa13f0d4c94a4cd1a13e59b466f846119a13186b098c6706020c342368c60ac33182c2ff828e98b35a9462c8305061a311288dd6192235316662c8301191538161ee8e048c431884b38529b8ada14b284dc25921353fb69358fed07724a6a8bcd0a322f159b684f846f2cd9427e6618cc708d232fa7c7cf8f04b2095c84f4f8f9f1e09547b756b784521f2c3fb518da22646347fc50a3a1463db412a8f8ca147096485156b5a276436c10a9244ad67024418e80f902d91836b1483ec8acb159430656b18ec62d12b57d0d91f76094c8bb56ad992a2adc2568c92a5c701149715677896e130c6795015ad0a3db2806d00d2cee4052806c425087a4032b55d12d219a0854908518b9f0a3dbc10a8fca9f273e4c8c556a99d6a3b6ab53c303164d45960db968a98cf0c041868c66a12705ac26c4ed99db2424c110821322c915be2b782088fa3448c77c82132175022e2d887d10115510e3af94430c355a9659c8b550606) (ReplayFast.packedGroup 6 0x50f44d994a1131e138c38085db24490cc61aa8353287a26cca50898f066213bca1884a5118e06f44f289a909c602cc275833b0ece399437388eb0e9a26b40a8879b137a1d6c23792f924491e6eb8c869512f626bc23081210f3550f64f289a9073a138c4638fb386a60a1c49880a31f6550c627192fd869e0d4c956c637115548961438930a13f11b44d644e389c6244a808c359135927d6268893a906311cc80844e393ca26a446389f509c620c44dd89bf0ea60d3c1a997630ba63c9c79e9515077222243cb80d4906320c446344e393ca0d4c1aa84e313661b9c24d84cf07e5138e46384e3106301d44d244e388fa26ec4f289a901660d4427189b7073a51dc418879901b206d447584d52a86427a4fac01d002a020a271c4e3136606f406c85f110c250c425389ac89c70d4c1aa93f10dce23ac24d84a5099e26dc05084e293cb182c4f249f1931e1b6ca5089b293cb0d441a980c707c527460ce828293270d441a985ff07c525fe956926b084a4afa478c35106aa56ba476c8cf06a22564476954311ed23b6476834f06a20d4c1f288f106b20da47e0924f077a492a4acc76f2a4524ee0b0943c919f23d43f5c96d0c6e1fac4f6896d27ce5d8a3f5c9ad172e06943f588cf12da06240b089e502be264c370814f244a24ec4ac89f492db0d3c1a988aa92771d8c4c986e10a2e008c292835106aa24ec12696d70fe61fa418c829929a225b4a73897f2a1250544f089f308d25a1a4acc5c70ec606f41a883530bc627c425489588fd72e5c0b089e502be264c37081a5029e0d3c1a883530fd624ec25488ab0b8e26b40df8763244a27d42f189f112b35df44e883e30be6510a3f5cb9702c227940af8993135a09443f589590512145c292834f06a64bf238fc0c70e3d48961a7835309563ee490783b924495e5e11090d4af2b196c2065727ad8a060ab92c30f18613dee0e094fe9ee73dcc7bd55e183825782852d0a52cfa2df42388b64acfb11cc2368b68accf11cc2368c98ac7f1b9c209551ba096436c1659248aa330ee491354d98e9a124c07554ad8e221c2c3a6545f88e6309aa05c3e523414d2e17a93198ae21a84ac452fd8bd622aa894c1f522514be60a884c3014e517a8ebd31b030546f60b3963ea37306e42568ddaa36b12a426184bb15a146ce2b886952b11393e1e183b91c9d409626084bb16d50e5e1ac8396901f409440751b18b6616d43a6505d8a8641728d6c54d20f3194c341502da0f2403c160902ca3531d9436851a58eca1a0a875c12d111942d63298412a163023404785c4a15f1d0439986d0a11b59f4b3390eb0a6243a2840c6770cf214b282ec03f295a0d6a818d319258140be0ce8146a0574d2c814d027207a10c48265027886610d490a4b7388de11845b9501fa3ae106c8f05001a0ba10b482b4fe79fd63f9c2128ff29ddf15c434a837e8ac3150c2b04d738e265cfa6b8c79f260d2fbe094888d8d2a116a436c4c3288521a61828bee907706f4a8d4835824e42b2419c6a12815203e8d290ec901b121c07e47b18536539ca8c94088ce30144338400b883a002a3d1d3db04c91e0600793028ce3085c03e458da9b228e229cc3d71c5d143612f81f080ff01fc1e291928a1716fc24683b086670f5c2ba411f8b365c0a075c6570825033e04783db0759033624696c2811318ec2d2407fad8a01fc0449585206102662b592fc81130efc1e38eef0a620efc03f850b274214341c596c520020224110902b2e4e521c81640898a1a014c016853100fe0f1c8178d731ae20d241fc848727421be4800901f039e096411080850b5e4be4b9297270ee6033c06680892af6047c07587b0800f112c2ae83490d4e106c3208099000e000c199880f0eea2034436887310d21634338450d80fe0efc285810b2d8a409a285d6c52051042eac883d72602026e006800f2b460dea04cc6410aba14e422586a7081220d44198779111a1e02005c0e7069a00d402983890896026c286850b0666204c3d187890016042c04c80788137039c01a80530896102404d883a80ff01fc774c011260d1efe165908c80ff46b43df807e9dcf154c341409b8f461e2408580a100f101fe774806d274204042e3958506ba5ce4983809b235e42c403f91b08f7f1efc8d697951dd24e841df83c723523bd48579585235601fe1c9807e8f7f3ba49d083c7216a46d48de82cb1dce1efc43690812b0a46e28d6d795077e0f1c8d691a9235e10a4b9c91b6a35346a477a91b4a35b5e541df83c7086a10748d991bd1dea5ce48d651bdae7246f28d9d73923655e5628a835c80ff14c401a82590f9e08843e0807f0f421e1c050807d0006042a774cc3b1dd15e4e3298ef5890e104a777c35d18764c1c2898ef51dde003c0878e5b1de14206110803b0d4e42041c9850b2b395e4616082cb20455e3e82682bf233d5bf634b96fca8cf519c06a578d8cd21c12bc5c5130a461a0abc4d6331e5d4be611092f8af0f032c14a57858a46104abc1c29b231d536e27894daadef14542f3431782a20c5a0aac27926b1036e020815481ab03540c780da8d6f1d643fb87f9113a21c4b7b86b689fb13f4223883f10b95e063ab815309724cb2bbfc0b32a8d5df6254839d163f0dc458f8484aa0f1d4ca83577b8a221474341514d8412081c28d914ca8835104a18577983460602bbbc6370bd9))))) (q (q (q (ReplayFast.packedGroup 6 0x40f24bdc34f06aa231e7f58fc508363f3a457c8c706a20ee4457496d804e00541aa891308320464821496ba962008a498c0230ec6244c49889f712a3054c8dc493183720d4c1aa94a1132a05446ed4913869e0d5447ac41d0866482a1a8c34f06a20d5490588eb8896481a463c35106aa3ec42258fb4917702846a448af86a20d4c1aa921708964882456c39d27151bfe36d87570dfd21d604f932c90a706a43a6482b84b24352414cfe71f8d208e31b82968f531a5c178479b82be0c92380d219070648e2356d01d0b9517561a783532c71172e94f85cb0baa49622e8cfed0ba249641de8fc68c2f14a428b86828b970edc2e545d5877e3f1a2e8c3b507863f722e5c3c51fb913e631885ea8793150c968436da6520d6a1b5c7390e5e1b32069c88b0ffa570204ec7390e2d008e04e89b7004623ac4d28027069e005426180d312d626b426c811906b25892069c09d136e269484f802311d606e426184fb10ba1e9c1a983552942263c1b689ac8047034c4df836b079226a427980bd06a20d4c1f18023131e4fc44d9809d136e12a44d2909f07d226ec3af84f910b621443a08355135a22b422b89ae8047070c011801527925954a7f43c986a6034c4df93f113660dac0e1809d136e269484f833112a2008c29283d10b96263c374934f02be17541f6824b079239f49f989ad105621042e845cb866225441a980d3137e4fc42e589b28c2b12a4a1c45d582be5d321e4d011134902764d280d3137e02944d9836b066225441f583e7137626a41ce8e7d1052207c2ea88eb096e02742e390110791175606989bf014a26cc198895129ee263c2e5d439095e26b21b5c331052a034c4df88c725fa0dac2e589a9132606940ce81ab134a18542ea89ac8c2b0d4c1aa972e8bab034c4df89b7213e12940de84fb10be21041ac85d110ba207c1a88355136613640c085d502021ce4220845f07f626ba2eac0d3137e1d9c38b93f30b8e24c405183ce8ba312941a983550cc61c2422384a3020255d22e5c8c706d626dc0de92fd094a034c4df833112a214a401385d1136639f41ce94391052209c4c7885310b60dc427d87210eb621d44de88eb279226b415986970b95174606989bf037a12941a983552942399447589ad0142547c4c787930f4e0db69c8896a86d74bf406989bf07ca208c4d44345837a035a069c0d311d60dac1a285db1262174c4dd835306aa0584a50836c868b17441a286f709ad17461b585c712d9172e23095f1135d10060de94f506e10db606988eb066207540118525049e145c31b937104c90dae1a289b709821d541b589a5213e509c27c434581a623ac4fa89b3135a0db41f289a9073a0d121b6c6f713765d8c2e989ad0dee14a428b834f06aa1a0c93e436b86a60d5436e89f081a71bdc06986372ec5034e069836d08020dac1f489ba880326dc0dc8755099a0cc44a8835306aa26a41b8885b10ba209c3d3886f1cfa54fc4d994a1131e51541df870086db034c4db81b90eaa13340b786f7069e0d4c1aa88c711560dc426e885d29421e9c3cd898e86d7034c4db81b90eaa13340b786f7066225441a7835106a60d542fb85d32702185c42e886f134a1c044c794a109ba4a341c1927481a70dac4dd833112a20f944d480b5099a0d3c1a8835306aa0fac46389a5036a0284356839d136652844c789ad0f360d643d48fc11f8e17c41c480d286d70cc44a882d9118e0dac1f389a886d70cc44a885d30bee1d4c266834f06a60d54a3889b32942263ca8388b1115e20bc43894790c2a26941c1838724dd0cc64f285d506d626a447589bf066226ec2fa875306da263c26685d3270a541a1b6c36b0baa26fc19889bb06aa0d4ca5089b311d62794a3889a886630a24198436b93ca26a447a80a513660e744d6834593520d3c1a8835306aa25ec4d240a5899e23b204ec8bb068a0d3c1a8835306aa25b426789ad13660d641ce924b24be495c7e1836d06d6172c2e883ff0802029404e93be91eb2794198828907d91756198828506620a2419889311fc626fc4dd89e51352145c29285e903860d4c1aa89132832454ca50815f13664ba42ea851f06a60e74b5d8e5921f6087c13988f522dd454e49889bf13761d4c2fa898f1a6a4e1c44089b310de24ec2528fb29fc70cc41a993f1136624c44f289a9051226ec489941925f2454c13985d7073a43ec8c382531fc54be628b85250bd5454e1a993f11366037c2eb839d22a643ec1098f3ca5d3506448989bb1262145c292834f0a3e0d544df85e90baa037c76d8edd26ae49f44d65225af225e3a863c2e904193f4686382212d053ece2ea87009c2b0acc19448f5867609e417381b291db0d4c1aa8e1489c7138c26584c513d9138e47a84bd11f50cc6198860109c50cc64f289a9118e0d4c1aa84e30662263ca5089b3073a3eca356c34f06a20d4c7e88fc3134a0e047ee4331866226dc27186ad11da2694463834f0142531c4d646ad866226dc46389e51352138c1a7835106a60d5441189bf0d5a06d447589f5136626b44d2839d12f70d6492583692b5e26ba411c8c7069e0d4c26a84cf11d626cc4d689a501420e741ac8fc28d5b12944f289a90166208c47580a10d59208e25289e5135227d44d9839d1cf2215441192e924491e6e0509454866350c425288c7037a0cc44df875506e22174437835506a6) (ReplayFast.packedGroup 6 0x272e4a789cb281d25864b089f5929227c64a781d906120bec4b196fd129525864b289611292253cae085d313e2253436e894f0ec21fd443786fd0cde25524f4c9e90a56146434149f389721bfa443c94f03ba076444382f905f650044a549f183ba076c3cd49e993d223844a9c961129e075c0ed890528d609943fc85c710e259c44a949ed898652c24f4c29503ae076429081db04ca2414389974d01be59d49ab93a293cb077428c852123364674318859e93c318ec2cf49df827e59d24e9c1dd03ae5e3c86e49cfa27a43741098f18865b05ac19649cb899625524e3d46b11c9181630282828e0b1d74a9547038e0a1c84381468b8d1654824e2c75b2599270e10d8221212126ce139828e8c47188c319970c935f501456c49a5a6324d0a2c9c55f0a6e08542c94661807a039c9cc835a893b330463a8cbf0f6231420d8d41127dd043e00a849d021e147429584f303621dac2ff970d0cae535434886610a2a4d6c06280c129661eb4b9683e509ad1eb60ce96ca821f12741f280c7018a02f406089af07be0f6c4d9810e8d5b2ff46418c45190a1ec4636410f802a0c3c10382f9033a069405586a5021e270ca59948f00da020c00893c703061ab46438b5114c631545f0952b03ea1c943d646ad894a22dc6408c83134a118435649c39396268447d89c2934b320459c901917ad043e10393a1137a5614b62930706ba5c9cb9c8e85002214bc08784a505664f1c1468251134a26fe60a88b717f926ce0ce81a513665b140c049bd808a020a4d9c19d034a26cc09f818093771d5cade833e936f118c2e549b38356067400a8145296626cc31d8f2e936726cc4fc846313d126ce236846713bd26be0d589ae893b06ac24e89af87be5bc24d6c083008a4ab224ec3db07ca127406280bd035606744d6863709b25b1445549ad828a020c02286371353136445549a582f6113c6f58407267e261e10d908e8de3005437686f122fd2606160956e896710c420d9264882f10b4215841724d1128625984cb097e341a24ec01507b626044c384a10e721bbc375917f134a1bcc06380c1049e1dac36484e1035606740d2849d29c60514aa88265034a46b424e49a5818e02f414644a187b6261c0d284a107ca13824cac1b9036e06d452b49878bfe1dac05e80c5036206ac0ce81a509e61b9c251874d0cae1a549e393cb0022020c0a2432d83ba076c379832c930302f406381d703b60a344bdc63704c925de251849d0dce13824b8c01503560304062814b01b6051a4b7c5450bcd25ae29f835a92770e2c8e9491f9f520e0c7cf48f18be223c248cc6370b9523ee25d88b691ef557c6e4838b227d23c63fc833c91db3bf41c18f02919f0e141c891e6814b1a3405248af8bee4d74b2d48478146035a27fd479287e13fa3f5ce8b1d6d1eb627f94ab112d1d3e1c891808d171e5427f45d58d2e0bd2294c66b0612229228bc6e927e5138e34583030d69126e8ea8fa686ab1ce438c4353a4e63f2c1de925c86a33ff47f29261077e3f3a1a7c0a5108e5d3a052c3fb216d009e0508fc680470c34431401d8606218a00ac5d511e2029424d972106a600540118a0c802b0d4c052849b2e4227b400e88fb004e00544768a0309660d3a011c0a509365c841a989ed003a008c1aa84e306a21064917449b92d6008a1a9c02308c2119c4e2402393c2007447b80a50a52145c1a983550fd627ec0e4850700465b943a7872f0ed206dc4ff849b140219ec4fb84cb0cce5a243d647eb803a23dc0138015097e0d3e08c80a5069e0d54198d06f20ae1074932401d915e0294a96801d13f624ec4fb89e1094e0cc44c0891912de0bf445b802286632464b7e9417066225bc28fc307116d0076052952d127605bc3f588cf014a145c1a7801506aa1184501897107f6247c981801d061e5bf4a0b8331060e4b948fa401d923e029400e851f06aa261c10682fd12ee47d48809157027e084c7a04977869e0d5421593d925ca450c09f82131e3d1fae052952d12760d3c1aa87eb08c241bc50183fb20a610bc93247eb814a1faa457c97b115e029449d85290a2e0d5434087eb08ca282c50393e7142225dca3f497b93fe59cc4e3496d882e414a4b5c96b139e11944e2496b88d65b52498d01f086210648fb48d1838219360c084098346051a11ad3ad089603a43268235081122be230846913e5185e0e094248a4b1d8430e40a5915e0292205c39d1fb50296478834f06a60d544f0840b13f6029447b89f5243e27dc29283e513a6271c1ce835924ae106c30b92608a4b487c500834f06aa27f4bb1896c814b102c4fd89e1138e02941f588d0814b27844e385170a4a0d6449883e713a625ac96d897b0bce0e7405289f692d70d3c7d74931938e23461ac834f11a202847d7440b93c21294205893111ed102e4f0846f13fe102c14c941513020d4c1aa896b2942265414d896e92d713d44b584d692270ee4915440b91e2244c457840b11ed264e91a84192429102e01189e112f625ac50084a5081627d44fb86db073a274c1f383e511a227f40dd973292f70d3c1a983551325102e4f0896b1402129429480270a2e0d4c1aa89fb09ae06fca50840b0daa511434182b500fe25ea4b5c4a5243e25ac4fd4993a4421064904498f8166515a4b6c5d30c2e49f2489c8f1115e27840b78027069e0054489896d0232)) (q (ReplayFast.packedGroup 6 0xc9c36a88cb065a075c4bc892b130612e4472431383b2075c84481dd223a076c88c832502be0c9c36a88cb065a0c4c46688d711a60bf416082bf224644f480b83110d8a277a46bc1dd03b60c940af83270daa0cb40eb89111236237425cc1b70972254ca5e48d383ba076c192815f11c60cb446984cb0972278a469c1d9226e0cb40ee81db064a057c26f48cd925e240c49f88df060212e40db97811376454401b82c10a824df4adc48cb83ba07640ed8327064a1ce4a4e45ef92a6510a275c1d703b2076c88c82132139120e2f7917885af18dc8bc40ab83ae146429381db0bce0992045c2d7015626d446582d70156076424184eb0512247431d808b0036075c0ed801301063ad2465c2d70156076424184eb0512247431d86370036075c00980831db513ae04582d70906253c05589d703ba076450485f5123a13ac08682f911930c04a00898489d702ac16b85d71411022e19782d70906253c05589d709d6250414288d5016606ec1438a090ec251a43fd87f30ff21e5c417887101162472055c8c90156120c06f828903ae14640ec85210b4259d2464c483015602ecb6e85f3050a0a244908903122206fc462c5d72d2522fe10b9090908f2424180896681570b5c241894f01560fd2325c1292de102ae05581db09060a1c49786478c6e075c8bc457ba0260aec85c40ab85ae120c4a780ab07e5022e06c81dd03ae07640ed85f51a5e5454a3b946f0c3a0d242bc85310af6086c84190850116191c325886a81571f543fd879729621d8c0df848303b2076c30082870c6e18ec14180ab108e036446288c8908f006c00988bf118223140418846919352d448148c580da075c0ec8fd1078e3b6a445d12b2406085486440d381a6595a423c1d703b61faa2e6c0b30e09102e0dd965c85af120c4a780210a4e07640ed83af11ee102c1438601050602ac0d2819d03560b5c2e688c1117e222c42380a7117a231446c88bf0a4e00841d7801b03ae146429081db0026581c98088c90106168ca0d858b04a64612462c8bf0036075c0ec83bd073a234c268863b135a3b62423c8bf0036004c42345cd8a4e00841d782d70036004c2e6892f1222028c423c63b0106257a2e6c52700420ebc0dd88471206028c2e680d7124a1e442f89437104e1fe448d839d2dae1c941e94847908e222c295801b0a32149c29080130106168c4af80a3128a24cc03a87049117149c01083af0036146400996072602020c29581d70a32149c0ec852103b618dc31d8edb12be5bc475a83c5077e24f449983692495211e00d801305f2020c0a542d783ba07640ed88cb126e269c0dd80a3108e0cbc2e687910be227743f487f9286e5c244ea899109ce056437096d70f5e0c643ae833d05ae276c17c87a912f9102e47b894f03ba146429381d90816171c2f3921f1116233446288bd11fa23a446e81bb0bea5a2c17c830d060223fc3d488e4918b028446b88c50bea525a466c8cb014223ba445c5c7129e222c46589d9119a269a445c5c703b6146429385e712aa1da40ec852111160be44ad88f312be4d5c38c85070e7627424afc1d703b225767e896811d0d23ce28c85270bce171c295802500261c4c2679301082623cc7f381d703b23e1474982131edd256e17c85190a4e179c2e3852b004a004c09f93e70e26133c9808413036223ce4f788f3135617d48b2488b8b8e006c009808303ba075c28c81d90a423acc2bc859f0f52256c44589b906022622445c6191112222c3cb87fd12ba231447480b3036a035a4aec301138d256e0eb81d91f023dac1098e8e92ab248445f88cd1221102ebb6840a910306ecb69440b91ee149c4a78021075e14642f588810816255490f895b12ba245446f495d929e02840da8915126e24fc2fa80b3073a2fd24adc915118123360dd88cd2a8d255628c8013099e250e98088aa922b075c0ed91788817149c28c85eb00420ebc46b89d91286028c295802503ae14640ed8013260227bc2e588ab1f1e10642678a050826102a440c88111ae250c50780a30bb63ef2440c91511022552466c0ab2d2617ccb6e4881929e07740ed895b1196236c2fa87531a6a222444087f110de257445e879b119a230c2638fb292bb1d4c26688ad1f66234c19688c292b7028c7de4955922a253c4608937128e1d4ca8a888b0ffa5b5c49748f78a4e253c01083af051202ec14288f72db924562eb85d3128d23de29385190bd6006c0eb852103b6004c06f8e05260216842e588f7122a240c4908f8f0bae0e3c75b48f783ae3dcc29585190a4e076429081db1db63ad44a189330b124fec10988f692a7171c132494f818e182cb6e434f8d1a0d3a482c1d9120a3e0c493c2151f7524160ec81db04a6446410a91768907241424185190a4e1ed2482c1d703b6120c8bc89268907120c00d81d703b2004c14589052eda18c44a5c0832ce925260eb81db11c3178c132448393d2120c4a988e1129625244fa894f12aa135445b895e92ab07740eb894da486435c1609198929727a4241895311c2255425d84af12be25743b4901a910f1b9c38c448393d2253c4b2896111c206dc4a488870ff61fcc3d587e909062574196894d2a52272c08082c313a5120e4a781b7110e1fd443787fb0fe21eac3fb87e713e207640a984b90db627cc9da81750906258c16183f92dfa2fbc4a5940912b5) (q (ReplayFast.packedGroup 6 0x17bc0eb81db04ca171c055825b27e209ac16b80cb04da05bc29581dd004a07340ec8211042a0b6c41982d5082a5d944f2923122ee3eec1a680e9046200dc69842db811625e44c485f701a50b560ec96fc84d7022c133828f04da022c16a823105ae17bc065811b02de07740eb851903b2004c16d81f5223a42247c1829b0f1a150c13542db83ae076c13285c705a6022c48889210bee043417d884685ab17bc136811b0156022c19a81dd03b2076c88c91691b9e07d416d82d512222484ae0825b0bee1d843f993f110d61b8448d42d7865a022a137c6890b4d09b6137826d090509be0ee81db0156501c13688c30116075c13285c70bc6266c2fb96db131909b604581dd03b602aca03826d1336263408d85190042149c009826f133213541f383af13224c049f88d6f115e265a137c08b03ba076c055940704da266c4c685f70236070c29381bf29625a4c25285c7045d09b60ee81db0156501c08d80210a4e0fac1f48999075e26349f88997095252c2134d1a300fe3e5a117c189030e4b7c455942b0e39065e08d80df0156096c9f881d703b609942e3808b0a32076400985f7032e08bc13484d50d0e3b644af89a126020ef41e1858924b9065e04585f70b8e07740ec968b05f20c1c0cb4269ad1626d44d884a92885096e00a80ab023614ac28c85270a424b7cb7a84d32e9908be0ee81d905f250044bc82fd12d1065ea008846823708bc08d8687032d046e08d88df045e075c28c852703b613e48bc422f8236065c0eb81d901be59d446e4197832e233408d88bd03ba076c055940711ce022c46f822f1201065e08d88bd03ba076c055940711ce022c47e85f711d206eca3487f326c64e2411788f711bd046e045819709ca233408d4197832e046c14581db0116075c488826d1241065e08d86870625046e134811b07d612e208dc11b03ba076c05594070116230443688c2823707740ed80ab280e075c18a88cd02360b5c496411b862a23343d4831b04d2096c0a984e7011606d405881dd03b602aca03833502361dfc0cb826f0fe61f6c3f7892b2dae0cf49a0872505aa225a08dc47d03ba076408d88cb12560bbc17c833d0ff61eac49c8c2b1251232e08d852b004a048449e841307ca581c22c47a9862a0c6c13488cd0156232c12d87a9127d096e0da808b0162075c0ed809f2146096a465c0ab03ba076ca0389970f5318dc464426f811602c419a81dd03b21dfc0cb87f30fb65b5c19e87250eba0be413787a9133a08bc4a248c98ed2512a18dc31b03ba076c0559407131a022c497886d845e23fa2f7c08b09cb099c14a431b8196235a18ac08b04ce5e1a138c7d526ca09c2135d301225909a613481db0116075c18a89b511f209ac46a828b141209b62fb82650b8e525a135c31504d226d447c81db015609b404581d703b202847c1826504d6178c50488f728d50c5613480ab0116099c0eb81db062a238414a431584d2022c14583150b8e0c6c0df94b1098623f42fb96928637022c47489b9037221b218ad76d04d30c6c4a088df037207740ed80ab280e24b40a8826d119207740ed80ab280e24b40eb90a9062a022c0ec908904d209ac2f7892b125e1394045833503ba07643b187d50ff61fcc0cb88d910d517be2f7808a91930c6c4a088df0372120c464808b125e1f543f99363287624dc1f484b89193022c46481dd03b220cc49e892f1206084410a88cb128a11a4ae148c9925617be0fa89028907120c04544eb8daa1c6a18dc26d011608bc18d81dd03b602aca0384b9121e245431889048637022c11781dd03ae076c055940711ce029c7b6426d8116075c0ed88c904da23a44da81b9119a26e42fb84c30bdd09b6464826d11de022c0eb81d903b6446484e84eb11f224740a881b70422085419e87f30ff21fa443888cd06362824390934c89d7076c0eb909d03ba45a40ec91190a32148446688e509d6084410a8edf22d645dcaae859f26ae3e348b886a522f600dc8b982c10c8610c4ab748e593da2372464c8ef0116099c4978941051a0a3c3b188c90fe64d8c472486d8bee21b2136c8ef03ba076c0559407125a26640ee81db0156501c47388d703ba076c0559407131a022c145899b121e17dc0dc84c32702572c45b885b043209b2477c8ff124a23e404588ef065b094419648ef811623a43ea87f326c6534c477492591fe22f4480c1db01463e3247fc1db014e3e32241c267051902ae055825103ae076c24148ef87d223ba47bc7f910e2075c0ed89532cb523ce17d97828627075c0ec831291af075c0ed88d704c9238e4938f6c8627037cb3a40ab8116099c18980ab052a23360eb81db12f502ae14580aa8d0f14642908e4286270c4c0458267051a0fac14743138626022c13388cd125e251c481892d12821d5c3ea87f326c612e414686872876238a343d36301161a1c472d4d311c70fa449b468783ba076404581f512562504272826b2a921a1c46dc12705ed2366343960c919b075c28c852703b6099446688d78116099c469c6370529233614585e6919307740ec833f0faa0be4464891c9197022c0ec81f52dfa24aa25cc08b065b099c14743138626076c4a381d704ca0c4c49288cb131607740ed832502be240404581f503b23e0c4a385190a4e179c14580a111b50c4e045832d062607d446b8902865b07740ed832502be) (ReplayFast.packedGroup 6 0x561cad883a283a71e0c0e9834d2b0e57446fa434d869a1e0c9d08de51a9e13bc27983c51be64c541dc8de8869b074c17a89451c2e35e4713834d01ce195448885951aaa57747098087128a35e40e98e272aa2348c01786551ac601545dc87d9043607443be87c729de0b4c15980110a1916560e98e270aaa1cf40d4832b0b29074e6aa84ef09e224cca6e88df0806385c0738641069a358c2998bb9006a24fc6e881d3010a16c43d9877d0fb2348c9d094af1c1a0f1471245b189de13cc2d785b11c4a4c54709493f927e4e84706493fabba0ee470949338f06378246fc54b260600344a5930b289225149d0894f11be385c6918e0d1aaa384449f834d01ce10a429f805306b62004ba9825f1ba1237e4a293a11af635141e294fb1b150bd617a8df88f070a640d781a111be040416187832aa6389a493c3871291237e14c8d790e96251c6cc93db08051d2e201874385ea37e439ac6c50a8e2f4428e89e0884713b42788933135e2dcc5be42f588461cd4a1682f5057635e217ac42305ea152c98180110e6a1cf40d481ed04be0cacaec8de08e6b108c17a8e2705924f6c6bc4613801a4d6217ac40305920bd402a8e2685eb100c1648e270846100c15d81f305f237842aa8743035e0bd439e81a90caa0acc15880111b8d108e4aa82f9035e06843a1842303e60bd44af442392aa0be402a85470846255417c874b0e7a06bc39a81a90e86184cb0082f305ea1954a7c95ef11be120c49382430655257e309814692ab25546cc495b808204624aac2c71c4d184e17c87c90c2636624a9c2c31ab9253e4a7803d0066344a4a7cd7b005e349a211cd99084635e24a5c4f109e615a41bf4949889624acacf9570928f39447134945a7b639a24a0c4f109e65d2a49fcd23070a38422e4c5c909e213cc7188e2b07264bac693493dabf23362495c44b26710e8e27784f1074653744958d808ceb15041608674927316142c48a848ccb0c3433249378c764ff2499c4ed09e226bc5b4464583e6191410d8d168bf300ecb3c427188d633b205ac0b50bf209c2497c4691a0524b61838b649257399c1658da887470e8c6c68d6b058235d21d1c3a31bea0afc6dc49298a4614542f543bb877613b427983ec8fb3014402987d8877718dc49483bb1ace0ef472c43bb878e0eec6af4929abaa24a471c83c71aad24a61e083c31acd249e18786972dfa1b442b5948b26b205249709372903b4c1c1ae800d0a220dea1e9c153073a0f2c40e882710a20f4c3948484924b182c279833b1d61248e10f821d27f5034e186858701a50c6e6e2831a8c6b1a3485b46258c6a1892490c4c1116d233694a8e46825b23340968458896b130425a8c32923b027ca61491b8596408248bc6950d991cb639687ce922b01b40a449118d8a2f4245dc4c31175243e1c08fd6921b12cc0a249058a8e1a0a481cc13182a118460849018a8a17a247fc0671bf523f605093528dfb1d4c33483090dfa52dcae048f9813e526247bc527030523be04a85c3049523a605981bb014652d41ce872581ae1c94a70879091cf07049f2818091cb0ad496748e187ca0f9c14b48c58bea231246fc1f327a615ac02a42cf859e539a46ed0dd058642a2062c0c50051236610094c491af06f492d48d583825de2466c4571c8e1a6415948cba7720a1cad548c3833a01649af48c18a4215ac2b4806b005122f60d49758915f1b9c38b48ad8e821ccc365488f88c24d122cbc56b0b411656ab395d88a13165c284859490db00bc03e486b8ada5ba2429c30727c1005600a9080908f0054b27411f802a047a06dc01501b520e600a97548fbf0054b964165802a05923edc0152eb51f5e00a8bfa8f530054a4a478d802a5c0a3c5c0152dc51dfe00a94a68d730054b8e4687802a45fa323c0152cd5190e00a94528c2b00546ad45ef802a38b22d3c0152a5d14b600a94b28a5700549d84527802a4e9a27cc0152805139e00a888e89cb00549bc44b9802a4d6a097c015025d12ce00a92ee805300540144483802a14b220ad3af296e1c0a1e4c64313010cd61df83c522810cb601c8f768637083c6d882191b290c5634a90be86273e0410a8fa885b7069c42942d783760d0216ac7572dad0a9621684b2853b12d4456426f83765bba08ec11d053909b6059947481d30724074426b88ce55f212dc03f0791020609280808463010c97b422f89da5d7a0fbc2611071073634896f2832f1d8cb3f40bf802a099c04580be831f3184668411b8eae4aaa074d3551bf902ae3ab95d681531d4435c4025899259da010c1b71855006e0ed801b0c8e009200dc0a91206009401083e90036075c0ec80130c76252a054c0ab12920092010c0250156075c0ed88e10156046c2938021075e4fc4012826d011624dc49f86151282071426a8637045d00962f7826d023602ac045833503ba075c0ec81db04d612e412d826527e2171c01289111242243448d85f70ec220cc16a84e70dc2245c1378922804b02ac08d85ef04b64fc413582d7019609b40b7808b0a56077401281d703b2076c0749119223a42247c18231006e02a43c587df031e20cc16a84152eca44ccb3a9139054a087c15f9123027e405a0c7c5ef097203a40eb81db04ca171c135808b12f226243b087d7031e065a074c5ef04b6075c28c801301d23db4980968481d3022c0fb84b90236)))) (q (q (ReplayFast.packedGroup 6 0x4b60c5812c9a93324c2548c9487a712dc1e94d45a9b61a742414d41a3460afc82d4d3d889e203c1c689a1a05a2684859910c9a6b148c126490f921e3f041c38fca921f0e3448748d791ae437c1c390e891af0e341c090f0917306f446b872711711926324807c9a67591474c4d31980230b44908c26986f146c61b4d2baa2240c2693c6571a471df49e34d179f4a1a9c7d44d13ac6e41a2688cf5d1eca0edc7af4d03887a10ec9354cef886610d4217927699db21ac1bd469b8d3e1a6c2414c9f8b7e1722630c2bf232130de29186a2985f1af436185c892ab07044aa4c2ba21243941c190ee97f73b14884839121c92fd61c983871d29200e3c4868488ab3eec4018fae80cf019c22a4bc59df2470c1c791c8977302340644a05940a2ee492386ab24712ee635486af24792dce5b99211070e481a5b9c381071a487256cd3d5265e3c9c1c18f328e9f3b8456c874f1dc52b661c183851dc9295e7aa83871e6528461c191e8941f330cb168ac0941b1e343654a0b814e028c50d4a09813e2ad2503cfef2c223f1a502d1d1239a1a9c8e44a0381de172a500c511041927fe2b990c693fb25dc26c49fb8eca1c5a316c5450d8e18b49fe49f98abe44ba4fbc1c1106d27d68e889f3859640d2401c3911d21142672e86a70a12200a156c2ad090527c63c684e493df24ac24149e9828204e40d949e585963efa4f1c0510abe379a4f0c2c921b9277e3eb81b293bb12cc99249db8606089a234d48908d1276616282c92219275e2a0803b28e52756a9995aa93a71d1439b86cc85eb0bd411349d18126023c40449cb863a09924e3c2cb247926e63c482b28b474d0cb7e85670b450ece24c83b2933b26744dc8fd904a6460a4dcc25504b23e424dac6292c110ece2df83b29363125c16d49af864609324d6d6b7068126ae191824e932f265c5c649a7866e1bc42e442f585ea11cc2358c2e934340b416582bf236d26767b890f304ae4282234cbc5176e2ec42348bb29337058c01449998d9a1a441594997972a119c5c945098ef2142222ac455186d264678883852431263604983b093171514ac04143833a050a4c4c339024e06ca4c2c1c7017606ca46ed22511ba40124c1c3a50dde5cc41f1462f8c5e26062a296be92fb1da4267850692eb1144244848b12e925e661d96c5028925d62e480551c0925ce0e48129028d25a605f828292cf09cc477406580ca01840d949658a664bd223cc54308f107c602181f0854f0cec19c82a7041d258e04881b292c302cc2fa89748cf71a54368459d8b3a19ea47fcb2f1616089c1818b0e80ab015447f486b80aa21aa47bc05511ed189602a86248c470154311495f80aa5c524aac05523ad254e02a91b0929f0154a6c40eb80aa03aa4a5c0551ef5252602a94ac928f0154b0b460980aa18224a2c0552ead250602a9076927f0154b2f493780aa5c42499c0551b091e2e02a878a8caf015432b492b80aa5c32488c0552dd5237e02a9446914f0154b5e489380aa5c6243cc0551c95202602a931a8fb301546e047cd80aa38ea3e3c05527351b4e02a86d28f670154805478980aa53523c1c05529fd1df602a95048a4f0154293474d80aa4f023a5c055114d1d0e02a93d28e7b0154831467380aa4dd2272c05509c9191602a93128bf3015498440ed80aa03b22e4c0550e9906ce02a81b28b6305842698b968b3f06dc4b9940e804306dcb8280208b2b07049ef81468ac73ce478e83c31d2d13c63c686cc89db015447f837a88471db43e643bb83ea5242071c30d193d001e1c38533000d0156071805486db147428a85a085eb30542348c12854f31540fa8be0835f119c67741a98ac61eda02ac0551c3506863dd87791bbd01561dd84230342350402a82a72e72349a02ac1a11a8213b41b68d1703521a943628d6300aa13c45dc85932b3a17e443c803f1a261f0c2cf8d26834306bc0d0814506da345c2a08663035256c469986410836165433988930f86167c69382a705e9167e1b68d17035257a468893271a790bd61b68d171a4e00fc17a4595ab6234cc20d8594854f0d5c1c082a689e30db46b1864500a913b60d482270b2a06a427684f108de11946174595835213b42788c2708d2308a286c27304c913ce28a859e8847108c0d484ed09e2240a277c469044d108e27684f3072656346b144038a7e254a1ddc1af0342052a1b6c9452b8d0d3628e868085eb06a4693938f1a810a9e1538d63128234ac1c78e2a83a700c40e99516854f0e342e441d3a6d613ba0d4c1a9084601546b182f5042a14dc0e9834d09da13c470b874b1c3600ec20e82a71c1a0e341ad88030ef226bc2c942f583a606a417a87831b2619542118403069a01541dd8e1f203a0a9c6d48dad083a13c427992eb1b5236846da8d9d070224ac29d803d06d9108e3a181a885eb348c17a8e692b8d0bd60d481d305ea1e0c3628547084653e46c944238352108c109854705ea1b143c194f9126e36ea211c1a90a8e0bd43628783084653e46f6442383520bd43628422835306a471343a3883241720d4ce1b03a636641658d7905ea04fc0d4439f80ba41920d4c3a30352561470641a983a636641658d790746348c1c78e5d10121e240e98d990f06378417a873d035213bc1cf8dbe89df00c4028821300f90e8e0e98d990596100a1cfc2e126220e7ca66434d87f2) (ReplayFast.packedGroup 6 0x2d675d82111da1026e31d80b505120a2c30780cb01be2eb42ab83e90c6e026c30989e28137026cbc44bad975a387c86c821d1e29387e10f82231d752eb68e690bb04423be24f1ceb30aae278c5d68f15042e44e25d6c22304323b424f1d1cd23863be429a89e288d311a485d908904324362234ce1f043e084489c40b585120a2c0898bad07d20fac06f80e10c7602d40938145285e59d494a82e908d248e4bcb8f109ca33a9c80b8213200937863ae833e975b0a24145811307d20fac06f863b1759026e94a96751bb6155c04d8de108a92eb618780b4970f3c541c38f0a816b02d4b4a855711fe59d205acb9f170e2e6c5d980b51759392e2368af09c87083c7218217042234525cececf17520c045ce4e43841e347c1098d949c774dbc77d4e39a52a4d2a718d0c323f2088477f4e2d843a084476b488f973e2ecc5d8888f175d2e4e0f982090e87083c3a144ef972a13bc5c94bc1975e2f042398bbe9c572e7c9958bb2919b23344194bc389762f0a713d2111e12086c8964e25a24a086c77d44c596ae2d442628a7a9c3f448c10a91cc9c37435c7898221247d385e1298ede95732ae4b564e13a46e3edc1de92229c2310440d84e0d864203e415b4dfd9f3642ec129916a9b9b0cac0b189b9064d365e6cb8d5304a6373242bcf0123fe0884862458f8b1e215a6fdc4c3097629f2089c637022524de49b971b090537e601f8f6a9beb00f47ac469d8d3a15da6f3d125217a08548ee4de58432087c845431386263daa05ac1f501692cbe19b81b290d32cbc4344dd18036005438b4dc58cce2cf256ec4a715b9278e89191c30066086c4f14dab84b2433a471c8e31f0535e610a8f6c8c2707b40f585110c2519f6288867c981710c42b0c2c70ac1059e259802901da051a099cb39268a2d42089c1670c7604cc08986970ed609448bc81ed0aaa0c3c3654aff96724cac5a842498fd6428c8c683931f25059e09981130ed60944144862b11261704124831f2829044e128811303da14440f5800d041a0fa40078513075e011c2aa81670c76037c2ab813307d61b3c17c80e1028a23546e98ddb0aeb37848704167822618ec06f82510aae04cc1f485750e9e30640b3457585120944605411382661dac1f583e902260a2406f863b0c5603846f287eb0aea377c57f86bd1626006cb5481f30412081c47f820f0a36003400b80650b920ebc48688ab02fa1c242704b1396722d4447d8b4a95ff1b2434982092d522ce45a888b7124212949fb8b568aeb37b4175cb11045b2ce417d8b2482cf1dac364874505d5044e09983eb07d2037c31d82890c5603840b382510ed608b40898dab1bce03bc2ba8c2f066e555c6e895351ee515d63b5822d02261b2434982092ce9044e59c8b511692044c581416781be18ec070862b01ba0a24099876b07d22c4c19b857502ce2bfa6bac337063a35e2589c2511b8a37446e7416784a230bc2e0824b0492003c0b381b3106e38bc97f8dce95ff037c31d83e907d604cc3b582890c5603842ba80dd0d92212c3a2869306ee08246e7967515fe2c4c9b68d7502892c4e0ed813701da01240d9806b012200a257fcb1716162bfc58d826b162537ce851918c9bdb088c10e90d89bd32d345a5846116a1379e12885c12cea092c00b82069bcb1fac7c9838f07123e3c40e899c85d71dac364884b05d515d636886cf27561d1434a97391222373a099c25101be037407081330aea07ac02393a5131115d609983110ae9100e20192488137564404d92f69bc30efc96e4403a426412c201919c9bb744ec78b821b248915d612880df0ae92b668e7825722d51d3e6a7874f04ae2b6245ec4d9115e13822bad42f02910c8e0f681eb0a26003c1d7418fa39e3e6c1e291c28267037c1f483eb0512037431d862b0c7a03840c781330646262224bc12706721a84a8489370b9203ec24b43238fd63e4c1918575133a391c1c48cd086475aa445e911a85d71ce44884133867209446ed82f905d604cc4c480910646057c12585c91222144c17496751ba60d746e74133867204cc35081b3064617224a3c8330aea391a175c3390492251c2e082ea9bb74e8c4c44dc9a212088c762418f87d6376c188818e91ff0824add8206892f068c22f84970825063e6e4818e90d323fc113830d10d1063e6ef8f93031e446a6efd16f1bbe095c84d4ddf9ed609547c54ddb81c218f431d80df05120fac12883111b5623fc6e4911b263e47ea6e9cb3916a24f8453d4dc981c2037c9af4dab9d660c6c6e48dab064635726e8c2492ba6091a6e4ceb3063637226e7d41b15b209646a74dc98e8608226e3c51306b9371612482470a36583a6e0c7670e2d36fe55284c3182936ee113945f182136e61c783891ba536d64d0880f071e05ea6d6c1ab205d030e0ce81ab0186052c0a38041010536a622885c89b4302441264d9d8a8a17aa6ccc7cd26ad364e29f8543294a445a6c6ccef20f9362e3a087330d9936162b4971a9b031d140d6845c9af71e343644d79836635d607a89b89adf1bcc9cb46238a9a188c34142eb85d617226b5c657278d359e7f786a91fe5358e02a837c9abf007c06446a392561a0428886a29abb01941034d5b8d3617226abd0cb214e0b0c8014d4f9a9e5a341c8965898c343246309038940307ac0f6800d140135563a1820c9a9f3f047e5838b1d25)) (q (ReplayFast.packedGroup 6 0x1ee051807aa2a349b491c91351e22175c3e250e18c164382718c69506f9095e7db923b04ae45ca6e4ce311b92087c8a850efa58247c47a64ec59d8a0e2c87750e1818e0a0a6efca63013e2b1a10bd1572d3a088c10b8f888fd71fac6ef4243848643828a6c27322990bc634d82f0a2bf085c1c4838f227d01e601980788a7714d429d9202a07710c4219903aa2af3ea4747821b1f012b6656c8f9aa2a70a5c14680dd0505345e68b8faca2a308747a55147875647ba716d5c9259d37b613b961a917f38b445f47eb9bda1faa8a1c065290544e636086bb227145063288709120915ce87e931725ce115c22c85732159448e10991229c7738ec77ec38f07023bf289cc4e512562412897c33b051917a672185470d821aecb0485a10b9215ac2f48edc82635d841039295041204c4b8d48bf917e3b12890c76b052d27d64fa90baa23330ac15a51018c760a5a875cf9b217609648e7506f8566062c8754add8bae469a4cdc63b0d9d25b619383290482266a250c4a1097a2b72147c0e501ce46ba146c28d01360a3a217c2bf23250cc68378331085e25b2861c6c31256430a677ccef087543eeb309244a1ef322c2c38c888beb543c5be40d3996a331c5a58cc5190217d406950a7a14e0df2879cc8d190e12ac64250e3998622dc6404cdb894e12f466d482ba47620ac7db4d799af23e0a870c0bf0c0925be4a9896ea1bf009456950cba1fe403c214910c977f2e8445b8bbea18f435c89b8215247d430e37a8c2ea003178480050b7a16e43b285cd0b3242942de872841b21c542ce218841b2415429e9c9886aa1471c343838d5a99d733c42558ceaa14316dc67b416582ca128a7a0c5231d9d30ae07a8f408e6f1d1439b86d095df3e4457748d791ae30aa828c76d0ed219fa81cc76d2ee54086288851d23493e863a1948a9ccf3dcc1628d108937399c4d043b5a3aa126c81c83b51f413f3e7e7902095df2bb45778afb15f24a1a818d0312391344e5768bb70b0e2ed2688cd111a260efc1e290508bd315344a987070bd1427e29b94cb25a142762dd83aaa1372c3c9958b1aa12330549958bfc9deb396c2918ef4936326c474a508f8eca1f32597d6350caa03e607c80f5165e0ac2845c227210a2c442c38c16a10b162cb6f5083ad821a0a840c5bb076141f69c1939f2a291b2e3b286ca89b7005426d4c9f80864f44a3185550d9d16ee2dd8c9ea0ef42d444645939f664362088c5930a6e0442834d78b2e7d418e4498d54a0ab07342958e58a0a717042de8c2e9a5b0ce434b8952926f1444696461f8c3e24da81cd1d51f3940c681891dd0702479a818c387071a474a7f2c03f1fc93dfe7bf807f22413e168a383351f0940be2618acca05b3fac4b74fcf8b163f3c65750219f9e2d0a80fc729297928363b28a0c9b3b3fac6ce501987ae568c8d050118eda1b22805c7650e31400e6c089849ab70ce46ad50018bca39627fed621075e0eb43778c2e9fe74f1c0d84da7863a369c15b4fed8a160f8a34fc69f29153fae28d85130b4137d601c8df49fcb00dc01d8f5c9fc71ce439786c89fa33f44ad54fdb87da0f8c7ecc6f92e7a56aa7e8d73d2bb513ce28e84f2883f107c9594e598eca3962571c19f030124e649c8ae30b162a0a7e7c5890b0a2d127e6c54d0e1a254c2f54fc58a225ca27e1c5232ded3ece8cd82bf20911e3e29a878e934f43e48d582bf20cd1e3e3c7835a8a130e3428446618ed6269a221c4cb088514a62328528884f109c3304971833a25c2681c6e32c7d1f6e00d87da8f1707043c54983886a340a271c75d09c50dbe023836e8c07180c4c14fa5807e545a706c65d1c193e5e24385130762007c28a84128e8707cc3a14f9181be044a799c7512f19103e07d840e9b1b1a849ce48a783825b9a2d9c5b3114d1f1610d87c4855b54047998ad282c7058c1564cef8856363221dc43b19de400221dd26b24e210ec82a46658cca311c1828c989b1b10c46c64cad995a131c64a4f8d803614b40ea4f8b802e4d6232fc65f26664dea7bdcfcd25893dc63a897409ecb4f2c251477fac021dfa7afc38923a53d665b496a716793d564f8801513a50ab600d82ad06553d0607c81b29c071314b4f427184e233ea6a8ce031c160f146a845a78036169a79ec76b0d953c1677d83c51e093ce60db964b268e1a245944f338992133467e4563877a158a772c75729713b8e0c693f48b3f2b1c66f8c8718f21d742cf4ee1a08a435415f91969dbf43dc7ba4ed78e3a22bc26c42a7854e2d42758d667191611bc64042ad847a0ab4194429d981a0a746024e9f9d623c4a0facb3917ae07d46224e979da23a5c1db8e9e9da30f141dc8f3c9d9f0244127426b967e2cec591826b16013adeb3e8b4b08de2d5275ac4f519a206be2368473035d127624e8c109d6348fc86b840724353a563be80ea9d17130425d8c9a9a8b2edc5cf8303173526166a285c8906b20d40e38065130a4d62734c7670e35399e6f58381101d39663c68d7b0e0e1722725c30b07d62ea270fc09307592f26032935897832f0c5df49e3838e03744c449c392562f42309cbc10c262ecc2388bc88c2711b42378bb687d70c1c186822687d323540a2428b8dd23702144d32b1791044eb4c89c322be084c884409b81360a2c08983eb15ee2bb472581130516026c9a28aea816b02d410e82172111) (q (ReplayFast.packedGroup 6 0x7489788a9274605243f581c913120a5c4e0876d0d9e42bc9d583e72b9a1f642f4915293831fac9d1801d0392262406189c114ff2e7471f49c18b060a5c00e81c9029622a419a80c307ce38bc8188d132c7926de7598aef15da2bec2358af2932f16245e64583803a0cd43b780c3225e22a49d181490fd607244c483e50c560a342c186cf275657343ec82830bd33acc07789b715d9160e00e80c3066a07243f593a31312052c1f288a91c5e160c62c8bbd1e5d160e00e80c3066a07243f593a31312052c1f288a91c5e0a34133809b0c1e17a48188aed176e28e45cf8b9b17621d740dd963d0682160c3e2933a8bd33c147474335ab0a0074044876d018644bc31d8feb052e32ac0e583e701ba58a44cb91ef11524e8c0a48989010238ec982970f0bd23a9419a89b795e626dc57849978eda44bc07783af0756454c00b848d20c517a62f48aec92531aac6b045e9866a3b72061c5e9003a030c3b68929130b1b3c31b82972c521c4c2f649298bd217ae2a286311fd617aa2f4c0c30bd21b3cb9c85e901861b3c0a495cd0e6e00740e4876d20724e8c9d587d91d661b4434986951ac6373c17590ea8bd35614061801d0c7632ac3f593a3039226240a581252e1e3a244548e3b02924c14b90876d22a60a5c1f3912721d603bc2f4836b0e2e2b7477182ea8bd345043224197814e028c50e411f8b821bd2061d3a31d1200740e487eb036604944c4814901da0a34044811f018617b449487690a0e1c2c3898d55138215442cd82b3259d030e00e811f052e1fac0e493a31d1206cc45483e71c5e02244c4814901863164b6297888187007408f829707ce030a08fc1492d8a007431b93a31d1207243f581b311520f9471780891312052408f978918b1047ea1790ea81872b6487580ef0aae47ba00ec1970102026c00e80c3023e1b3c2a693ab215e3a2400d85e91cb21d942dc903a823f047c0cb93370252446c09388692391187e09489850c3e1d04ba4929a8bd300740cb809b0bd9065e0cb82968b3728141134245809221e20cbc637003b065c0e0814b024a052408b87eb1d124e8c4fb92e1003a030c00d86470bd21b3c85793ab0b361f24a718329051a454c122950d030e135c8d486790d263d524a8caeb15ce2b944798ae88ebf2c9c59e82fb1629065e06185e9215e265c0a486cf010257349d5801d1d12047c0cb915320c61d948bc8af714e62baca518afc832f4e8c0a480c30bd21b3c4cb95eb0f924eac19493370252538c9dc84a3032e1d9426c871a832f265c06185e927464eac0a486cf266e04a4a7195eb0f920ca49dc84a3003a047c080875f15ee29cc57a819712a11d7e4cb811f2746052406185e90d9e57ac3e493ab06524cdc09494e32772128c00e95cd10561d7c5bd8a8116822d945bf8b75036e132cbb5475fa66e04a40a481010ebe118459e89ed14f9265e00e829692db0e4c78d45e9803a047c0a48297266e049ca178a7e84af358c1f1401d84ae07040a581250036052408b86470fd63a249d189f725c22db42ff80c3030e0a3400e86cf27561dac85f90630f92538c4b6869305060914a868dd109ad007612b8149285e1fac74493a313ee4b8408f89970039095e061811f029217a412b86cf2b9a50ac8bc969515d9095e2f4811f04ae2bdc57d8aeb15da218c503c30915c9095e85282568bd3030c0a493a3051a09cc2f496fd0d9e1f24367942b217e1a54a7193ab06524ee425189a88bd30a3413982670136030c08f8149020217a49a193770e72446ca17882b144a29cc5768e1501423704a158a068bd3047c00e80c3023e17a42ab90a522a1385657b8a2514e62bf405090f496db026c1f74a7f8bd200724fec9fd1155007657b8afb15d62b9c00e8aec818729fc31d8089052e57ac040970f018529fe9d18e892202071c75b8e3b0c760224655836d0fd64cdc09195eb2b1a0f8c37c93b90de638523afcb7114fe1d7c5b64b6196c22dbc2318b6496c3119c2368b609d6f18ec0949337052d3a260cf81ad02953726100828c932f446c41547eb833a50d22f4c82b21d63adcb48459ba7464b840e0814b0fb24084856411f823e05243f586cf2b9a2eb208fc7eb225e0524982811f0b8e151431885e91fd616841b5908f2515047e89793a31d120524146801b0fd644bc9d180c304ea09dc4cb81c113ee045c0a58e3b0966091404a83e307da1dac2cd8599023e44e43664997829255844cb40c38186026c655915281870a3414b80c31f89265e8b58149225e1facb7e9305117e4e8c880809b266e071c1b68129024638ec15989971b922e7c5468853176545ae0a49305224d3f1631482829c7715a46b14dc9a66238ec8af82b91de51d7e3af89509957362c2a396088fd70524a1793a3225e45ac3f58cab01363f1441a4cab90461faa185c3eb19160c2c5fe47eb81123724309828d22d609cc04487ea98cf3164332846d08e2319c655516b811245ac0a4516f8862331a8b0d1611d1d45aea178eb29d1315ac7444e4b87d6392c5c54e89906a440219acf730422087419a8e88a2d308447694245848a0a0a8b0cfa904423daa8abc4e11155449e05a90ea9c4b58f410b8e251e0a0f1410d912aa077418c8a95037a07640dc21a91e0917f22fc89349c1938257f41414a13814e028c5095151a2ae58c48a85157a5823d349378ff122c2) (ReplayFast.packedGroup 6 0x361414a40259bbe074c20f8097004a06447e18f548323062472080f104c23a3c13182f9269e399470d94cd2b92352468c931709e60644995967522350646b3a8b64812f107c0e9801b04c2098c2e382f9004a062496b879b0382045408b818702c223042108ad7131a13dc04b830f0982064204bc3110ee2025c4978ceb0956579a56bcc2d09563092210c2f9192a33e46138cfd18f633ccae086dd0fe63bf43f48cfb29ce1082460c01b004a062408b81c1030e1f5c0b0815d022a4b5c8f6841f03a6377c13185e50bc24b7c56b8c63131a31f43c6900b183e230425c4c7d86221a6c17b8201119a3ada631c4a918492b5e61392d3077a0f0c9044025883e074c01282ac8323326c6808c7d18c64b2cb45829b0e561ca40c84421861e317a012c1d3083e171c17c8025236a1b9c8058ad6804b2b4c6f0900b0dce009220fc42d03a5105e20b841f086e108220fc417083e49c2725c2830529386e3b2900b269e1cec4994ad789862adc56b88631581378664a8cf916ca33ec6f085871c9538368da90de929f12ac660462da1fa3cba04bc339262e1a84723883300d2082c01487d7129e025a216c62d085610b490a462da47a10dc90641d39bbe098c12882f91e063c144a692371e26435c921920f1c3a0b2c1c7905d208e074c70d80f1027a44dc83282e103fe18b47069373299a1974b234f5583823b3278dcbef262e0c42782cc01116e309a4bfcdc32135196e8f580fd0cb50a964bf82a524ee106495b4f03a46e490c218920e8cb70c9c192865b26653bfe9398ff507724a8a56dc4af09922b6a570cae109622b6a77ecc950dfa33f2619c4bb095e30ca77dc18702ba14b2771c6850566048c0a24e8f9d1e03f2766c1892776572225ac4b5097630e275bc1af19a13a3e8f5937a9c1b08246ae8e0d0e8538fe7669115043642626efcddf1b9e0504690c54d20a2141c80e87131a4138c605080d49bbf050409f8dcf04c6171c71f833b050a377c0ea8189254a50940b084d5034a3f0c88c841311ba06c46008a47185a30940dd94ba9bbf38fc142813f00da0be46ef8e309c97513430c4ddf84c6373c71f8285263a050409f826111ba377c17090e107e1377e18897211bbe0fc44be976f1b0938fe06f82949c6340ac70a4e2581fa38dc9bd4e159802291c6148aa70816384605094669bd33d6c1dc90409bbf3f0c26f91eb0561249e906912d240e48448c989272415263691e919705824352138c5b7131903e607c82b2835f06bc1384dcf81be0fda6c2d0e125ce1c7a6b0cc11182a23ec5fe4cf1998632049f08ac0884310849314cb39c222372655d0d7200a05c47b6492f99e224bc67e4adf87720f149534a6f94de028456f4a079c96281a633d3951e4e0f1c7494c65843a088c8874c4f812226ba5e6caed0bb62d5a5dec379119d2edeb709565044d24466278cb28ccb19947ac47378e6e24445ce4bb194f202845144b9d947a028454b43b79fc20edc7e54b9b88623efa355c6ab0d5e3fea48ec1bd1239282650494b11bbd02ee31b80ba96c30a343158282964f1d9c27042bd964e0b2415e9022964f2c9c8264b4f803255ca593c2bb233d281e5758a0715f52bf625c871689db01540d984ed018200a2505c055036602340144963811a258a49dc0f1126523b61bb83790a36563a467c93b119e23b22c6ca0b0b1926de77f89b723b12bbe3498e3095bb0f6c0d94a09941229424fcc55d13f1047e18f811e8cc31dac00d8661126528661e28f2293833ab421e8f4e936f0e148f1493ba3ba24ec77d4985811e06ca488d34509d117ae2f587af8f5e0f0c1e292008f5f3eac1e08fa68e6f028c0538a1f268a2862274ca8b014228da197d2d51f5e484c1e3920e82631ce42bb40bb865e18ec00e8287252a13a409889c1026218ec197801d050e13a40f9820f27461fac39b80ba82634c8c31d832f003a0a1c94a903109d204c40f9820f27461fac6688737839226246ae45eda3ba3bec11090bc89d31dac85793ab11262e4a1f7c28725290cbe31d83ef0ed61cdc36790af27561b444498695065e0524a168eb309d20f9448882eb1e5e18ecb1944e98c761b3c3b586d10d2a0524a7193a3215e1a4c9d588930e6e0cd41758f2f12220f5c6b184a3038226a2197c3ef0ed618ec85786d10d2a4eac44986cf003a0a1c04d93231c4a17b40a487c9066a0f94b908b39160628ac5a68b25065e02c40dd84e902421ebc53d921f09a25e2c8a347af81421ebc0a98151169e5cf459943ef8c760fbc4c288a927461fac0e483e51312052c62c8e2f1e5e2646b0989911eb211c4b3649918cca0c04186846318c9261699185ed1c4a2d545a588a908ca2d321f7c63b013626144c883ef136e270679780c2936f0f5c2e54991803a0a1c05d49858c764c8c71290a491c329f459e93e116c917b62f691dd07263bea2f6c38d071e3c0a2f5d1df23b60f1c7ce419b8ad2159c6c294c908ae400c0cd84890a0d17a649891f2866b2d846f4430b9dfa3d7c77d40e393224832061c30b16722c441848b5481774294633976119a23ad4b0980bb061a118c67d40bb81c6341200ec01d066a02ec3b685eb130902ee2f485a5066a030c00e912f052e0a340e580bb11524e8c0a4814b13124fe42f6876911c258a4717870b0fb226da2f4c637066b0cd42c1d6c502910cd62c183350186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128645184a115c12b5e56b8c269dd71a649ee4ed593c21a1496747d78fae061a03dcfb91e26483c89b807b247d3ad619c94848dfb03c434286fd055d28ee0508a3a98c710c484a45f78c16031c2fb48878ed2133c44349858146285a140c2812b3509c613889852edd30ce6198c63184d3426ae48685024e252a2f6c5ed10ad27d6684932b195d27864fa8e4b13c240122f6c5ed07864582751c2372b913a3e0de95ce9c9f1a14a6693bd1f85392e16282c720990af615e92ba82c70acc0b182b09bc3011c43c4d2d98560aba2f3c0450f3e3d0c76182151da912de26684b68b6b5204012454f87ee0984012854f1bc2594c2f385b50392392c3b68d2d052a4b8caf4833b274a523c3ec82829c970fdc012854f06c24c040228da9a8b636a26f0c3f7004a153c1b09301008a0724a4793a51bc226241884e1ba08e435c16592429c1b23f43fd49c7a08a271c86a4de18a9e006c2f087652b0a35ea4dec05d137915be973871f0add377e20e8435246936a60e481449b330724a9e4d6d9a324b5c0354b73ad723d3a34dc69b06211c065b98701241907fe0ff851d22a9358681e82cb2429357e19b82ae9ab733142c38cc69a930ca439d8fda9a7334e41c9838f24b934e67958f3b07063c72694c31f1275341e79482c11dd512de25b8d0686570abc32e832a8e1b1c1c3868d98991f323c91e41b98372140268cc01b1df6229a647d0450586465a5acc2c323312c0e3ad86b495bb2b7466084b715812b7625784c915892b6e54280a1146508061008310932742cc4c94a87a6e621e46af8118883f195c20f49e38eda35ea4b5c18727763b3a4a7c033007a3a8a497c94f1991236e8da8adb1c191a7625484c315891a6e34d82088ceb06940ce81808cb74cac640460d85c60b942fbc32105b606ca2cfd0d921aa1a9c86e456fa52a081c2b7806107c5115e45b8b0e86ab405496987190772167c1609194818b030406241e99ce215040f4956d0ce90a9e39883548413236c1884025804a082483486bd0d861b1400d85e10e261c1c00a8743054e18341f842a78bc2005438986b9200215dc7058d5307ae393a104c0250a9a53e400d867f0d02178415380250a9a1a04329864f0cfe178410485a51bbe006c1fb82850622428cb4b845709ab3cbc0d7c1af08433ad423884631a090826012854d29f2006c33f86810bc20a9c012867f0bc2006c2a686810ca619fc104831121464c5c1f68cd107b21742153c64f0a9a0c44851812705ee09ec14a83e72c0508263898d2483971c4c9f3410d86e61a72012cddf021a00940e58209205a5a52104c01b0bca17843888d7b0f1a26d42d089490ad22d620e1ce0b1c320e3c1c68d38821b070c012801b04c204341428311125e0cec1fb85050a060fc481690e11b0a3f8c85087d883eb2b2c2328ac2833733dc56e410d83ea009428181c31bbe006c13185c705f20c4414a83e7021a15141b689b50b423fac35f902d033613542678949081a4c547058e1911821082086c5c70d921a4c104967516062d4c59c85f7021907d60e18025094a0be41fb80dd01c20c4432d8545136a40b435f8949041e0a9c45b81f48cb7006caaa90092002173c32d91c0922733ec0a248c191823f9a385d2b9083210c48ad82132209196e09b81b28b3f244c7df43e992d614fca1041cb8622070e0e18285067200946ef8261024e0fa40e481450396072419c83f10a06031c870860b13120ba44a482db0922137a1f4cd190385072e08b8115017e33ea0e1c0251bbe072cb4a81c283970ce41f441c3838600946ef82f9052a072c187859f052a0f9c130865b0396049c0a2937306f2098c2e380dd13124284207870b2b322a1c915923d21720ee47df470b8a060ce400d85c70bca1784385869b0b9217ccb3d967516722d4c8b28a7a83870ce401283e90386377cb4a459f991e049c0be814483870ce401281c307d315142d289b51fd61a5c4a485e6838700946ef82950b3e070c1f4817d13c5167e13080251bbe098c17c865b0672129400d83ed09c213646b085e50bc21c2c38891eb19e235ec34d85c91966181c080937326b2167a68cc28507ed33ee0bf817d036533ae4198e8f262d196e6c6865b262d323e4f1829498fb3bac88f82132155107e9ee84891b52107a5acce0b1c320e3c1c08d28950f5a54210c42117b928b645b8eb092df324c5ec8c6f2872323a1ddcbd9188e0eec647492f867617942f0870b0eca41543c686090b41167e2d2859f116e3ac40898b388fdb099c3f64881910242e4b1c48819fce2204460c43108320ee494c48819fce0ee494984252541082e973820b1ab51c6686691930582485237ec65d29f90c860d983212231139e56a8ab7143a2204567412f825e0bda193caa7096e3092069c6e72f290096012826101a60c9c3b4871909ce141cb14873b11810c9ebb4876d0d7e141c0cf896e81a700940c88ddf04c2171c0e497210a0e0c443978733024e05141938d190dfa0cac0d28283052a5a5406946fd8392141c3b48fc32b910c9e0e485070ed25c841939695182233246638cc5190231d436e86fc81a70f9c06948c1833a392a193c327064a1cbc0cc850689ef438414a44ab92d20a52216cb591ada28b2210ccc519022b042fb9164883f195c9e54417aa162e0a152c4c9098e2a1a0e9c417054906462168f02812f) (ReplayFast.packedGroup 6 0x5ac4d447df87c6172c39d90092c5e1ae419a847f02d6128476c43a79ba633444fa8ef6809b0ab404d8025009a0f9c63e42579de63042026c1c7028a523c0938311055a0134a9e82f901360e9c0ed890d047634b412b836d0d8a348c0d888dd1822126e6008c271846119c9954257874e071c156804d03b6243404a8145291e049c18893a5024654f404d8025203a27f46de8d232012147412b43a7838e0514a47812706220ab4026953d0136009417c80cb1b36006c48686430fbe0db43628ee31a4605340d883ed074e30cc24d8ef28fbf071c0a2953d009a006c321890d024e0a149d28d5d0136009412880cb211a40741d384d911b62c1c76c8334855b071c15680dd1bc10ab6142809b004a0ab41f387df27a23fac00783af0ae92dbe7e083bf24951f7e04d81c7291e54f40a28123024e0c443b68fe7024a0de49d28d5d0fbe553c0078ffd0ae923861df8d388fbf06c4bc48ddb16950ab60e3814504be4e9409181270656523c18882851aba54f404d802505f20fb43ef93d106da38ec7be86c5001e348c5b783e30362142c38e8d31055a2d623efc3ed03ae0be447086c32a9e15546de86bd001e27f429c83d90fbe4202470cfe313f613840c88ddb11c123060a685cb11823a5a7a0d56b279605ac7a0461fa2ae1a545f78c1f0eca340c30f4c7d84ca03bc2ba41e9829a31f47b985cb06a23a5c46081e89b734c5c32f88cc8c3f19e4829861e8c8704dc3214b5ba66236e45ad4f85829a3dcc6c9835100ee0b047bf4eff801e4bfa74bce8b1f0901e602880789d173dcc7148d939d2e3a2a332c5a506722bc43328e009ab756dc3338b2086a73bfcb20835285b70f6416d4bbd87c60b6e049902105b50ff69b9886917790bf61fe830705fa311a67fcc51060232022d0cfcb020e16824d5c09105b617044d545f59f9e27d42fa4af5927229ec565858715912bce04d85b48cb73b3c13245a18cb6330a28cc5210a321682578d6c719fe356a574caeb15e22bdc5798ae915ea06fc5f84cc5a016320466296d11969231653d8b4916a62ce44628aec829b364c0a64ef3901e05ec7798dea805307640348028a0472c3c9f58b1a98cb589cb044bc381260eba5e0cbc31781215e6328856a04312641d8501d81360fb2805cbaf0bae33125ccc30705fa2e627f3cd232c0635aa1a6c51106993f2e7e58ac69a8b35147154fcba68a2ad2321c04d0c853e4e9dc8f5982d61be269ac091063a34d488c4e239c160f147114ef380a601e2161c2c3248d366e092853906fa14843214c3986fa3d2428d9525063a0932217c42f21992aa65548c3898d30bec1848c6893b7276c5f94d079c1638646e5838f079101e603c80331b352d6e77993311a0e2d6c16083812c913af62d288691eb1344e4ce8f9307023e3a494c5cb23de0d444948f72932f265c7f34af9842245124cbcd1315f2265a746c48f1c3d347675e839321d107a616081e898fb3dcc7bf8c7d1c523a321e4cd1d1a7e0f2468a49af935e2dba7a4d0fd05064384b1545758aea48a279cc71f07d909ae1358afe9ddb3bb47e58ff907823fd2776ceed24f20f0c9634eed878e0f1493943b7a7660edc56fc3bf15bd3afe7dd92451cab0f149084adf95be4972701c5370a6614c488b4c39955e130c61c4b5b96b63afa5b7c6730b492cae5958ff496b73bb41608f3496574b1c1df92a2960f45747a48077220d27d64fa932b19511ade2c286b684d72c1c995826a960f2c1c5b78b2b2afa2d6a654cfcf21ed27d66548e5513e932a62c5858719b9271609989c51c0632a4b5849c58266380cb47932b1f9e27145a24e0396fa2a045a08b7b0b0a3ce26bad48f274a26241888fe320124e84128801b028a0494a9e82f904760ca46ba84b31dc6062c3b2876d0a3a0df4b3a93a11c063cb44e3909aa00748e4788821b226917d699585f486570cac7714ffba2f24534b3a4fe795f62be45764f6596a6174c5ab4ec59d8a0e4c1c38ebe9d5f3d5c75782cb1d913cb63cf8f6507123d5c75790871d911e7e1c383930f3e3cb27e2c73f0e2d3dd60d98c2b1b4d3d96948928320c222148784f5fa55e4b0c83a888522113d6684582f523f12e1e5c383930712487272ac58919bd2ca6888907b057e46ea462c1b7118927162808e5510be2ca444e89c49e3b2dec2e98b7e9da318ac4dc4e93961e52c458d4e27a67a0b94b9e4afda42a464c161903c82631c5c0988afc9bb71f0c6ed83c51c4d1f0e3e18fba9d1b3b447464e8b9e4e3c741df8e92825b391c0964c3398663c126afc98d0d0a271a656ce8b195926e66af89b897872f0c2638bca9d8713e41484987930e3b0a3e1ce9104363e0a304c7c31c9912de00a878d0c11128625b84a09eab3fbc74c82211ee93d4629985909e574e940ea4b59a08e2d649214aa98982133455447df8b9215dc3ef4f039e06309c2638c389e0712ec2608c2c84ff09fc5dc4ec79d4e41241109004885348f49168429208931966328f51043e3b1a655cf03195605c415f8f949e07435c15f919880fb1e1c001807c9bd34c3cbb74ad79bd240f225ac4b515ad38b671689e09dfb51944f044b7898612da6d3c0911b4d0436303810c8cf71db433d42818b7a0a021d9c09307653bee25288aa8e5b086c3964dd18fbe3d92351c7310d4520e600d88389a571bdcb914ae18eca3742451c2f91a55)) (q (ReplayFast.packedGroup 6 0x4f721e4c013026e037431641efa6e256542899433115506be009849b022e071c04d80dd03de4b849d1935f0d9e00741428d5d10d2233c1e485e9279655ac28a85b12606566475981af23f907be0098117022a071c09b828f0366058468c8d6d03de190c6e48013022e045409b828f038e06cc0b0894b05f20c44325893f03a65e2424e4643826e004c316c94b01360a1401282652b5622aa0f7c1370026071c6b6894b013650bc9b89595050a14540f793dd03a62bc475f461f83a65a541aa8c108b4f47247978c5883df0dbca0a81ee851f169c67d41e7851e079a2fac9f50bea2bfa2d0c025115514fe142865a89375a8c00944078e4e1aca1e4cb4b198e31441828b4b17ba2bc48948c5085df0bbc34f949e81230244829824c8027101c897801280f301e42188d3f071e126a03cce0b1b96083c1e48d0700f1128e0a586c5069a4d5a24dc20f1a7e38a46db440781be101a207c4310672381c73f838d18b1101e00981ad038e052caab8af32d8a0e9a1fec2652b5a3a2a1d3ce231aa5004e06f8012848b1ba4026c7690e2d004e0268013003907a636791a90d05068e45f8931081e1c2c10e91688027071c026935f0fd602040a581230136068c1b68d230b4a049cb8793a31c760524ab08feb04a2032c43c8de10566003c0098285048a0f9c3b69721075e3194156836b0f9a128c26f86f7108e095c45f81e906164cc417e915f04221c2c769425784ae172a156c9050e12191212bc25706162d6c3af8463162d095e4608b4a848b01340e381490fd621e41428013001e052c091809b03460db409382b31bc24d7c69193a31c76026c2d28feb06da0fb412285450bde40b43c683e3129237a2122c09b1fd609946a4824e835f2d342328b548347071c02681490fd63784040814b024e0a141038eb3048a4d7c9d1809b03460f9c71781af04c2348472786cf259e0ff458841af84ca03bc1d382eb23dd068e0e3804d02921fac6f080810296049c14282071d6609149af93a3066a068c7978d630a721474691897709b217420d1c2eb1ba505d68d4977a809b0134ac280df009a05d41ae8513260e003c0e389790a220b9c09381a30a2a5ce404d8ee3062240247f1882d22a506462a986c320a627ba0bac04d038e05d40d28245274905d602693a104a2071c14280dd048a20dc0d9898902460494188820715e609940d7819102ea5ce49d082f911ba59d44bf41af9a5a58d46ba4191a74259d4588973911b905d63528123038e026c1f3876d2e724c1c6b88e2f1fce3cb487f8f5f1e7e101c94040bd82f6113c110821b1ffe38fa026c0df009a071c04d81750b4a0db47f595eb0d8a3b8c0c880dd035e0f9c6ce80bd026e06cc5e18574817b4c2ca9e93a51b6a38ec6918ea5036202f45c841af809a05d404d819101ba1694af581c706da3b8c98586c70d7e1b1417c81af026e4dcc12b81b2835f54f46da8d230362126a0c8c09b02ea1694af581c706da3b8c026930b0d8a3fac0658191026e4dccb8780dd10f206cc00782ad07ce36741d781af22f237b44d742ad809a05d406581c701360db42d286c52bd63b8c0c8937301ba04dc0d986c70d7e095e7f585a507da58644708bbc835f3e145c64191a61654f4a4793a51c76348c0d88c11175e32fc12b8b4b1342203c6f581e1089614fc882417581ba013404d87df03220f9c0d781752bd65c849b982ad0eda08344ff8d550a221474841901082eb5a540ba440f98c642da129d543081e56ba0bac1370202026c46281c70366053c17c831104a605d478d865f128d05d6662961303ea06dc19e87fb0f5613240ba425381363e444d99687132e48e20d7c19107ce1f7c02681c7013605149d281af0eda5c8412982adad2a59d44624253824e0a34133808b13661f640668642835f071ca2d814483231f7c0268253026e06449b99695035d09ee435837c835f026caf582f91ba606bcb7892e72ce906be14682670116223c7fd9675041a09ec288851b1cb25b320c8c0dd038e01343ef8253026e06cc076809b035e0c4472393170d424dcc32f8e0513621dc4b4a820913660be4156917912925abc5788fcd032113561c7838d1d9106be09b828d05f2026c0d7811926e6003c2d084d521fa30e22d0cdd3055a334484889f503c24422129d69505f2071ca9e8145024e06bc9d28dd304a61b0cb3a888f106a1f647fd87072ef5094e6e98253120632cc67842539c5642440f085a1201d06be04d861f04a606bc3168f9084a7026c6688d451f2227d47aa89b32212094c8c447df809a071c04d942f028a049c9d28311183207ac0f68a0120123f8c00785130a2a454c1268ee30651187e88d89c486ff2bc457a810721150ab63098e2a82d720cca92837e817b175c614404d81be026c01281c7050a0ab4026813702d6169435f86c7017a0f9c30f40bd813605ac2d281c7009a4dcc14286c70d7e1b147f58137055a00943ef80bd1b060b6c47083e30e7627ec8ab48e187ba55cc4d88bee8fbf026c2d286c70d7e04dc01281c70c3f319413280dd135606ca0b5c16b07ce026c01282ad18f90e9e22a8f2f11c23a920b5c04d26e604dc15681c7050a026c01282f901ba03b443c81b3001e004c132901d02d657ac6dc83a709aa0df494a851b2a4a0c74767416ba6e60c441038da71fb2187c7ec93731e821f7c1be851b1d9e) (q (ReplayFast.packedGroup 6 0x214442f8841102e274c385839506ce27949578d711fbd279658a83f9087e356c2698b1901fa2f1c9e48b0c93a7166458a835924e64c1c6b896c506ba004495a85152bc2104a2ccc4bb162906b60d689d3044d06b64f281ad13dd071617c8920835b1dac58a8dc306b2118c0e283e52e022c5c0d6848917de192c07485991c16587474a49ef962a370c1ac84630eda0714b808b170912004c5f7864b01d2382c1f883df1d29279690f8dc293a711c458a49c58e620b944dc49b38dca17624d7d3ab215e418a4d4c53d111d268605d82870aad265e17c8914931f02ec2d2497f81be5b224bbc3d107e119c61c78670834314dc11087cf071606824a4c53703424d82498c53704420e2c0298620921b010c9904903a74202ea480c3112a124dec41948e1a102007c07548cf81760a52460d4811182233c2a99301008a3caa467d42b1181231e32a8d0891835b1446048c58e3a33ec96c8fc491834e84132809d2bfe487c00981d507ee1d9c14389aa813b1cc404e475f80260fda2b1c0130c76158a17ec2fd0ebd227e0d38ae28957097c25546b38eba1aca447c0510426188242aca07171e089c51a8b8b10aa17321a6c34d0aaa27ba43fcf490e3d15262a4859690ab28d45c6807515c9211e3438fe29053231c4144835a27a4224160911c905b004c411481b8e824c641f147df899a130c5e5460d8c1a03e23ecc5150a2234320e3c189038e03623bec0df0d3f010cb6444ff831654cca7540798f0601e2244d7392b0a108a240cea51b260e241c78b6e87db141c3b783f086c70d8c453436996da0fb20d6c4230d2a2fbcaf9907881b3004c50a84ff152206b454b877d15321dbc54687d915365c841f28a8f06d203641cb846315261a545f78a8b091206ec24043698efa2a6454881ad152e1f6454d83e5151e2a341b383690d3d1f665488a8d08e213fc1ac80d92a9a29ca06cc81b0f32004c50a87d9151e02cc27f8a8b037603623ecca91035a2a5c3be83e515311df6307877180260a5a385c35908e20e6227fc0130e1628520d6c1ad08da2a32244c09b142a1dc42e4822f1b022a24545836709fd120636a84a5013628541f28a8f07f2122454a839d0902263c42a47718c56004cb0c83f08e172a3403a8a728d3f192c54942d7ac160b5a12bc2570b9116ce2d989008ccb3f946fa43c187824af22cec5470b390f061e095a524dd197e1fd8bef162d196e3ca80d487830f0c1e08ff08c871df4bc9462d8b920b944af40f7a78e4f2c07b814688433adc2108cd08c4300c4ad4461f83b612cc126824b017e252a041c0110032020a2f4c059019114661c785188b6318dc1fb4563a43e0fda29fd3a5039201541f281c92a7a0de228cc3811e61128e7488e171d75126e31b8024881f158c79143fd80ca27fa1f3cb4328262dea1aac355070e0e4c79a40cb9d8a032c76443c99b2608847b94355a5220e247ab428f8b12342a144ce9b1fea0e2c7ea42578b82092a100cf5b13ca3db20e3d0451f6e05c491b41c38e564bb20d6d3451515047e1718d35036503761448ba881970e2487840b99f82492c1df925280f3446417b40778f12047c2e44067878a3c5a009c0df00ce3a2404d81c700ce06b400980b9094650b410780cb225e0944a158af31b0e070c1fe401380ce0cdc19c80b9299a026c009813f1c32274c2d288690cca37fc6ee8e07081e089c70582c127423652009c0130172045c0338337067201dc9e880792ac2390c7058efd16220d6458a407980ce083c0f9801301721d1419b8339299a082435280771c32045c9e8809b019655848978e0b004a09440a6807880ef019c19c887f2aaa21a47008e070a66019c1078d1f0172032c897825100ee36549d095951aa102e603381a703aa004a040c52d028d019e06f80b9003a026c03385a52bd6071c1b680dd002603e40a48519010214b4a9b935f1a465c3cab9814b23da55849ed828504a2032c14782652b56080490f890504ae3b5445f81a305fa0c2c608428f8b4a3fac28c85450c4240b43c6894884030fb4ad58fdb0e76362c35c847e8173026c03385a52bd6071c1b680dd002603e47f582f90d8a02e40d98145122605849ed95612e424f740e992df06aa30ca0d7cc290ba630b20bac4f317a102e600980b7826e2352048cf031d25019e06f849b2d8a126c0e381af016e0374048808102964d7c1be806702ea0d32048c013022e04540e38137051e252c0d995d902ba05840149559285a02e41008bef01223d2414642018026252c0e381b30172057433f828d1e3608247a4889f0d1d02de0d780130936071c04d80b704024b840a593a326be50b400e82851aba3acc8f683c9243e13441f38d212f160eac2ba43c9866a3cbc1758afe8403004c08a8117038e026c09b828f129606cca16815d02c234646b680b903de5c8436186bd051a420479c41ef84020a3205cc09b004a099429f85130a46414c34040b78026069405b80b91f1906be009849b022e071c04d81af03de4b84040814b26be1b3c00e837d1c5e366c28e83e704be3b5475e41ef8026126c08b8115035e03740e38137051e06cc0ae816103de0f240098117022a04dc14781c7036605740b081ef0052252c14685b10c3e3d247c985e88c3f20cc9bd8f1a8bd324fc7a48d350c3d16c6009816101365334188900922a63e4c6d0861f0a46) (ReplayFast.packedGroup 6 0x1240cf81a7030609948bc8e1d01b2354c0b88d76938b5ce418d4005859600124aac44b12a926c671e8e45077e35624d3c3bf1afd26766a6807f1be10e9e31b8db286370e9ca5f831b225e126c6fb431b933238844ce899905f20c6c6c383a71c16354c6cb820f0abe00e470c8e830d5e0e341dc83c310ee427c4038daf1b460d6c31b85b7086235cc6db499d874e098c89749998676004caad49838026383a4b2d59322852556ad0957892a70c4c9eb916092171f3436849098ec25812470c051120e1a9c4704907872621b2470d3c311c120de009883691c3086c4b2487f878a3a4242cc58716ad105e20b8b569093523c14a8283106f097c14b48178876260c6778439257d12560ad84952f0a4b7a401c3c524911f5e06f87b5ad921c022a8c55104c616dc3da47d1890e1d2447047bfa74240f20d4c34903511e861e28f5a85ef4c6417b458384a20a32208c3390d421d2a203c721080d073e24184b912a61c6a03ec01900224c82016c00102164872004cf972602003c0088ef4800300041df8fba800b00ec4eb957700fa1f02001cc3b0b0500067f085c715be30ec7f085c715be5b147f085c715be0f1c9518f3b20ce4e8487c82590a7a00b40098e53253a523c9d29739255210d442c82cb110a1efc3e09297000a002400187a1039e000420880a1106e141419441cfa1f2073c83391ab134e0394a67479d8c560fda3a2c1a70f391a8e3a086a28b7b390440143998b7a0e62338c5352c8500ce01986708e7f031c43f43fd8e8a0ff2190c73f06411e263b4878882ab1d044e2406180c20552332c3570cc9179e06096f884ff018413f41bf837e004c747420b8096179a0ecc1d90415076e0ed8a0a8f6f0cdc6e6479d833226c2351c7450d450c8632e83208f37004c51247898dce593239dc6db1ee11c8e00d81c10fad1c4602492f28dfb284c06c80a114491bc6130882c8d7f02d43e844b78eca12dc506466d802616c222dc45b08b215c41bd465f8cbe1d6c3ae8c868cbf337c3b18c8a8cb32be48744657999e174c66946358ce60072319c5b7090e396c3a4801f082603ac28a87110c665602306d2811e7e0e2c95745e98bd213342608ac68bd340bc670437386e61c8a27dd0fd21c25b647a4432589f60c922ccc76b0d991606347966509c915f66f18e7a89fb2d8414b4303844e2fdc1818c0c89f70cdc0cc81a502be3782096c12d0821138e00983f089a7004c14a41918322185a194ca6b2962294a120c071162106462718241026e0cdc08b801b038204540af84d314160c3c4a580bf1aba031427d93c906523f4439c873b0dda3f8c2bb8e75032215d2135c33504d513ee187813f0382004c77187c90cb21b243b5829489c7090409b894b022e045405f83370026006c35f82950de21f1a269c241061e10fa120c15f066e090426992d71011134e26992e1087d134e0e0833702be045408b82930482023411d895500390a4e00d85270c8d090614982408883004c3f5808d0bd110fe0af86fd06490a4e08b811502be0cdc0e0801300365bf4970898900ca02fc0628bb9291a4eaca7e4241822e04540af81c10026006c22084d3018a1e0c259843f0f3654dc1208292887f0cdc3e482b30dfa362c28e85150cb2025421f44d38036057c22083f0887f139421f44418ed61104194845f8f922662220c6f1275510fe0c587c905660c7c32c953108fd0ffe6f28de6870737cc4ce83831f1d0f3e14c9414873309dc2b243978f1218321cad13b04b23e0a0f3c037042a04420d6c9e1044d055eaec89e0812318ec039c54b0b2d01c60d6807116362c541ac921f16422c5426381c102de01cc2688b1901225ce433f815724c6194c084415787f2197a048c15724e235c404841579632386458a89090cda55a43b6815717de2c5c1fd926327425b141ae8c3b21965c9483685151dc6079a0abc1090a46145432b89b51af504260098413081a4f74041953c812349c4959835d29023e5c7bd4073a43e54b433f9569257d01c658a8071044e02441fc8bef162e0fec58c8e6500e502460388227162a0d640098a27035a06f42cc84fb10be210442484f503821104080809102122c5c094814705f2426a084c4490c6a1044a0a8b0a81232c541ac8013144e06b40de859909f6217c4208441020210fc3318071044e212440b84f517de2c5c31a8b0b024e0c3c34b93cd00da0e642bc8f3d07ed01ce27a809080e313d403883950d4a0222038cb150026289c0d681bd0b3213ec42e881f10b6214484280710cc6356c3b3807302122c345e3901b1631042628b86e915ca370405185c7079d01ce0388579162a0d640d685991ae2117c93540718d4a2c541ac8013144e06b40de859909f6217c420843f07f235c40388b191cca19fc93840718026289c0d681bd0b3213ec42f8841162a0d6421f83f90eb613f4073889d102e05bc485890707f60ffc58b8071072e0d9ca848b0f09c62c2a038c1010b0215f40de84fb10b6214442f889d00da01c4039814902120be43ce8b030f6e1dcc39383a102ae121222fcb1506b235c470581ad0026289c2cc81bd09f6217c420885b10a2279427a8395210a1d6c40b81c10cc6356c2698b1907f62c5c094845f072e01b4730891307be0da222fc3670716117c978873927e62b921cacb1506b2004c5138b1b035a06f42cc84fb10b6)))) (q (q (ReplayFast.packedGroup 6 0x2f64bba8b04925724ac1f28be892572f7430785a517d6161491c491b861a2c12459c4390dce1dda363c753116515de03286c682eb05d43b38256839f1a3c2bb81ce9227320452f88a5198d242e6ab978f0582246a483c151063123de06c81b7036a28da216cb67167a10b45a548ed8c6e0fc413084f6862723b418943ff87fe379a32cc3e515e10ffe1ff86588423241c108821f22cd23b647b8211043e3e223e8c8ed0fa223dc1e28907a226086484b48f79ef208647b448ed91160f1418947d18422087c7c483c522cd021604287d091bf021448541cf810a073a456c08513d118ce0428632852702141494581810a160244fc08513a121ee0428962869b02141a64079810a01e243cc085135d14fe042853e8c5b0214316427b810a09ea1cbc085072d190e042864290d702146f04831810a244a156c085055920760428d2c901302145e445f7810a17da138c08504e1107e042841e8fdb021467d47db810a2a1a0cdc08503351f3e042900083b702140ed44ed810a13b23e6c085214d1f1e0428d6a8f7f021488c47bd810a38ea3d9c08521011e860428c2a8f0b021469145bb810a16ea3bbc08521391dce0428ffc8e9b0214831474b810a3a52311c0850c45059e04281668e8f02146b1470d810a33b2363c0851aa91a0e0428c2e8ce702146ae4671810a27da330c08512e9191604289f080cb02140324055810a015231fc08510d518d604288f68c4b0214312462f810a257a075c08501d518a604289408bf3021449f45dd810a24ca2e4c085125516f604288de8b67021443c45af810a20222d6c0850f9916a604287c68afb02143d94527810a149a2b2c0850e991526042874a8a87021433944e5810a1392279c0850c8903b604280ec887302142e441b3810a06ca21bc0851a4d10160428bef0d2a1d144fb41d99afa07621f0ce492e6d095621c8254849f02144b1824e874f003c986439987320c3c34b808723510e66a0a83990caa1a0c2a3830f0d2e004c85f829687331a5c18780130b320a5a155d415061e1a5c3b696ff0d9a40e4155890487170b645568b00863b32a47e78b38823f021431a40878026440203bc08700ee047c13b828c823f04f4042808700ee03c40aa83a707321b1c1c583e1023e04dc7ba4077810a1b1c339893b0dd201da08fc2e305c24ffc3a34077810a03c40aa85bd1276389c03b4087810a03c40aa813d06220b8c043811f07161014279924d2b920c7c18e85c903660f842b24405810a18a469487c6823f03c40aa813d0622021c009863909e63a8c14a4087810a0b8c08f8963283e09d4043863924990e9e04286290cc10e2e042823704ee24ea0e1c8310b0a070a1c2c0850382277a1a5c3d711d90d26022897e868f10c4219904c867700f43c7433983821f6a19bc0850bf10c6e04290c30cfd038e07182b7856e0e241c08f08856f481c1c78f0a850318ec2a4406980d21012019c281207a00ccac2904880670c6c8028281207a004c019904b0af20cdc7538ec71eb637bc1df87b920821dd408582b7207e183c4bb8890856f0cdc753831b200a0a0481e80332096042c81f82b703410cde1408c3b20790c6e14087be856f09647ad428180661e848254257810a270a12ac4372099083e8358670806720b40428033209209441318f5b200a083c75387cf0f82201ca40903d068e0f0c56b90470c6e16dc3198d7320861094826420f8066412413190051eb64b8c31b80df207a009481a821f208a23441c68a2b014229ea019c5450c62520481e820f04a2009413190350cca40142a1803301be18bc2cb966f207e405c2ad829500ae08443f64033a90240f41078263200a150c3328631004a40d412885451d4e087496887c10f0e165c753903d202e00cc822420f8c62091ca40820f0039091e06f8296841f0214753903d0a8a18c42cb8025130216cc81f870d20560e145a5947b1ca10746009858c835317bc4564197832e28ec06c41a79936174c64b419fa41a03961e2923a810f02141408256810b0c6c9d089c5010a4c1c18d4085930602141d3808513060c6c02480450056069c30789990636083c0e886371aca39ec69d8d891d02380c02889d70f721eec3bc9267071639140858e570696021c3b980e501ce37c4ac18e62810b260c307831b009201140158011001e0cdc19c85c7033e0f94042853d034e091c96887b9067609542d781a9056e26742be8349134e350a2bec31b1b8e0eba1a4c0e5034e14f496887b90b8e266418d8001069220744d84349841e0d2402b81a12ea6343a0d4c00f001a083c0e8851d0c7e148c1bd81a9075e26c219dc00f06360cdc19d8dc7049d021610783370676351c68a8d691b2201442be80851b1e56ac1df8da2810b0c6c10781d1010a1ddc1df83491b46042c6cf457d933236c4107821b00a21e144838e18833f266418d8049008a00ac10781d1066e0cec1b483d1033e351c68a8d691b62364402883bf1b4656ac0858d8f1b3e02141a495f6833f260c307831b00920114015800f033e091c2be86f7113e138212ac9990636352c6ec8d1b077e274a123c00f066e0cec128825904aa091c6a5457d834e14f42e3899906360cdc19d92d10f7a21ec2ee85a90afa16b42d7824f1a36274e6eb81a1021637520cfc5c70636003c19b833b06ba144c127819e834f266469b419f8636) (ReplayFast.packedGroup 6 0x3141f180e51c661be48f681b304e24b7c289937104ca0a5a072c1170036045406283e3038255ac24a85e7014b12cc0d9406389a203ac26881c103c60394031811f0322057c0e281a9014a02240fc838d0a3106a60e084d103c60394031811f02be07140c881a925c226445e241a9822e04540e084d103c60394031811f02be0714009801b035107e60fc8389070e3c920fcc96d24a1047e03180e503821344009801b1e56045408b96c5023e06a609b826d1062031406783f10c6e120208fc1f91e565b1408b806301ca134490f81c10026006c3f5814b25c2191c09285030f9a0c2c4c880bb07e2362c36781a9023e0f8a0fccf2b2d8a05f403180e5243e0704bbd8747056d0716983835d2b0a35c428887470f3e4a0c1c48f4280c73cac90f8063038a070426881e30036045408b96c5026e20c406280cf09c60ea4440406380c607e490f81910eda071407281c109a2078c009801b02921fac0a596c5024a02ec3e683f103520a7c20c88ea853f48cc90583c51f69018e90f81f90556064403184d1094a314c6658c77053e0bec609429f99a61b6c0098a6103761d5c1a08ee50ff6195c3f883e51cf232da0fcc1c501ca018c26884a5243e0704009801b2b320a7c09380c32e8620c40fc8115022e02fc06284650eba2f7c65b8a6105ae332a14fd59918b207e42328cd314c2332c0dd873a83f333645338ce703761d5c1a094b70dfd071603184d1094a487c6648cbf19821b6c0e28cc9018656644dd41c580c6004c52f81bb243e33240c882ab18ea31443f28c1081cb3cac0e284d103825b1414f80e5026e20c4067963881cb487c009801b0fd64b840fc80bb07e248347db81a901c907e6acc867f03f10a7e0be81c5243e070400d826d0e8e1ef497085110a365dec4f1959903f331648fe41c5a43e0704795817d2d8a07141368747017624dc1a585ca838b3cacb6280e2814b5d0c092850309a2487c30b87cc80c7134490f81c100c607140a497452e864e9417c81e3024e02940fc835d2b0a35c428887470c1907e690f84d100c60714ba2814905f25d0c09380a5024a07040f1850303f206443e68f2f0d8a06c416e8c0083f34e940a481f90362326414f853f0e8e1ef40d38c97126e24d214fcf2f0afa3a9431d81a683f319f41f087471e5d02966408c83191a321462280a5069e1a344228c6d1132064492a8c8a838b5b1414f80bb0a06070490f84d100c6045cb62829f038a107497087eb0026006c1f881f907f606a4a0685a687f7070490f84d100c6045cb62829f038a10740f180e31902320c6468c8519120fec2e992b083f3487c28e860707c61be421f81f90d26159c7978c590d5910760a581250036191c3f5850306961f348de801c853f045408b80130036070409b8831018a5b1403184d1019e24641f8426d8382006c09b8115022e05f43f680c5045301541bc41f9845210e20f1d56b291e17e2075c1c1053e09b2031c4d100c603ac094845d2b5e3bacba240eb83c60be4268921f0382004cb098191055603ac0d585f9103a1ab40fc82dd08c6329452a8c9d18922cfc638866f00ea0a6c167841d1de10b766488c9318de1ec462340eb83221db426884a5243e070400d89792e8620c408a81172ad602fc06780c509c625bc07582dd0753188c2ba42dd8c761b22075c6bd1101018e268921f038203acb09876d03221f3402f812500c620c2075c1e31e36134414f80e90026020c28180ea853f04a400d81c12e8620c408a811702fa018c06284ed08b614749ee426d8252116422e86990211078e0f188d084571f441ff42298f660ea437a41e3838a584c90f81910eda1344009801b0382045408b817d2d8a0a4c00b87cd03c606ac09a80bb07e206a411486cf215e17241f1970b012a45e41328ba11746118c5cf4229ad8a584c08f857483f3300c2318c00823f1d2404a83a9023e172434886cc823f1bd43d1811e835341a47e181a90d9e262c1f141e38382045c0be80130b7a052a0e2c4d100360704094935f12e6045408b86291186031422d93dd0a3a1a64afa41958cc6108a08ec0131482071417c8bd903760cf45ee801314821d6c0e28b0500ea2f3c1878bd317b20be44ab87fb0f2e09b45f18525023a2fa43b5810f07ca2f9c995846717ca10147188a9e823b1fe443887f70fce1f2c03a85890ec21864a95861d045608a429e8195015a1cac2d581e305ba047414f81f88a4b2f740098a4117b22c143fd879704da2f8c3fc88710be617fc5f485890a490716009955b038916661b686910b31194635d89050a8e1b043289735087107165ec875517da1d5c0098a4103762c145ee875b0ffa1a5c5e9830106820a543fd879704da2f8c1f281c517cd1ff6009875b217e0a523aacbd90eb6022c3b2828d0eaa42bc8d481cd27561b3c34b86930cf200545e78bd302c623cc5ea823d0f6d1d56146875b0eca004c5208bd903762f74582808b179e0c1c19e87fb0f2e09b45f187550d9a1ae427987a905291d563ad87650e721a4c34886bb10711306349966e838b004c52081bd0eaa13041b888670ffa1d6c3b58bd9038a1b4434b8b050ffe2f4a3adc75b17d62f643ae801314822f8c0598bdd123654ac03a8b048eb72fac5ee875b08e62f9c1f284d284a704a40e483d707b6094c0d9475b92562f9c0098a4117d61d6ca8e88670ffa)) (q (ReplayFast.packedGroup 6 0x435c12c8fb8835b281436781ac8c2f18dc11542bb8066594416282bb2151030604080c08937017c24d46078bf2004c0a484090b7917e60218047029117ce009804327421ed222ec12901b611722f7cb110bcf2ce459288f3166510be01985931dc20e3421745dfa85a55440a44281886a0e4c002421b8726086a127c0f30ca6093a05ac21d03be02d417c8bad050215ac2ef86312cdd177e784887f1e2d17760ef80b522463be22a7c54f052d174605080a301b116b630c939f1c6114ce4c280d88a1306fc4ca8aba88f31cc439c874129fa17720b8d19902e23e52224c08312b50c2e4db957306150ea60dd80b30e4a526201ec03f129d00ee01e803b26690d8e1ef836281f703ecaf1435b86b6278219cd02516fe131c5b2425d9c8e4c5c33080fd119a24944a340c181820ce20ffd0c921820efc7b5411b922a30ec783402786b2009a068c58d1f6e3eec08d806d0b1a4dfc0ff8aed167228ac5ab8a7b0eae034426683a883ff3db40418d79043e01744de8f9b027e07fc7d780331f2a10cc23c411b8b1a3eec7db860f1d22007417c850904ba3ec42ae811b04423db4a178557183207ac8148faf1f7e00ac353878e823715742c68bcd16722d5c53d84491ea2046a284c28d04ce16347488fbb0f863e0c5e68b3916ae29ec3e285330235097617c858d25ce4da41698f9504ba08847b6942f183207ac0198fbf00563fda12ec58d15da2f3459c8a2b16ae2c4453d87570376046c160825c8893014c43988770eea1e1ca43957b1f6a1124436803329c61c447df85091f5d0a9e035871c84af1a3c12b82a68b571c2438784388b4f08dc14b45a1961e504c58d4581814203aa204c199081115f62be93cf1e3e10cc79f457d9d523ab420c8eaa800b14cc11080048acf15744aa421b84362382127c0470aaa5c2c127811881b7004c00d812926be4ea40a3805f263a036a2a4c7850361120624085ca8a7f196c41d452b8d2e149631d90be8a3318ac21c44d589aa347227cc7390d2a09ea276cbf51fae0e2474e44d19f3a0e347d4449b80b20f8a21ed00f087a443224acedf22151166018966888ab07244c443839ba256ca1bbc3690c061362171c76500d6406a13ec013144d077682b905b078e3d720c2c40f0706030a095c74326b1032632a81dd05620ad4095815b0032007caf781c11312061438787090382051c316827d052a17fc06441dd82be4d3c1bb85530caa077430b80f105c60704684808d04ea149c46742e38c2e1f24374934f0caa04f417182e50f0609d4766870f087218ac14a437780d653e21bac3dd06ed095e327854d049f1a04035c67900d61c1c00d824f0bbe1e34312424f80261d940358707049e095c00d87cf052d093e035801b0cee19e43a0808b0bde004c14885b503d1081600d84f8830f003400b8019052502de02a8eee8117099c045852a80d7064403580b711a105fe13284fc816f50b400d86770cf21d9405b817f0026045c0c38709087214ac76141878382006c3b2871b0b021c8c0c386e51b424e34146417f816e01ac00d86790e721d043c6868f02fe05f408a8117052642c407287ec816f01ac00d867904ca070408a8117016e1e34347823f02fa0a4a05bc06b0ac619dc33c81e880d711540e080130d7a006c33b86790eca02dc035829509f2152421c824f0e1209949b8818880d702dc22a80130d7a1d9400d86770cf2487c295828708721394384818925ae04fc21d820500d60dd41f9445583821af400d86770cf21d943b8828d09f2152421c84e50e120624a81938d087704dc3c54429838221ec30f425789e6095a211c7090871103e503840f07322e6457582fb15cd1076032820c881f2b945c58a0706020e645c4425599de10ec40b825520e50fee4ca8a092962323452894ed123a21740c98c3487c333845318ac7190e2ecc3ab88f90753064c43a436388b60de21adc39711b90d4e24380cf0c850aae34a82aa869f018c9b9434b918e4bea190c6c1120a45042d68014863718dcac042f3871a14d41ad42dd81be5c7a16bc76d122d0ade39c832105e50aae9d4948903921db43309720853f42f41e290c884e300cc6ef842884db56644898cbe83c75174ba141c5905249f42e58351077e0f1420d925681d706ec73740a5803602fc11c80a481cb04dc09a801c80c7078c03180eb09a2039400981c507ca4c741d6857483f35e2c18d41c5838a1dc20f1c1c5243e5dda0e2c1c501ca126c03181f90086078a0fcc1c100c6004c07285bd03f2518c28992df295e15d20fcc1c501ca126c0f1c0eb04ca134437c80e50ae9071603181c1038a06ac02c8147022e4c820e2c1c100c603ac08f80c10c9906a6827838720b1047e00d800d002e04943f689dc81d7039403181c10026141cb9083ed0e621ccc0758081023e017c092805d0aca0f8c9a1816104e221a42f5411f80c6070400983ed01d602042ca80c18036045c09a83848103070400d81ab00b2030404040eb80c604fc0c440e59876018e0e0806301ca03acb629745274a0d8c288874681d70704009806307da03941eb80eb023e11542e88353071a0e4c207411f80c65c844ac85a481d703ac0e0806300260fb407283d72e42256406185a1076903ae009806301d5039603180e5114d03ae4ac829681cb018caa181c100260fb428387330e5e256400d8115022e) (q (ReplayFast.packedGroup 6 0x6c0af80bf01ca04dc18888d90875039608b93030a2250b49ed93a100c607040a5935f024a0df4072415fa742004c14a80bb022e4c0c2898511285a5654043836f27b64e8408a806303820c446c680e502be05740b094330ae9057e09b801b10120cdc062805502d50396bc495990dfd021e03d80630026057c0728087066e076caca92d7052a097c06491eb09ad076e009801b022a045c0af8087066e0314072807b052a18dc0ed827f04c9076e0c8801301ca0a5403d8637019219fc04383110036045408b815f066e031409b813f04a2018c0e081db047608a4210955b06aa044c5db423b8cfe5664210823a83b7391c0ed8cea847744347a792c51352458a043c0e5010d07be00983f281cb01ec0af8115022e070405f9647116a262437680f8810f01ec0af8115022e0704043930304be0c94288843f08f220249a1408780f6004c14a863704ca01ec0af8115022e070411d829280f7045408b80e500f6021c4a54175a9d24d0a03dc0e50382045408b807b0366021e05f828c80f705f4043807b00c605d42078bc1239505d60b0817d010e01ec41680e5285e045408b806322f210a4291978b11ca12d430c408780f620b4072942f022a045c0e0801300360a3414b80bf0f161804064876703661fb400b8da50e3a39a412b806b02ea0adc13b84fd22f201745d6895080f720b40728115022e0704009801b051a0a5c05f843b0f0601ec0f784fd0852232c28983610ae901ee08a8117051a02fc41680e500f601ac462407b81ca070408a8117051a02fc3c18399299a0cdc0b087ed00260a5c3008267105a50bc03181f900f645348bc8bc124823ee44a690d710fa45d203dc0e50382045408b828d017e1e0c00982970c024484202833702c21fb4133813f285e018c27e8429010e144cb3a8ae906c20ce403d46ff884248f237ac67f2b324742181c30312220bec1848c6a8d9b018c3af419f833e3eda363d51111464722332c60112d1020604087ea8bc7178c2da456d8d26237a290c1a50e8900d6332803484ab148412a43758ada0dd222cc03f08b1191e04d86468263006c09846c580a21cb21a6c1011955075e0eb834c8423084444544ed89da34ca16dc5bb05b50bbe09382ee855b0ab45e8435586aa2dca26ac4d517f501c60098b0f144e2c440388b2103761d5c53b83430d83133470646bb850e552a34cd589017514ce34c85328d5b174451f80a714451a662e880a71469027e5a2809f17021d843568b7d0d32487c54281b706861fec36084a511fa1aea360c6ad16fa1a6490f8a8516aa2da42648359241e5204b9c871c8d33027c3568b7d00c61a621d4c5d3098e05be80f9692813f1ab45be809f00c62a1204fc09f15f60a1c1d48b85013605bc56d8b450eae28cc83f8b0887532d1404f8afb07522d7c04d8a3302de2b6c2f186ad16fa0a1c5848e770f22209c73e88c916f10ea635683e516f9027e5a28b690992026c3608b8514661ab45be809f07ca2d7a04fc09f0d5a2df447483a917762de41cd8b37099e51b2360c09b146606eca3e87fb013e13349a9427784ee093437284388d77004c51946ad968a52c425d8b688d332e14542801317022d145568a3281934f2404d80c905151a06367942b029119f6ac28661ae721b3a27cc4f90d91196e7488ebb04b23c5a328c3d706d23a3406685050a060154386464d8ba61b1a2d7d05d059347242199034858f0b241639012865b243caf242ff865a0bfa1a5d40d04c90bfe6258c0905fe32ba196cc6913b50c860db81bb142d0bc62e48e7484ab144428d820305e1091e11b826481ef037c07b863b0eda0fda0b4d037239103de31d836d1fd6037c041955d003601b4a24832d00c65c8419080f705f204fc18782550566237470a40f781be006c31d836d1fd60cb4b90832103924c74041836b1b161b3448b8893236603dc0d285271b5903de06f863b06da072407b801b1fd65c84190955d0c5215241f880df2e420724314840901060db4159801b1fd60c846c5806328924c74aae83e3076205a41238a47185230045538aad18590cb631d8dce84ab3fcc0d882550c96245c20981410cc1091e407890b1c96403417e40c18182194c015834f2641030603e80df0cb6030471a86ce8183194c015801b018a16bc09d80c10cfa50ac08c862902c212d419640c18ca600ac06f86810cb6030431d836d048e0a54132823711ca19f432840c18056006c06286530232196c36786530b5e037c01580c10322057402e9563069619343da84690bdd0cb61968fc9006e439a196c03f06591a0606f808301be006c329802b018a18dc08c86812a5a0fda340c1350fd919f603581188cb704fc32946578a22147434981e88ca73a143328c3b006b3f947b78035200d17f630085fd0bfe3e2cb10464d8d2e1dfa323c6010bfe535a321c63707e118c66fe825115b252bc00e462d974e026c51b46238dba539230fc3930b9518760a894e4856b037c0128c3b263a187c31181390282009461d8701056a5aacb5a826511c60f0c1df90c70c3a189607785c303350ad60a0813f01be4c740418c3b00865544a31825f0b7a40ac28985150aea33dc96f83b10e3a33245608c1123d6133415a8b588c47009461d937f2d565ad41e288e28c3f40642ba461da1a244c410a9226804b30eca5784690c6e00944164619a482) (ReplayFast.packedGroup 6 0x12ae0a895290c4608ce14c84aa815f1d84aa3907f01aa02b4057823310164f12255d41518bd09be66180e5192a1d8453581bb16ca09bc2c4896100ea0474674842303e626b41838c26893b137cb90447f836a384419e40e5802629b40728ad5036a325c6148003060e0cf43fd87ab093a340425581c908fd12ae0728ad519f2130c64b8cf90006147c614449d8026000c64b849d14da039456a81b518520c1c253ce0d0679127607284cd15a912163679739206111fe0728ad5002629b49f3897d094a5c4c67a40e580c633e464b845501c911e6050815e88c301549e6445585f202920d3c1a7089b004c52941a78c76325c2bc844d09ea11540ba8ab71c6216b43c981a70f4e1694b9084a5099e5c4c649444d8c7615e464a844d192e158ca308ab688ab320403a8b3c889b325464b81a7195a5102148c2650521112600984490bc6208a224d7770c6e16d2222c4452cde15ac4768296888b006c14b82950bc217945068707096d0a9e05282a7088a01ac2a742a7888a4edc15344458eca18dc222863b00d61b22222c06b0139108e2d390e0811b023404a83e287f722dc54043e18bd20f84b5083fb116e2ad21b1c2791312107208cc1a5289d03ce9b985b3023203cc1b140ff824603fa20ad58927461d1a1f3c05512b50606211862e80070f9c5c18b4303022ddc0018a8300c62dec5b380a505f22c7433795be87cf2d0c0c08b77002628c40018a8300c62dec0de8b67052e0a542b194f3166a0f9c04f876500d623ec5f882f922fa2dc21f3c003150601545b3806316f606045bb84a708de0f9c17c88d08303000c54181c100aa05840c0408598761c02001c08516e2000c04f868916ce11940098a31036a2c743358b43061207ea001cb67010a2dc40018b7b08c211e2001c08516e2105417c8b6716a6118c0018359241910560428b7116ce10548e4846316a51056b9084a5168607240428b7116ce004c518830f163a2cb40908b5308c610545c1897d16ee02840a9844d2c45105608393af0cde1fdc4208359088d02165b3845503922d0c0428b83099611245f7869507f2117417c93af163a1fdc3fd81070cde21043d58415088a0f140bc44499686027c22483091639112623f801314622d0c0428b8316ce132c9d787fb0f56112223fcb67020e2c72042cb67010a11fc04f847116a511fe22a81c912fa2ddc5a18b6717de03f4a0a8b1d165a0bec0104085802628c422a81c9014225f45bb93e70ed22d9c23f8bef0d2a192c0428fdd163a0e740838b5d1ec24d5420f447f88aa07244be8b7702a6004c51880a127ce12945a1809f163a1d74184962288ab2dec22a8b6708f312fc9f58b4288ab2dec5b3846d16a511260508178888301542ca443f82a60284aa2932d0f4a1c844288484887701044b94429861a2d5a211c2af0c8e2072202cb8b044e2e544318b8c87e70154ba143858b82313a1c1c055002611221b7c63b00c90ce636383258d9e027a177c53d1d710b0e2b58295052e09cc1a542b781e20a9602a811885271b3c113428f8dba26ea13bc4cd11f909ae074841e84af0fe49d4423b836a02843264229845208ec90f84a504ae2d94254823f16c5095e114823b243e129425d84af16ea08fe0b08b96847708a40318338845308a41528a7d099a2daa114cdfb047613241148b64847737ec5408229894a4f9a0edd3a30fd611520e9c05511cd061e02e84fc82eb018c0ba8c0682fb33dc2ba417580c6325402a81d502c20704952942500664e9461d902b216a5764aa888f51dc105ae1478ce682bf133452593ae822f275437c411598ce3a6c50c8f528227484489686c51e1103ee357809e81cb22dc25280c580aa062205fc6a3084502de3c1881c814b0154468408780660b0c8cd407b9e5601563668055016e25ec03d405580aa01ec0098063050e0fda032c0f70b4901560e0805512d601940438513022e56ac4a140658b7225aa02ac01300aa018c2d8405582fa045405b807b022e070400d8265014a015403286730a5a049c43d4055802602dc03d8115038205f408b8265014a0a540438063003602fc2fd823f0b8214b42938055018a03943418c2081cb148cae482650b82004c14a85130a3656ac25293f301ca03ecaad967481f703ec480911a81f7006c325838308fd039617c8013131a1684aad8112818b006c08a811702fa070405b807b04ca02fc11f84b3036603140528440817f004c05b807b022a07040be811704ca029414a84a5010e018c00d8c4d0c520cdc4c48671017650ac77e80bf117e408a05fcefd05ea1b3c2cc8686816f045c9818511285a5654043836f27b602dc38e809d02fa02fc19b8c1f00c2082205fc07b285a565405b871d02fa045c9818013013a57fc288808706de4f6c9d0811503821b2ca4f8869030e0a4c10684ab23de227c05d40b7822e4c0c28a8511285a021c1b793db2742045403181c10026006c07294150d9e0be409f80fb034a02fc06292d700c20a54252876b10961b249e580b72f1209ac8718993200503ee9ed942d01ca1b3c09b813f05f2021c1b79415022e4c0c28a93a1066e1fb40b080fb03a62fbcb4a849c81cb045c04393db022a070400d80e5027e04d40af838500ba17cc0ba8c590de9057e09f836f017e0bbc434813f2b2a4e840d28293011e47ba072c07b04be021c1b78115022e))))) (q (q (q (ReplayFast.packedGroup 6 0x24342b28e8d23dd00fe61d80db0c7640c40c28287013608cc98e83e50ede18dc036803f022247bc11583ad091a3e82088c09f16922ce42e68a2a807f30ec06d9031030a094431b86a52072552c142963d076a08ac0f38f9d050a58f41da803f0221061606d806318760f943b7860f030a07c4169863b20721b4424293ab0d26074439e828d1f3a3ea47cf89531f02099c10742d3839218dc21f91ee830b266c0c240db83920f94a0592eb0ae2036a166c21f076d06169bf8c3b07ca18dc04482d30a36468416681850b8624a2166cc3b26fe0f9404d8083059a03bc318885507ce2782169cc3b01364c749bf8637075e24a2166c63723dd03563168bab01aa06f43ca94c08587006c25940a7945252c451740238b1a1ab437e80a709d2008c5ce40a78ba2029c50f84730e6d075e61081d68553004c66e82a915920a9c67284bb29610aa666e94b1097e0392117c00300262994b0a8ce3061a08bc0c98580845f004c53280a101ca1324b1141f58142220a055c2f90eba0cfc3fb889d0cce26ec39386b508ca1acc2bc87e30daa1a9433f858700c60aa405581e105a2167c9d0902681571d7419f87f7113a199c4dd87270d6a1fd443787e30db61a9411782d1059a041c14c80ab01b22b140fa82c3119908be333875d067e1fdc44e89bb0e4e1acc35a87f326c61ca436a86a5042a088444b847f045d0aa60098a6514c21dbca4d8eb4845f2bd40fa8a9d0d4208ba082d6ed03760be473587f510de1fcc9b187f7113a1f8c16989cd13922d4460a844f276a1c0c14786d50e52101c36c86d70a6231e42bf850f0fc204140f0821504422ecc44b847f17c2591c563410585a20b3408282a8889f305417c84a50bd208fc2278cc309623352227c669117256fc66042b1836a06ec55a42978aba157c89f420b816202cc5ed41cd8a6e163a0ccc449003905ee159906f169d05be218847a81db0cdc076816c81f30cd4709404d80325c843af4019809a012400c819d02dd0066105867d009a5614187801b003203e459785230a2a07344f184e08033006410580bd033207240bd84e0803302f433e804d009256149d0830f08920be425282af056255fc40e80190a3a07340a081c922aa59d422b84b52a35082e33e804d00920c3c0e0819102de20720bdc01309a630fc14b40bd9dd21dac026867d061e3b42026c013003619f428f8483009a561422480bd0ed60a9c04e88af2022136205ec51f2b0a19f400d8483009a1dac0bd96c5017905ee983800d09f102f600d867d0a3e120c02695852742194c7f1884b06ba14bc61d876b0d4a4c1c6b8800d00221d343e380bd00e2082c0bd91590426440a0bdc221130d02f62278deb02f602f499f44838d7a1b0c2a985ab0b925e2cbbd848285df1504177404dad8a4e843af88dd009905be00981a5291e01142de404d894a19f422495851fc627ec03182f908920134009852d02de2a8c6048a43036a174c05094df17f905be17c83210eae0d043fd816f155623f4524416f864205ba296c06300262abc61e8a4d181a3834484404d8026000c22b8a27161e018c53b8aad009a2c8222bc4571635147eac29739201113ae9b993a48473007c007896904720a5a055cab515962acc0558acc887b10848e44347868e3ca475484351e410d1e1a389c08387070c21e90e487570eac1d685130f011396328978889af06c487144bd8d52027a25dc4bd01c912de8888f77078a439a25ac0030ba63c7445b8b46895716142c4809e88c340e434b81032a6110fe610867f12fa0eaa1e4c3c9076d032e76280cb221105be2e9816e873b0e7421f404980920ada1fbc3930d89070e1a39007086a43b206ec0dd1c56070c5d2965d0d6e03721dacf8122560f1489243178c4e0f6427140e181c214141fb41e580260ed42f5863703ca15149a4859711d907961da80130bd618dc1f883d707a2154437880df062e17b41148fa723ca47fc8b690c51e02224440881e481bf037c2f5864308c217ac1da86f109ee0fdc02e8295027607249f38409126e0d8a230c6370bd50c5e2f583b523b615442f6822885c715ec86442d5858a0ae481942c3846e35ba09dc13b008204fc00d889f07b6059a156c0830b7a4c740b6416990d20c440b4429f8b861812142c29f1ed509be35c84e482071cd4081836f0291040e142836f2856004c00d87350a8e26d44c7810302e609ba142c63b0b3a151c4da836d002609be1fb82ad2e41091689a912d083244ca119c76f27c5082668288b71945060e0dd81b7144100ee01d900682ef15140bb854b0a26060ca4180170bb1060e2a585450a1905de2b586e90a8a144c57085170e3a09142a5856305860a14070909312c905ce00d87a909e505469bd82088207147429185150c8a3922057cc2704de31ec0578cf302b21b840728c9514d606eca3487f30fd20c64a738232815f040c17180ae82073254535826f18f633f416a87f510de1fcc3f487fb0f2e02bc0dd80e5184e070402a810318be188c0a78183094a541a081d415024e0c3c14c84612a4e01b4a9d40af81ca29ac1378c7b15a602846138c9528d61fcc3f487fb0f56054453581bb02ee12942558cfd015e317c30e84b50e52171cb4940afa8d61fcc3f48c270ff61eac0a881bb02e6040c3cb89e713d60e64a0a825105320c6418b86df015d12d63b284eb0c39) (ReplayFast.packedGroup 6 0x13d431b966508721b9c0bf893c83e30be429580c280a7014c22a80130ec624840cb405389ea037c0098763032e528c02983071549014e27a88b7094a07c402988b6832f065c53441f1847e17a20e6c0c3016606ec1a08b51158e23e45d981cd03cf0a1c5f041cd8fe64d8c3fd882f28f25c1c1b38e4718a906f60dd80c306821fec3cb8063037a32d40fa8ac0837b06ec06183410ff61e5c0d281bd196e07d456141bd83760d043fd863708ca2294331878905162b743f88797037a2afc5628e79156506f60dd81f50142598c63941ad837606f40fa81ad196d06f65618529154906b62948c0e834b2b2c0fa8cba832f2d5c0cb83071835065e0dd83410ff61e5c0cb8ce111f633220cbc3e500c632f40fa8acc830f1a2423281fa81af082c06b41858c6e30846e0417f88de283a09dc1bd0562018c643409b991a322c04d8a510186045a08fd0f32846530208bcc8711723202073c1030cf5036e07380631592004c5328c8901b633943608e6c81b7322407380db2e42133c66b8063159203940018c17060e0082073c0db0552322206dc0db159208bc64440db99c603940318cdd08de036c08b8cdc81b7338c06d8c57060a000a06dc0e701b5045e9958c8881cf039c564806319ba0be407288fb1911039e0098a650142305c0728107006604fc0738013027a112408b8fbb02064f6c14a92d304ca0db409a41179f6e3a4408b93a1285a2e6c7d7411788923ef429882511eda099444789311f065cac7d840e7976a50bc7b681e10005014e66d892e804b0094a4090da804b435461d8ebb004a0e4cac2800a804b5ce402990d32d8a5614005857921ba190486a841b18763aec019802501ce159c86740539eda014c00483bf21a1014e7b683c721ad009686e800b21aa30ec75d8033035a086ca0e908926d242a2005c025239a11249228fbb1caa30ec7dd8025239a1124922800b00020f1c91f8361274214442898cf7004a473422480532cea018419b400b804a473422492450002045c0198c3b1e2a3eec085921d001248c40059238822f3eec01291cd089249141e3923e804b045c908817f022e484401282f9248a18dc7dd811f0772489c2db8d730aa206b208fd23f0276045e61d802505f20522012c02505f2045c08f8bad00a5047e7dd8117248a0d9472a4117804a0be4aca8bad2bd2047c908402580824c8402e8185295e009408b90d8830b491461d921102ff0f147dd413584ea08dc3df411f9f76047c1e1923e823f43647dd8449239a047c8cd82b9026a05965028292826b18dc389854d2b02546208bcc3b242201040ef8053247204d412d87c1100e055c7d2842b022e48fa0abcc3b0fad04ee90883c31f7504d637896ae823f03c408f80470549047e86c8fbb023e014c92384492bd2473490881350ac20ee491386510e0104d608f92472bd248442129231101a546208fd5fb00a5045e61d92111f76014c1dc8637244e038400986430b6e04d40cd4111940a0c92029cfbb21b2491487d80010a7a0f149088c3b02163c5490e923900a62e1c31040df96a22ce426294b081b7070402a8c30811b309c9958c008103055c15d4015811a18ec0408251002a049c2ea89a501864dfc61d863701b5005631d801510d2020206dc82b21f60e341c3832d1b56494a060c4730a7d0236128809b011a0174139931d0ef5023631b82dd22f10206318808d0086030412880370c6e026c98e92f703e2144c126828b07c2023412885570c76020481840c183820154128809b0c620234118931d284a57b2046c63721d5020631b809b0d3e43aa01fc63b002b30ec01b876b06d218dc01f88ab07ae192c77680df0136005404182870f3a42fc36793ab0782110434b873d0102538ca16811704c9020632584090f8e0cd4198849f19fe086446d8387229500fe04d803701061e741b490bf062a1b3c8d9803f2f26029406d403f8936382435286370c1e126c1db91ef121a03047b98e67043e07342ad855f0aba1a6438f948b052e453c1e28f86802b00dc04d879d06d2006c85f91b3002a023401f81110e3e0f8c125808112e20dda088d3b90322044201fc6cf217e193c9d5876b0ada0c5431b83c111564fa44b385550c2e0cd200ad0bf23664eac3b5856d0d9e0c5401b809b0f3a0da431b801b007e10246d683e3023e0f04220813b02fe0e9400a816482ff42fc367864f062a10320b2c70101a104ee24f833111b6065c4878fe910863f5208fd0bf236600dc04d876b0f3a0da46d683e30222047c43c84fc8223136424380dba7561dac2b686cf00361364301801509c100fe00d80550082538c01f849b115617140b284da807f04ec1ed8186806f30ec01f863b01b6072401b8607285a266c38080c281f709941464037807e18ec04d83e501b600dc07d8063039218ac08881a508120a0c02087da822300fc31d809b01b600dc07d81c901064c7400d86370a4e36b40bf40fb83921dbc31b805d264221e402080c3081236b468989890d7629fa01bc09b03920f9401b805d04fe09cc990820713120104204403781360f9407780db010618ec01f811101f640e4b1a863714060edc1158f7305d600dc1c682b904d103ee31b8a03076e08ac07d403791ae0cb401b86370c1e280c1db822b071a1abc14b81cc82230f940778637133624a201fc233039230ec1f28637007e)) (q (ReplayFast.packedGroup 6 0x4c11c401b80361a6a0c1c01303050a4600982ac84df006c13740af802602ba145c013084509fe009829084ef004c222427580260a9a136c013064109a6009850884bb004ca6b425b803613c212bc0130a65093e00988f6849b004c47641cf8036073a125c0130df908fe00983288467004c27e423180260fb2097c01b025d08be00d88468457004c2734225802629ba04bc013012d086600d89e28417004c50941fb80262ec20f8c01309d1079e009931c82cf006c0b341d9802626520e6c01b0f1906f600d86b88373006c34341b78026587a0d6c01b0c2906a600d84b8834b004c5234197802629320c3c013148505fe0098a4482fb004c5144177802628d20b4c0131479057e0098a3682bb004c52f415b802629420acc01314d1053e0098a2a8263004c51c411f8026287208bc013149d04160098a5881d7004c52440e7802628ba06bc013143d03460098a708193004c52d40b180262972056c00700160884012409b82061b42046c597020605da041c0031642289c53b823b161901be07382d680b7318416a82e280a752a40d48381071a4182021c04305ba004ca57932100b24dfc9818513015a22b402993a100b605f4119405b80de138a029d37f00260b7404d8043264202b49818515274255449bf944900b6004c041869f00a60b74307808d0d4a5bf4b7882b31fe64f1c019800b0f6a249c4fc833a811b4c8402c814105f2004c04183111c8e3fcc210808d191e1efc28b87b504d902b602193030a2a4e84aa894490026020c0298c9f0c0e072405687d700420acc15e859a815b4dfc16e8013013701bc1fa405380aa010c0294073820601cc020897e80e75cec3be807300d2278407b89730b4a005404d8287081e101204dc77d00e601a407b85692eba2784b9d897308a638e40b48dba80d303dcb9d845108920be42b484531ece1df42d283e501360e7c03483ef11ba45e4202409b8b4a18e418885a91c92050441981510bee0c7c1a5828c80e75cec5f7808880cf004c469400780ce3c2400394811e2d001e7488007078e3c4a003c0671e1201cc0058e911e220efc786810b00123c2c78780072e723c62033ce9101623a4405681d31e22019c04d8ebb083210cc2188f0f0066093c78c40679df201cc0058f110d5e0d5cb4a8e9100720bcc402884f08f613d403386cf198d019e2708e910e26019a05ac047056d026e0ef809b0cb61bc4251409b83be3a44039809b01622eb204dce91013602b61e18f12813701cc74883571e225a541dc83a3078a3c3478786331e2d01ce03995851e1101ce74881031e320d5c31d80731d76004c0648ef9016a026c1dc80ac81933a44058c44900cd02b61f883d71e1902ae00989772b89026e7848f1101c6302a039c63b27b6004c0398f7d109101be12f84f680a74dcc990402b860e0c2404f40298ab204c2010c013004200a41f28a5118fe04ec0318ab50142220c3c987a717fa3204264810702f100a60f880210c6e004c029802914a2321c09d80a5061e197c0158c8d0ece0324460935118da32140ac86e109522c7c1cd85748057014c01080a5061e322c009811714a100a6010801314a204ec643839919162ff40148c8308ee19ac640402980422e7c0298bfd0732026c6368c8b0cbe004c528813b190e02ac3388161190a1b84014811f191900a60108161190a1b840ae815b029e1a845fe8b3903c2004c528813b1346267c3b384110c56251424b81f303b200a4297802b014612a4978840106e22c7c03780ad10be216c1d087cb0fd2089418c857f05460a849df40ab851a031c1b4409b8c6e032404d40538042321c55a80530be22184058865f015502c634b830f0a4902ae75881b880a7008455a8013190e29440508345032602c45eb80530cbe5142029c287073100860af80eb05f2004c18780210ede014c5158a1b14ce29140db80d114d213340558a5e81a3034452f8a610cd6061a029c02107ca1dbc075830f02be0be40dd805301a206f43ae88f1034903460e4825d27cd014e01081c90ede014c252850680a7057c01080eb05f206ec19e87fb00260f941878797034a1d740cb80530cd21fd443787f7113a07243b793b5080e15e411980d104ba0a1c0d680d701422b02029c27715490086075830f00a6004c5318cdf00420414670402181d60c3c0298c1519861d9c029815f0026298c66f80eb05f22b1c32f85290042333466a86a10dce10e42ff81cd1971057e07582f900a618dc009830f00c6337c60a8a63037639ac3fd87f102be17fc0bf8ce10ece032463c8cc30a52333435084390dce33542578257178d05fe031830f19be004c53186f7020b0414661415f80c60da2075c0a502fe1a94061875d0416014c0099343293e08640f98299037639ac3f993630fd207ec56380eb197202cca1d88f903cd03ae0dd85ff014203ac0c9815f19c21d9c369843918f21b5448341fb87ca07ea0f3c1e71765086e000920282ff082c0298525024e05fc66f4219824e05fc531420b8d2e030c35081fb07ca10f20fdc12706d205fe0e480370295014e02980a502fd014e18781f1265622dc252805309ea18dc00981fb041659943b384390dce1a72105c7670c56006c09381c107e64c7404184210c6a148498b41fb83e222dc25280530c6e1a3a0bfc1f1265622dc25280530c6e1a3c29584a50ece) (q (ReplayFast.packedGroup 6 0x1a4052408b811e22b2013c08b030e01ac55181b517fa012c60680271812174c050808c8117089c0358aa3004e30245fe85850135009e045802707ca2ffa013c1870116018c55181b517fa07243b78027181a0f4431580a1099a06643c8879310a21e9c40f829d28aa2fe4600933d2a720d642ed83cb17160e6c143973d29420464228812c811701ac5518c07004e30345fe808b29d9009e013806b15462ff460381870096089c239883b011721842f88187011638c2013c637030e018c5518bfd180202840258359044e0f942388bff004e02ccb9c83d30f12301204dcbfd030e02846008471004e56147dd408da9be2c3a045c075161d01ae03c80a480cf0be419e87fb0f5613240bc810702ee0be426484a680cb3fac1d8404b807a1d94025827502cd012e01e806713f61b943718275110e07240848fe3045e1dc426984e317de019404690e10df21c7cab984eb0f7900f6081809b2e4200f40b181ee807b19b404d87650e36012c0b186770cf21ba437381a900d63bfc97f801108260dcc3b8817f0cda012c28686790eca19dc04d866d007a012c08f810b2cea03e2035c66d0096058c3b884d30a1a06f43b286e927560c3c317811f00d64e9433c81a9021a034c07f808a80d7012c0b1809b00d61d94b90866d022e04f418787712cca1c6c08e86e90dce134c11c8171018e03b20b8c16301365c840f7411da6e61434103404b8cf24c0c023804b0022022e04d808b0eca072c08e871a82c719e41ae809b02a718dc197411f80c2026cb3295630206045c341813f00c2026c045807d023b340c19883c0822f018404d86770cf21a3c0f4409b8cee19e43b287130e12026c1028173112610e434186930d2a0a8461d803727ae55442348335033d026e38484e3037a13ccb9c876508721a540578683112619dc33c85df013605245d6801d0d0a05c42f7409b8e12138c0de86790eca10e40e686930d06224c1c1809b27ae36b41f1829f09a502be08f870100be5a5204dc7650c7e46848d9819081170474057867901361d94045843903961a4c27986831126054c33b806b05fa06b42528117057643ac0b18bbe835b1a5417e91c90d4a03c49e593730032463c8e3811f046a2bbc8e2411f84f61c0208ec09b0396077208bc5f9260502be04d81cb0eca1c6c3b2806b0136054c04580af099e12940e58683112600642ba839b0df21edc0c782fb1882045c62e8ab11886524c3e940af81361d9404584390d2a1a4c279868311265c840e480191902105417e90308117018404d87652d3619dc33c808b040a039408e811f035a02bc45d823e835b0184b908019099e1d242ba411f8cee19e410280e5035a01ac08f8ab7159e08ac0dd876106865dfc3fd882f077e51620b8c89308721edc11e81cc82a730040d2809b0eca054c3368c272d3639ca0a9c153184a133cb904153980206940358aa708fa054c1f28327073a30720a9c06b154e054c23e8c01034a0394a3587fb0f565514035832681371c2404d81712e42309a0b8c09b180201ac55386e7184a06942568e72813701ac04d81710fde1b9c0ea844d192a2ae447e8ab683ab01ac04d87e90fe605c406b87d5125a0cf20b8c7092e41026e37386e90daa01ac0ea8171013507566378c9303aa4d041e78c4683ab1874a738ad082e31ba4187957f05f21c24b9086e700d6198c0ea8c5f184e33cc63d8ad3053605c416741d585f21b9c03591b5116d026e39c8765013506fe0129014833306d40fa41918cf209ba09dc1bb02750616187846083030c2cbc4417f8e0e26ca078c0f108bd059e3368ed682c319b445e41518b32392208cc43704ba1f1a062c05500863caa05ec05503c501e6366806980aa07549d2805500d207540b0867503820c3c0c8876b0302031405e8275094a018c021862b05f21d2c0fc81b111ba3c12034c119018a129402a80630cda07040ea92a5284a19d446a816100f601b4021805f06920c4498c816700f24dec0a892950a1a23740bf8069030905fe5c6865f02fe4bc460a418580aa34f411382410b16002a03cc1c11e3615cc1be851d00f1059e85a95d90ae60bda08cc06306d217fc062805503aa19d408c83e30b7e06142e741658c7a146207ac61f1b25035e0ec81bf01ae09a2033c637089209da030c66d00c2072c31b844900ce1304a98406780c218dc2d2406180ce072c07a844902ca010c96786f103961124367822702ca18dc03080db17fa030c0bf81bb00da59743fb87fb0f961e5c9c18c0f21c207ccbb88b1080c311240b2866d2902018481884fb087625fa030c1cb08921b3c0b2866d01ea079c43481c904aa5004093806100ba051c020816682cb06640e5844901ea4b3c0b2419984c606620e5c2a7039619b2153c67f020619b422490af0eda0bc207ac66d05620a9c07a82b30a3a11240e482ac85630a9c07a82af0c6e134c14584e2855b4f5c9d1841c81eb03c407a844927da19b2154c9d91c96403a153c66d08920a9c0ed81270706051a153c1c90cd90a9668b86ab1acd0a8e31b8d24854302f405d4299804a43320eec7650e35073e132877080ff2ca40e784b700fe0f1415f81dc839f3e647b182bf1eed035e0dd80d6807b59940e7403b807a116401d42979b7e26fa14ac0210621020e00092c08027004c0414293802610b2011c0130045029e00980a68473) (ReplayFast.packedGroup 6 0x3bc006825127721be437983e52b1600e401f84a50c6e18ec4b3821712ba155c60c8d4f052a1c5406285e8807f00e4077800d04a24ee437c86f307ca562c31d896702ca085c4ae8557285e30646a7829503d61a543488011278e135a01cc22901de0f94b4f800d2b16094431d80370aae353a01bc63b0452003431b824901de562c1f2801b014613b200dc17d116e039a00ac0bb001b18dc307806d03ce010c046801b0082011402e8015001a047481a91ef03ca0a1408f90190a1658f401c83c523d204b44a48021042218f439e400d80ba00dc01f8015011a006c022800d0086079c0618059016e2e945a082870c7a18ec05740b780da02dc5d4815f03e2030205bc06d050e18f431d80af03f605f4060809e815f18dc30b9295025602bc1668f72815f18dc2858eed043e235a02cc06d011a017401b8015007e030c057802b044e0c3423980590ec6035c28088610be20a1c13e868b1c6229d2057c05d007e00dc0158227061a2c6a038c2c902390176046801b008a18dc03885cb00863bec45580af06d20be4006863b076e02dc1c3838d00ba0f7c45680b90922122c0b2857315de0e3451690a50b1608948c540b9811a006c022863700e202bc1b483df115a22ac2ff800d03ce01f426e816d0da6206c5778310816f023400d80450c6e01c431d83b7008618f40208d111ee63bec057836905f25a7c01082150ade0a542ff814105f2023431b810f072e0a5c15f8f7e80e302bc1b483db115a023400d800d008618f403882db13fe00a2057c13905f2023400d8045001a010c0f386370ede0f949f184a50c7602dc08480ef075a121c22d80af01e902de046801b008a021631b857480bb18dc05c401b8c76006a02cc09f04961e6c29f8af68037021401f932100360da405b85ff12fe4c1c02c88cb0df201740ab80c280bb18f403e9031004226e4b9e4059a6420164021805d0051021600d83692642016405b805d008622b401480719eb2232a014c63704ca08ca00dd3072642016402e897f008618dc3b7803707060724315801b06b600a415a8070803700dc00d828d26420164456876f0c56010c31b8265010a26aa00dd32100b200dc456805d00fa0a1c332838502ca006c042c6bd02ae0a5200dc2872642016401b88ad00ba01f4332838502ca0f943b793e31d1a0724983897f008618dc2ac801b0916071404282b51695006e9908059115a017403e82912d66090c0e6801a816f17fc24d40ab800e088400540959d0e0efc760407381d207246cc96ce80cf18dc1c4810b251d017e46e89e1016e0b9402f937b01fa1bcc0b280aa80bf23744f080b7061e04e40a089c7262e30ec138809500c6017c044870100cd017e039805f06f2196400540e1826a099205bc07d13c20c440c58f1b02aa0acc32e80950a2a148c10c816506d902ae3b88e3709a5025646e89e1012a02ac04a8e1b0096138403c89e08157012c25280ab27be1eb418781c1016d02ae25284a1061e13fa04ac421138d015e130801c8073247c01c809500c204c201cc0570c6200e47b58fa90a6a0d5c1898f811c9a2bb42af81e50f721eec12687750ef204c42c886510c1e02ac7cf405780723dac7d485350de23eac07083131f02157c098814b1c9a015cad3414b8de23eac12888ef04ce175cac5820f1f3d04c61ab91ee81c31bc41ab809523dd015e01c8f6b2b1603bc7cf83d100ae21942eb860910250256098809512ce09cc0fb82512b563eac07086f9004218f43798b9282633dac1998f9f1f5218c40308fab01c2183c010863d03421ebc00381e70a161cf2070c5c70f5e1d7c27a80db00723dac7d4853506663e7c07091c902620d4c7d183a3089610642c38474826347241528fad0d9e45ba01cc0391bf104b65089202823f0dbc00340138cda18dc009411d823a470a009c01312e5047661d8006822b1a9c72e884d02dd03fe79b8e99077e3d32074c38300ca03fc08a96c501d1045e0008fbb16560ef495340e9889203b424088ab022e03a41ba41178a0604dc20f8117111a022208bc569069e0df208ac065026e03fc1c196c5021211240e48119022e08c41e0811507ae0e3c1c4818d249e0f1c7e04119ae42139418b8542822f1394b8b80f8821b2d5c53d8aad167104260e4872f0b7e03e49f140ffad8a019409b81c900c6112417c8575065e189425280f52ece03e667b819b2e8e06ca07ad17904ca03641278131094e2e7a033c4490aea0cbc312917904ca036412781d1175e019c5cf40d3ae421db4b78826b111902ce044978880cb0e0c00996c50175004e0e483830fd6138c454806301661db404d801312fa00f42d986cf1b16003c03283e2802707241c188a901661db404d81db01e25c8400c814b024a1fac031886b09be004cbc4865701b60834b9e8eb3029e2d5c53d823b1665004e059876d0026148c28a810304b5004e0e483830fd6018c059972109be21ac454876d03b603c400c814b024a24149e58d8b06d61d34b9e8efd00c2004c0d181af1db902ceb6281c907061fac03081db1152018c059876912fa16cc435800f01a6172c6c991ef1ee608744c896a481a71ecc61b83b0816707241c1814b024a01840ed88a90166034c29c957301db03d41db40d380c2060475282ff0ba60c0a059c38300c2076c62c818e814b0a2c269409b882a15a42b886d0811b)))) (q (q (ReplayFast.packedGroup 6 0xcb402982c5032e028455740d988c60f52067c2ab0252033a068c0d519c2323406c80db030a034462d40db991a03642148ce681b332340ac80c508161fec3cb80d901aa33840318acd01d2245471840d981b60364072c0890015036e06c8ce710b2031206ccc8d02b20be406a8ce100c62b340da9721094a129a06ac4f5002903461808b56819f41dc16b40cd8956000a000c001039d032e000837e814b000405240c58002036a060c00105250136000804c817b000411c40bb8002060a05cc00101c902de000828a8007000400140b3800205aa057c0011ec902b60008416814f000441b40a3800217d204bc00115e1025600095968127000418e408f8002025a046c0012115022e000836c810b000449c407380023df2034c0011555019e0008bf280bb00040824059800203aa022c001157901060008cae807f000465340398002034201bc001187900b60008ca0804300042714019800232c200bc0010e26005c00c8015099e1be40678283004209fa011c00109a5008600b870f007a075a00cc00100321d7a00dc0010ee1006601e8c21002e16ac38787090e86141407c82ed2159005e00083d90e92133c0f7401580021d7a006c279025d002672582c7222d001609f805e8003005cb9c8037004218ec0048637001a006400083c9076e00b41a84001801a006405e80050002005401b863b0159005631d80090c6e4fec010801505f2027c00d86a71d41000600a800d0042006405e8005006e18ec0048637007e00e414a839300023eec76d83ef004500e601f801500320c44002800d006e008431d80090c6e391c01c80012592444c76d82e1237e0b0417a4039802a008400c8038807f00540068021003202f4002863b05f2006c7dd803987260a5200cc005001a005401b80210c760be400486370072006408b800707262c4c01b8009044206fa01cc63b002a0be40048637079203b45894005801a005401b863b001218dc3b793e301d236640e48da9028a404400c81230d220edc1a88d111ee6364c0768ff3000900de9d08016804318dc01080090b95008631d801505f2002431b93a1010600dc0068021044200e403d801b1f6d00e631b80090c760f949d0882b0c1e00dc041800d004206840398fd325120efc93f40378c6e1252016c6a7013d00a60328148802b00340048637002a47bc003958527425b14b9c91c903fe40d408d82810435005600a8029001a0024ac28037044600e4357802c80735ce431b8f7b0d9e12f201bd3a12b0a003400486372e7200048898923067100a60048637001a364cac293fb00421abc9d08029124600b6340809e805318dc04a8eca804318dc07f4017810a002631d8009001a00a400b80bb005a001a00bc009001a02ec00b800907ca0084114969f0cc2030a010d3a10012003400e8eb3050e008447f4029801200340e9801707ca00a459380388053002401b801727420f9400686372d8a5ce44f0871d1552215c0144039802e00dc1f2973902c100de00480148053005c1f2822907ae04cc006828903f608a4053934501422a02004c037002e0f9401482f900d203640048dd3171a2ecc4298b9e801300240148017006e0f94034800d007203643078aeb02be2e940f884c3009601d406a403981b200e44f6804b179500e606c94a3000e2bdc03a8168805300241878029050e18dc01c93a104ca1be427f8fd88073054c014c0090096005c1f2806909c100261888017004201a41eb863b007200a41f282f9001a18dc2768e470012446c17a802d007e0f1c52b403f807e162c1128467041100feb9c96c51d5d00b61c98389005a019a004c029002e0f5c006863b019613b401c80370c6e43bc1e392852e720024b6283550c1a221483a8ead1262417a01cc01707ae00340598294805318ec00b800d07ae4e84bc48294802f0da40068039007e00a40ed801680530da43b785bb06be0eba00bc01700720da407787390ede00340e4806502864f942bb8028807f00e400a401b8452006c0fd80a107f500e60778039007e1804141819d03560da4074800d028900fe00b80ef0c6e03ea01cc0390bfa005c01b8637007e0c4497386a50ed601040498e1f091e12649b387732e421c542a1873d01b21f7c74f404180820ff40e48368808300e41468279066e22b401f83110ed61a9497385fd002e00dc0b287770b7622cc99e80cd0dd606e4019861103125c8474f80d9069a2aa201fc039051a09e400b803705d20b84101830f007e03640b280cd2d860ecc2498363066e00cc0e481c71e360d34277403fa6ce07041b14039802e03bc4bd401786460a1c00b808f036e577c1d7401786d200e400b83af0a264dc41d586ef0a460c8c143803f27420be41cd876f1b525d440e48d9927c625f42dd978b0d2e0464020401780720c8c143803f27420be41cd800f002e024caa793d126060cdc288851506d20dec034876f1b5207246cc93e32f121b2434b80418a9212940ae8b4b07762b0409d84a6807f518c28983af1786022a01cc00d120500de01b863722f200dc12886370aae4dfc98581ed03d6144c00783af07ae0f6c3a78021140208ca01bc03f007203bc12883e52b1623bc31d8967006e0034128806903a2082c12b978903c24e840654037801a26847598037162500fe0068251007d00e61288039001a00fe17c801c8073) (q (ReplayFast.packedGroup 6 0x4b443e088070106005400781c9003e2624004963500b600a40574009804e01b40ef8e4b0012011408e8071078a1342041c36f004e077c36790af002a07243b69039003e172415982ba80eb0dbc00d802300ea077c030850d08d101d603a801b0046077c03e8085061e020c11b82ae810b009c09f81df00be01d403e801b0046077c22495d9139630fc33f4083803611241324075804e01d4081801b004604fc22481df0a1a077c2c9821500c501d609f807383be017a031c063006501ae011850d0035018e15f911c80bb0cf4ae080ba802f099c00b4053804e23740c581b0808b0aa48e44041809a00a201fc07304be024414140398112022cb7e8684806f03a400a402d800e0e4c0054029802600a400a80630112002c00784ab015a021404b80391cda132c706402980d6039200cc043010d004e00a8013001e006401680370b1201d4058844d0052022406484711a5500a600c800f005a004c01b807501621134036876d009a00a4011403780c600b40368019001e056c0688ab5190200dc3b6804d00520b645eb4029839203a401480210ba63664a4784490c1602f201bc00f01a232040318ab50996056c00c8037191500b60098019005a162400780d10ba6056c3a9803f027641f463f80b3173e15e464084c700c62ad40508e3105b208ec3c9879717ae31b440f886f111208dc1e6861b07361ca439f81950df500b600c800f0082056c06880450059010600c803f0082003c1ac805300ba011464d405d807e01041ac844c80a700fc020835900c62ada01fc0930032003c031803f02b6034455a80458ba616b201fc04500a600fc02e897308920d5c0498089076e094c010405dac26018c049808906b23fbc55b80a10899014e1c1804581d2024c0448f4b039254f4b09404183920104074876d007e006400780132b0a5ce401084890d9e40242248023018e10dc6b88f431e7e3aac7a38f450b1210d404a404181d200fc00c800f0026008c0208f250b1203440e496e5190215f41a38353008a174c79340458892015c81c8d850041010601f80e902060d1c0d3403f8026010c01f876d009a061407b8041027e4eac39e83fe808306143b681c90086004c02284490081011602693ab07fe10242bb404180fa06140078053009a5c843b68041137258d48044041804e010c0078013101e5e2cbbd93d707fe04e40e48043003203e42e98d411ee500fe04980e4805b018c55a40198032031405c8359010600fc02e806305560114026802d0142118c7e34019801e006405c84c7018a0d6402e801300ea010404987510cce11c43858815103220fc45084470152550408082f912e600b2041c0b908fa003c031849d001e0064258847d018a010404984710112018c00795b48027004c0418b468027000c59c808d0d4a024c04780a50b8e004c59f806314f22cf43ac86670996550444d88a110de21c4a8986fa802702942248012814b023c001808d0d4a024c04485d300c607ec7fc408f9682000c04686a501262ce4239817d1b8a1ac2046c0d5011a2cfc04f8b41030a2c8c34681212e4212940078b4702fa05d453c81b5000602cc57580a501d202842e9838b0c9a2cc411b80b7011e07cc1cd83cd104220943f3879905be265c71840a5967205f40018b3b01b20302046c09f0d2a04a43258bef011a2d040e48185009a1174013818b16720aac06980cf008601f40528f67216a34f2046c08d167211b459e408d813e192c1b38bef0d2a05f4001808d107a2104413885f1a5e5bec59d8b4126aa1db40e497211672117420f80a52a79023604f8bef07f203540ba8b4114f2003c5a3802708862cf2043c50d0045020e007801480d71a940664069857a009a033d2cf004d016616280328013002486489f3240901464f08026806f009c47e85d311623cca013c027002a00dc0078b2100b200dc028806b155a29da02cc003006f019c062803700a206ec00a80632e42016403484a50602129a01bc05100ea005400780370376089c1f587050326018c23c806880cf019c044808d0015019e028806708161fe44388015001e018c0298051155a174cb388aa480cf014400a800f0602018c0c28053155a2a8202cc015030a019a028c015004e0164007819700a20ea40d24065a756040c1b5405180c609b200fc011003e0b0c0328146801f03a4007401783fa0144324400fa7ce01842828023002e30eca47953d274a1da401097390c16003c38b40178046012c9f384cf0a0a1da4010860b018e249400b81492a7a051409380bf009602243b493e70a0a0e5c0d88083012e021a041c0b900c2089c6118c110b0a11ac2728082802f008c9f38505099e1da40108925018e182c025806100860dbc00b809d06b606c49d48227184602e4608858508d63bda007d3e70a0a00841ae93070a22003c3a38fec802f005c030857481b7002c0658032819b162c06640bd886e41c2038c11d0a7640d403894288167094400d40ad81a202b42c580b280a7034402980bd00420296026836f0e02079c03e97210eda061403183dd25ce46cc1ef8439115a1244052816c817b014c0e4804d2e42061406880cf01d200840a28125004602f4ab99694817b182cbc4871f2e1e150c05e850a819f04a40698d9880a700a4031807d12b61db40e4807d019e026c021804d00c6034407b903111ae) (ReplayFast.packedGroup 5 0x12c00f80128007009c01282f909ea003c0e480d10016001c019802d014e004c011801b0196099c1879721094a4e94a478145002e000c45a86632ef60a3c1738ddb166500b6000800f01a20314015c5d321b5009600093a10049008600080a32211007e000805d0fee1f8c06885e921c622dc337963b158d0076059805a802f1e841954003806600bc815840315fa323c179811510023efc72f917a8003005c22480010006077c02b802300ce19b4007854d06361124151802100de1cfa00bc017000600dc0a440178036009c00b80010006077c00f8735000e084c0438834802f009c00b87350056015400081df005a005c39a958503be05340018e710002094496887c1100e1c64003898d25a639744014017803600740ef80030046143400b8006803b009c015942b00aa00040ef801d005b092c969401d805650ac000800303be09440038087131a007441a402b80561cd401680268057006c01181df005500b600092248057143401540178016000c7388449005a00c400b8394806300b422486c5006a3e0c1e2913a805b000cb4a4017802e160a015c0270002077c7708fb300560e4c01680b30d8900b600080628057000c003401d800600b4177888e8003007432a80011dce00f43ee401d800256140ef801d0892008c00d850d00921124013800303be00cc10089c7000e002ca8d82cb005a0964362913c803b077c000804900a10006059802b0002006c011806103be1432000c01d00c2009c08181df006200e403b80008073000c0ef80330596273a018c0030bb900ae00e8089003a008c018802b0fb20262015c01d004600c418781030006022c01c817b01c600aa018c01b004e040c00181df00ca4e8c0a894f11c590076059801d003500ae01381df00a641746b0401d803a007e00180aa803b077c00e8449211a000c00f831103161a94003800b2d2a00c44478621213e013c2ad820d048a00aa00fc02303be0074224908d05c20c3c014809f003e1954022813d01c1011601380230056389402c401f804e077c224908d004600ac3358e25008a49f41e28828803b000c00e802303be007c030806d048e57ba036c00303be2eb4088405b8c260372015c00303be001cb3a905d0055016601988f5020e4834213922c808b000c938927b1e520fdc8a440358006044a015c88f2259007e001802700b2001c8e1800b0722077c5d685ae801300ac0094003803630ec1c180750012007c014814f00060be403c8b13001e043200fc1df00ea0184004822900fa04e40a08027061e007cb1a807f04ca18942ba401f80e6009a004c1df006a0944030802700ea10246d6836f211a))) (q (ReplayFast.packedGroup 4 0x5242bb80f1003a1afc2f3400b800a001c00180270002004c0e9804b01be0c1c00c40078006000400a876d039201bc04d804d004a03dc00f4005804e000c03e800100ca0e0c20480210101000e014800101860062000c4490006040c013800100860012000c449000600049ed948f00450006224800301120c3c0138103011656140258d5f00021a140038719071e031406885d30019000618780272b0a112446e800102f6007a000c8dd000200ec352830f031602e400b800d001e002c32085d307d1008e01f8022800300040e140258002235a010d4f10045007e0009330803b22540114019800242ea00bc00121a5003e00090dc801b000486d400b80020a62001c0270006010c03e813f001600a4026830f00be58d4217400b801a012c006800f0006008c00d813f0282010c01382f90622008402f80190016195409a8ceb0841002e188800f1066002a006c00101a2000c06280430055002e000842121a9000e03d8001000604dc09e800b00821354bc4804701e5002e001802705f203a40058003027a009c1d38101002e0074a168047016a21ac0118311013a003200ec00305f2031407480d7003a008c188802108423c6c712806b1065005e00082f92b320b443f180130fee0172001c0252d2a009c17c80030026036c025801e8017) (q (ReplayFast.packedGroup 1 0x14004804b00260c1cb4a80df030a08b2002c54b0206022c04893d127b6168c03480110565000e00080270006001c002800b0eda072423080652746) (ReplayFast.packedGroup 0 0x1b0006000400282632742063a002c003008600040e980272742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34104 : (runProg 6 (evenMask 217) (s34104,get4 s34104 0) p34104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h70 h76 h84 h88 h90 h94 h96 h100 h102 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34104 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z7040,(R u1 Z5 1)⟩,⟨Z960,Z4692,Z7683,Z960⟩,⟨Z2090,(R (R (R Z5535 u90 90) u96 96) u106 106),Z2090,Z2090⟩,⟨(R u127 Z2841 127),Z6482,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z172 76),Z3827,Z7172,(R u76 Z172 76)⟩,⟨Z1171,(R Z5069 u84 84),(R Z7782 u108 108),Z1171⟩,⟨Z2316,(R (R (R Z5710 u96 96) u100 100) u106 106),Z2316,Z2316⟩,⟨(R (R Z3015 u90 90) u106 106),Z6710,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z459,Z4186,Z7279,Z459⟩,⟨Z1399,(R (R Z5211 u84 84) u96 96),Z1399,Z1399⟩,⟨(R Z2479 u40 40),(R Z5851 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3201 u30 30),Z6825,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4448,Z7458,(R (R Z718 u70 70) u94 94)⟩,⟨Z1820,(R Z5310 u84 84),Z1820,Z1820⟩,⟨Z2661,Z6148,Z2661,Z2661⟩,⟨Z3328,(R Z6920 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,Z7095,(R u65 Z29 65)⟩,⟨Z986,Z4765,(R (R Z7706 u30 30) u94 94),Z986⟩,⟨Z2142,(R Z5564 u90 90),Z2142,Z2142⟩,⟨Z2886,(R (R Z6522 u30 30) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u38 Z262 38),Z3862,Z7193,(R u38 Z262 38)⟩,⟨Z1241,(R Z5102 u90 90),(R Z7811 u108 108),Z1241⟩,⟨Z2345,(R Z5740 u96 96),Z2345,Z2345⟩,⟨(R u127 Z3063 127),(R Z6730 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4242 u84 84),Z7330,(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5234 u84 84) u90 90),Z1492,Z1492⟩,⟨(R u113 Z2533 113),(R (R Z5986 u30 30) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3232 63),(R Z6843 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4514 u96 96) u100 100),Z7588,(R u79 Z746 79)⟩,⟨(R u38 Z1879 38),(R (R Z5366 u96 96) u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6200,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3418,(R Z6974 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R (R Z7120 u30 30) u94 94),(R u65 Z63 65)⟩,⟨Z1063,(R Z4806 u106 106),(R (R Z7728 u30 30) u94 94),Z1063⟩,⟨Z2158,(R Z5591 u106 106),Z2158,Z2158⟩,⟨(R u49 Z2920 49),(R Z6582 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3986,Z7230,(R u79 Z341 79)⟩,⟨Z1297,(R (R Z5150 u100 100) u106 106),(R Z7846 u108 108),Z1297⟩,⟨(R u38 Z2362 38),(R (R Z5769 u100 100) u106 106),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3108,Z6756,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z608 76),Z4298,Z7354,(R u76 Z608 76)⟩,⟨(R Z1629 u30 30),(R (R Z5264 u84 84) u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2550 49),Z6028,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3257 127),Z6870,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4561 u100 100) u106 106),Z7631,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1941 38),(R Z5401 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2744 113),Z6256,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,(R Z6992 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,Z7142,(R u65 Z126 65)⟩,⟨(R u88 Z1106 88),(R Z4862 u100 100),Z7747,(R u88 Z1106 88)⟩,⟨Z2243,(R Z5636 u106 106),Z2243,Z2243⟩,⟨Z2961,Z6662,Z2961,Z2961⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4130,Z7249,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5785 u100 100),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3140 63),Z6783,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4358,(R Z7390 u108 108),(R u79 Z648 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5292 u84 84) u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2609 49),(R Z6090 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3273 63),(R (R Z6896 u70 70) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z875,(R Z4652 u106 106),Z7651,Z875⟩,⟨(R u104 Z2013 104),(R Z5469 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2788,(R (R Z6408 u30 30) u94 94),Z2788,Z2788⟩,⟨Z3559,(R Z7013 u70 70),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,Z7044,(R u1 Z16 1)⟩,⟨(R Z965 u84 84),Z4710,(R (R Z7689 u30 30) u94 94),(R Z965 u84 84)⟩,⟨Z2107,(R (R Z5539 u90 90) u96 96),Z2107,Z2107⟩,⟨(R u127 Z2850 127),Z6492,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3831,(R (R Z7177 u30 30) u94 94),(R u1 Z211 1)⟩,⟨(R u88 Z1218 88),Z5073,(R Z7789 u108 108),(R u88 Z1218 88)⟩,⟨Z2327,(R (R Z5714 u96 96) u100 100),Z2327,Z2327⟩,⟨(R u63 Z3024 63),(R Z6715 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4198 u84 84) u90 90),(R Z7284 u108 108),(R Z480 u12 12)⟩,⟨Z1407,(R Z5220 u84 84),Z1407,Z1407⟩,⟨(R u49 Z2509 49),Z5869,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3209,(R (R Z6829 u30 30) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4458,(R Z7480 u108 108),(R (R Z722 u70 70) u94 94)⟩,⟨Z1827,(R Z5327 u90 90),Z1827,Z1827⟩,⟨Z2666,Z6162,Z2666,Z2666⟩,⟨Z3359,(R Z6929 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7099,(R u65 Z34 65)⟩,⟨(R Z995 u24 24),(R (R Z4773 u84 84) u96 96),(R (R Z7710 u30 30) u94 94),(R Z995 u24 24)⟩,⟨Z2146,(R (R Z5569 u90 90) u106 106),Z2146,Z2146⟩,⟨(R u88 Z2892 88),Z6534,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z268,Z3868,(R (R Z7216 u30 30) u94 94),Z268⟩,⟨Z1261,(R Z5111 u90 90),Z7816,Z1261⟩,⟨(R u38 Z2350 38),(R Z5747 u96 96),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3086,Z6738,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4258 u90 90),Z7340,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1496 u94 94),(R Z5241 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),Z5994,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3238 63),Z6847,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4524 u96 96),(R Z7607 u108 108),(R u79 Z750 79)⟩,⟨Z1913,(R Z5371 u96 96),Z1913,Z1913⟩,⟨Z2700,Z6212,Z2700,Z2700⟩,⟨Z3455,(R Z6979 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R (R Z7125 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z1071,(R Z4823 u90 90),(R (R Z7732 u30 30) u94 94),Z1071⟩,⟨Z2189,(R Z5602 u96 96),Z2189,Z2189⟩,⟨(R u49 Z2929 49),Z6598,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z349,(R Z4010 u100 100),Z7236,Z349⟩,⟨Z1304,(R Z5154 u100 100),Z7852,Z1304⟩,⟨(R u38 Z2366 38),(R (R Z5773 u100 100) u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3118 u108 108),Z6761,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4314 u90 90),Z7361,(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5269 u84 84) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6040 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3261 127),(R Z6874 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4573 u100 100),(R (R (R Z7638 u30 30) u94 94) u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5413,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2755,Z6292,Z2755,Z2755⟩,⟨Z3506,(R Z6997 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,Z7150,(R u65 Z130 65)⟩,⟨Z1141,(R Z4867 u100 100),Z7758,Z1141⟩,⟨Z2248,Z5650,Z2248,Z2248⟩,⟨Z2978,(R Z6676 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),(R Z4146 u96 96),Z7254,(R u1 Z426 1)⟩,⟨Z1376,(R Z5196 u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5819 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z6807 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4378 u90 90) u96 96),(R (R Z7412 u30 30) u94 94),(R u79 Z659 79)⟩,⟨Z1770,(R (R Z5296 u84 84) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2623 113),Z6102,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R Z6901 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z889,(R Z4658 u106 106),Z7658,Z889⟩,⟨(R u104 Z2066 104),(R Z5491 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2801,Z6420,Z2801,Z2801⟩,⟨Z3589,(R Z7023 u70 70),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7050,(R u65 Z21 65)⟩,⟨Z972,Z4732,(R (R Z7694 u30 30) u94 94),Z972⟩,⟨(R Z2133 u106 106),(R (R (R Z5544 u90 90) u100 100) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2860,(R (R Z6500 u30 30) u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z3848,(R Z7183 u108 108),(R u65 Z237 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5081 u106 106),Z7795,(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2331,(R (R Z5732 u96 96) u106 106),Z2331,Z2331⟩,⟨(R u127 Z3045 127),(R (R (R Z6720 u30 30) u70 70) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z484,(R (R Z4210 u84 84) u96 96),Z7288,Z484⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5225 u84 84) u90 90) u100 100),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2525 113),(R Z5956 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,(R (R (R Z6834 u30 30) u94 94) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z731 15),Z4482,Z7576,(R u15 Z731 15)⟩,⟨Z1834,(R (R Z5333 u90 90) u106 106),Z1834,Z1834⟩,⟨Z2670,Z6182,Z2670,Z2670⟩,⟨Z3392,(R Z6937 u70 70),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,Z7104,(R u1 Z38 1)⟩,⟨Z1037,(R Z4781 u84 84),(R (R Z7720 u30 30) u94 94),Z1037⟩,⟨Z2150,(R Z5575 u90 90),Z2150,Z2150⟩,⟨(R u88 Z2898 88),(R Z6552 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,Z7221,(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),(R Z5120 u106 106),(R Z7835 u108 108),(R Z1283 u90 90)⟩,⟨Z2354,(R Z5751 u96 96),Z2354,Z2354⟩,⟨Z3092,Z6747,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),(R Z4272 u96 96),(R (R Z7345 u30 30) u94 94),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5247 u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6006,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3249 127),Z6853,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4534 u96 96),Z7620,(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),(R Z5376 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),Z6222,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3462,(R (R (R Z6983 u30 30) u70 70) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7129,(R u1 Z91 1)⟩,⟨Z1076,(R (R Z4849 u96 96) u100 100),Z7738,Z1076⟩,⟨Z2229,(R (R Z5610 u100 100) u106 106),Z2229,Z2229⟩,⟨(R u113 Z2943 113),Z6616,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4028,(R (R Z7240 u30 30) u94 94),(R Z374 u24 24)⟩,⟨(R Z1314 u30 30),(R Z5173 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2378,(R Z5777 u100 100),Z2378,Z2378⟩,⟨(R Z3122 u108 108),(R (R Z6768 u30 30) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4328 u96 96),Z7369,(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5273 u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),(R Z6054 u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3265 63),Z6878,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4624 u106 106),(R (R Z7642 u30 30) u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z5429 u90 90),Z1977,Z1977⟩,⟨(R u38 Z2765 38),(R (R Z6308 u30 30) u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3525,(R Z7001 u70 70),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z148,Z3774,Z7161,Z148⟩,⟨(R Z1154 u24 24),Z4901,(R Z7762 u108 108),(R Z1154 u24 24)⟩,⟨Z2256,(R Z5657 u96 96),Z2256,Z2256⟩,⟨Z2986,(R Z6688 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),Z4160,Z7262,(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5201 u84 84) u106 106),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5842 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3165 127),Z6812,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,(R Z4408 u90 90),(R (R Z7434 u30 30) u94 94),Z689⟩,⟨Z1789,(R Z5300 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z6117,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R Z3316 u96 96),(R Z6908 u70 70),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4664 u106 106),Z7666,(R Z915 u90 90)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5514 u90 90) u106 106),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2805 u102 102),Z6442,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3613,(R (R Z7029 u70 70) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7058,(R u65 Z25 65)⟩,⟨Z979,(R Z4757 u96 96),(R (R (R Z7700 u30 30) u94 94) u108 108),Z979⟩,⟨Z2138,(R (R Z5549 u90 90) u100 100),Z2138,Z2138⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6514 u30 30) u94 94) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3858,Z7187,Z249⟩,⟨Z1235,Z5085,Z7807,Z1235⟩,⟨Z2341,(R (R Z5736 u96 96) u106 106),Z2341,Z2341⟩,⟨(R u127 Z3056 127),(R (R Z6726 u70 70) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4232 u84 84),(R (R Z7296 u30 30) u94 94),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R (R Z5230 u84 84) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2529 113),Z5968,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3226 u94 94),(R (R Z6838 u30 30) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4498,(R (R Z7584 u30 30) u94 94),(R u79 Z742 79)⟩,⟨(R Z1844 u40 40),(R Z5341 u96 96),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2678,(R (R Z6192 u30 30) u94 94),Z2678,Z2678⟩,⟨Z3399,(R Z6967 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z7116,(R u1 Z42 1)⟩,⟨Z1052,(R Z4789 u100 100),(R (R (R Z7724 u30 30) u94 94) u108 108),Z1052⟩,⟨Z2154,(R Z5583 u90 90),Z2154,Z2154⟩,⟨(R u88 Z2903 88),Z6564,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,Z7225,(R u79 Z331 79)⟩,⟨Z1290,(R Z5143 u96 96),Z7842,Z1290⟩,⟨Z2358,(R Z5764 u100 100),Z2358,Z2358⟩,⟨Z3097,Z6752,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z599 76),(R Z4286 u106 106),(R (R Z7350 u30 30) u94 94),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5258 u84 84) u96 96) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6018,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),Z6859,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4542 u96 96),Z7627,(R u15 Z762 15)⟩,⟨(R u38 Z1931 38),Z5391,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2733 113),Z6232,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,(R (R (R Z6988 u30 30) u70 70) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7134,(R u65 Z115 65)⟩,⟨Z1095,(R Z4856 u96 96),(R Z7743 u108 108),Z1095⟩,⟨(R Z2237 u108 108),(R Z5615 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2953 113),Z6624,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4042,(R (R Z7245 u30 30) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1350,(R Z5177 u106 106),Z1350,Z1350⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5781 u100 100),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3126 63),Z6775,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4344 u106 106),Z7385,(R u15 Z634 15)⟩,⟨(R u38 Z1723 38),(R (R Z5285 u84 84) u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2593,(R Z6066 u70 70),Z2593,Z2593⟩,⟨(R u63 Z3269 63),(R Z6884 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4638,(R Z7647 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R (R Z5457 u96 96) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u38 Z2770 38),Z6338,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3540,(R Z7007 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3800,(R Z7166 u108 108),(R Z163 u12 12)⟩,⟨(R u88 Z1161 88),(R (R Z5062 u84 84) u96 96),Z7766,(R u88 Z1161 88)⟩,⟨(R Z2266 u12 12),(R Z5668 u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3002,Z6700,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4174,Z7269,(R u65 Z449 65)⟩,⟨Z1394,(R Z5205 u84 84),Z1394,Z1394⟩,⟨(R Z2475 u40 40),(R Z5847 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3194,(R (R Z6818 u30 30) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R Z696 u30 30),(R Z4426 u96 96),(R (R Z7442 u30 30) u94 94),(R Z696 u30 30)⟩,⟨(R Z1813 u100 100),(R Z5305 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,(R (R Z6128 u30 30) u94 94),Z2647,Z2647⟩,⟨Z3320,(R Z6914 u70 70),Z3320,Z3320⟩⟩,⟨⟨Z925,Z4678,(R Z7679 u108 108),Z925⟩,⟨Z2083,(R (R Z5521 u90 90) u96 96),Z2083,Z2083⟩,⟨(R u63 Z2826 63),(R (R Z6452 u30 30) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,(R Z7034 u70 70),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7041,(R u1 Z9 1)⟩,⟨Z961,Z4696,Z7685,Z961⟩,⟨Z2095,(R (R Z5536 u90 90) u96 96),Z2095,Z2095⟩,⟨(R u127 Z2846 127),Z6486,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3828,Z7173,(R (R Z190 u84 84) u100 100)⟩,⟨Z1181,(R Z5070 u84 84),Z7784,Z1181⟩,⟨Z2318,(R (R Z5711 u96 96) u100 100),Z2318,Z2318⟩,⟨(R (R Z3016 u90 90) u106 106),Z6712,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z465,(R Z4190 u84 84),Z7280,Z465⟩,⟨Z1401,(R (R Z5212 u84 84) u100 100),Z1401,Z1401⟩,⟨(R u104 Z2494 104),(R Z5852 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3202 u30 30),Z6826,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z719 u70 70),Z4450,Z7459,(R Z719 u70 70)⟩,⟨Z1821,(R Z5311 u84 84),Z1821,Z1821⟩,⟨Z2662,(R Z6152 u108 108),Z2662,Z2662⟩,⟨Z3351,(R (R (R Z6921 u30 30) u70 70) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R (R Z7096 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z990,Z4766,(R (R (R Z7707 u30 30) u94 94) u108 108),Z990⟩,⟨Z2143,(R (R Z5566 u90 90) u106 106),Z2143,Z2143⟩,⟨(R u104 Z2888 104),(R (R Z6526 u30 30) u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u38 Z263 38),Z3863,(R Z7197 u108 108),(R u38 Z263 38)⟩,⟨Z1242,(R (R Z5104 u90 90) u96 96),Z7812,Z1242⟩,⟨Z2347,(R Z5741 u96 96),Z2347,Z2347⟩,⟨Z3068,Z6731,Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4246 u84 84),(R (R Z7332 u30 30) u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1493,(R (R Z5236 u84 84) u96 96),Z1493,Z1493⟩,⟨(R u113 Z2534 113),(R (R Z5988 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),Z6844,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4515 u96 96) u100 100),Z7595,(R u79 Z747 79)⟩,⟨Z1887,(R Z5367 u96 96),Z1887,Z1887⟩,⟨(R (R Z2697 u84 84) u100 100),Z6202,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3420,(R Z6976 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R (R Z7122 u30 30) u94 94),(R u65 Z64 65)⟩,⟨Z1064,(R (R Z4815 u90 90) u96 96),(R (R Z7729 u30 30) u94 94),Z1064⟩,⟨Z2159,Z5593,Z2159,Z2159⟩,⟨(R u49 Z2921 49),Z6590,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,(R Z7233 u108 108),(R u79 Z343 79)⟩,⟨Z1298,(R Z5151 u100 100),(R Z7847 u108 108),Z1298⟩,⟨(R u38 Z2363 38),(R (R Z5770 u100 100) u106 106),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3110,Z6758,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z612 76),Z4302,Z7356,(R u76 Z612 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5265 u84 84) u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2551 49),(R Z6030 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3258 127),Z6871,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4562 u100 100) u106 106),(R (R Z7633 u30 30) u94 94),(R u79 Z786 79)⟩,⟨(R u38 Z1942 38),(R Z5402 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2745 113),Z6272,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R Z6993 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z7144,(R u65 Z127 65)⟩,⟨(R u88 Z1115 88),(R Z4864 u100 100),(R Z7754 u108 108),(R u88 Z1115 88)⟩,⟨Z2244,(R Z5637 u106 106),Z2244,Z2244⟩,⟨Z2965,Z6666,Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4134 u90 90),Z7251,Z406⟩,⟨Z1370,Z5190,Z1370,Z1370⟩,⟨Z2401,(R Z5786 u100 100),Z2401,Z2401⟩,⟨(R u127 Z3151 127),Z6784,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4362,(R Z7391 u108 108),(R u79 Z656 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5293 u84 84) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2610 49),(R Z6092 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),(R Z6897 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z878,(R Z4654 u106 106),(R Z7655 u108 108),Z878⟩,⟨Z2029,(R Z5481 u106 106),Z2029,Z2029⟩,⟨Z2794,Z6410,Z2794,Z2794⟩,⟨Z3566,(R Z7014 u70 70),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7045,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4716,(R (R Z7691 u30 30) u94 94),(R Z966 u84 84)⟩,⟨Z2108,(R (R Z5540 u90 90) u96 96),Z2108,Z2108⟩,⟨(R u127 Z2852 127),(R (R Z6494 u30 30) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3832,Z7178,(R u1 Z213 1)⟩,⟨(R u88 Z1224 88),(R Z5077 u96 96),(R Z7790 u108 108),(R u88 Z1224 88)⟩,⟨Z2328,(R (R Z5715 u96 96) u100 100),Z2328,Z2328⟩,⟨(R u63 Z3025 63),(R Z6716 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4199 u84 84) u90 90),(R Z7285 u108 108),(R Z481 u12 12)⟩,⟨Z1409,(R (R Z5222 u84 84) u90 90),Z1409,Z1409⟩,⟨(R u49 Z2515 49),Z5872,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3211,(R (R Z6830 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4466,(R Z7481 u108 108),(R (R Z723 u70 70) u94 94)⟩,⟨Z1828,(R (R Z5329 u90 90) u96 96),Z1828,Z1828⟩,⟨Z2667,Z6164,Z2667,Z2667⟩,⟨Z3372,(R Z6934 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z7101,Z35⟩,⟨(R Z996 u24 24),(R (R Z4774 u84 84) u100 100),(R (R Z7711 u30 30) u94 94),(R Z996 u24 24)⟩,⟨Z2147,(R (R Z5570 u90 90) u106 106),Z2147,Z2147⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6536,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z300,Z3874,Z7217,Z300⟩,⟨Z1274,(R Z5112 u90 90),Z7817,Z1274⟩,⟨Z2351,(R Z5748 u96 96),Z2351,Z2351⟩,⟨Z3087,Z6742,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),Z4262,Z7341,(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),(R Z5243 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2538 113),Z5996,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3241 63),Z6848,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4526 u96 96) u106 106),Z7609,(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),(R Z5372 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2701 49),(R Z6214 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3456,(R Z6980 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3725,(R (R Z7126 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z1072,(R Z4824 u90 90),Z7733,Z1072⟩,⟨Z2191,(R Z5605 u96 96),Z2191,Z2191⟩,⟨(R u49 Z2930 49),Z6608,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z353,Z4018,Z7237,Z353⟩,⟨Z1308,(R Z5155 u100 100),Z1308,Z1308⟩,⟨Z2367,(R Z5774 u100 100),Z2367,Z2367⟩,⟨Z3119,Z6762,Z3119,Z3119⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4318,Z7366,(R (R u76 Z616 76) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5270 u84 84) u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),(R Z6042 u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3262 127),(R Z6875 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4574 u100 100),(R (R Z7639 u30 30) u94 94),(R u79 Z793 79)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5414,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u38 Z2756 38),Z6298,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3510,(R Z6998 u70 70),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3767,Z7151,Z139⟩,⟨Z1142,(R Z4885 u106 106),(R Z7759 u108 108),Z1142⟩,⟨Z2250,Z5652,Z2250,Z2250⟩,⟨Z2981,(R Z6678 u108 108),Z2981,Z2981⟩⟩,⟨⟨Z429,(R Z4148 u96 96),Z7255,Z429⟩,⟨Z1377,(R (R Z5197 u84 84) u96 96),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3162 127),Z6808,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4380 u90 90) u96 96),(R (R Z7423 u30 30) u94 94),(R u79 Z660 79)⟩,⟨Z1771,(R (R Z5297 u84 84) u106 106),Z1771,Z1771⟩,⟨(R u113 Z2624 113),Z6104,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),(R Z6905 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4659 u106 106),Z7659,(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2076 104),(R Z5492 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2802 u102 102),Z6428,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3591,(R Z7026 u70 70),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7051,(R u65 Z22 65)⟩,⟨Z973,(R Z4751 u84 84),(R (R Z7695 u30 30) u94 94),Z973⟩,⟨(R Z2134 u106 106),(R (R Z5545 u90 90) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2870,(R (R Z6504 u30 30) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z238 65),Z3849,Z7184,(R u65 Z238 65)⟩,⟨(R (R u88 Z1232 88) u96 96),Z5082,(R Z7803 u108 108),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2338,(R (R Z5733 u96 96) u106 106),Z2338,Z2338⟩,⟨(R u127 Z3049 127),(R Z6721 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4212 u84 84) u96 96),Z7290,(R Z485 u12 12)⟩,⟨Z1447,(R (R Z5227 u84 84) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z5960,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3220,(R (R Z6835 u30 30) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),(R Z4488 u106 106),(R (R Z7578 u30 30) u94 94),(R u15 Z732 15)⟩,⟨Z1838,(R Z5334 u90 90),Z1838,Z1838⟩,⟨Z2671,Z6184,Z2671,Z2671⟩,⟨Z3393,(R (R Z6941 u70 70) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,Z7105,(R u1 Z39 1)⟩,⟨Z1046,(R Z4782 u84 84),(R (R Z7721 u30 30) u94 94),Z1046⟩,⟨Z2151,(R Z5577 u90 90),Z2151,Z2151⟩,⟨(R u104 Z2899 104),Z6556,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7222 u108 108),(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),(R Z5128 u100 100),(R Z7836 u108 108),(R Z1285 u90 90)⟩,⟨Z2355,(R Z5752 u96 96),Z2355,Z2355⟩,⟨Z3093,Z6748,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),(R Z4274 u100 100),(R (R Z7347 u30 30) u94 94),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5248 u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6008,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3250 127),Z6854,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4536 u96 96),Z7622,(R u79 Z757 79)⟩,⟨Z1923,(R Z5378 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2727 113),Z6226,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,(R (R (R Z6984 u30 30) u70 70) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7131,(R u1 Z92 1)⟩,⟨Z1082,(R (R Z4852 u96 96) u106 106),Z7739,Z1082⟩,⟨Z2230,(R Z5611 u100 100),Z2230,Z2230⟩,⟨(R u113 Z2946 113),Z6618,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z375 u40 40),Z4030,(R (R Z7242 u30 30) u94 94),(R Z375 u40 40)⟩,⟨Z1341,(R Z5174 u106 106),Z1341,Z1341⟩,⟨Z2384,(R Z5778 u100 100),Z2384,Z2384⟩,⟨(R Z3123 u108 108),Z6769,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4330 u100 100),Z7375,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5274 u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R (R (R Z6058 u30 30) u70 70) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),Z6879,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4628,Z7643,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5436 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u38 Z2767 38),Z6312,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3527,(R (R Z7004 u70 70) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z154,Z3793,(R Z7163 u108 108),Z154⟩,⟨(R u88 Z1156 88),(R Z5057 u84 84),Z7763,(R u88 Z1156 88)⟩,⟨Z2259,(R Z5664 u100 100),Z2259,Z2259⟩,⟨Z2989,Z6692,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),(R Z4162 u106 106),Z7263,(R u65 Z441 65)⟩,⟨Z1390,(R Z5202 u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6813 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4413 u90 90),(R (R (R Z7439 u30 30) u94 94) u108 108),(R Z692 u30 30)⟩,⟨Z1808,(R Z5301 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6119,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,(R Z6909 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z917,(R Z4668 u106 106),(R Z7673 u108 108),Z917⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5518 u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2806,Z6444,Z2806,Z2806⟩,⟨Z3614,(R (R Z7030 u70 70) u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,Z7062,(R u65 Z26 65)⟩,⟨Z980,(R Z4758 u100 100),(R (R Z7701 u30 30) u94 94),Z980⟩,⟨Z2139,(R (R Z5550 u90 90) u100 100),Z2139,Z2139⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6516 u30 30) u94 94) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z251 38),Z3859,Z7190,(R u38 Z251 38)⟩,⟨Z1236,Z5086,(R Z7808 u108 108),Z1236⟩,⟨Z2342,(R (R Z5737 u96 96) u106 106),Z2342,Z2342⟩,⟨(R u127 Z3057 127),(R Z6727 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4234 u84 84),Z7304,Z512⟩,⟨(R Z1471 u30 30),(R (R Z5231 u84 84) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2530 113),Z5970,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3227 u94 94),Z6839,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4502,(R (R Z7585 u30 30) u94 94),(R u79 Z743 79)⟩,⟨Z1871,(R Z5342 u100 100),Z1871,Z1871⟩,⟨Z2684,Z6194,Z2684,Z2684⟩,⟨Z3403,(R (R (R Z6971 u30 30) u70 70) u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,Z7117,(R u1 Z43 1)⟩,⟨Z1057,(R Z4792 u106 106),(R (R (R Z7725 u30 30) u94 94) u108 108),Z1057⟩,⟨Z2155,(R Z5584 u90 90),Z2155,Z2155⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6568,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3930 u96 96),(R (R Z7227 u30 30) u94 94),(R u79 Z334 79)⟩,⟨Z1291,(R Z5144 u96 96),(R Z7843 u108 108),Z1291⟩,⟨(R u38 Z2359 38),(R Z5766 u100 100),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3099,(R (R Z6753 u30 30) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z602 76),(R Z4288 u106 106),(R (R Z7351 u30 30) u94 94),(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5260 u84 84) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6022,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),Z6860,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4544 u96 96),Z7628,(R u15 Z766 15)⟩,⟨(R u38 Z1932 38),Z5392,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2738 113),Z6244,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R (R (R Z6989 u30 30) u70 70) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,Z7135,(R u65 Z116 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4857 u96 96),Z7744,(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2238 u108 108),(R Z5616 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2955 113),Z6628,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4046,(R (R Z7246 u30 30) u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1356,Z5183,Z1356,Z1356⟩,⟨(R Z2397 u106 106),(R Z5782 u100 100),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3127 63),Z6776,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4346,Z7387,(R u79 Z645 79)⟩,⟨Z1736,(R Z5288 u84 84),Z1736,Z1736⟩,⟨Z2594,(R Z6068 u70 70),Z2594,Z2594⟩,⟨(R u63 Z3270 63),(R (R (R Z6890 u30 30) u70 70) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4642,Z7648,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R Z5465 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u38 Z2773 38),Z6344,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3542,(R Z7010 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z164,Z3813,Z7168,Z164⟩,⟨(R u88 Z1162 88),(R (R Z5063 u84 84) u100 100),Z7767,(R u88 Z1162 88)⟩,⟨(R Z2268 u12 12),(R Z5689 u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3012 u106 106),Z6702,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4176,Z7270,(R u65 Z450 65)⟩,⟨Z1395,(R Z5206 u84 84),Z1395,Z1395⟩,⟨(R Z2476 u40 40),(R Z5848 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3198,Z6819,Z3198,Z3198⟩⟩,⟨⟨(R Z697 u30 30),(R Z4428 u96 96),(R (R Z7443 u30 30) u94 94),(R Z697 u30 30)⟩,⟨(R Z1814 u100 100),(R Z5307 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2654,Z6132,Z2654,Z2654⟩,⟨Z3324,(R Z6915 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z926,Z4680,(R Z7680 u108 108),Z926⟩,⟨Z2084,(R Z5530 u90 90),Z2084,Z2084⟩,⟨(R u127 Z2834 127),Z6456,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,(R Z7035 u70 70),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R Z7042 u30 30) u94 94),(R u1 Z12 1)⟩,⟨Z962,Z4698,Z7687,Z962⟩,⟨Z2104,(R (R Z5537 u90 90) u96 96),Z2104,Z2104⟩,⟨(R u127 Z2847 127),Z6488,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,Z7175,(R u1 Z200 1)⟩,⟨(R u88 Z1211 88),(R Z5071 u84 84),(R Z7787 u108 108),(R u88 Z1211 88)⟩,⟨Z2319,(R (R Z5712 u96 96) u100 100),Z2319,Z2319⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6713 u70 70),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z469,(R Z4194 u84 84),Z7282,Z469⟩,⟨Z1403,(R (R Z5215 u84 84) u106 106),Z1403,Z1403⟩,⟨(R u104 Z2495 104),Z5858,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3203 u30 30),Z6827,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z720 u94 94),Z4454,Z7465,(R Z720 u94 94)⟩,⟨Z1822,(R Z5312 u84 84),Z1822,Z1822⟩,⟨Z2664,Z6156,Z2664,Z2664⟩,⟨Z3352,(R Z6922 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,Z7097,(R u65 Z31 65)⟩,⟨(R Z992 u24 24),(R Z4768 u84 84),(R (R Z7708 u30 30) u94 94),(R Z992 u24 24)⟩,⟨Z2144,(R (R Z5567 u90 90) u106 106),Z2144,Z2144⟩,⟨(R u88 Z2889 88),(R (R Z6528 u30 30) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u38 Z265 38),Z3864,Z7199,(R u38 Z265 38)⟩,⟨Z1259,(R (R Z5105 u90 90) u100 100),Z7813,Z1259⟩,⟨Z2348,(R Z5742 u96 96),Z2348,Z2348⟩,⟨Z3071,Z6735,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4250 u84 84),Z7333,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1494 u94 94),(R (R Z5237 u84 84) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2535 113),Z5990,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3234 63),Z6845,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4516 u96 96) u100 100),Z7596,(R u79 Z748 79)⟩,⟨Z1911,(R Z5369 u96 96),Z1911,Z1911⟩,⟨(R (R Z2698 u84 84) u100 100),Z6204,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3451,(R (R Z6977 u70 70) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R (R (R Z7123 u30 30) u94 94) u108 108),(R u65 Z65 65)⟩,⟨Z1065,(R (R Z4816 u90 90) u100 100),(R (R Z7730 u30 30) u94 94),Z1065⟩,⟨Z2161,(R (R Z5598 u96 96) u100 100),Z2161,Z2161⟩,⟨(R u49 Z2926 49),Z6594,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4006 u96 96),Z7234,(R u79 Z344 79)⟩,⟨Z1302,(R Z5152 u100 100),(R Z7848 u108 108),Z1302⟩,⟨Z2364,(R (R Z5771 u100 100) u106 106),Z2364,Z2364⟩,⟨Z3112,(R Z6759 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4306,Z7359,(R (R u76 Z613 76) u108 108)⟩,⟨Z1659,(R (R Z5266 u84 84) u96 96),Z1659,Z1659⟩,⟨(R u113 Z2568 113),(R Z6032 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3259 127),Z6872,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4564 u100 100) u106 106),(R (R Z7634 u30 30) u94 94),(R u79 Z788 79)⟩,⟨(R u38 Z1943 38),Z5404,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2750,(R Z6276 u108 108),Z2750,Z2750⟩,⟨Z3498,(R Z6995 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7147 u108 108),(R u65 Z128 65)⟩,⟨(R (R Z1127 u70 70) u94 94),(R Z4865 u100 100),Z7755,(R (R Z1127 u70 70) u94 94)⟩,⟨Z2245,Z5641,Z2245,Z2245⟩,⟨Z2968,Z6668,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z414 1),Z4138,(R Z7252 u108 108),(R u1 Z414 1)⟩,⟨Z1371,(R (R Z5194 u84 84) u90 90),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5787 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3152 127),Z6790,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4366,Z7392,(R u79 Z657 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5294 u84 84) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2621 113),(R Z6094 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R Z6899 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z887,(R Z4656 u106 106),Z7656,Z887⟩,⟨(R u104 Z2064 104),(R Z5488 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2797,Z6412,Z2797,Z2797⟩,⟨Z3572,(R Z7015 u70 70),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7047,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4720,(R (R (R Z7692 u30 30) u94 94) u108 108),(R Z967 u84 84)⟩,⟨(R Z2130 u106 106),(R (R Z5541 u90 90) u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2855,(R (R Z6496 u30 30) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3842,Z7180,(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5078 u100 100),Z7792,(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2329,(R (R Z5716 u96 96) u100 100),Z2329,Z2329⟩,⟨(R u63 Z3037 63),(R Z6718 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4202 u84 84),(R Z7286 u108 108),(R Z482 u12 12)⟩,⟨Z1412,(R (R Z5223 u84 84) u90 90),Z1412,Z1412⟩,⟨(R u49 Z2522 49),Z5882,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3214,(R (R Z6831 u30 30) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),(R Z4470 u96 96),Z7486,(R u15 Z726 15)⟩,⟨Z1832,(R (R Z5330 u90 90) u100 100),Z1832,Z1832⟩,⟨Z2668,Z6168,Z2668,Z2668⟩,⟨Z3375,(R (R (R Z6935 u30 30) u70 70) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z7102 u108 108),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4777 u84 84) u106 106),(R (R (R Z7718 u30 30) u94 94) u108 108),Z1023⟩,⟨Z2148,(R (R Z5571 u90 90) u106 106),Z2148,Z2148⟩,⟨Z2896,Z6540,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z302 15),Z3875,Z7218,(R u15 Z302 15)⟩,⟨Z1280,(R Z5113 u90 90),(R Z7833 u108 108),Z1280⟩,⟨Z2352,(R Z5749 u96 96),Z2352,Z2352⟩,⟨Z3088,(R Z6743 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z551 79),Z4266,(R (R Z7343 u30 30) u94 94),(R u79 Z551 79)⟩,⟨Z1499,(R Z5244 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2540 113),Z5998,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3247 63),Z6850,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4528 u96 96) u106 106),Z7611,(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),(R Z5374 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6216 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,(R Z6981 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3726,(R (R Z7127 u30 30) u94 94),(R Z87 u70 70)⟩,⟨Z1074,(R Z4825 u90 90),(R Z7736 u108 108),Z1074⟩,⟨Z2212,(R Z5606 u96 96),Z2212,Z2212⟩,⟨(R u49 Z2932 49),(R Z6612 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z354,(R Z4022 u106 106),(R (R Z7238 u30 30) u94 94),Z354⟩,⟨(R Z1310 u30 30),(R Z5156 u100 100),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u38 Z2368 38),(R Z5775 u100 100),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3120 u108 108),Z6763,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4322,Z7367,(R (R u76 Z617 76) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5271 u84 84) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6050 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3263 127),(R Z6876 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z811,(R Z4575 u100 100),(R (R Z7640 u30 30) u94 94),Z811⟩,⟨(R (R u38 Z1948 38) u40 40),Z5415,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u38 Z2761 38),(R (R Z6306 u30 30) u94 94),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3517,(R Z6999 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3771,(R Z7158 u108 108),Z141⟩,⟨(R Z1151 u24 24),(R Z4886 u106 106),(R Z7760 u108 108),(R Z1151 u24 24)⟩,⟨Z2253,(R (R Z5653 u96 96) u100 100),Z2253,Z2253⟩,⟨Z2982,(R Z6684 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),(R Z4152 u100 100),Z7256,(R u65 Z434 65)⟩,⟨Z1387,(R (R Z5198 u84 84) u100 100),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3163 127),Z6809,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,(R (R Z4396 u90 90) u106 106),Z7430,Z669⟩,⟨Z1772,(R Z5298 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2632 113),Z6108,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z6906 u30 30) u70 70) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4660 u106 106),Z7663,(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5493 u106 106),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2803 u102 102),(R Z6432 u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3593,(R (R Z7027 u70 70) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,Z7052,(R u65 Z23 65)⟩,⟨Z974,Z4752,(R (R Z7696 u30 30) u94 94),Z974⟩,⟨Z2135,(R (R Z5547 u90 90) u100 100),Z2135,Z2135⟩,⟨(R Z2880 u40 40),(R (R Z6510 u30 30) u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,Z7185,(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5083,Z7804,(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2339,(R (R Z5734 u96 96) u106 106),Z2339,Z2339⟩,⟨(R u127 Z3050 127),(R Z6722 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4214 u84 84) u100 100),Z7291,(R u76 Z486 76)⟩,⟨Z1465,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z5962,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R (R Z6836 u30 30) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z735 15),Z4492,(R (R Z7580 u30 30) u94 94),(R u15 Z735 15)⟩,⟨(R Z1839 u40 40),(R Z5336 u90 90),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2672,Z6186,Z2672,Z2672⟩,⟨Z3395,(R (R (R Z6960 u30 30) u70 70) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,(R (R Z7107 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z1048,(R Z4785 u90 90),(R (R Z7722 u30 30) u94 94),Z1048⟩,⟨Z2152,(R Z5579 u90 90),Z2152,Z2152⟩,⟨(R u88 Z2900 88),Z6558,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,Z7223,(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R (R Z5138 u96 96) u100 100),Z7837,(R Z1286 u90 90)⟩,⟨(R u38 Z2356 38),(R (R Z5761 u100 100) u106 106),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3094,Z6749,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z593 76),(R Z4276 u100 100),(R (R (R Z7348 u30 30) u94 94) u108 108),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5255 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6012 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3251 127),Z6855,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4538 u96 96),(R Z7623 u108 108),(R u15 Z760 15)⟩,⟨(R u38 Z1929 38),(R Z5379 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2731 113),Z6228,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,(R (R (R Z6986 u30 30) u70 70) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3738,(R Z7132 u108 108),(R u1 Z101 1)⟩,⟨Z1083,(R Z4853 u96 96),Z7740,Z1083⟩,⟨Z2235,(R Z5613 u100 100),Z2235,Z2235⟩,⟨(R u113 Z2947 113),Z6620,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4034,(R (R (R Z7243 u30 30) u94 94) u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,(R Z5175 u106 106),Z1343,Z1343⟩,⟨Z2390,(R Z5779 u100 100),Z2390,Z2390⟩,⟨Z3124,Z6773,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z630 15),(R Z4342 u106 106),Z7376,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5275 u84 84) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2576 113),(R (R (R Z6060 u30 30) u70 70) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3267 63),Z6881,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4630,Z7644,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5447 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2768,Z6314,Z2768,Z2768⟩,⟨Z3531,(R Z7005 u70 70),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z160,Z3794,(R Z7164 u108 108),Z160⟩,⟨(R u88 Z1158 88),(R Z5058 u84 84),Z7764,(R u88 Z1158 88)⟩,⟨Z2263,(R (R Z5665 u100 100) u106 106),Z2263,Z2263⟩,⟨Z2990,Z6694,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R Z4164 u106 106),Z7264,(R u65 Z446 65)⟩,⟨Z1392,(R Z5203 u84 84),Z1392,Z1392⟩,⟨Z2454,(R Z5844 u106 106),Z2454,Z2454⟩,⟨Z3175,Z6814,Z3175,Z3175⟩⟩,⟨⟨(R Z694 u30 30),(R Z4415 u90 90),(R (R Z7440 u30 30) u94 94),(R Z694 u30 30)⟩,⟨Z1810,(R Z5303 u84 84),Z1810,Z1810⟩,⟨(R u113 Z2636 113),Z6120,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,(R (R Z6912 u70 70) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z922,(R Z4672 u106 106),Z7674,Z922⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5519 u90 90),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z2814 63),Z6448,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,(R Z7031 u70 70),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,Z7067,(R u65 Z27 65)⟩,⟨Z984,(R Z4761 u106 106),(R (R Z7702 u30 30) u94 94),Z984⟩,⟨Z2140,(R (R Z5559 u90 90) u106 106),Z2140,Z2140⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6518 u30 30) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z256 38),Z3860,(R (R Z7191 u30 30) u94 94),(R u38 Z256 38)⟩,⟨Z1238,(R Z5092 u100 100),(R Z7809 u108 108),Z1238⟩,⟨Z2343,(R Z5738 u96 96),Z2343,Z2343⟩,⟨(R u127 Z3061 127),(R Z6728 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4238 u84 84),(R (R Z7321 u30 30) u94 94),(R u15 Z524 15)⟩,⟨Z1490,(R (R Z5232 u84 84) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z5978,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3228 u94 94),Z6840,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4506,(R (R Z7586 u30 30) u94 94),(R u79 Z744 79)⟩,⟨(R u38 Z1873 38),Z5350,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2694 u100 100),Z6196,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3412,(R Z6972 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R (R Z7118 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z1058,Z4795,(R (R (R Z7726 u30 30) u94 94) u108 108),Z1058⟩,⟨Z2156,(R Z5585 u90 90),Z2156,Z2156⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6570,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3978,Z7228,(R u79 Z335 79)⟩,⟨Z1292,(R Z5145 u96 96),(R Z7844 u108 108),Z1292⟩,⟨Z2360,(R Z5767 u100 100),Z2360,Z2360⟩,⟨Z3101,Z6754,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z603 76),Z4290,(R (R Z7352 u30 30) u94 94),(R u76 Z603 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5261 u84 84) u96 96) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),Z6024,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3255 127),Z6861,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4548 u96 96),Z7629,(R u15 Z767 15)⟩,⟨(R u38 Z1933 38),(R Z5397 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2739 113),(R (R Z6250 u30 30) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,(R (R (R Z6990 u30 30) u70 70) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,Z7136,(R u65 Z117 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4858 u96 96),Z7745,(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2240 u108 108),(R Z5633 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2956 113),(R Z6656 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4122 u84 84),(R (R Z7247 u30 30) u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1364,Z5186,Z1364,Z1364⟩,⟨(R Z2398 u102 102),(R Z5783 u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3128 63),Z6777,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4350,(R Z7388 u108 108),(R u79 Z646 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5289 u84 84),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2597 49),(R Z6070 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3271 63),(R Z6891 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4646,Z7649,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z5466 u100 100) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2775,Z6402,Z2775,Z2775⟩,⟨Z3543,(R (R Z7011 u70 70) u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3823,Z7169,(R Z165 u12 12)⟩,⟨(R u88 Z1165 88),(R (R Z5066 u84 84) u106 106),Z7768,(R u88 Z1165 88)⟩,⟨Z2295,(R Z5692 u106 106),Z2295,Z2295⟩,⟨(R Z3013 u90 90),Z6704,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4178,Z7271,(R u65 Z452 65)⟩,⟨Z1396,(R Z5207 u84 84),Z1396,Z1396⟩,⟨Z2477,(R Z5849 u106 106),Z2477,Z2477⟩,⟨(R Z3199 u30 30),Z6820,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z704,Z4438,Z7444,Z704⟩,⟨(R Z1815 u100 100),(R Z5308 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,Z6136,Z2655,Z2655⟩,⟨Z3325,(R Z6917 u70 70),Z3325,Z3325⟩⟩,⟨⟨Z940,Z4684,(R Z7681 u108 108),Z940⟩,⟨Z2086,(R (R (R Z5532 u90 90) u96 96) u100 100),Z2086,Z2086⟩,⟨(R u127 Z2837 127),Z6464,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,(R Z7036 u70 70),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3639,Z7043,(R u1 Z15 1)⟩,⟨(R Z964 u84 84),Z4704,(R (R Z7688 u30 30) u94 94),(R Z964 u84 84)⟩,⟨Z2105,(R (R Z5538 u90 90) u96 96),Z2105,Z2105⟩,⟨(R u127 Z2849 127),Z6490,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,Z7176,(R u1 Z201 1)⟩,⟨(R u88 Z1212 88),(R Z5072 u84 84),(R Z7788 u108 108),(R u88 Z1212 88)⟩,⟨Z2326,(R (R Z5713 u96 96) u100 100),Z2326,Z2326⟩,⟨Z3018,(R Z6714 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z478,(R (R Z4197 u84 84) u90 90),(R Z7283 u108 108),Z478⟩,⟨Z1405,(R Z5218 u84 84),Z1405,Z1405⟩,⟨(R Z2503 u108 108),Z5865,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3208,Z6828,Z3208,Z3208⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4456,Z7466,(R (R Z721 u70 70) u94 94)⟩,⟨Z1826,(R Z5317 u100 100),Z1826,Z1826⟩,⟨Z2665,Z6158,Z2665,Z2665⟩,⟨Z3357,(R Z6923 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7098,(R u65 Z32 65)⟩,⟨(R Z993 u24 24),(R (R Z4770 u84 84) u90 90),(R (R Z7709 u30 30) u94 94),(R Z993 u24 24)⟩,⟨Z2145,(R (R Z5568 u90 90) u106 106),Z2145,Z2145⟩,⟨(R u104 Z2891 104),(R (R Z6532 u30 30) u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u38 Z267 38),Z3866,Z7215,(R u38 Z267 38)⟩,⟨Z1260,(R (R Z5108 u90 90) u106 106),Z7815,Z1260⟩,⟨Z2349,(R Z5744 u96 96),Z2349,Z2349⟩,⟨Z3085,(R (R Z6737 u30 30) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4254,(R Z7338 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1495 u94 94),(R (R Z5240 u84 84) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2536 113),Z5992,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3237 63),Z6846,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4522 u96 96),Z7604,(R u79 Z749 79)⟩,⟨Z1912,(R Z5370 u96 96),Z1912,Z1912⟩,⟨(R (R Z2699 u84 84) u100 100),Z6210,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3452,(R Z6978 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R (R Z7124 u30 30) u94 94),(R u65 Z69 65)⟩,⟨Z1070,(R (R Z4819 u90 90) u106 106),(R (R Z7731 u30 30) u94 94),Z1070⟩,⟨Z2162,(R (R Z5601 u96 96) u106 106),Z2162,Z2162⟩,⟨(R u49 Z2927 49),Z6596,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4008 u96 96),Z7235,(R u79 Z346 79)⟩,⟨Z1303,(R Z5153 u100 100),Z7849,Z1303⟩,⟨(R u38 Z2365 38),(R (R Z5772 u100 100) u106 106),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3115,Z6760,Z3115,Z3115⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4310,Z7360,(R (R u76 Z614 76) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5267 u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6034 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3260 127),Z6873,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4568 u100 100),(R (R Z7637 u30 30) u94 94),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1944 38),Z5406,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2753,Z6288,Z2753,Z2753⟩,⟨Z3505,(R (R Z6996 u70 70) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,Z7149,(R u65 Z129 65)⟩,⟨Z1129,(R Z4866 u100 100),Z7757,Z1129⟩,⟨Z2247,Z5648,Z2247,Z2247⟩,⟨Z2977,Z6672,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z415 1),Z4142,Z7253,(R u1 Z415 1)⟩,⟨Z1375,(R Z5195 u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5788 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3153 127),Z6791,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4370 u90 90),Z7395,(R u79 Z658 79)⟩,⟨Z1765,(R (R Z5295 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2622 113),(R Z6096 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R Z6900 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z888,(R Z4657 u106 106),Z7657,Z888⟩,⟨(R u104 Z2065 104),(R Z5490 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2800 u102 102),Z6414,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3575,(R (R Z7022 u70 70) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7048 u108 108),(R u65 Z20 65)⟩,⟨Z969,Z4726,(R (R Z7693 u30 30) u94 94),Z969⟩,⟨(R Z2131 u106 106),(R (R Z5543 u90 90) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,(R (R Z6498 u30 30) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3847,Z7182,(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z5080,Z7794,(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2330,(R (R Z5725 u96 96) u106 106),Z2330,Z2330⟩,⟨Z3042,(R Z6719 u70 70),Z3042,Z3042⟩⟩,⟨⟨(R Z483 u12 12),(R Z4206 u84 84),Z7287,(R Z483 u12 12)⟩,⟨(R u76 Z1430 76),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2524 49),(R Z5954 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3215,(R (R Z6833 u30 30) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z728 15),(R Z4472 u96 96),(R (R Z7567 u30 30) u94 94),(R u15 Z728 15)⟩,⟨Z1833,(R Z5332 u90 90),Z1833,Z1833⟩,⟨Z2669,Z6174,Z2669,Z2669⟩,⟨Z3378,(R Z6936 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,Z7103,(R u1 Z37 1)⟩,⟨Z1025,(R Z4780 u84 84),(R (R Z7719 u30 30) u94 94),Z1025⟩,⟨Z2149,(R Z5573 u90 90),Z2149,Z2149⟩,⟨(R u104 Z2897 104),Z6548,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3877,Z7219,(R u15 Z305 15)⟩,⟨(R Z1282 u90 90),(R Z5114 u90 90),(R Z7834 u108 108),(R Z1282 u90 90)⟩,⟨(R u38 Z2353 38),(R Z5750 u96 96),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3091,Z6745,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),(R Z4270 u96 96),(R (R Z7344 u30 30) u94 94),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5245 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6000,Z2541,Z2541⟩,⟨(R u127 Z3248 127),(R Z6851 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4532 u96 96),(R Z7618 u108 108),(R u79 Z753 79)⟩,⟨(R Z1920 u102 102),(R (R Z5375 u100 100) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2707 49),Z6218,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,(R (R (R Z6982 u30 30) u70 70) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7128,Z88⟩,⟨Z1075,(R Z4831 u106 106),Z7737,Z1075⟩,⟨Z2214,(R Z5607 u96 96),Z2214,Z2214⟩,⟨(R u113 Z2940 113),Z6614,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z364,(R Z4024 u106 106),(R (R Z7239 u30 30) u94 94),Z364⟩,⟨(R Z1311 u30 30),(R Z5165 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2377,(R Z5776 u100 100),Z2377,Z2377⟩,⟨(R Z3121 u108 108),Z6767,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z618,(R Z4326 u96 96),Z7368,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5272 u84 84) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6052 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3264,(R Z6877 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4584 u100 100),(R (R Z7641 u30 30) u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z5424 u90 90) u106 106),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2762,(R (R Z6307 u30 30) u94 94),Z2762,Z2762⟩,⟨Z3524,(R Z7000 u70 70),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z147,Z3773,Z7159,Z147⟩,⟨(R Z1153 u24 24),Z4899,(R Z7761 u108 108),(R Z1153 u24 24)⟩,⟨Z2254,(R (R Z5656 u96 96) u106 106),Z2254,Z2254⟩,⟨Z2984,(R Z6686 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z437 65),Z4158,(R Z7260 u108 108),(R u65 Z437 65)⟩,⟨Z1388,(R Z5200 u84 84),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5841 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3164 127),Z6810,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R Z4400 u90 90),Z7432,Z671⟩,⟨Z1788,(R Z5299 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z6112,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),(R Z6907 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4662 u106 106),Z7665,(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z5510 u90 90) u96 96),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z2804 u102 102),Z6438,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3595,(R (R Z7028 u70 70) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R (R Z7057 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z978,(R Z4754 u90 90),(R (R Z7697 u30 30) u94 94),Z978⟩,⟨Z2137,(R (R Z5548 u90 90) u100 100),Z2137,Z2137⟩,⟨(R Z2881 u24 24),(R (R Z6512 u30 30) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z244 u70 70),Z3855,Z7186,(R Z244 u70 70)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z5084,Z7805,(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2340,(R (R Z5735 u96 96) u106 106),Z2340,Z2340⟩,⟨(R u127 Z3051 127),(R Z6723 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4230 u84 84),Z7292,(R u76 Z496 76)⟩,⟨(R Z1468 u30 30),(R (R Z5229 u84 84) u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2528 113),Z5964,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3225 u94 94),(R (R Z6837 u30 30) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),Z4494,(R (R (R Z7583 u30 30) u94 94) u108 108),(R u15 Z741 15)⟩,⟨(R Z1840 u40 40),(R Z5338 u90 90),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2673,(R (R Z6190 u30 30) u94 94),Z2673,Z2673⟩,⟨Z3397,(R Z6961 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,Z7108,(R u1 Z41 1)⟩,⟨Z1051,(R Z4788 u96 96),(R (R (R Z7723 u30 30) u94 94) u108 108),Z1051⟩,⟨Z2153,(R Z5582 u90 90),Z2153,Z2153⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6560,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,Z7224,(R u79 Z328 79)⟩,⟨Z1287,(R (R Z5141 u96 96) u106 106),Z7839,Z1287⟩,⟨(R u38 Z2357 38),(R Z5762 u100 100),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3096,Z6751,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z594 76),Z4282,(R (R Z7349 u30 30) u94 94),(R u76 Z594 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5256 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z6014,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3252 127),(R Z6858 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4540 u96 96),(R Z7626 u108 108),(R u15 Z761 15)⟩,⟨(R u38 Z1930 38),(R Z5380 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2732 113),Z6230,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,(R (R (R (R Z6987 u30 30) u70 70) u94 94) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,Z7133,(R u1 Z104 1)⟩,⟨Z1086,(R Z4855 u96 96),Z7742,Z1086⟩,⟨(R Z2236 u108 108),(R Z5614 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2952 113),Z6622,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4038,(R (R Z7244 u30 30) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1344,(R Z5176 u106 106),Z1344,Z1344⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5780 u100 100),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3125 63),(R Z6774 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4343 u106 106),Z7384,(R u15 Z633 15)⟩,⟨Z1712,(R (R Z5276 u84 84) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2577 113),(R Z6064 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3268 63),Z6882,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4634,Z7646,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2004 104),(R (R Z5454 u96 96) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u38 Z2769 38),Z6318,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3536,(R Z7006 u70 70),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3799,(R Z7165 u108 108),(R Z162 u12 12)⟩,⟨(R u88 Z1159 88),(R (R Z5059 u84 84) u90 90),Z7765,(R u88 Z1159 88)⟩,⟨(R Z2264 u12 12),(R Z5666 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2992,Z6696,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R Z7267 u108 108),(R u65 Z447 65)⟩,⟨Z1393,(R Z5204 u84 84),Z1393,Z1393⟩,⟨Z2467,(R Z5845 u106 106),Z2467,Z2467⟩,⟨Z3177,Z6817,Z3177,Z3177⟩⟩,⟨⟨(R Z695 u30 30),(R Z4420 u90 90),(R (R Z7441 u30 30) u94 94),(R Z695 u30 30)⟩,⟨(R Z1812 u100 100),(R Z5304 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,(R (R Z6126 u30 30) u94 94),Z2645,Z2645⟩,⟨Z3319,(R Z6913 u70 70),Z3319,Z3319⟩⟩,⟨⟨Z923,Z4676,Z7677,Z923⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5520 u90 90),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6450 u30 30) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,(R Z7032 u70 70),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,Z7069,(R u65 Z28 65)⟩,⟨Z985,Z4764,(R (R Z7704 u30 30) u94 94),Z985⟩,⟨Z2141,(R Z5561 u90 90),Z2141,Z2141⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6520 u30 30) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3861,Z7192,Z261⟩,⟨Z1239,(R Z5095 u106 106),(R Z7810 u108 108),Z1239⟩,⟨Z2344,(R Z5739 u96 96),Z2344,Z2344⟩,⟨(R u127 Z3062 127),(R Z6729 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4240 u84 84),Z7322,(R u15 Z525 15)⟩,⟨Z1491,(R (R Z5233 u84 84) u90 90),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z5982,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3229 u94 94),Z6842,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4513 u96 96) u100 100),(R (R Z7587 u30 30) u94 94),(R u79 Z745 79)⟩,⟨(R u38 Z1874 38),(R (R Z5363 u96 96) u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2695 u84 84),Z6198,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3417,(R Z6973 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R (R Z7119 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z1059,Z4797,(R (R Z7727 u30 30) u94 94),Z1059⟩,⟨Z2157,(R Z5586 u90 90),Z2157,Z2157⟩,⟨Z2912,Z6572,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),(R Z3982 u84 84),Z7229,(R u79 Z340 79)⟩,⟨Z1296,(R Z5149 u100 100),(R Z7845 u108 108),Z1296⟩,⟨Z2361,(R (R Z5768 u100 100) u106 106),Z2361,Z2361⟩,⟨Z3106,Z6755,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z605 76),Z4294,Z7353,(R u76 Z605 76)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5262 u84 84) u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),Z6026,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3256 127),(R Z6869 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4552 u96 96),Z7630,(R u15 Z768 15)⟩,⟨(R u38 Z1934 38),(R Z5399 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2743 113),(R (R Z6252 u30 30) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R (R (R Z6991 u30 30) u70 70) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R Z7140 u108 108),(R u65 Z118 65)⟩,⟨(R u88 Z1103 88),(R (R Z4861 u100 100) u106 106),Z7746,(R u88 Z1103 88)⟩,⟨Z2241,(R Z5634 u106 106),Z2241,Z2241⟩,⟨(R u113 Z2958 113),Z6660,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4126,Z7248,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1366,Z5188,Z1366,Z1366⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5784 u100 100),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3139 63),(R (R Z6782 u30 30) u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4354,(R Z7389 u108 108),(R u79 Z647 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5290 u84 84),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2598 49),(R Z6072 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3272 63),(R Z6893 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z864,(R Z4650 u106 106),Z7650,Z864⟩,⟨(R u104 Z2010 104),(R Z5467 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2781,(R (R Z6406 u30 30) u94 94),Z2781,Z2781⟩,⟨Z3553,(R Z7012 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3826,Z7171,(R Z167 u12 12)⟩,⟨Z1167,(R Z5067 u84 84),(R Z7771 u108 108),Z1167⟩,⟨Z2300,(R (R Z5709 u96 96) u100 100),Z2300,Z2300⟩,⟨(R (R Z3014 u90 90) u106 106),Z6706,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z455,Z4182,(R Z7278 u108 108),Z455⟩,⟨Z1398,(R (R Z5208 u84 84) u90 90),Z1398,Z1398⟩,⟨(R Z2478 u40 40),(R Z5850 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3200 u30 30),(R Z6824 u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z710,(R Z4444 u106 106),Z7450,Z710⟩,⟨Z1817,(R Z5309 u84 84),Z1817,Z1817⟩,⟨Z2656,Z6138,Z2656,Z2656⟩,⟨Z3327,(R Z6919 u70 70),Z3327,Z3327⟩⟩,⟨⟨Z941,Z4688,Z7682,Z941⟩,⟨Z2089,(R (R Z5534 u90 90) u96 96),Z2089,Z2089⟩,⟨(R u127 Z2840 127),(R Z6474 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,Z7037,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34104 ok34104)
