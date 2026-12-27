import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s26925 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178801) (lf 9002893916859104002108) (lf 155653)) (node (lf 127555698237606) (lf 1080983764853276688) (lf 127555698237606) (lf 127555698237606)) (node (lf 6241787973) (lf 8265069186607118663734) (lf 6241787973) (lf 6241787973)) (node (lf 7584161833) (lf 8707854071681992327180) (lf 7584161833) (lf 7584161833))) (node (node (lf 85771370446980) (lf 3211625) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339638579221) (lf 1135009369000722456) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410953375891) (lf 1008923972329013334) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192074449) (lf 8560199058696801173524) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330428900450345598996) (lf 927831143905607708) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115288719529) (lf 8265069172313467502620) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510256153) (lf 1062954526829281322) (lf 6510256153) (lf 6510256153)) (node (lf 113643749955258445950943288) (lf 936839987327270950) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1564815) (lf 864776894657298448) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268288176160) (lf 8855301942174068244526) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8657838173) (lf 1099005865245966440) (lf 8657838173) (lf 8657838173)) (node (lf 2023663) (lf 8707691962986127622194) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3391803) (lf 8117459212916736180292) (lf 1335443)) (node (lf 15906349197) (lf 963856087935844376) (lf 15906349197) (lf 15906349197)) (node (lf 100949364644900102929465358) (lf 8265069188806141919290) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 6936741465019331723284) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605750796) (lf 3375481) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325524299797) (lf 1080980466318344216) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135158293) (lf 860280996711710732) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 103358119936036) (lf 7986896979) (lf 7986896979))) (node (node (lf 8043618171440365453450) (lf 107214061633582) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 9298239962830412316700) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 882810542271004722) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 882806686598234160) (lf 2072701) (lf 2072701))) (node (node (lf 123158188531868) (lf 864786790262095888) (lf 123158188531868) (lf 123158188531868)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 990868890009763852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 9002902918560800620594) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 8707908145663846449220) (lf 4765048839)) (node (lf 1071961176664260774) (lf 954858784151683096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436465169) (lf 8265069192104676802624) (lf 5436465169) (lf 5436465169)) (node (lf 16175177957) (lf 8560090972305744085012) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161436819) (lf 3441023) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 756690507358601244) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 105013292859412) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 1062947375842476068) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 103914654638221) (lf 1080971125838446656) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 8855392010868080934952) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605853) (lf 990896933730746424) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 1044942872669356080) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 56628540203047) (lf 954863182198259728) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044231) (lf 102262634922036) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 8117369110137863028748) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 8707908135768241799218) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1138699) (lf 3391835) (lf 8560280156475442823248) (lf 1138699)) (node (lf 32439284441139) (lf 138546787024920) (lf 32439284441139) (lf 32439284441139)) (node (lf 15034097870) (lf 9298239982621621616704) (lf 15034097870) (lf 15034097870)) (node (lf 16040911023) (lf 7674692292762348781588) (lf 16040911023) (lf 16040911023))) (node (node (lf 116558702747794) (lf 13087211536) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524816023607) (lf 1080949679992504348) (lf 66524816023607) (lf 66524816023607)) (node (lf 999917328870719638) (lf 105015977410596) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147507) (lf 1062957271447273508) (lf 8121147507) (lf 8121147507))) (node (node (lf 221207) (lf 3489857552) (lf 221207) (lf 221207)) (node (lf 139101174472861) (lf 7822239238048180518958) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890928797) (lf 936857586962661446) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056879) (lf 1044949469739221040) (lf 1056879) (lf 1056879))) (node (node (lf 8486322021408760414342) (lf 981890277923356688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 1135023662652096564) (lf 6107553867) (lf 6107553867)) (node (lf 7449927751) (lf 8560172032700990390284) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 7674755362948341383224) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 8707773033276978577468) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 123153356161040) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241787917) (lf 8265123229802647207990) (lf 6241787917) (lf 6241787917)) (node (lf 132506789388457) (lf 81367081975828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3154239499) (lf 3375473) (lf 3154239499) (lf 3154239499)) (node (lf 64325524299827) (lf 981890277923356696) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206032956583854226) (lf 8855446081551400173658) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419314385) (lf 8560226080294565445652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959644179) (lf 837765199141748782) (lf 3959644179) (lf 3959644179)) (node (lf 12416630952) (lf 8265096193911231774748) (lf 12416630952) (lf 12416630952)) (node (lf 991329) (lf 105015977410608) (lf 991329) (lf 991329)) (node (lf 8389615675) (lf 936842186350526506) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830097) (lf 1080949679992307728) (lf 2214830097) (lf 2214830097)) (node (lf 869299194305118368) (lf 927837188803641390) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 141302345375905) (lf 6936642381429482881036) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445859000902036996286) (lf 8707709977384637136946) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 8560199085085080240196) (lf 2483134469)) (node (lf 129754989936780) (lf 85769960259608) (lf 129754989936780) (lf 129754989936780)) (node (lf 114912858300559) (lf 9298113878533520130106) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 882786895388868628) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1080981565829988376) (lf 1499191) (lf 1499191)) (node (lf 7852433477) (lf 860290892316508172) (lf 7852433477) (lf 7852433477)) (node (lf 111830139851395719213236274) (lf 114354578391076) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 51131384569877) (lf 10939727924) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 8855220874082240544808) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855771) (lf 945860937054306354) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 1062950674377408560) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 417827) (lf 1080959575597105168) (lf 417827) (lf 417827)) (node (lf 125358554259650) (lf 954863182198259764) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876163) (lf 8560054939110678544396) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 8560199075189475590194) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1630343) (lf 3457357) (lf 8560235114981610897478) (lf 1630343)) (node (lf 35737416622121) (lf 1080959575597105176) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434513) (lf 8855392024062220468288) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 7231952420594004721684) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 10938941456) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 7084333436405832597532) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 860288693830090772) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582258228) (lf 1044936275599491108) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 121506572181645) (lf 981897979403911246) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 1080956277599633448) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 909832140706365500) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653501) (lf 945864778902454320) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88859811120682653817520134) (lf 100063611633680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 981890277923356724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 7453313345080875483148) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 7674692312553558081592) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 9003002015344788996178) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 963870381587218456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033618231379) (lf 8265123242996786741326) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 9002857866071852417044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 10939170840) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 8264961085922410414108) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510272597) (lf 115461539381284) (lf 6510272597) (lf 6510272597)) (node (lf 113038991888536552793096246) (lf 1098987168514752548) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 778263) (lf 113254932348944) (lf 778263) (lf 778263)) (node (lf 532543) (lf 819750797746552878) (lf 532543) (lf 532543)) (node (lf 1135030266232520860) (lf 1044946177043005514) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 1098993765584617520) (lf 1007711) (lf 1007711))) (node (node (lf 31338833174565) (lf 1135012667535654928) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 119854821228596) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577798375) (lf 8560181039900245147660) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 8560226100085774745656) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 8707800054874742849596) (lf 1335429)) (node (lf 11745452171) (lf 138546787581968) (lf 11745452171) (lf 11745452171)) (node (lf 7315431437) (lf 9298167919530025418806) (lf 7315431437) (lf 7315431437)) (node (lf 131957033566376) (lf 882786895388770324) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286629) (lf 1135012667535654936) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933445) (lf 1080987063925211232) (lf 5704933445) (lf 5704933445)) (node (lf 1153054011731837136) (lf 8707854076080038838292) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537361555) (lf 954858789453594670) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 963856090218020892) (lf 67623924949035) (lf 67623924949035)) (node (lf 12691900407449786155032) (lf 114362027737136) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980599003) (lf 8117414162626811232298) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362346521) (lf 92362466721808) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231119008) (lf 8855401021365870575662) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005126304) (lf 8559955859918876213260) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067553) (lf 7674728338052042227762) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 8560226106682844512324) (lf 4630814725)) (node (lf 61026184060967) (lf 864783491727163416) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125297862) (lf 8855419042361449857082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501035) (lf 1044916484390125588) (lf 8389501035) (lf 8389501035))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 119854821228568) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 936853735249412108) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 846774590507466788) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663781805736230924) (lf 1008906383028650038) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 92367030222888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 1098976173398417458) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 990895278289027120) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10773132748219717271556) (lf 102258474123280) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026937276495052932) (lf 100063611633716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 891789696731316236) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 8560226096787239862322) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 8707800062571324244042) (lf 13355901063)) (node (lf 62126769446959) (lf 102258474123288) (lf 62126769446959) (lf 62126769446959)) (node (lf 7584096337) (lf 8855401031261475225664) (lf 7584096337) (lf 7584096337)) (node (lf 7449731119) (lf 7748461254658811691028) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980732527781374738436) (lf 105564055535632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 8855220867485170778140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 945860935041040404) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664576213) (lf 936852081955274788) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117288054694580748428) (lf 1080981569252753494) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11658900734477227950108) (lf 864786790262145070) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8389369885) (lf 1098983325056270396) (lf 8389369885) (lf 8389369885)) (node (lf 139104127525053) (lf 1098987168514752560) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 100616656707719) (lf 981886979388424208) (lf 100616656707719) (lf 100616656707719)) (node (lf 663623) (lf 1135012667535654964) (lf 663623) (lf 663623)) (node (lf 16443580645) (lf 8707691942095406694412) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 7453367412465659838520) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624369291) (lf 3473761) (lf 13624369291) (lf 13624369291)) (node (lf 133603213598867) (lf 1135007169977434136) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020455122562727954) (lf 963886876543598676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722499121) (lf 7748515297854340235284) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159251) (lf 107215269134360) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 8855274910680699322396) (lf 66524279119913) (lf 66524279119913)) (node (lf 794711) (lf 134153237332004) (lf 794711) (lf 794711)) (node (lf 16577781943) (lf 990906273405468708) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319055) (lf 123151744958480) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 8043618181331607306286) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 1044949475577888848) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 1062977062656868400) (lf 2105595) (lf 2105595))) (node (node (lf 57728185999399) (lf 1008922871206674448) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315529803) (lf 131949449314356) (lf 7315529803) (lf 7315529803)) (node (lf 16040911015) (lf 8707773006888699510796) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 9003056044246666379320) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 9003002003250161090620) (lf 1335431)) (node (lf 8633913991695749628042) (lf 837755296490422296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285802479628) (lf 8265006138411358617658) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7181262891) (lf 1062930883167944724) (lf 7181262891) (lf 7181262891))) (node (node (lf 927837190347636870) (lf 3309941) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325255864357) (lf 113257751363608) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045651) (lf 107764958093380) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986913395) (lf 9003074038853966594068) (lf 7986913395) (lf 7986913395))) (node (node (lf 12550627475) (lf 1008913530592428078) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 8855446047466539712540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 129755190755376) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 882803388063301680) (lf 16846250203) (lf 16846250203))) (node (node (lf 6510092321) (lf 1134999473395925008) (lf 6510092321) (lf 6510092321)) (node (lf 680003) (lf 981880384332185646) (lf 680003) (lf 680003)) (node (lf 942181) (lf 846753699786424332) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 9002893911361545863218) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 9002956971651933814852) (lf 10000375941)) (node (lf 91277957943850287122137102) (lf 819750793317302296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092016033906830) (lf 9298167921729048674362) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 7231925398996240449556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1135030259721961496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 1044940126306500620) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 936846584397053988) (lf 16846315699) (lf 16846315699))) (node (node (lf 121506572230797) (lf 1080966176089964602) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 882810542673657912) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 891820483057057840) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10773348927598900822020) (lf 131948911951888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302181895) (lf 963872580610506804) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 990868890009862156) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 9002956961756329164850) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11275387012) (lf 3277139) (lf 8707908148962381332554) (lf 11275387012)) (node (lf 62125695639569) (lf 117653515960344) (lf 62125695639569) (lf 62125695639569)) (node (lf 7583965201) (lf 981890279936835648) (lf 7583965201) (lf 7583965201)) (node (lf 16175194287) (lf 9002839851673342902292) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840616371656237060) (lf 123158389325840) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772813337) (lf 837755296490618908) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839151175) (lf 1098983322371915796) (lf 5839151175) (lf 5839151175)) (node (lf 138554908754132) (lf 909834881834975268) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 8117414157133615890572) (lf 123158389522528) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 95665565106222) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766869) (lf 990899682979577924) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513899808129212) (lf 1062960569982206000) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005338427527) (lf 1135009369000722448) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047094341) (lf 981901273039798324) (lf 7047094341) (lf 7047094341)) (node (lf 16443547845) (lf 7305793435686459179020) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 8560172056890246201400) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1140957189) (lf 3162467) (lf 1140957189) (lf 1140957189)) (node (lf 1089973376418857106) (lf 963872580610506776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211795902611) (lf 9298167936022699835476) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991730552880) (lf 9002893894868871446548) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429905047) (lf 10939727896) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 8265006121918684200988) (lf 66524816023577) (lf 66524816023577)) (node (lf 712729) (lf 882810541734133802) (lf 712729) (lf 712729)) (node (lf 8121131113) (lf 1062970465587003428) (lf 8121131113) (lf 8121131113))) (node (node (lf 1564827) (lf 783712100156669968) (lf 1564827) (lf 1564827)) (node (lf 1581121) (lf 7822284274044454305838) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 1044956072647655516) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 7231952437086679138354) (lf 2105535) (lf 2105535))) (node (node (lf 12416524455) (lf 1008923970718318608) (lf 12416524455) (lf 12416524455)) (node (lf 5033730061) (lf 837769594302578742) (lf 5033730061) (lf 5033730061)) (node (lf 9076870068535266164902) (lf 8707800028486463782924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 7748515319844572790844) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 8560181066288524214332) (lf 90119)) (node (lf 1400875) (lf 119854821228560) (lf 1400875) (lf 1400875)) (node (lf 7315529797) (lf 8265096208204882935862) (lf 7315529797) (lf 7315529797)) (node (lf 8121032745) (lf 8707908114877520871436) (lf 8121032745) (lf 8121032745))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 927847081589604376) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056162730178) (lf 9298167937122211463254) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303419347177) (lf 8707773011286746021908) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269787) (lf 1080953531236483100) (lf 1269787) (lf 1269787)) (node (lf 105565532897448) (lf 927827293198991388) (lf 105565532897448) (lf 105565532897448)) (node (lf 991317) (lf 1098983323848310826) (lf 991317) (lf 991317)) (node (lf 2056315) (lf 7231925408891845099558) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627507527822) (lf 954848888546885648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268019740704) (lf 864786794020339758) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 106390194929471084095471648) (lf 1099008064269221996) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 9002839868166017318962) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3440955) (lf 8560181070686570725444) (lf 1597587)) (node (lf 12617859212) (lf 981870486713761816) (lf 12617859212) (lf 12617859212)) (node (lf 100949364644900102929432590) (lf 8265096210403906191418) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 801722100888240148) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072140) (lf 3424633) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 116556286296088) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820741) (lf 105012756086796) (lf 6241820741) (lf 6241820741)) (node (lf 7986896947) (lf 107756703318052) (lf 7986896947) (lf 7986896947))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 1134992876326813724) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 1004410480989077554) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019293) (lf 936849882931986480) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 303139) (lf 954858784151683088) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1135002771931463726) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1044912086343516172) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 7674755359649806499890) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1171591) (lf 3342663) (lf 9003056050843736145988) (lf 1171591)) (node (lf 1071961176664260750) (lf 963865983540641816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436465169) (lf 927847084408291392) (lf 5436465169) (lf 5436465169)) (node (lf 16980517101) (lf 8707664924895688933396) (lf 16980517101) (lf 16980517101))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 783712100559470620) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 860280997248581652) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867061) (lf 1098976173398310948) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 121506840682637) (lf 105561169854499) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860085) (lf 954855488033030184) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321749) (lf 1044940129259290680) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 1062957271447273520) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88858040197222780681601030) (lf 981884780365135888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575865442498) (lf 1135009369000722484) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047258149) (lf 8560090967907697573900) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 9003056040948131495986) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2885787659) (lf 3473755) (lf 8707854109065387671632) (lf 2885787659)) (node (lf 63225878470707) (lf 864791188308672536) (lf 63225878470707) (lf 63225878470707)) (node (lf 16107839694) (lf 1135012667536113728) (lf 16107839694) (lf 16107839694)) (node (lf 16040714415) (lf 8117414150532183326740) (lf 16040714415) (lf 16040714415))) (node (node (lf 116558232961156) (lf 107212852920344) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772715033) (lf 85769960456220) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 107764957872164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 1098986069003108388) (lf 8121147479) (lf 8121147479))) (node (node (lf 221199) (lf 100059182202896) (lf 221199) (lf 221199)) (node (lf 16980091037) (lf 8043600166933097791534) (lf 16980091037) (lf 16980091037)) (node (lf 139103322218653) (lf 1044943978019749958) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 1062963868517138480) (lf 1056863) (lf 1056863))) (node (node (lf 8486322024707295297670) (lf 1008911876090232848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 1008923970718318644) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986798631) (lf 8707745985290935238668) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 8117477220718175928376) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 9002920938456868274236) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1135030259721961488) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315529741) (lf 8855419040162426601526) (lf 7315529741) (lf 7315529741)) (node (lf 131957033582820) (lf 801722100888141844) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5301723147) (lf 3457393) (lf 5301723147) (lf 5301723147)) (node (lf 29140480991253) (lf 1008911876090232856) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056095482002) (lf 1008926171352268890) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445818464107210014928) (lf 9002947938064399990804) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6107127827) (lf 864786796906020910) (lf 6107127827) (lf 6107127827)) (node (lf 12886417576) (lf 8855392004271011168284) (lf 12886417576) (lf 12886417576)) (node (lf 794649) (lf 122608163455024) (lf 794649) (lf 794649)) (node (lf 8255135803) (lf 7231925411090868355114) (lf 8255135803) (lf 8255135803))) (node (node (lf 4362346525) (lf 85769960259600) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151800) (lf 8855392014166615818286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 7231790286609372577804) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2105473) (lf 9002857882564526833714) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 8707773037675025088580) (lf 4630618117)) (node (lf 15839232140) (lf 1134992876326060056) (lf 15839232140) (lf 15839232140)) (node (lf 131405666967751) (lf 8265105217603160948794) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 891794094777827348) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 117655797940248) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704818709) (lf 882810539720867852) (lf 5704818709) (lf 5704818709)) (node (lf 16577896691) (lf 127550328537124) (lf 16577896691) (lf 16577896691))) (node (node (lf 85835946946058649289785356) (lf 8053612596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260109979) (lf 783718702192640040) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675210) (lf 990896933328093234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 1098979471933243440) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368227) (lf 95665565057040) (lf 1368227) (lf 1368227)) (node (lf 116561454579844) (lf 981884780365135924) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876131) (lf 828739301008605196) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 9002920932959310135346) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 8560280150977884684358) (lf 11208351879)) (node (lf 26941189333009) (lf 95665565057048) (lf 26941189333009) (lf 26941189333009)) (node (lf 794705) (lf 954868682172563520) (lf 794705) (lf 794705)) (node (lf 7584211023) (lf 7305739396888977145876) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190542357) (lf 13086425104) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 7822203199355556839452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 860290892853379092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434528969722038816768052) (lf 1062950674377408548) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121508719730837) (lf 1008919577168183374) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311901) (lf 9298239969427482083368) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369941) (lf 945860937725395004) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 990900775847247920) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 100617059377319) (lf 1135007169977434128) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436399685) (lf 1008911876090232884) (lf 5436399685) (lf 5436399685)) (node (lf 7852564517) (lf 7674674273965792755724) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 8560136028093227171896) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 8707908158857985982556) (lf 13624254603)) (node (lf 102816619585683) (lf 1008906378532012056) (lf 102816619585683) (lf 102816619585683)) (node (lf 63228026200147) (lf 1008919574282502222) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129856946225) (lf 7305793440084505690132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691192343) (lf 107214597963800) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 8855256896282189807644) (lf 35737953542169) (lf 35737953542169)) (node (lf 712789) (lf 120959097602084) (lf 712789) (lf 712789)) (node (lf 16577880279) (lf 990902974870536228) (lf 16577880279) (lf 16577880279))) (node (node (lf 86441664369572614215221262) (lf 116553869885456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 9297978763947629002798) (lf 516155) (lf 516155)) (node (lf 1135028616763703452) (lf 1062960575552520266) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974959) (lf 1044956066809086000) (lf 974959) (lf 974959))) (node (node (lf 57727112241189) (lf 1008919572671741968) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 1080987063388209204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257863) (lf 7674755338759085572108) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 8707800052675719594040) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 9002947960054632546364) (lf 1597573)) (node (lf 15772016811) (lf 783712100156669976) (lf 15772016811) (lf 15772016811)) (node (lf 7315628045) (lf 1080963974181027894) (lf 7315628045) (lf 7315628045)) (node (lf 1925227) (lf 891794094777729044) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3424627) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286613) (lf 954876376337989656) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852433491) (lf 9298240000213807661152) (lf 7852433491) (lf 7852433491)) (node (lf 1153054011731804368) (lf 9003001981259928535060) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537361547) (lf 963865988708352046) (lf 10537361547) (lf 10537361547)) (node (lf 67623924883483) (lf 8265123215508996046876) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 115461539381296) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 7674728333653995716650) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509830169) (lf 864783491727163408) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 963865985822670894) (lf 565315) (lf 565315)) (node (lf 1153045214564843680) (lf 8707529812508821061644) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067521) (lf 7748515314347014651954) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1155205) (lf 3440961) (lf 8707800059272789360708) (lf 1155205)) (node (lf 25841409253391) (lf 954855485616750616) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191291231262545068174) (lf 981886981401952314) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389533805) (lf 1098959680723877908) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 1135026961187029016) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045589) (lf 945860934504169484) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 882803388063301668) (lf 16577880275) (lf 16577880275))) (node (node (lf 86322065875085) (lf 1080963977066709046) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 7084369471799921393704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 1098983324385181746) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 1044938474622779440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10773348927599102173218) (lf 105557411659792) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1630279) (lf 1135007169977434164) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 909804095509233676) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 8707800049377184710706) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 8560235117180634153034) (lf 13356032135)) (node (lf 62125695688721) (lf 105557411659800) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510223377) (lf 963875881427320896) (lf 6510223377) (lf 6510223377)) (node (lf 16175194347) (lf 8117396136133673811988) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840616371656237074) (lf 107215269134352) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653868811560468630) (lf 783712105122873372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 990896931314827284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 990895278289027108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414157133615939732) (lf 1080983768276009050) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559227) (lf 954858784151732270) (lf 12953559227) (lf 12953559227)) (node (lf 123709890978005) (lf 891820491177246788) (lf 123709890978005) (lf 123709890978005)) (node (lf 9445872513900345131228) (lf 936859778536783920) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005875314855) (lf 1008908577555300368) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094343) (lf 1008919572671742004) (lf 7047094343) (lf 7047094343)) (node (lf 15638241477) (lf 7674692288364302270476) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 7674728341350577111096) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624500363) (lf 3490145) (lf 13624500363) (lf 13624500363)) (node (lf 837769598262853778) (lf 864793387331960856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102158438020456222074355730) (lf 9298122900026426048596) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129454063665) (lf 8117450179329202356244) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429642899) (lf 113262784528408) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 837755300651417628) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120967255) (lf 860288695038050342) (lf 8120967255) (lf 8120967255)) (node (lf 16577650871) (lf 1044949469739221028) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564833) (lf 131948911722512) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 8264979110216524578862) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 1098992671106433104) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 1099005860212703280) (lf 2105591) (lf 2105591))) (node (node (lf 31339370061861) (lf 1080980466318344208) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436432397) (lf 1135039055815114804) (lf 5436432397) (lf 5436432397)) (node (lf 16577781959) (lf 9002920912068589207564) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 7305793462074738245692) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 8707908141265799938108) (lf 1597575)) (node (lf 12684976269) (lf 864776894657298456) (lf 12684976269) (lf 12684976269)) (node (lf 12249124504285802430476) (lf 8855301948771138011194) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16040960235) (lf 1098959680723779604) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 3342709) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864341) (lf 1135020364117164056) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995624981) (lf 134153237332063) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255348851) (lf 801734195516096548) (lf 8255348851) (lf 8255348851))) (node (node (lf 14698111123) (lf 1080959579020197934) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 1008892086491807772) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 134153237332016) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250171) (lf 936846584397054000) (lf 16846250171) (lf 16846250171))) (node (node (lf 12953329821) (lf 95661001654288) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 1008901982096457774) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 882782497342259212) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 7748524321546269409330) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 8560280149878373056580) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 837765192095219736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 1080966173204283450) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 7305712375291212873748) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 131949449314328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785941) (lf 1044912086343999500) (lf 121510330785941) (lf 121510330785941)) (node (lf 16309182643) (lf 945853783786012708) (lf 16309182643) (lf 16309182643))) (node (node (lf 121508719730843) (lf 1008911880586788928) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026805) (lf 8855301938875533361192) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241869909) (lf 909832140437930040) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245789) (lf 909834881834975280) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1368103) (lf 8053489680) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 981886979388424244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 1044912086343614476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 8560280139982768406578) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11275387012) (lf 3293523) (lf 9003056054142271029322) (lf 11275387012)) (node (lf 62126769446929) (lf 123151745187864) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192721) (lf 1008911877701107776) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943823) (lf 7231970434992514236436) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670547) (lf 131952334995472) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136309) (lf 864776894657495068) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 105014769303588) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615636) (lf 936856480001851428) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 270363) (lf 1135039058432458864) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 1135002771930906670) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733455517) (lf 1044942878508122180) (lf 121510733455517) (lf 121510733455517)) (node (lf 9335178535360133824700) (lf 1098989367538040880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6715398561535624495238) (lf 927847081589604368) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 860229) (lf 1008922871206674484) (lf 860229) (lf 860229)) (node (lf 1099008067021611204) (lf 7453367388276404027404) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440927) (lf 8707746009480191049784) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1946296333) (lf 3260771) (lf 1946296333) (lf 1946296333)) (node (lf 8929061901273685835922) (lf 1008908577555300376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361361107) (lf 1080980466855444564) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279994892218925104) (lf 8560181044298291658772) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 31337759301653) (lf 13087211544) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279021593) (lf 8855301932278463594524) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120885273) (lf 909832139498405930) (lf 8120885273) (lf 8120885273)) (node (lf 66528306077753) (lf 1098999263142838308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1826971) (lf 85765396856848) (lf 1826971) (lf 1826971)) (node (lf 35738222010417) (lf 7896071250339426730030) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827031) (lf 1062970471157170268) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7674674294856513683506) (lf 2056439) (lf 2056439))) (node (node (lf 128105521160359) (lf 1080981565829988368) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315628107) (lf 8855301946572114755638) (lf 7315628107) (lf 7315628107)) (node (lf 1908841) (lf 9002947933666353479692) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 8117450201319434911804) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 8117477222917199183932) (lf 155655)) (node (lf 32438747488267) (lf 1135026961187029008) (lf 32438747488267) (lf 32438747488267)) (node (lf 5436383245) (lf 8855392018564662329398) (lf 5436383245) (lf 5436383245)) (node (lf 108807751488355205487820840) (lf 9003056020057410568204) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3154255887) (lf 3309933) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834789) (lf 954868679756480536) (lf 33538661834789) (lf 33538661834789)) (node (lf 8043744303020015894674) (lf 1080981566367072342) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856721) (lf 9002920916466635718676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959660571) (lf 95668450787374) (lf 3959660571) (lf 3959660571)) (node (lf 105565532897448) (lf 7896161312436369653788) (lf 105565532897448) (lf 105565532897448)) (node (lf 696345) (lf 105015306240048) (lf 696345) (lf 696345)) (node (lf 8389615731) (lf 9002812839971183280166) (lf 8389615731) (lf 8389615731))) (node (node (lf 1318945) (lf 981870486713761808) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 9298023799943902789678) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345474257) (lf 6567707499954620760076) (lf 141302345474257) (lf 141302345474257)) (node (lf 1958111) (lf 7674692309255023198258) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7674755369545411149892) (lf 7158066364012550996100)) (node (lf 15839232170) (lf 1008892084880637976) (lf 15839232170) (lf 15839232170)) (node (lf 114912858300615) (lf 8855392020763685584954) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 828743699055116308) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090458612408334) (lf 3449251) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 93091568025198314593337380) (lf 1135023662652096536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852499029) (lf 860285394758287372) (lf 7852499029) (lf 7852499029)) (node (lf 8255332403) (lf 108856349163556) (lf 8255332403) (lf 8255332403))) (node (node (lf 33537051025429) (lf 123156241842228) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393243) (lf 783718697629237288) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139083) (lf 909832140035276850) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 990893079265738800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 319523) (lf 963865983540641808) (lf 319523) (lf 319523)) (node (lf 696389) (lf 837769590141796404) (lf 696389) (lf 696389)) (node (lf 1925349) (lf 1062926485121433612) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 7748542335944778924082) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1237127) (lf 3375437) (lf 9003074065242245660740) (lf 1237127)) (node (lf 1071961176664227982) (lf 981880382318559256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192783) (lf 7896161332227578953792) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484325) (lf 9002812830075578630164) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 6715398554930970476572) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 105013292957716) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305913909) (lf 846777889042399268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121508719763613) (lf 105564055994432) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 8855446054063609479208) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402717) (lf 1098983324787834936) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719037) (lf 1098986069003108400) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88859811120685952419553314) (lf 1008906378532012048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 963883583311200390) (lf 927847081589604404) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852630117) (lf 9002812825677532119052) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 9003074055346641010738) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885902347) (lf 3490139) (lf 9003002014245277368400) (lf 2885902347)) (node (lf 92484965266054652776169490) (lf 927841584031383576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131956429430990) (lf 8265096221399022469198) (lf 131956429430990) (lf 131956429430990)) (node (lf 8855513644349823500462) (lf 8560136008302017871892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848892909928580) (lf 95668450738200) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136297) (lf 1134992876326256668) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108007568553853078) (lf 111063492804644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 936857579513495588) (lf 8121147447) (lf 8121147447))) (node (node (lf 778267) (lf 102258473893904) (lf 778267) (lf 778267)) (node (lf 1135012671898730652) (lf 8264961095818015064110) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053717661) (lf 936859785985917002) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007735) (lf 1098992666072973360) (lf 1007735) (lf 1007735))) (node (node (lf 1384489) (lf 1080969471201902608) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 117655797940276) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 6912794663) (lf 9002893890470824935436) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 8707773031077955321912) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 8117504244514963456060) (lf 1138821)) (node (lf 10994736881380117200906) (lf 131949449314320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7315628101) (lf 8855446061760190873654) (lf 7315628101) (lf 7315628101)) (node (lf 128108541542568) (lf 828743699055018004) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5301985295) (lf 3482023) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412517) (lf 1080969471201902616) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 9298167939321234718810) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 8117513229723985657876) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6107127819) (lf 878307492130979886) (lf 6107127819) (lf 6107127819)) (node (lf 33539064487979) (lf 954848890963263516) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967193) (lf 107764957872176) (lf 8120967193) (lf 8120967193)) (node (lf 16980599027) (lf 7674647268860702900266) (lf 16980599027) (lf 16980599027))) (node (node (lf 6509830173) (lf 1134992876326060048) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 954858786567913518) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1013431976714698912) (lf 7453151215494289850380) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658067577) (lf 7305793456577180106802) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 9002920942854914785348) (lf 2483200005)) (node (lf 1433647) (lf 92362466721816) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 963872582892437562) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023324234301610) (lf 936830091722620948) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796951) (lf 1135024762163740696) (lf 31339772796951) (lf 31339772796951)) (node (lf 7852433429) (lf 891817738975625228) (lf 7852433429) (lf 7852433429)) (node (lf 16846332147) (lf 134148203610148) (lf 16846332147) (lf 16846332147))) (node (node (lf 85837127663781805736280084) (lf 13087211572) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 864783491727261736) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675162) (lf 1044940128856637490) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 891816085010481200) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1400995) (lf 1135002771930857488) (lf 1400995) (lf 1400995)) (node (lf 125357547602052) (lf 1008906378532012084) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925351) (lf 846753699786522636) (lf 1925351) (lf 1925351)) (node (lf 1157563658807279808) (lf 7748569357542543196210) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 9003056051943247773766) (lf 13355835527)) (node (lf 62125695688745) (lf 1135002771930857496) (lf 62125695688745) (lf 62125695688745)) (node (lf 925777) (lf 9298113881832055013440) (lf 925777) (lf 925777)) (node (lf 7584210991) (lf 7453313349478921994260) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801155093) (lf 95668450738192) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 8043564128240474112028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 882810540257738772) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676543674628493180980) (lf 1098979471933243428) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121508719730829) (lf 1080977171206242382) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 819750793317351470) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820701) (lf 990896933999181884) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527037) (lf 1044943972181000240) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 96218610196615) (lf 864793387331960848) (lf 96218610196615) (lf 96218610196615)) (node (lf 581701) (lf 1080969471201902644) (lf 581701) (lf 581701)) (node (lf 6778560549) (lf 8117396131735627300876) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 9002857885863061717048) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 9003074078436385194076) (lf 13624270987)) (node (lf 133603213631667) (lf 1080963973643681816) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222141603906) (lf 9298167932724164952142) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695761) (lf 7453367392674450538516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838675991) (lf 107214866432024) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023605) (lf 819740902141902876) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120885333) (lf 127556167467044) (lf 8120885333) (lf 8120885333)) (node (lf 16577880247) (lf 1044946171204288548) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319067) (lf 117653515730960) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 7084387489496965791790) (lf 516151) (lf 516151)) (node (lf 1135030266232471708) (lf 1098989372571549770) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 974943) (lf 1062970465587003440) (lf 974943) (lf 974943))) (node (node (lf 31339370061863) (lf 113257751363600) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436432453) (lf 123153356161076) (lf 5436432453) (lf 5436432453)) (node (lf 15638257831) (lf 8117477196528920117260) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 9002947957855609290808) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 8560280145480326545468) (lf 1138823)) (node (lf 12550758539) (lf 85765396856856) (lf 12550758539) (lf 12550758539)) (node (lf 12249124504285802479684) (lf 9298239977124063477814) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7315742795) (lf 936830091722522644) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3178869) (lf 13892706439) (lf 13892706439)) (node (lf 64325524332597) (lf 963883575726948376) (lf 64325524332597) (lf 64325524332597)) (node (lf 5704933397) (lf 1135030259722158176) (lf 5704933397) (lf 5704933397)) (node (lf 1153054011597586640) (lf 8707908119275567382548) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12550643867) (lf 981880387217866798) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665770) (lf 981870488727535644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398278219) (lf 120959097602096) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 828760191729549360) (lf 16846315739) (lf 16846315739))) (node (node (lf 4362346513) (lf 1080956277062172688) (lf 4362346513) (lf 4362346513)) (node (lf 581699) (lf 8265123225404600696878) (lf 581699) (lf 581699)) (node (lf 843877) (lf 9002677717688710758412) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 8117450195821876772914) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1220741) (lf 3473729) (lf 9002947964452679057476) (lf 1220741)) (node (lf 61026049810471) (lf 92367030124568) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297806) (lf 8855446063959214129210) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501029) (lf 6789203541226405904404) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1080987063388209176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 990896930777956364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 891810587452260388) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914386186389) (lf 927843788759089210) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 819747499211669544) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321755) (lf 1098976173398679602) (lf 6510321755) (lf 6510321755)) (node (lf 114852565098911132447113276) (lf 1062952873400696880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10773348921001831055364) (lf 116553870114832) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5839118407) (lf 864793387331960884) (lf 5839118407) (lf 5839118407)) (node (lf 1925283) (lf 936825693676109836) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 9002947954557074407474) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11275387012) (lf 3539279) (lf 8560280153176907939914) (lf 11275387012)) (node (lf 35737416572945) (lf 113254932578328) (lf 35737416572945) (lf 35737416572945)) (node (lf 7583965201) (lf 8265123235300205346880) (lf 7583965201) (lf 7583965201)) (node (lf 16175194343) (lf 8560117993903508357140) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840614172431630340) (lf 113260637044752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 9297942725255005323292) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 1044940126843371540) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1135041812513980628) (lf 1098981670956531748) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414157133615939724) (lf 1080987066810892384) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 1008901980485484590) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218715) (lf 909834889686761540) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131196) (lf 945866977925742640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100617059360903) (lf 1080966172666970128) (lf 100617059360903) (lf 100617059360903)) (node (lf 860231) (lf 113257751363636) (lf 860231) (lf 860231)) (node (lf 16443613413) (lf 8560136003903971360780) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 7748515317645549535288) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 1089973376620322978) (lf 927843783054671896) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410953392339) (lf 9298140914424935563348) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225344864161882050265136) (lf 8560172037099036901396) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12282159239) (lf 123156241842200) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 9297996768450533867548) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510272537) (lf 860285396771553322) (lf 6510272537) (lf 6510272537)) (node (lf 1112522164304265398) (lf 1098992666072973348) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269911) (lf 8053260304) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 837765196256067630) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 1044950575089516626) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 1099008059235991600) (lf 2105583) (lf 2105583))) (node (node (lf 57727649128485) (lf 116556286296080) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241738821) (lf 138546787582004) (lf 6241738821) (lf 6241738821)) (node (lf 16577781927) (lf 8117504218126684389388) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 7453367414664683094076) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 9003056046445689634876) (lf 1204363)) (node (lf 15906349227) (lf 927827290380009496) (lf 15906349227) (lf 15906349227)) (node (lf 1695823) (lf 864793391090106426) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 6936723450620822208532) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398541) (lf 3252619) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538661720085) (lf 963886874261880856) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158341) (lf 860268902083624972) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 97859890708516) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550627467) (lf 1080971124630487086) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 9298167905236374257692) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 860288695843356722) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 1044932977064558640) (lf 16846119099) (lf 16846119099))) (node (node (lf 15100813469) (lf 819750793317302288) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 9298167915131978907694) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 909804095509135372) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 8117459203021131530290) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 8707854102468317904964) (lf 13221666949)) (node (lf 96218744414351) (lf 864786790262095896) (lf 96218744414351) (lf 96218744414351)) (node (lf 663631) (lf 9298239979323086733370) (lf 663631) (lf 663631)) (node (lf 16980484331) (lf 7453286327881157722132) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1135039055815114776) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 1062954524816015372) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 990889780730806308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88521223348365) (lf 1008913531800387648) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 864783495485456424) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369947) (lf 936853738202202168) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245757) (lf 936856480001851440) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 30239724216359) (lf 138546787024912) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 1008908577555300404) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 1062926485121531916) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 8707854092572713254962) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1376390) (lf 3293529) (lf 9003074068540780544074) (lf 1376390)) (node (lf 11216124835161333678120) (lf 131948911951896) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132506252353743) (lf 9298167925027583557696) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943791) (lf 7305757411287486660628) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670533) (lf 131954482479120) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558569) (lf 954848888547082268) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 12818186276) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 990899676335603748) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 270359) (lf 85763786211344) (lf 270359) (lf 270359)) (node (lf 12953559197) (lf 6863008546213539004462) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766813) (lf 1062957277017636932) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872510601273245884) (lf 945870276460675120) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8486322024707362447522) (lf 954868679756480528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 860241) (lf 1080980466318344244) (lf 860241) (lf 860241)) (node (lf 7047274567) (lf 7674728317161321299980) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 7674737348549831868472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10537246859) (lf 3309923) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286643) (lf 1080966172666970136) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410819158163) (lf 1135023662652391508) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 9002902902068126203924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910037) (lf 138551552344088) (lf 1677910037) (lf 1677910037)) (node (lf 94300641405253634983526424) (lf 864776898415689756) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 794709) (lf 990896932791222314) (lf 794709) (lf 794709)) (node (lf 8121131065) (lf 1099005860212703268) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237135) (lf 819740897712504848) (lf 1237135) (lf 1237135)) (node (lf 96716463925156082222497824) (lf 8043645202929371578414) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1827023) (lf 1098999268176199772) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 8117396152626348228658) (lf 2056431) (lf 2056431))) (node (node (lf 15637749927) (lf 117655797940240) (lf 15637749927) (lf 15637749927)) (node (lf 6241738765) (lf 864791192066850870) (lf 6241738765) (lf 6241738765)) (node (lf 8121098345) (lf 8560235083095773691916) (lf 8121098345) (lf 8121098345)) (node (lf 3506479) (lf 8560172059089269456956) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155659) (lf 3195187) (lf 8560199080687033729084) (lf 155659)) (node (lf 58827831894059) (lf 1080987063388209168) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315628113) (lf 8265105215404137693238) (lf 7315628113) (lf 7315628113)) (node (lf 132506789404841) (lf 9003074034455920082956) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834773) (lf 963875879145439256) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929188018558074372242) (lf 1135024762164019286) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347153) (lf 8117504222524730900500) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6107144219) (lf 819750800632234030) (lf 6107144219) (lf 6107144219)) (node (lf 12886417590) (lf 8043735265026314502172) (lf 12886417590) (lf 12886417590)) (node (lf 8120868889) (lf 105015708942384) (lf 8120868889) (lf 8120868889)) (node (lf 8389615707) (lf 7674728331454972461094) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214830105) (lf 1008892084880637968) (lf 2214830105) (lf 2214830105)) (node (lf 141300197728441) (lf 8265069182209072152622) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709890896033) (lf 6789068428839538032652) (lf 123709890896033) (lf 123709890896033)) (node (lf 1958079) (lf 8117414167024857743410) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 8117477227315245695044) (lf 1409392645)) (node (lf 15839084684) (lf 1080949679992307736) (lf 15839084684) (lf 15839084684)) (node (lf 131405666967755) (lf 954865383637680186) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 846758097833033748) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389090458612408332) (lf 3539321) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 93091568025198314593337364) (lf 1008923970718318616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820693) (lf 860288693293219852) (lf 6241820693) (lf 6241820693)) (node (lf 7718199347) (lf 111055640854564) (lf 7718199347) (lf 7718199347))) (node (node (lf 33537319477269) (lf 8053489699) (lf 33537319477269) (lf 33537319477269)) (node (lf 102816351084699) (lf 7084333443002902364200) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 936853737799548978) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 1044936275599491120) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 1008901980485435408) (lf 352291) (lf 352291)) (node (lf 125908377182341) (lf 864791188308672564) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990885) (lf 8560036924712169029644) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 8117477217419641045042) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1368199) (lf 3391821) (lf 8560226107782356140102) (lf 1368199)) (node (lf 8781505959233624260750) (lf 1008901980485435416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 8265096213702441074752) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 6936804515414115024916) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944596496403) (lf 3539327) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418983) (lf 6862972507520915324956) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206549) (lf 860285395295158292) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 936849882931986468) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 107215269593152) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 1008898683561574440) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321693) (lf 882810542942093372) (lf 6510321693) (lf 6510321693)) (node (lf 141304224653533) (lf 936857579513495600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811084653856798556166) (lf 1080963973643681808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 954868679756480564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693605) (lf 7231952416195958210572) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 7231970454783723536440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033517067) (lf 3539291) (lf 9003056057440805912656) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 954863182198259736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16107962577) (lf 8265105228598277226574) (lf 16107962577) (lf 16107962577)) (node (lf 1974385) (lf 8707709960891962720276) (lf 1974385) (lf 1974385))) (node (node (lf 116558702747780) (lf 107214061027352) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279136281) (lf 7084369465202851627036) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 114362027737124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1044943972181000228) (lf 7986667575) (lf 7986667575))) (node (node (lf 188431) (lf 105557411430416) (lf 188431) (lf 188431)) (node (lf 1564735) (lf 8855256906177794457646) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520916) (lf 990902981514461258) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007727) (lf 1044950569250865200) (lf 1007727) (lf 1007727))) (node (node (lf 26940786663461) (lf 105561169854480) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 1008926169741606964) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040927463) (lf 7674737324360576057356) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 8117504242315940200504) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 8560226102284798001212) (lf 1204357)) (node (lf 12550791339) (lf 1135039055815114768) (lf 12550791339) (lf 12550791339)) (node (lf 6241689613) (lf 1008906380142968886) (lf 6241689613) (lf 6241689613)) (node (lf 131957033582760) (lf 846758097832935444) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 11745222795) (lf 3506545) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 105561169854488) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820755) (lf 1080983765390327898) (lf 6241820755) (lf 6241820755)) (node (lf 1085498367919587536) (lf 9002956945263654748180) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6107389979) (lf 927837191689322542) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 9298113862040845713436) (lf 32439015923739) (lf 32439015923739)) (node (lf 991257) (lf 111063492804656) (lf 991257) (lf 991257)) (node (lf 16980599019) (lf 9002812842170206535722) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214797329) (lf 783718697226534928) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231151776) (lf 8265105211006091182126) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1153045214564941984) (lf 8117234002149041668108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 7453367409167124955186) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 8117504248913009967172) (lf 4630683653)) (node (lf 26941189349415) (lf 819747494782369816) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 8265123232001670463546) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 990873288056373268) (lf 1941613) (lf 1941613))) (node (node (lf 5570453523) (lf 3391869) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508519) (lf 1008926169741606936) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327672045637) (lf 909832137485139980) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 828760191729549348) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663781805736280076) (lf 927841589735833654) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 1080956277062271016) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 1062954527366152242) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 936852081955274800) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1466531) (lf 100059182432272) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 1080963973643681844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 882782497342357516) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 8117504239017405317170) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 8117504252211544850506) (lf 11208417415)) (node (lf 35737416622097) (lf 100059182432280) (lf 35737416622097) (lf 35737416622097)) (node (lf 663569) (lf 8265105220901695832128) (lf 663569) (lf 663569)) (node (lf 7449960527) (lf 7674674278363839266836) (lf 7449960527) (lf 7449960527))) (node (node (lf 46732801187861) (lf 107214061027344) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 8264925057125391384604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 909832138022010900) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187076642734132) (lf 882808885621522468) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 6936696433977169445004) (lf 1135020366734786638) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11658900736126696767540) (lf 837765192095268910) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725718556701) (lf 1062954528037240892) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 1062958370958917680) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 127005338443943) (lf 954865381221548048) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047012421) (lf 105561169854516) (lf 7047012421) (lf 7047012421)) (node (lf 15906709733) (lf 8560117989505461846028) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 7305793459875714990136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476885643) (lf 3440993) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 100063611633688) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438002440724053245970) (lf 1135020364117508174) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695729) (lf 7674728321559367811092) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838921751) (lf 105564055535640) (lf 5838921751) (lf 5838921751)) (node (lf 31339638497305) (lf 7084387479601361141788) (lf 31339638497305) (lf 31339638497305)) (node (lf 5839167513) (lf 129755190755364) (lf 5839167513) (lf 5839167513)) (node (lf 16577781975) (lf 1062960569982205988) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319063) (lf 119852807421968) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 7822257252446690033710) (lf 516143) (lf 516143)) (node (lf 794719) (lf 990906280049344592) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 1098999263142838320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 57727649128487) (lf 963886874261880848) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241787979) (lf 1135030259721961524) (lf 6241787979) (lf 6241787979)) (node (lf 16040911047) (lf 8560199054298754662412) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 8707854095871248138296) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 8707854098070271393852) (lf 1204359)) (node (lf 15772115115) (lf 819740897712504856) (lf 15772115115) (lf 15772115115)) (node (lf 12249052440094292082700) (lf 1135007169977974838) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7315742763) (lf 1044916484390027284) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892968591) (lf 3277173) (lf 13892968591) (lf 13892968591)) (node (lf 31339638464533) (lf 1008919572671741976) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995625029) (lf 1135039055815180400) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 9003056024455457079316) (lf 1990771) (lf 1990771))) (node (node (lf 14698127515) (lf 1008901984982138926) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 9298140883638609985564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978123) (lf 127556167467056) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 846774590507466800) (lf 16846315707) (lf 16846315707))) (node (node (lf 6509830161) (lf 92367030124560) (lf 6509830161) (lf 6509830161)) (node (lf 614467) (lf 8855419035764380090414) (lf 614467) (lf 614467)) (node (lf 876645) (lf 76969035464716) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 8560172053591711318066) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1613957) (lf 3506497) (lf 8117513256112264724548) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 95661001654296) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 1008908579166224442) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 6936777493816350752788) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 123153356161048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 1044912086343737356) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 909824986230177828) (lf 16846315731) (lf 16846315731))) (node (node (lf 103914386186381) (lf 1008908582051905594) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 837761897721184296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 860290895269298232) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 1098981670956531760) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88255274414891845003001860) (lf 123151745187856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912860231) (lf 954865381221548084) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 945832893065068556) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 8560235103986494619698) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1097860) (lf 3162451) (lf 8707854105766852788298) (lf 1097860)) (node (lf 62126769446953) (lf 116553870114840) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510223377) (lf 8855419045659984740416) (lf 6510223377) (lf 6510223377)) (node (lf 16175194319) (lf 8707691946493453205524) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980840616371454885892) (lf 123156241842192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558581) (lf 819740897712701468) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 1062954525352886292) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 891820483057057828) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 8117414155484147122316) (lf 123156242038880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107357) (lf 1080959575597154350) (lf 12685107357) (lf 12685107357)) (node (lf 123709890977949) (lf 945863686705791044) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 990902974870536240) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875364007) (lf 102262634922000) (lf 127005875364007) (lf 127005875364007)) (node (lf 663621) (lf 963886874261880884) (lf 663621) (lf 663621)) (node (lf 15906676933) (lf 9002857861673805905932) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8117450199120411656248) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1946263563) (lf 3539297) (lf 1946263563) (lf 1946263563)) (node (lf 1089971177395601554) (lf 954865381221548056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605092925651) (lf 1008922872817385556) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991998988336) (lf 8707745989688981749780) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14429642887) (lf 131952334995480) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 7822284264148849655836) (lf 66524816023593) (lf 66524816023593)) (node (lf 991319) (lf 860290894329774122) (lf 991319) (lf 991319)) (node (lf 8658034805) (lf 1044956066809085988) (lf 8658034805) (lf 8658034805))) (node (node (lf 1269903) (lf 138546786795536) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 9297996778346138517550) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 1098993770618060882) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 6936804531906789441586) (lf 2105567) (lf 2105567))) (node (node (lf 57728185999397) (lf 1135023662652096528) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480645) (lf 8264979114614571089974) (lf 7315480645) (lf 7315480645)) (node (lf 15503777959) (lf 8560226075896518934540) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 7674728343549600366652) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 7674737355146901635140) (lf 1335435)) (node (lf 15906201741) (lf 954848888546885656) (lf 15906201741) (lf 15906201741)) (node (lf 100948774286038799349235726) (lf 9298023806540972556346) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 9002758786880050085908) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389081661512728588) (lf 3277175) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299813) (lf 1008922871206674456) (lf 64325524299813) (lf 64325524299813)) (node (lf 46734814781461) (lf 105012755988492) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 101158828245028) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698373275) (lf 95668451344430) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 1080949680529866780) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 860290894866645042) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1098976173398310960) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15101075617) (lf 837765192095219728) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 1080959576134516782) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 936825693676011532) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 8560181060790966075442) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1105927) (lf 3260743) (lf 9003002007648207601732) (lf 1105927)) (node (lf 855780147877691534) (lf 927837185984806936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223439) (lf 1135009369001230394) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 7674647256766074994708) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 138546787581976) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 1098983321835044876) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 1044932977064558628) (lf 2007157) (lf 2007157))) (node (node (lf 103914654638229) (lf 1080969474624847936) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311931) (lf 9298023796645367906344) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869853) (lf 945860937456959544) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180253) (lf 990899676335603760) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 30239724199943) (lf 864791188308672528) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211393151111) (lf 1080966172666970164) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 1098955282677366796) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 9003001997752602951730) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1376388) (lf 3359067) (lf 8560235120479169036368) (lf 1376388)) (node (lf 1466419) (lf 8053489688) (lf 1466419) (lf 1466419)) (node (lf 131956429430990) (lf 1080969471739166784) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040911055) (lf 7453331363877431509012) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771907383428) (lf 10939727888) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558553) (lf 1008892084880834588) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 105015708942372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 138554908639444) (lf 1044942872669356068) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 270351) (lf 95660598820880) (lf 270351) (lf 270351)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 139103322218709) (lf 1098986074036666436) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056891) (lf 990906273405468720) (lf 1056891) (lf 1056891))) (node (node (lf 8486285992611741450374) (lf 963875879145439248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 116556286296116) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 8117450174931155845132) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 8560181064089500958776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10537246853) (lf 3342691) (lf 10537246853) (lf 10537246853)) (node (lf 31339638579237) (lf 102262634922008) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361377491) (lf 8855446079352376918102) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107217) (lf 8117477200926966628372) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825410069) (lf 783715955829489692) (lf 3825410069) (lf 3825410069)) (node (lf 94300641436780481642561560) (lf 9298023790048298139676) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120967253) (lf 1044940128319766570) (lf 8120967253) (lf 8120967253)) (node (lf 8121032761) (lf 1099008059235991588) (lf 8121032761) (lf 8121032761))) (node (node (lf 1564823) (lf 837755296490422288) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 8265006131814288850990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843297) (lf 1062977068226936936) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 8560118010396182773810) (lf 2056383) (lf 2056383))) (node (node (lf 15637881001) (lf 1008926169741606928) (lf 15637881001) (lf 15637881001)) (node (lf 7315480589) (lf 9298023804341949300790) (lf 7315480589) (lf 7315480589)) (node (lf 66528037642281) (lf 8560280119092047478796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522863) (lf 8707746011679214305340) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p26925 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe222c7c5770b1d14c62bc85308a5b15e4296452f8af214ba842c39f210916362bb858c8b1715dc2c545918aee164288bc19b222d42de2bd90b6a1b706bc86d50c386ea430a8b9c03b09910ebe01e83aea2e3174436b47cb914a1f2a8b7c0b701c945b62d786d6902b229440a516b8096060a8b4c6590d19459e107832e91331f1c44c51658c7218fc2dd51638126023c01251618abe163a48ec11d1239457e24984ad095239c28aec7110aba1d5a8adc18b067a04140965037894240da8acc5cf0c191f5e41d87d6a2af1c4c1984b338a0e13fc2768aa6945f195432985ba9147229445142e585ca2ccc51882e1145d2cce17c82e716650b9617d82e505ee298a8aac047006a01526f9c3f7082237ca8a9ce79092a40e2834ce93207e127c83442e38ee61dec3a942dd85c60b728a8c11300fa053a8a7c7a10c861d527b4cf451c66127c7b4514d80f625d259ac39f0c5616ea199c37306651fde30b80630b42082c43f82f5905a1fda171c2e305ea0b7c59a42e3967a0b8c5fe42dd94de28d416e8a8ea29702dc24451498bea011c0f045f58bea17c43c45147841e0cc2133c1a904cd45161298b82890f0e8405b8486a2871c4c199438d8f4a0e328a0c3a1090d44fe0d585ed03b944f60428238866b0dcc19a513b86e61c4c19a5139822a055289bc78d0d861cc2122c377048944d61b8819b071144ce12091318cc219742dd43918f560e42897d12f2262377c1fb8e00a26344bc89883f51bc544c61fd912f9be237b42068ddaa25b102420283f3204d44ae846912b225a2e9c17c8bb0a25b0b7c1738bcea257423452f8a4f05c2294a894c3fd07f240f2033c1a700ce0832893c6d90d5e1332892c0ad005a0a8c25090b922471f1406a47c790d21f1a42cc5cb0346216442b888711521f9c44a81b705f61b2a890c5d50e9a1b5a848c5f72121447e067812ca23b0dc43d5819f07191ef6438888d0f7a029288dc7ab033e0e3a88cc64d06de094c0428236a22f0d843d2838ea22b1e4c1bf51138ade1e6c22d85828ebb01f43ae804b004944463f887e08f8720143e145938f56164a887c24700da025c1f3510d80ce082a4d0c21104260fa2402c8a91009093612682571341164e2bb819f0b250ae61b682b8a217009484c826f059d442603583e4a20f045c08983e48ff322f43fc510590da440e45887cea2031c3c38685ba83bf06ac0ef50ff80d60f9a848c1ab212143d67b183f71ea537e66fc903321ea40926fcd0ff07f20fdc6fc50ffa0a210446f550fd86e20e4228ec51b0a3a0ffc87dc163014543e6388855d0eb143de083851ea1eb0ffc1fb8ddc886b15f404b8434a1e701ac1f450f18e2a11ec29650ef8aba0d8c3ad50eda1da40cc2078df8a1db10342098ddca1d737d48318411205d439e2b7819921ce160c874c83710e721d443950e783320e0a872c70b021e0c5a871c3730e36194c3c450e18aee15842c750df8af20dcc38e8788875b00f41d650dd833e0e4286dc6bb018209da0acc6ab0db5055e0ab816d02b1436614784b50156035a86bc5c3036d435632c8690a1a700e406f50d1816a00e40a380dea19f1e843a950cd83ea06d2865c72509661b32864c1a3005206e2441c89d1105431e100805ca18b00cc02b50c38de603e416750c1802a003402b50bf8d0619f43c450bd8d721c7413c50bb894202b406b50b98b960a8c0dc50b78de603e427150b581ae1f163f388870f8942ce01d83aca163195c34850af82e205bc122878105a1039e32c824481c31c44296405f81ce003c070405d80be002c02e50ad8aee164a059c39f01651a5605880de8d1f1a3c3ba8694816718ac03983e6816302cc0588182a1570e6c2eb83ac886b198c21a424386ee090a83bc57d0cc610e23aec133027a01f40c180b120ed1d6e3ad87710eb941de0d58081004a04cc09e9076a11706bc84550a9a132060a420c57d086920f643488408f631ec441e4849911a21221d7c39b075d1fc645487f091030fec79f47b58f6a21623d9c7b31101201e37c8dbe8fdf1fbc4558806a14f22ac3f743af8bb20eba264c39b0ba60eb21d7c4c9075d08fe1bb823ea14b0e6c1d650a38fde22ac3f947ed91521fb2850c0a7213f21c484ec88d0f79426e07980f70049426607a80f100490e3e1b8838ea12f1c4408b852ca12b021412780a4a1271a442e78692a123014c0f0508f86aa066c1c7438186d20e0236fc0b504ed1b6636f85a70db14236846908f05e60b6c531508fa11a2ff416c8a8ea11b0bb416b82eb14dd13a628084ff09d22aaa845c0b50d6209da844c16f02ea0552843d0871fae0fe47f1508787fa103c7e850858226045c1f4507fa0fe3f942088fd0a0ff0ffc1fc8fdaa0fb05c40bb815492830f747fe41b5834606d246ec1ab0b5e09b40f1427d84fa41f446e8ed504fe3e2a48ec7790ee2085419a427da0fe0a5413e82911d8524363bc8771022a0cca46ec28305323ac2467c8cf1282234c129890c919f233c48e824f11b9420e750828d1e2d41f683f907ca10302d401285b704f141fe83f8289053e3aba83fcecd050a3e0a4cfc25104b6267a83ecec51eee0a347e6466da0fa19c43368f32a0fb3cd4339901aa0f7112c227843d13d5233e128825b119d41e60259077809e060a83ac25104b626aa839c7770ee2047c296507180760ec2837c19906fd) (q (ReplayFast.packedGroup 6 0x83c12086930442072c0fd912b1b95477e127808523ad4776571805d137601ec2a891d5179e062c3c9833908ba2f5404391d7049e2d6432c91d9841e09040e591d8a3b700e404051d9979e44ac8e991a11179475e1c091a10145475619c83531782297c0828187137601ec09787d3213a164c8e9c45d17aa021c04f51cf841e090a8a4cbf117ea18cc3c78ae30aa246dc19c91cf179e26ec12d91a723a620c43b39148a3a7469c4488676a3a318cc3c78551020e1c1c1f08733235e147a8e7c6330f1e154419c83531782297c0828709030e1ccc45b87d5025e01ec4dd51cd823e14ba8e5c73323931f5c45c51c788761a4432b843d17a9471602381dea38745542c150fba1f604ba8e0c5ed03bd46fe2eb83a8a37b06742b18590a377067485651b98876164a8dbc44f137546d608b852ea367192c21051b18bee0f228d7c82d116d46760c6919ca35b192c5ea51ab823e1c7429751a98f02139233dc3190406090a33ac67b0ec219d28d3c18b2349462e19c818d0a8e46648c551a58f3a0e028d1c0a523431efc41b4be58332112c8cc84fd09e214d45ef8be517d2425e2bd8475212d467e2b19188a33b444c882812ea337160c43987fca3331e7c1c090e9a1d2160a8cbc88b0cf1465679f84051b71464e2018daea32304bc8828582a31f0ed42114891907222428c6c07b0261462e1af8bcea31306742c75187874a0f8479d5185a25201628bbc43b22ed460e43280a516b2020c043820f2303090c3318bd4a2ff21cc447517d909a1ee28bdc663048545e612a89baa2ef01ec05342398ca208e27b4d15f1ed145d62e983a8a2cf42743e9516186a609e28aac73322a7221c4365149910e1cca8a3c371072144f6299858ea267045c5f45129808601140c1512580121f7202ad155006a036c02a8279008a0b2a88ac16b10fd443e0518677221b1f04448510b802a0152345c6570d1522a638388a8a1ef021c05250ed911619da875c6590481439e4148876a1bb030435d827881cb002c00b80e4a1b3221c39b50d78e621714399451d8ae214723aec0390eb91fde0d387f6a19b0dd488550cb86ee44ca85cc1ab2291216614c8858a15f0e7c8875095a2be454a840c5c5219541be1b490e6934343b487548c7835e4202462c37322cd230e2bb916091830ffc89448bf86de44f2172c377228d0b7617282dc849b096412648bd86d2445245dc1a3224922c630c910c915f1ea434848ab873e2682454c57121ed22960b990ae913b1e9c86e488d805a42e243ac1a321ad21a601790d884cb170c86641a9835209920d8c1a303610e0e1b48382846f0dbc11b4209834e0822106c1a70419082e0d3820a90cb065484a45838ade160a15dc36d057507260d281c8838b06940e241c7834a071a0e1c1a5038508e61b78238856f0db415b42b586da0ad218ac36b062908ee1b7823a836f068c0db41b3834606ca0dcc1a3037109a60d4826890770da4837437f86d20dfa1bec36906f911be1cc846e87770e541dd446d873211b2239c39908e5147e2b8851e884315d4210451b8ae2146a3edc83b0fb520e641d8838905320ec4144819907620623ffc83b0ffd1f0641d87c082d721d40b547d590ea1f52425c8751095214e43a8852905b21d443247bf90ea1efa3f5c82d0fd50026434800890bb21a442e485b90d2216a445c88d1115214644688508ff722343fd46a9914a1aa2406c8a51019221e45888ae90c322c443048479162211a410c8b11041202e458880a90f722f443d47b7917a1eda42fc8bd10bd213645e884c903f22f440f4811917a2042374c8870dd1225e44388969057221c415481d910e2072401c89d1005206e455881a90f322a443c47af91521eba42bc8a910ad1dbe461876e913f231c3b74893917e1dba43fc8c50edd21f6460876e90f722ec3b746e9913e1ba2354c8930d51168643d85a090f321e42d047df90fe16823eec87d0b4105ae3ee816a8fb71f7c0b547d98fb605aa3dbc7d902d500263db80088f5f1ebc00447cf831a15bc2c1886d11621f3c082812d115e1c24398886b117a207c1478316a2af00f426283b0862f0dac18b431986d60c6220fc575083d108e2ba842288e30e64238457986e6455a070c57901c10e361b8838c8723067c1c85071873641c259ac1ad1669450e1b99142a2970e848a55113832e444a033c61900cd441e1cf9106a2130e7c88450f3873e43ca864c5c7219143860ce90e0a17b06bc85e50e586d6439287fc39f21fd0eb61cd83aca1670e6c85950f18af243c2073c37701cd425e2ae909684830ddc120424786ee091a21cc57d087114ae2bc852a87570e6c1d543b187360ec21d4c39b07510fae1cf83ea87cb0e7c1f243e3873e0f8a36fc1af0dbd10ce2be8432886315f421844378afa10da166c37505990b461ba82d085a70dd416944838742120a19bc373066d0cc61b98330865f0dcc19741e1835607820eec1ab03b9078e0d581e284e706bc1394277835e09da245c3a1091512161d0848483b706ac0ed43c9873a0f22273c57b09cd13962bd84e489c715ec27142cb86ea0b2a167c375059d423e1b9908e84f706bc13d4275835e09d213cc1af04f108660d68218878f0e741e343c3873a0f0a1e2c39d07890f9e1cf83e687d30e7c1f444898742122226fc57b09bd13862bd84e087170dc41c5438986e2) (ReplayFast.packedGroup 6 0x87c8c050f98106025c8d6910ea14303ec6d6906f238d0ee64dd91ff23f22fc407d81d722362f3c156819d00ea41bc5e091d50f3a03ec3198709067e0ee4299853d226541be107822283af075c5f680fb055a119c9048bcf0f3e26ec8ff87bd2142160a3dec0fb0a8a14d45fa8be90f42190c87c40a3979e1e7c49689290a6604e40a1858320de21c484e80a323e2020c0438b5917aa0ddc2be8183213244aa0ebc07501f60ab42339209179e2fb44dd91ff0f7a2d6432c81d720fa473c5e092130a8a0cfc79841d780ea2fb407d9209179e1e7c299906f2332075c909521587f23d0a0ebc65901f648245e7892d12520cfc5e08115041e23141148241066a1ae431d86410b76075c89547bd80ea119c07d87bd24272fd4321822a8f7b03ec15687bd13762fb42339209179e1e7c8ff85451e62160c19f88711782460e84e9182a4231bac3c447bd937647fc0428bed01f60ab42339209179e1e7c29987bd0b05483e1f0920d8ca21082905c6b50f1148260cd92078f520e3a902c7b30fc5480e8428438a4031dd41225149822a45228ffc0fb032a065c5e7911b17d947e65f880fb16b2119c88d8bcf0f3a0ab40ce89bb23f22ec431991d4a3fb012402b51f9855a2d64233819d00ea47e48ead1d517e947ee8fd840f07fa3cea8fdcf3f07f23d5a8fccbf101f6119c88d8bcf0f3a19344dd863323b319dc44487f92232080c11151c7867e2f028bec0750f36193404280fb238e446410182290c5e19dc8be888ea38f1ff48bec7bf014944ce8998154a2ef1c442aa875897630214326910e855b479457189bb01f624b4494911b179e45dc5f8845d17aa1d8412a824f16622d640ac8bf50aa20ab20acc65906ee1e9c2bb864322d2182430391010eb2453c3c4855f02b10ab64dd8ae323ca45dc5f880fb22362f3c22e8bd50ec2093c5ac865904aa2cc4043857500f606241a582ad23b22f02156c34b06d2041438491f90f9a440c40f87b710620c5c18c88bd055a080c5d881cb04811d864dd808701f6446c5e78ae300f6062405187b90f7642744269103106a45f45fa91c717820cf48fc83810ec2108432183fb1e69471e0c480fb22362f3c043807b0146427441a917d17ea1ee442691c70c9219445ac820f239e05dc89d51f9820a0cf4097517d86961e4c1c05177a2ee01ec8fb8b5901f6446c5e7825b03120cf41a58bc117ea083c89d8177239e19243318bd5010e471c8be80a2a2ef03ec88d9177179d47de07d911b179e096c3ce8189010a19348f8910f0f7218bc3fc9119040608928f1c18923a60d148f151f590da440c0c480fb0696478c0978bc10206041c1078be923e71c7419a51f1810a093c05151e1a1b614c28e9c5490f22160a8d2c20f0ee21dd419a8177239d45261079125a39e1df419a4be58e120c6252fc53121b60cca374c7a70b21193e5ea85570ac22fa41f28bdf075645222f0c5d90761146e37485a081f726ec22780fa88d71ea434940fb81f62f921dcc3810e660436443883082171a7c3fb4079874a0f843838087106e20c441688531096221c28f851b0842107c20b90d7021a042c235864f0bc20ee403c912481f746943d38a5f01f614148708bde97cb03ec4dd8bed17ca47845e7836317ea0d5c5e08709234a093c5ac86590f3e065c02e8339125a24a42a2858310da21dc44388390e6620ec31782d52256072c8f582410ee61bc4376821323a645a28f7d0d50ee644ac8f5c1cb05a205f40734be58672065c8f08bcf233203ec2a28be517e946965f8844d234a26ea8eac7a30ac6163a8d2cbf101f647bc07d836301f647548f08bcf032a0ce45f891a5106620dc3df8bf50c6620d4445878f0cee192c5ea8831110e1d9c39985330a962f7c29e8be9022e15dc3268b5906ee025c0ce818314be03a43e5805d125a24a4053807502a2031406e91eb020147be12d835d179d19ee04181630cf5475607d836317ea2fb45f883390a8a47845e7819923aa26ea8f0c35d01f545563cd91552225474e30485baa38f1c4c8e351cd80760eaa8e3c42107be0f845f485552399462e3fc87b881f703ec4dd5149874a0f8481240fba292462c32187a1238e47845f685772292462c32187a115c60d7c5e7818b06b22f0402e8339125a24a407d824f16b20ddc32c90d522d2182430391010f12474c299854d0a7e1d4c5ef8be90d5616ec1098243048205dc0e580e108ea1bd28e9c07b020a04bc3e9909d23a547b62aa858e8ec71c2c1f0851e81f7462c8a487a10c8647845f691ed15c60d645e0810506be2f3c0c58369067201ec8eb80a30ec61ee43dd909d0f6e440c41a812b06fa03ec52f51ed810e02145ea8b5908ba43528f0c45322920d645e0835f179e2b8c2a3879f15c604140c5833923c2160a8f5c2d52256072c11f824504221e048eed09905a1469e0468422a3172fc4571914906b22f04082835f179e062c19c89bb04b6469c41b87d523161e8c8ee8ae322ee162a8eec53323b945de12d91a7106e1efc0c59176a3172fc4571914906be2f3c4dd825b17da116c8c55149a29247968f28beca3d319042dd51e78a6214bc23a856ca3cb142c52f51e3820a15240c691e190da440c8eec07b025d475622d825b233146de0e5912aa29345243d38ae317ea15448db805d067247545e783650f26062c4dd807b23ba477c5ac865921aa))) (q (q (ReplayFast.packedGroup 6 0x45261a9911aa277283458f855100f6062422991d310da440c09880c91575059e2a8807b03120dc4082812f0fa21f4c3e5909d227232441c882d51576032408081670b2610ec04f513988a61e443e7513384f242f435d852ca24b1dec37686f3090e14b287ac6b90a59231e01a805681e3072c3de821106ea054489485e3006a231c07882caa1db108486bc85110e1435608880db02a1428613090e497db03bc5f64f17816a09ca5fac0f909c92fc68a9873097db15cc1b586e704c20ae440c889e97d3021c0428b8897cb1e448e14bdfa2a6160a184c245039a07541844bd5a2c609125e7cc370a36303c13982611e2d2f0604b82449763059c0524b598dce0ae25a3cb0d0a3628a402f80cd1c660a9c12c825315822b4c3e086e915da09845794b318eea1dc43b9825904a62cf45c181cb04820914107817702fa14b487882d308fa09e2571c0571377005c06f492d8d8e033c749492b84b2094c5a387c1173524a6384870718651f0618090fd0ee61dd43e04927a39204ba462c2530dd22e6a433c7d5104d217e0828709239604ba42ac79122264554438876721d921263638f368f9f15243e748478422090a3dbc36b103e1edc18b80e904be0b3a3ffc1bb040609023dec1cb048208fc3c087bc8c6b094c12c8353071218d416a8b2b0602292c5b480c901d604023e0c1cb048a1ef60be82d08f7709d413980bd21e11d8623a90b68dd30d4c31a46a1812e45ea28dc51b1375193e0ce86e88bc700d489480248b2300dc1d54079889a01e228ec6430d21146e2278078897b06648cc4435816a038a20fd0f51e790ee62d285b30db5085610a851c846f0454101833483b32184436411d825e03ee3ea88368147192c043910e80f3107c5e789bb23fe01e407d892d12520474051917904b6093c5988bf116b2178c5fa823700fe01f41dc8bc1067e07645f6819d0f4e164486a85570c7643cc21a864e8773196408a91a5041e0cd434990930e2e1c6c30385ba83b32f3c03c85e317ea1e4c3de858310ee20e407d900d117a04e41dc862f043e07643818709066a2f021dcc2d500f247ba11bc07904b62fc41278b590bc62fd43c991ff01f641bc5e0833f0e1208ac317864103b22fb40ce87a70b2215845ef83a9074a3fda0ecc7bd2385028e5e7807901f624b44948f2f046e01fc0518bed033a1d845fa833f178207645ac851b2292155c04b8be917aa442435041d980f21d845fa8793033a01d407d8f2f23fe47c43dd884701c22fc43d385910a6605242b08e2d17be1b647b28727096a106a070c6331761028e11b807d00fe01d45e791ff00f203ec49689290f3e028c7af85450f7a150c29a8bf517e22f7c5f4811701c243c423e802507723d8c5d886450c7a087c5ac85bb03b2432a1dccf5f0c5e10343ad84bd1e7908de5e78079046e2fb41dc87618f4646f21dcc19d00f203ec7978bf50f260cfc5e0906f22722d642b086d91eca1c9c1dc83eb8f4e42b21dcc0fb17e219348ec423780f236d407d8f2f179e08dc5ac906f17820cfc5fa85e317e20fac29985430a6a0ee4207815717be2fa40b68f3d097e03821f5c0791ebe444c2ae886b17d2217c385810f0ec6147c5ea83df086908de5e7879f00f236d48ff80fb010a45f45f883eb0f42190c34882290c921df41018759046e14cc8cd43eb80f247fc5e7879f01f63cbc5fa833f178215142c1918310e1047620f8bcf137647fc03c8ae3023a096c1278bf116b219642f18bf507d601d43b08bed0f4e435410f824302e242b23b0d1d30a9247d21f5c0790bc60fac5fa45e38f42190c86a43eb81f60d2c03d8dd2823b2b8c20f8bcf00f203ec797834b067a2fd45e085e316b2083c89d8177023e04741218be90cba198c1f58bd50d430f847a945e393762b8c20f8bcf01f601e4797834b17ea178c03a91ff23e2427443886a117da1e8c8fb8bf10c861a4432b876117a91a863cf85470b05194604d87b70202040c062814e8c6b4694107838f02da05c489246318efa473a2f1c07915c601ec6da451d84d60092234c7a3233d107e8f280fb2235105e107913a882b080c1dbc105076d044e088811300490ee607d85330a6a44ca1dbc34517c90ab6430884e82b3044406d815282171dcc3bd875880f30ab44dd80fb125a24a403c91e5033a446c5e7825504b6093c5988bf116b205643d3845d0cb22f54043858f17ea2d6407d911b179e24ac29985570ac22fa45ef86d9074a042c5e08115118a083c837824100fe05240e583ab21b64252085c3e10e0e1e4c19f810f0ec6218c433885f1092214441488ad082e105420f90e50632435c39883b70215075e3d187130eb101e60eb82ad033a0ee43d3845d00f201fc234858e8a370454462914902a602d48b1446997aa155c2b08be922122f7c1d5918680f3075c1dc845d17aa1e9c156819d137601e42c742af9b7236bc1fa8db280f303ec88d8bcf23fe24ac49385330aae15842b18be917be2fd43c982af16b241bc5e0833f00f20e02157c7930ca2021c2ba83691256249c29985570ac22fa45ef8707241e0f841d2884f10aa214442388610f821ffc41c876f082a147445f8383055e178c35086310c6a11a428d43b983ae0ab44dd819d01f6446c5e78bf123fe47e41dc90a123a943e63d1858ea1431e748ff80fb214218cc87c914917820cfc8eb8f35010e) (ReplayFast.packedGroup 6 0x251c0e58a8f031e03c403a821b048208fc3248083221d03c608b85331b7a43540a8840f01ba3d0c8b184bf048a1df429640558aee25144a3851b01e22cf454782ef1e5201541108150872318cc22a885518b60e4460e83570e42146c79885610db2212462543918c661e3c3848733116e22b445a882d103e222c33b864b0c9a310c5c186a1072231642ab8f6d043a3cc220cc1670ca216a41298b83083214f462c811708360d5c10791f28837059c32885a9083214cc2a28c5b0a96312c29e8c590eee2ff408b82531706096459e863308aa146c60e85e304c2106c183912b1eed106e183841a8cf7198c5e0441b983a045c2bb8533128a251c28d80f117fa178c130912b1ef63e0410e86a108c510660b386510b52094c5c1863308aa1e3c20d811506ae083c83783350d4201d4381871d18861ccc62c83e1116e212c20c441b82ce19442d4825317060964319845512861e3c60e87090e66455445b88ad18b620b4425881f0722316408b85570cf6055480b8075043e106c20c8f111da6173401888b1222206d233dc1670ca216a43198c1d0e12455462d825317061e3c39988b7105a22b440f839118b2155c08b88b3101a19ec18382d504a62e0c12c8b3d0e42146c0e58a8f0eee1b6462586c7019a41b474982a7043a449412f87ff847e1eee0be82d28eef2cc42c7467b82ce19442d48633183a1c248aa8c5b04a62e0c3c78733116e20b4456881f072231642ab81170aee096459e8945128e146c0788bfd04c2178c8468f7c8bc7436c87a827481e303c410d87bc8723043c18c876304060e422d4c72106e219ec1aa8115211e0e2448687710eee06bc19a86330f763cd410f86210c8e24740a785a9016a178a3ddc63306aa446c847878f0a3623142a2911322aa21b438388870e6e1b1c374825306aa24345798b8d17320c042ad90db20e519ee22a867b0f7614cc2a2854b0a7a1ffa422c7ab0b1d1ffe1b8835d071e446c7978d0b0ee2255c4ac846518ee322c08b815302aa14bc01c80db00fa10a48548bce8f7718cc22a851b10aa1e3c390835d22363cbc79a8465186e1c2439988ad116a207c44586770c9a2e6c350820304260c543238ea10baa0a3479b467b8c66115428d867b0a6615142a5853d04a6146c1ae911b186e24ac5cd8c771916303c3dd811704c23e140aa8f8908ca087c350467b8cba094c3c7835d071e0e243b8877505aa19ec61b892b17361c24607873304c22adc45988ad01d6205440f82b50ffe0c5233dc2d506ba094c12c83710f1e444c8aa886f10da1d943848929102a221c59b8b75022e1cdc18086c717f229fc61380eb0ab60aec80b852f02aa06ec30f821f215d19460b38c5f0ca20d5488d8c910a162aea328c6510a8a152c6488c7b0f564382328c6510cbb0d7488d465198761c2428d8c910f22065c229858317ca21bc435886d10e21f2c40f8887213a0d7439886c718f61944609826121ca323c2ad87bb1f0d19461ae838905aa0e3c3ba862f1922114c0cb856f06022d2455d865108ce3cba328c81f06d6092c5cf867b013e01d411486510406058418c41678a36059c4f38c5f15fa1154319807b0aa21e3c0c4885f183a2b04129865d1706083c3508c43010e192c8e88c590e3a047c19b90db0a620f7c20c8421109a2112560c9e715fa062462f878f00f618cc22a80e11706083c35080a3188519765608c5b0c6601ec3c785510312217c60e825904a62cf45c1820f03961ef43508241047e0b54621877d0cba05dc0478a8f23a20cdc1f380c918b2097c29781310aa61f44625880d0d8e0a9a560c07b0aa2062422a9113233a21c40b18635a13a027a1c8c6a11885059e28d81670722262c89c89d70c6a45245044635931644e44eb8551031a18d4437886d0f96440c56082d512ea032489ec12d02c2040289cc5510c661e3c38481050e6622dc3ea89751b5b03240c3812c8c6b063422891d28723059c28d8391229218d23b3c7070e6518d63c7913b0c6a2c6c22a86332226455443887670dd2222c56982530ced18d689d878f03121154319807b0c6a03841a986e9071e3cd46d68b9b043e1dc48ce8103066918d60c488c5222621bc3e58634968f094c5694af384b2094c5954ac186a60e221c8c1670a3644e43d58ac1227a146c89c87ab0b1e0dc428d913907220b543c7872122ce2bcc57686330e12098439988b3115a203440f90e5162a154c36c8b0d0d8e2d1a8b3c78f031218cc03d885f14fe032409887d5116e1ccc39b89290d8e154c6134bb190ce04b2560c51b02ce44e43d5913d06e2146c89c839106022b045d8825915e629fc22a807b03120324053916702612ec612c878f0e122ec451484550c66063c39988b7115a22d43df881f1116029433b80850c9219ec5694bb184b20dc41c882d50f1e146c0c4810523722ec48a691538c66217a5d8c189019204b43e887d30f9642745d8810095831e3c5609153166d44e689c913b8a8a154458d51398f1e45e40cb845b222644e489d886f10da2fe457988152206221c319807b22aa1cdc098812f0eca0a6c1478161057145e63c78b1b186e454e0c4863300f6217a89cc19708b6444c43688712206427489c913b15e601ec87d513b8e1218cc5f2513988b61e3c12c825322761f045609139166d44ee56987cf16e9059e28d8a0d163e059c61d913b1922)) (q (ReplayFast.packedGroup 6 0x358e3e3921e8c331fb40e3427b838609ec2e48ce284f7070c1b9837522a633c20e1c25f038617342e58d62838718649179231038648ec918922f0c32070c64e917b196600c491a8cf303ce328a0e1d17b19e6070c13d8d75245248ac0f38d16a45700c491a5229a3a2360213dd17b04f6127c25a91d11aed44fe8f8822484f700c48bd837506e244fc914827b054606dc3f487c72456048c85d912b1a7d48ae1b98375246e09ca13dd229006209ec91581b724831fa43e3923f81ae48f609191998066466291bc00f003a0202915c37306ea0a5c91b5229a45633ca89fc37506e207fc18241c386e60dd466a82750386169c2d78cc903fe18320e1c03119e60dcc1ba81e90386332c14881b70fca200c13a85af0b66169c43a860b1986199c9148cc4838745ec1b9837522a633cc0f482d519a200c466c913f093a1a740db87e10fce1f943f887ed112e200c36586cd198a33cc0f48cf3043608846618cd7045e185c319825d04160b8400181c284f702a413d523ba3a232fa91bd1531a8948d61519237036d48362e7920ca46348bc8bd825f19e6355c666802d246a48c491b81b72473079c68652378d3a128405687e10fd21f9c42b87c7112e11bc06a84fb0d9548d61518d62a46713ec237523184be358a917c37306ea3c5a103c1c1040e21e2916c1b72457079c0f48d06a4530dec913c22f04b921d61b9837723e518661ed825f06e60dd430c8f171ac60a8c6664619a2f6355c1cc8cab19e6177c0f5825f034a0dcc1ba837704e63c5c13a8d630152007466686970b6600b4250821910ea33e43f0885710f211c430b86190a2635748ce8d54a44b33e4911c22f1a1948861b983770c4247ca90fc0ff01a9487665091f1195d486e129825b147944fe14c82a31991354e1b98377243133ce679913f1aa509ee056837306ea45ec13d86b11aed44fe1ba837703fa44fa90cc22b0446188410c52178d0a484e3a89178a41b1a14305407780ee1eba8f2cd83095e35ea6a9d1e51aa633ca3ecc8150fb1482e2d68646a413096c1298b78a3ff187c87f51118baa44428fac37506e244ac8fa51f986ea0dc489583071a7147de2d986d6a3eb0c1c66f4d6386e60dd46af91531a41354e6a98d631ab547ce0348218a35b05341124d63a35a0f346b14d53a35a0f6c1ea8d52a3e30dcc1bb91ef8c5601cc10c51e599e642a41bb83750b46011c0f151d9860e34728ebc7af0fc206da8eac5ad07cd47461b9837522a5472e2e5828d036d471e27d850d13f1470e4fe897509ea28228dec575011a05aa8dcc96305c2259a8d6c37506ee46962fb805303c5467e8cf86ff0dfa36028cfcd430df235128cec61f21e5466e2e983aca333015c8c3c0150101455e2e99156a3071094059518180920f22838c5d920e11b5635786d4a2fb143c27c8c52a0e3130c838517b86e60dd406086bb04f545e630f8646a2cf174c8545155979a093c5ab51538d6209d28a1c33d178544e60a4805ea267174436d51258d5e44463a586dc95cb2b6c56c833f15c9443e3a8836480f317f403c50fb86e243d61ba83068f8b00b406a87c5036d43c62f583c8a1cb1a9c057846e99e70dd41b88307225633ca86ac1b90d9642be44b87e6a15300dc852509d8bb20ea2847c6af22950c0e1ba8371060542361ba8377008e076a1f5c45d07d5420e1a488bca0e72044417506f835a06ac120506d8d72482a399c7090e65415e7278fed05463b1a423c02522c6211a813c02d03613e2603d8189025d3df62ec90b29e23090c1228213039e16ea750c64d08b2094c33c4d0b82e22102647c6210c8d2ff6046920c97f31dcc3c0868c97e314dc3838791031a474c1a68bf097cb047c38e852c979f041438483169783118c8564b5986ba0e3a5a4c549025d2cde2a8885e96632084449485f868a217a579c34522a52b0628684f5190d256684d84e48633063418c42bb85ce03ac37282ba928724a455b892b89ee2a9a494c4f90a1e320227ec50909fa2a8a278c50b09e1243607c84e6918b14dc51544f18a1213c455540bfa25e2304813841120ad02ee05f80bb030522d62a285470a6a2c5a455c47509bd223e2a28547145521c62a285470a862c3a42ac19110a9219e0ce85610b1921561a4879305d60dfa425c37506022272424c849141210fc4f6484988a61104635477786e604540c14703822a0cd2363c9e7088e310a328ca11088e31ba308c663012e10da307c0ef16b1178e78b827c8b5304548a14319820a1c2c29c831910ce04ba070c1890f1e01ec070441b8c1e168c308441983121efc3ea90fa882f045420b43918cc61a8404b8245115607340e783c90871028e3cd81970145075607786e702d6205c15c416781260754122415588ea138a04dc10506d606240b3812b013605543ec41678fa205563e5810081e3178c08d827280ab059c32885a90c6610641c885330a7a316408b80550e3a0d5c79a8155043e0cd202ac1670ca216a420c83910a7a31642a58c4b0a66045c87886330e42146c02a8f3502a6036c89990831e6e02962ea86d680ab14f462c854b1896151462d85330c6611543c780f100aa2e0c042864d0cee223c3df8a8f031e0292078cc1d022e146c5fe85e304c20c1c8958f1480ab14cc08b90f1128a251c02a80f10442087486a8151061603740e59163047d03c61858455128a) (ReplayFast.packedGroup 6 0xdc40928129068a0cf469586cf17a2157c2848bca824b331c246817302f20dc406c812515b6054c2b0850b179504961ba83710249031e663848d06e605cc0bc8371176a049c06380d915b2054c2b0850b1779031e6638373018e2942093c37506e20354092c2df23b102262e6803107261234679837306ce0ddc1b8826319b2354464d80ab03721f843f487eb0f8e035c0918129024e04943e18d7d056208245da8b4f069606fc5e180890abe1f6c5de887708961e7c2c1420982461f0c18682091a05098e679837306ee098c66582679982330c1868cc5169d098e34f85cd006233cc1ba83710156098c0d487e1100a099c15583071a6d098e055869f0b9a00c413181b8860b08142e68031194a32746548cbf015606e434f82638fc21fa43f388050f8e225c0e2c26910d20d1436641c18362019424691f5038643ec0e281c1194a32741318cbe8383071410283390b9a00c4246837306e2184c3f487c704420704299814d06ca1c842af8559060a0c6466b87df1b050c66679840306320aac66487df1a890c66679837306ea0ddc1b88ba5174e2b5c5a68bad175612f41178318860b173430987e7112e34cc68e86fd0d9d07063bf83730ef20dc40e0875306ca048c06b80ab1a56103469741c58b9a00c4182849f06a208840e2449f893e0d4411081c0893f00c430987e90f8e1f843f8849f1a3a086c67a848d19e608846978d050c2e08bc1058007243d1ebe24680ff01b1184e2e68031245a33ca24fc0ab006212349204305891a33cc6528c9d194e02ac14581e9036e358c3f442638516173401887df037108163098cc7054634ca0e2c1c519ae0a2c69741c583820a2c24f41c199a6103466b41b180ca47d40e18cab1a4233cc66681b1055643ec69c41b199e648e4055828b005a0c146af81c11a8e06c4055848d0fc21fa440287c704ce035c35381291aae12e46ac41c1805a0a2c0558cf304c60712032d1f500ca070410243058b961a7c0db826704f720143f041c584f61f840db85990b2a099c3f781c484f71fb4402827a84c7086c91242059956070c6908ccd05160ddc1028b53043633e49118cf2840b333425684a71abe0d446ac41c180ca47d40e18305193a12ac0e18ca5040a3284055828b0b9a00c41c98cf306e60dd41bb8ba9176e2d4c13181bd036e1f843f581c08d470fdc65e420581560a2c2558cf306e60dd41bb8ba9176e08145a94305860a128c18284ab19a60d442548cd8860b086c1828cc3043633d4055828b0b9a00c411081b91a021fa43f387c7112e03542068cfd0d460d4468146a38d3e1eba182c6a3060a331c69982a31a0a33cc1bb822f16a51a8e18286a28fbf1a7c05587e90fce1f1c44b80d50f5f143c36546a38c261a92102c205037d184e146828b19b10c16182861306a20fd4669461387ee184c35141bf8b9a00c41c981a5037a06fc8eb46a3844234ba182c3050b9a00c41c98d250d46333a182c3050442335c69786138b9a00c414586128d4b173401886138726184a182c6a5198e0c143f08857081a334c0a6874f0ad6144c2908cd1046702bc11943058b9a00c41ba8371037206d413f81e5060a3322352c5cd00620e4c1a8849f0d470a2c309c1b9040e1f8224fc40d1a550d461b98371029a0d3e3a7836484671a9c2384065a3ea070c0328d47195208cc6a783f7227e352211ad1bd10fd08ce01885cd1a3e332c14581a90fc20e4c9108cf7040e127c25884b51a96353466e8d50840f33cc0d2837306ea0ddc5d48bb716a6098c10341a999e606dc0f38d0880cb47d40e1817302f201946558ca5193a053c01885cd050a06e43f087eb03510836186921d194202ac1c9837506ee0dc40948345067a32d41fb8cbd0e962ffc5c28263038333cc0d2837306ee07020d4c0ab07261f0c0d4820d061a0824650420d872633cc0d2837306ee2d3c0df87af00c2354a104ccf3034a0dcc1bb837104c60cf45a881c1838206fc3ef87af0c26018410c41a989562b72032d1f50386336c66681c31a420a14679837306ee019467c830d24462d3a032c0ab005a0a148f8922110ea35546ae86130b4a16cc1cb85c703721f843f5880503521c8403241a999e606941bb86dd1abe1a7c39387df04ce07045ad4065805a0a1464c85c703721f843f387e50fe22014415888300ca33e443a86130b5a343431b866f0cce182c6ad4065815633cc1b3830d0c2e08241068269069e0d440d48637046a08cc03286a30d4a1e7409382b1222933161178cc499b70dcc1d28ce1198e0a145db830d19b533862e6803106e605cc0bc8371053a2edc5e3833d067e06e456e8be10fd2054c2b187c717b6142c06c4cdd8baa449266dccc3198347c49108ccf07ee335a453c839114d22163cc83828fbb14545ec47c386e60dd41b88ba5174e0cf456b402f815600bc06a87c304cd09ee0e2859d04cd070e0e1827b193e45ec6748ce306e60dd41bb837104e63c5c13a80a9003a33042d786970b66169c358821919e2336c66e888506ca053411087dd19d61c94677488599d2338c66087210fbb0884677861719c20e4c67981a5110a1f7431b85df0cce182c6764ce1893e216c238851307ee43cc6724cdd86e616cc1bb821919b633c46748ce31982127c6798ce1054248a41178cdca4530dcc1bb837116a62d3c5a884d3067e0cf45ad85651585)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c049823ea1cb324455d90d789ea3212866d0cd21ae258416d8962a1af0b9c17989aea19b272428d82d912e94326864851b175e0b9c52e50c9a1920bcc16d8a6ca193304c16c8aba805f1a7c0174ee9809e078254ec4f70a062a72709cee91c260a3c75a4eef8aa62112770c03700ad36967708da507f23bba85fc04509cd42ee2808c4a9b3b36747778ee107ea3be285cc05303bd202e40588129dd7023c775405580aa325a85ac31d04f113f628584fca15f25dc28389f6a147033c7224bed8e122fb2847c50d0a3542363379032a0cb14345bf505d8a1a278a494c92918ed4116287851aa00b00348854ffb9186017a0e3d0a3038d3c5e1e68ee69e23052c02f4eeb80d208fa76cc0bb09153a1e0e582d09c0f109c0594d9d9b3a3b741fd8ed89b3b0fdc2068eea9b37012413d4d7d9afa366c17682eb1575366e28d82f914b935f662f8bcd05e62a326b1cd631db20ffc6cd4d6388220fdc6ce4d5fa08a41741fc8e069abb01241e34ccba1b6138a3aec1ab0eb91a9e22c8cca815f1a9c0574269805209a2102c0290409211e83788469ab744c478841d58ae60752184c093061116de2db90cc80cf070c03340a38892028a5a4c18d1691038622a80e09ab306548ef492d8a9e24b23e7c3430f9d334684690b896672ccc6684cc38a72330a6abc029036932b60168cac9aab02349074763821e1d8a672c7a921f903d607a8ce4979f0d145e7441786b2105a6a6c18d23a5230e3d188c29163069c458489d86e22272446c1a3111920ee3cf883a9a8f11040438195117a468404f4899894222626a1c0631a73185c1054d378a420fa25fac6f317e934962f385e90f112d660cd8b5899fb156c67e4d218dca0ae268ec5570c9d34362c190d7084533f623a8cf9822e14b267bc7810efa1af45174cf580a20f12678c17502de0542674c1ff00b9281e2f783c6889b112c227844d140d33960e882d099c7177c0e34ce199c20a2c1518fb499c33a2c1468e3e99bb3374146828b1cf9337671d82a31f4132ae6558fc305463902655c28d05163a5a0f4ccf303d607a46a1406780ce32aa66dd06d04f124ae0c5819503222572494c9291255336666c840d07ee401266ccffb07f63fd266bca29019a2c32669ccd319ae2f1c0648a8499af033c0658a5299a7286c56d80cd15ed33462748ab709d213bc6404ccf84c20a9a666c62b00e615741f44ccb810e468a664ce871de20a8c8324cc78cb616ea422c19f108933163ba877d0ea5330e083818d025d226601682a31131330626c90e49967011c02b4cad852e06da650c03300d2020264ec4a10d95326e85781b69933069c11788b08fbb32643ee8a5a993313cc2868a5897ff175c85947d78fae227a3fbc22f0fed2f0e00e80de97730a9c4068822976702d406f4265805209925d5c74f0db9146642984208a2f146428b91149753011c02d4ba78d622e9605a82789663176485448998d3a226485d4ad98b4a42a256bc14d0ea924363588278918b0b4c183489991321b3243bcab914b61b0c55b445f88be21dc5578549156521de29c8541157121d635886d690d3175c854485b86c61d623efc7df070520ae3cd845b222645fc33c47ef8e162cc485047dfa32e20d23eec4fb17c51f6e15181b68f5f187c1f146a580920f12309c71d023e0cd228ac34b068a29ca157d1fb055d127e02991b088bf288c4628a248727471c8e140d58f8e216c91980d486cf01040e3435191260d3e4108316863342fc30543058d0a191c2d6920c84f717ac1e34269a16a4322133c61f07cd098e31583e8846748140da420d86c608aa104c1170a61081e15e81e0840b448c86441c18de624320dfc5a50b4610941e380c7802a0f9a057c0af050a09a413d81b880cf1de40b98ca500ce0a146548089196a163c0638cb30d5e10348908cbc8363173401881b4818f031c2e6803119e6328c0d4c1e70369031e05786a709461f8442b823308de145426c840d08020f6c6578cad197a32c465c84250d0a117a033c0c7098232cc05786a700ce32a404481730ef2163c2468cb50b9a00c40dc87e110ae08cc237853509f2296a063c0671952022465a80c7243a128c35240c7996a1dfc0bc83df0a5e423c65984970fb902261b9837102960d3a033c5cd006206e43f087f1100a02240638067243a128c2488cb519661abc88886a280cf0c340338caf0946124465a8cb30d5e04a6290914a818f00c42e681b90fc220140448393040e031a093c2ab194d031e650921d07ee0fd41f68cbd196a32c42ea874b0c42191c34283db1971022626084c7196632d435380af07ea09a4186921c80cb47d40e18065091a06c401885cd038202240638ca5193a32a414580ab03721f843f487eb100a1f1c06b8129041a32d413484b90d4e32ca063c0c7024e0a141458cca824f031c2e68031091a049c66581a901564902093c0c70b9a00c424681b90fd21f1c09380ab247d049e679837306ee099a063c5cd0062331c68f829d03721fa43e380c6824b143c58d40c7891a05fc1b9878306e2031c0948d2b097234a427180ad024a2ee427c80d4824b0d1419e8bd10abe2f2c284851a818f0dd41b887af23b102262e68031091a0dcc0b9817906ea0dc410283050112347c69981b90fd21f9c3e38897018e1f0c5d28ba702a6159419f8bb2818f031c68f8cc7091a) (ReplayFast.packedGroup 6 0x94c51c521b9576292c12989749493292490d896704a2257a97ac9e5137249cc4c44a49951a25cc1278a48a5e7291c55a825312e14196979825b04a64192979d2f10a1a269c12889e2a5e341d44f352ef89a2135423a8568a5db143c2858b9b04a62822975cb8f173613d45c94b8f8a1a13ec5c745b78022007c04040238f0216dc1678023145d4ba60b782d0a30f002c8c352678efa1dd493352e79922325c2a48b1e99132824508854913152e564ff8c8904a62e52920c77d0f024902972c44b087a2a5a971c6090c821a3a170ca1b05c2285a945c261176130261e78cdc95d32ba45d68c1125163022970c78d18b90ad6064870905694b7e2ea8646a2971e1c3c280b922954b762848a5aa5b732ac1ea8cdc846b2b7c5aa8bef17a62eb411a8bbca517061c945485b8efa1dd42b1885aa5b313dc54352d7867208aa96ac1f9060e426416952c58aa62a2295dc2cf03f20b4a11ac18706de041438486e50aea08d2953c4e309e123e647c850f0a1223d247cc9570a1623e2462c1f911894a9685b8306a4f31e641bf50e58db61d4a63fd0e518fe49e455a4c7f8a1a13ec63f529f89ea2c448888c86a1af4a9486b929f24f24aea86bd2a5254e435c96252a5a54a4a7c95d84f3150e0944521529f8a1a13ec94f52a5a54e4b1427a92a48047008c13c5011a02219bc80752ab87f239da638ce19051e3b0256ac6b104ed2a766388ad51539474e9558bcd18360d0457d4cd7a3a6335a969c28d1c85013e027929ca5a306640c6819314354b3e0fd88c4a57b146c28792bc98e32b845e6834b17e52a76630834d15f513ae27584f90a1e141463844eb953a2a8c2758aaa8c4b189410c52cda596142c28492c4a5974a9c28792baa593174466352c797ea13c2962d2c515753e0e1438f829eef3f34723828f1eed4b16547825114954af695e8a52a58729c41308a80a583294c50d834d1521474e8e980cf15454afe362923b15494af652e8251146d4aee55a8a8b04a2291a95cc95909e116de07a85b692b30e844ac48618dc6218257ac33b068e0d2457a4b33844e08ac1ab821892871394278c4f1128524a659984fd12514a4e3589292a56f06b411352a597260944629529fa54a2e3a622cc4509ee4a7a95ac6650c4a089a959c34724e603ec09852b18b9e331a619c107020a30ca957c6d319894ab60c5834724e603ec095411d83160d1c08e9272a5574aac570833d177d4aae1a3833b15e12b569558251068e0d2456a52ab868e0d24590529d8f0e1df43c2877525394aa631183e6a54f324462d825117354a9663f8251189d4a8e005800d01314a8602683c6a53f13ac6254c4598a6140c622529d8bea078a94dc43d15054a6631190fea52f06ec11d5295899a135435786d6a52722942685291889610f4620528f85e62cb2946c177066d4a2e064926ca513141c5c54b6396d649b45b1528788ee28ba942c3b309cd49b63838541020e49b2941c2e7169941968328b82a503141c4f9527f8a0e312293ec77521c149ee2838c4694b313dc52c49c18a0e270293cc4f31551497e2ad925e8fff06b40d581af0ffd49de3c080f5218603e450388a509cd49d642a8d5510a620da939c18b068e0dfa938c47f0d790ad60758ccf04c20ad440448618aea1d8c3858860a4df14c40598336a4db04b48e4d1c9226d49ae2a8915a81370d0404d526988ee138a933c6d10ea549960d581af0599498e86e90b690c3218444952618a9e2ec65e78345020a2ec2663c5e70c15197e32f8cc6a4b303e492c81c0a4bf11ec67c525d8bfa0e9473a5073a0e6348292dc0cf00f6365292cc6bb05a5495e23b80f789c6137c07b83c687430e841ce84dea4ab03e416990b7114b06bc1d086bb0b751f0618087c103962292929c03300b549463a786d8a49f11dc85b524d8a8a0d2487488bca34f22cc45b88a310a61c041ea91a6a49722b489b524985da28da923c503156d4916175851aa4871d8c156c2ad1aa94906298817509cd31de282850b0a1e31da91fc0cd01962b0a91dc6c10d86295a91cc6c30d822d4a91ac3df17f948ce67e8c54a4630f7c298522d902a0ae2915c78d10aa0d2436190d8a453141c4ee4d4780f60d2c6a352258f3e06442a290e910a9488e2ae91b4a43f19fc2c9521d8a1a26da907c5710fdd48362298441170d4816230868ea3f72d941308b72a223032488842b590220ad25efc01d002e026218ac54517be44da15ac81f056a08bc18a51df81f20b4a888c34d22212c2e8ef8b0b15c1477e06480cb17b92c2e0668b0aa3b303b404d47ef86da1fba8ebc1cb0401384e58d8501161932ae6558e1323ae3bf2670cce11dea38541478eb88867012421951d7851e0a8c75f51d38192335a8dec16d0a5946c6287850518f5468e285850f1921465e1838200a2ff0ecc5fa517b81d6348270bc79f21d220ea709ccab1c2d337666e8e12864f0c9c0c1514b817a060a86cd0d9106141fe83f8dd11b8e0fdc6e4513f81f20b4289ec031036d186630c87e0a263005c02b509fa13e027a1b3c5e506cd44960a68cc4a16b02f485a510b83160d2c45e4fc18176122274acfc105163a523b3c107124e1d9a3e8c6c30f1e1f443ea88a3116e44dc39b87652215448e01681b490df06242a48d4d10de21b43e591032279448606084cca22315246a691050261442e33787008127)) (q (ReplayFast.packedGroup 6 0x49b44e18eef13810ad64eb90cd12fe26e44c489a913aa0ad4507497f8c92275c37290cd0f2a14342839243108a28144e7897b130625fc2a9920f1309273e2998187215e03243e8926d025a04144e7855313a142be3ca899b13620aec45686330e65281637289bd215e27642a9920f1409490e50589d3130e269c15a89b693af486c28d89c91316275c5088187019209845d88533108a322215dc811103e0aec11783b692f318cc128922b0aa225e28d1ca0d2236468c524520582de163a8d1d11b0a1e2e7a5afc55f0ead283650692f325da468a506c509243628342858c90928b2d7c4a2514b84e6005c8a551c786820d0c57f51b5949a093c5484ab192ee257c4b4896f12ca218629e92428047466498980230eea09bc8cc80230eea4cc498991990046194c0ce886123e60892430c7870f0a045489490c490b7146c4f389ed1356284493a8a028e07155c8da43a18c86216a137c67f2375008e3ba919916b22ac40118a8b25f225c2011d3130046190c902402395621dd48cc8b5911b20e8403e807f1232426499b93130ca6195c87f86550efa19243c091c7240a088410f86410e0628bc011826f03f201240219259249a21828e3cab10eea46645ac933707424c4c329865721fe1df449e8507087627c497188f1249e471a48cc91911ad2186970929d18822dfc62e8c55189e30641b7853d10c14a761278b8e927b278c4d389eb141626dc42a8507106e27c44298d55253a27fa1d0c77523322d641d08b66923324ec127891691b3236448c824f1279481698986570742481299dcbcb049e2d52970c79925c14ce60438085170d4cde83a8a088fa700cc040463582de0e3a098c1310c6a1f4a99ac50f263d4ace06492b29a8f093c5098a4d1a8e28fa63ac5510a7e153463a533380d20892989c77523322d645248ab125962e7c999850721c248249898c48a6674664558877516b24b2c524932f173d4cc60a69188a65f141c87092d4a65b0a747454b67860e2d9a994c77d0eea157c3ac87570da213ec888932913f54cae467877d0eea157c3ac87570da213ec88889a5265317bc5fa5327a4124c8e9918c48a64b06440c3898097432e141278ba0a647093c5c54b7984b6094c5bc528b81924a2a96ad2d513b94c867f486f91fd94b564f9825113454a7608b855b0a5d49363c3877d0f0a045c2978143030548961008047218909be18392d5004a09bc2dd49ad935a27a2558c509156145ae1a18c1aa223186c85dc6450b752d9e100804725392d7e5af825b16cd15fe2bf89e7142221240cc879f2499330e2a290e8924315fc4f38a11191206643cf9083106e21cc424858291c324844704ab18afe0e8403a850b12ea486c5258c5f0cae114c54c8a5f21762afa52fc77516b228a428d877d0f220d343e78d4d14fe21ac4368353109a440c1c5838f17fa330c180816d07be297c55850bb8c864812027c7870f0a013c8b581e29997064c3c892250a8a2e0c621858310d621346aa8c59022e14bc2ad90ba987f064c28d856f0efa1dd43c080c92222305c075809b187e4a7c1a9838f02da05bc6658332a63f2bf41278ad2a13f427c2c1531d9746093c63143a187421dd45ac9198a3932d541298bea96931e5c98d8a2714fa2af408285490e1247245a4531b84a6116c5098a3b0f9e293298cca3704a6297298bc25316d12e4685b8b90941b486c9768a0ca62b0bcc524514b8132452a989c25b049e4a22869d23721a54c46939930f84a225e2982c4fb13bd492617c824f24914bfe21e89eca5fb030424452f18aaa1d4a8a2d14525e2279c1798966a5e30bac1768974a28b146c4d982f912c12d7e5af8bfa8743179c8e186090d024bc41d091450cae1e0497e850f26094bf697f8c5ea28b093c8a2850f260145168a28c5ea5e3195c3c092fd0a1e4bc297ec6570f0225d447088df09f2141451789fd24ae27d2943cafb1593094c5644b8598c2094c5c252778bce093c9805145849e13e497e49c78aa23e224dfc5e70c12194c32b9276933b14349654945937e26744e343a18cae18242f38781228a31dc278850f074203dc4a29286a3734c3c8dc82f905ce26fa987c9e712ea0b7c4e44b5f84a62d7a930ccd714522a8c55f8a7f03120984930530d8d861b144fb530b8ac2193a4c6c98d06920d2c4bd498d931a0d1c4de4947849e065493c8a1306962932490c947049e24824a2c945049e247a478c8d711b228ba473c8f1049e239a5bcc50716f14c263cc879513c92d9e1278b66933b09444ce5307a60e266a8aad15504b6094c5a85307937209444d94c919736094c648493f927e094c48549ad935a0944507530591e223bc517850309ee2a14981d257150d4c0632b878111ce2394517850309ee290492b8a42a5ff164c32b878109f24bf41278945128e314c2828a2f24ae312a97ec6570f02247c4908b93145e141492b8b8ca5e3232c4648a2f169f140c27b896b24ae25b2579cac3169e2bcc5ad42b58d860ad28e1cb9f0a1e2922628c67d25612e461c991c325e613cc4b64b7b8a1a29224efc9fb134b277c4d249fb93f6094c1278c5093f72dec12d8b9093bf277c12889faa28b4514978850925f72a2c97cc24f148d4bc62848970a28b317c4ba50759736093c62d4c5f951e093c5254b9fa5e241d462f824f173d41d683a9144a5e34bc450652f794da) (ReplayFast.packedGroup 6 0x437415d84f5976214cc2964193882a064c27a85010a12015432b84531452292c54c914d14bd140627a819700aa2afc5268453010a1e5c32b8a9b0c921e0427984ff155a2a944478d0d0b060ecc43588ab109a355455944f580aa195c4ae895f12c225d44bb89690d861e5c046843f0eea25843be86491a9a1f3c5f8886b12ca25bc4268353023e10841c5833307be0c048f041938a1a1b1c20a80550cae146c5f4858108a61404569865716061e440c986490f0213d47098b112276160c686886b076621344558d5516291406064834d0a921e440c987750f021f3c6a6886f10da0b54881838b21fa13d4280812d06a605bc6168c2702aa30ca2c0c65717d21dd428d80230f0219442c082d505b20e2c87e8c1706a605bc16790dd09ea42dc643458196461f4427a85010b02321c63e807b187e0c043b085691b991f4628d8b230cae31bc0c9864900f6151c61f8d0d22fe4a7a363c50d00aa262c4d58a111912195c4f6808d0f22064c32487810a0227d41c988491a9a343443583b3109a22ac6aa8a02882b015432b877d082a1b1c97d80550cae1df420a86c70a1e41d23b6c649084610841d983df24811b1e3be80550cae105432486c70f2e1db48da87d11506286c5298087088e1b0c3e78d4d17e229cc4358a89109a047c21083df1015072602081c8901713cc8f38a868fa349241278947142628fc41b844710e635323b6c64900aa195c3be84150a1a1b1e968851b18be4c7c98e8be901920d343c885490eda310c3638d0d10de0ecc89584f517ea314a3b6c5490f220d3406482eb256602744374415a28a10544f18a0912e2282c4db89871256263493c86c309f603242838833106e27e493689f1101a1f544ff82a708ea097c93589d3023e49ba20ad14525a210544b3895d12c225dc4b49083106e21cc21f8d4c8a9f14344f344158a1a248428d416598ba093c5ce405582ca1dd402a8b5914922e7c50684150a0e438499144158eea2d645cf927d16f106161a4916a82cb1dd402a8b59173e29240b2877516b22dea0b2d32f259501563be87750f0201540b28301071643f48a3833906a60d7c0c2816d02de0b3c12f90dd1722105490d931925e61e5c5a4931b013a289c53e87cf1579105620a854f0eda094c2868b188edb1434567454f968e2c7a20ac4150a9e1db4064850d186a324c5d8926d0a6614b45ca476d8a1a2faa2a7c2530a9e0bcc064850d173a2dcc3618bb9179d153e28691c8882b146c64880c9082a30ec4b98c96882b094c3cd845b16ea1f3c5d142bb8a1a274a0b2cb9f1492153c3e8927f02ca015415d8a490fa24a1c2a78b9f133a455452480c9127e2e7c17988cf26521db419c835913be105460d47d18a9e29245cf816500aa0aec127891b09f627ec28692cb25121db62af87d08a9f29245cf816500aa0aec12d8253250e41945bc91551492032449f8b9f05e6233c994855f06720d643e88b6d13be10562b991d8857729240b2818f173e0154011915505762e8454e86c3082a4a1c064926d09f6315c4fd876100be1b6492d8c48882b063c1278ad1019213ec283926d13f62e2c3b08b96857729245cf9155031e096c1298b85250e1b0c1a680c909f649b44fd8b7d0ec2017c36c925b241105965248b9f00aa4c2420a914502ca4bd44c488370faa4a045cf8a49260e279427d89a50192236c15d89d522b614cc28687d125950aee46d8359265626720b2ca49173e05949148055149210540b2906511a22e7c2af87d12609059602a84150a9e059415d8a49260e03248a28b9f26124c441289065106e23343ea915b0a664c143b687d181f2233c01187750f022fd4934858b0bde10ac88892b48a9f29245cf83590a9e0d645cf8251119a4194995876d8a0e268a2a7c8d120ca4cac914441594924c945cf8055135a4c1c20a8989153a141c06489f324da13ec5008761134910569928781057603241a6926d09f6269407c897913c2141c0aa89dc85774c3c4c042b5903e10520b2c99f13990156011864923460ce48e1835306be0ad402a816526324bdc1b686e505b60aec5138a7d157a0984384878d12f90aee3ca82532636284c51d8a4d25e609843848bcf108a207c299924a82cb063c0b282bb175e2bac60a80c90d8614349368c0d18163bbc02f86d924b6301215dc18f04a62b145a68b5d16d60324179810516c614345b28eef16c2153c3e8911e82cb19241b682e70dca1db415d880b16422bc43c682610e1245ec4098815104221f40b283169017063c0648769187a141c286926d184a30d47778c308ed3032407582e70ed10aee5708b57177e2fcc08282bb0f9a271a3b6c6e50c921e54129876d15862b1c283850d15962b3c777920f15991db612982e7031e1db4283897f0a1a0324361926d1016211429987d1025a04145b7855316e1202e1738b7323f6333c405917a92ff094c3ca818f0a1a4724422853300f62bca3b6c0eb05ce2d6c5bb80c90ed30984082809b22f61da41a7c34f1025015690d8055262e304a02ac18f0a360de43b68253163e015461d8c970192067c1308973a5ce2ec23b6c0eb05b22dd45698ba304c203245e7809b10461db491642b58c9243344eb82b512e6258c4ae896112ca25dc3ca836d0dca0984384897d979e208c4108815112605a469042b593ae0ad44be89af1396061c28680c9138a))) (q (q (ReplayFast.packedGroup 6 0x27e12f80e906a2062462f91b50f1a026c02a86570046027c190862f0cfe04041278a5325824a6c361807b0aa237ec6fa8767258a1b62190c09f01d2097c62f88e700aa19543298023256e16ec190868f076a09b4080824f25b21e044df80f9259d0ed662f91b50cae0aec32a8781060e44ac93b8a5308861b0c7f684f726061b62190c09f01d2097c47380550caa194c01192b70b760c84136805501d2097c62f87810202093c27b8a8701f20b4c0fc90c2864301543408b6682031954980409f84be03a41a8818900aa195c15d808718be008c32486090c824b8c11582270876080c190810105aa4924100809f1479040602a86090136195c0118641044e02cc11583390caa4b8c6ae843b16ce03a412f8c5f236a1e341a882bb0efa19241da824f14a61b0c2a88101234e44dc3838a890a5e154c5fa8c44820303a412f8351236a0154127855114a6008c320822b0672195c15d808718be1d943719137150e22b43fc8100876b015432b80e904be351c51e43519436093c50942bb947e093c54142a794e6093c51d425f81d2026c02a86570c9225744af897512ee25a41b7857504be212c88d896112c60d4c0e0896484bf03a44ba88c91196015432b86550ca61e0412f8b4f0b75097e074897712ce24ac02a914512c2420c41787f9106e214c32b896912be023432492e3020210ec8c7896c846b09cc00e914a81d3015404d80e9243e026c074911b06a6064e011816b844e430431240e981d24cd4287898a813f06ec03d809f231608ea098c07b0882374a096c1ad044503a628780e88203015401186490f0218243208b670456089c07c836504060c6c94b82d281db27a41a689b281d303a402a8657013a0494220851b01920d345f4818700f6154409840e9a28a015432b81251356023404e89e706961e4c46f857511c2061c04d87750f020dfc41b87d501d210ec9718a2f0a36032407689fd215a162c299812d02de041c271847f140503b61b4818701da05ac27781070b1627d42a98a0281d302744f3834b030e1e4c1bf883710a620cc3e580550cae04944d5808d0c921e0421183b30a3603241da89fd09ca03a4080412593da2e241278c42813b4c74508409b80aa195c011877d0eea10540c9809b156e296c4b88a25152e2ae443b8a47267206241a6857506de08d41a9838b071e05b4199809d05aa049204ec43b013a4b8c43a8dd6846b296c55c8a25069a1df43ba86490f0229ec0828709038229ac18090fd0f6e05b40b788ad059e44dc86e85330a5a117a0e0c7090f1a1b94130889310422f3a092c36f0aea296c1a6878d0efa1dd4324838b071e0c040b6816f14d61b940928aa70382436c1998a7b020a1c24130835083831e04271412594d6296c3be8649024a0ccc5f68a7a824b29ac3be864904be436c30781d5102e041c4298aaf2462108204dc19300aa195c15d809b024a1104580412580aa026c15d84150326140432b93390b02110427a409b8326049402a841503260aec32b93390a0216040c787750c921e0404d82d505e60b9c1c590fd17a62d545d6833906a605bc2ba836f0c25026e02a841503260aec2808657267216040c787750c921e0427a823501921b0c1a684fb01360c041c590fd06a605bc167825f21ba0a9c407880910a6207c2118bcf07660704615409b80aa10540c982bb0a02195c99c8581031e13d411a80c909f60d342ba87810c6a0d4c3288ae9180e2fdc04d80e909c611d42838c028ca3063c064834d24da13ec3be87810a0e1da43288c23185630bc0ba84750a5a1db4299884f2206463231ac055082a064c15d85010cae4ce42c0818f09ea08d406486c309f60d343ba877d0f020e3c0b6816f0c6a0ccc3288ae9180e055402f86d91cd119460c780c9069a49b427d85070ed2308c6158155185d18d6324878104be436c153880f1012214c408842322f60ecc2738c06846b15d43c687750c921e045aa836f046a0c041c590fd06720d4c0b78613977a0b3c082870904be437418b882710a605ac21180ed076607045f1423596aa0dbc2ba877d0eea19245d680eb046a0d4c1c7816d0666097c86d917b102e214c0b58421020e0f7c2988be689eb063c3ba877d17a603241a684fb24da319c634861318020c041c590fd21860d4c0b6825f21ba13d46104613831e03241a6926d18d213ec63387750f02141c3b48c65184205541a986348b03063c32b8b1b18d6184c22085808c27146c064877d0eea1e0416a82d9071643f4607835302da05bc61b82cf04be43745d885330a8214b464545818cae31ac2ba87750a360d34064818f0f021604180838b21fa0d4c0b78c37059e0414384809b04be437418b80ed1762209c640854110a61db464545818cae31ac2ba851b0192063c3be8775181e03ac04d8c3706a60e3c0b6816f0666097c86d85810f9204022c0c6490f022044426860f08464a1464045018cae325458e8bef18da0bcc2ba850117de0324179877d0eea1e0460880eb013630e41a9838f02da05bc19990db09f6138c641450198da15d458e877517de03243c08301071643f41a9816f18720b3c04d90dd01da42dc64142bb8326105402a86570efa282450589b7130e0bcc064834d030e49b427d89ff13f20aec4e2924306a6047c30980b323cd0aee0c380c90eea1df4180838b21fa430c1a9816d04be) (ReplayFast.packedGroup 6 0x10f684a915f09561244747441582ea14b21e9c3f51bd50f2e204840f1e790ede1db8e33095e38a21dbc4b309623d120eec5f103b90ed62f7842b0cc90e86301860118f50e0e2e48efc86d71a7c36643519e8a12b4714434f807212ec8b743218d3a1b3218ac6bb25f90b861708f4d079a3d02170c3d507b63ce2137c3f108063cea101c26f04063d041e58f4c84df3cf47a383cf1ec1070613781c085771e1c3c282a781761212137c2f905c1097e2fe867884773a3424e8e72846b13f463b9247153d08263ce838284070f4c1ec8f3883ab083c08a83570669070657682df1451064e6a690e7076d06460aa856881370d2404d927282d7175443a416587f23f820b0c623084e0f8a098c34f1a4104961b586e505b6098444f88191052040669080e982c20c5a04ecba104b62e12042c5590ea501560cb810080471dd402a8657010a2d6409883a102ca02748da8c5f0576239c3c681930c5e19fc327930b1a3a14cc074802324760a9c1a18737116e22e44168839024a1d8c5444125832a4924841409d810a0154098877504de05ac287809c817f44bc05f88c10826103c815409d826201540b2808507421dd45ac8657013a04942208b83038230740c8886118b105ae287813100aa02140b2824f07421dd45ac86570c9202740928be90882146c42a883710a610840c883e117310596042805502620e843ba8b590cae05944bb8967119625a40ea862f0cfe193c68e853312de05ac011896483ab059402a865712d2021409883a1038210f40c88ab082cb021402a813107421dd45ac865702ca27a44ed88d313ce1e340c9862f0cfe193c9858d1d0a6627744f086c10e0e1cb445b882d0ec6008c4e641938382064a0b2c50f02c906463ba855723110596042805502620e843ba8b590cae1df404e8165024905ae3c9833f0ec646bc3994165935606448a2851b25fe420c42d88370e06214c91a41318eea02145ac80550cae1954329877d0262190c320816b02ca46d462f82bb11ce1e340ea88ef147a2a2c2dd819708a615142c1886b109a35545fe8a8907be082423d847f09d22a120eac77516b20aec0438c5f0f1a239c3be8649049e06544728a47241a16ec2a2858310d6213421083df07c22914104847b08fe13a4520416582d6015409886410c8618bc3ba808516b2195c32a86530efa080c0ea933711b224640b292e116fe31042dd84412676008c36184fb1832313c1a187090e5e22dc4298d5517fa31541ef847f0411080e0b580550262190c3ba808516b2195c324824f241a075499b88d902ca4b8499d802304bd07560b580550262190c11a416b80aa04c432086430eea02145ac86570caa194c3be816b12ee259c4b888cb12be25d44b488c90a8a1e340cc843f0b76160c435884d17fa35541ef896f0412497c23f84e912d505ae3ba808516b205ac2a789e282d7015409886410c8618bc3ba808516b2195c3be914503aa05ac50589b711e248ac283853d13e2497c4ff416b80aa195c3ba808516b204c432191450a1a0752011c0550c8219f43ba808516b2195432980230efa04541ab8333025a16ec1368b6682630214011820d010a1dd45ac80550cae0704098816b236a317c07482a706861c24972878d01d2080c54581970629080e3c69249049e065493c8cc3148d05ae4bb914512ce25c44ba896120f61e341a48545033243a493c41318eea02145ac80550cae080c0b58085040604c43ba8b5904764cec0b286c325c201540e086570efa192412f8c1916fe0d0c38484fb189e0c8442788870e62152c29e9233188d0c8632b877516b231043be8d5518aa33f493d425f8d864ce4127885506922dcc5c3883710621c244298887226e1cbc1fd84208477080c11ac50d0263063c3ba808516b2015432b877d0c924cdc229809d024a2fa409887910a8a0f7c8768582840702143ba8b5900aa195c8a281d520f6417490e877d0c92143450589a713d624f442a808d07be146441b41d5a66e15fc28d41c1810a008c1ab822a82d74834127929082634cdc229809d1996146a080c07b0a8e464204fcbf509d5021602a80850c86027c0c940e9946e093c529409f8046021402a864306b208aa04dc55121b1021604d8055013e487c12f8055013603a404f884b22360ce41a9889d05aa008c0cf8101026202141b78657046a195432986490f024adc0b581d50f1a164c21d81c1143a28544718a17143215d42dd86e50e1213dc3f7876f1442288c428847f0ed907063c086530caa195c1b7808503aa05ac324820304760c8447988ed038223aa190c6570caa194c32487810b76495c02f86d919ee11fc2b5892d1526299c53b81c18aea070211dc36f047615d427b8a79038229a211dca6514ea2a542b981c084071e3452a8a4f14a215d42a886e50e1204143eb8f8883ab05ac5158a6111fa29c45408189258616ec08281d5155a495c02f86d9154a4afc851416b91f628a428d8a6f14fe16ec0c4926104c2041492b81d5155504c632a930114950406320816a813f097c07480550cae19543298023236a317c15d835111ce027c1b28515025a04042dd8203045219fc0984203a36a0a9c384836b0576021c2ba878d06a219243c082030c4a0edc00a8825103e208450387fb105e224c37186e5064228f45438a63047606ec92c4321a492251a080c6410455)) (q (ReplayFast.packedGroup 6 0x30c012803f0ba6123420583ff00ee3adc75c81bf117101de0568399004e068c151888d04d201dc3f040c38b22174c2ec85a3091a009c1ff841308fa030c7d28eb71f5222de7d5869d0df20a8c3e740c3802e02a406283e90a26030c07983c9117222dc460cfc3117b0f547d048b99d7e0f5475a48b7911a1f8442b81691f6e22861ea8f9a88fb12dc23e83e91f4d0816151820491033ebc7d18d371f5921de290848890e717442e98f988fb30a3414f82a31c6d1f363e6828b053a3e2a3e6ce69050a39122b9d1a1014103ae07587d90ae50ad62a8885f025e18bc3e682b5044904be0828345025d1d9e2a0876690c7218c4cc825b167d218e12b825913d1214689386d6905708bc6a1482395ca2bd48e38aee8f83173c34286468edf052c887476386be0e3a385c57b242107662bf823482bf169c323410f87c21c2c087876303b2218c0af885108411ba60cd88768a3f135469b84d0814f03e437990c305a6072c18540a18142057c05341d98b06076428f46e587ee2202068c0d1154508de3d4838a81a308d488d80d1143e0d7c1a98aa514ee48ec082870906721e340688a1f12d6062411b807b10e5015622980548cef0d7c3b745ff902e2fd21b7c28f1d5908de0688551143d0346551835d223625ac0cd835d240e2a8488b8aa5046e1ba453b80d11466096452b86d924760d0c79b40d18f82299c52b834301a108de54f8b590ee2066c1ae8389240e2a8488b8aa514820dbc32682530bfe0c0452b86d92476299c79b86e5068619dc53b8237223117fe0cd835d240e2a8452082530c9a2a7c88b8aa5146617fc2a2882a902b025c3db8fc09013148c24146698812101c6f146198c3e0fa2033c067193d180e20283f91ac905960b28dc71b960fb46e4416582ca3f4c1f98fd082cb10140b241eb880607aa2e0c80f1f320a2c73c43838b820e0a2cdc5eb0f09165e2cb84ed0a0e2ab22cbcc7309f62a922cac5ad0b4a182a123c1ad048d11c6517868c856f10946cd42a5a182099a0f5c3a3134210142008e00838f172c64d832082d31a74238413188c21f5c231411b80760202084c0630201030e08d80c2820304042cb8595038e082a080c1b501d21f842cd87f1041503a630c81b481a30b6c13086e50e121e343618101101222844568ccf054a1c04398872f094e16f40748823179e0c5c0848603005a06d43f487c70a1e0342074c6c30e121e3413082db020222b4397862f0e6214cc37288a10e0217ec40482a501d204c445e82a9102a0adc2b98d2103d605a409286490cd2142445b88b91516204455a48b9837617ec4229196916f22dc4228a30916f2d1459c88118f521a32098c2db04c204c2080c811103e040244fc117033a155c0a9466186ee19843c44899945e1a4a449c5eb0785223e261909c91131e8c2aa858a905300cc414487786ba481a439c9270e6121be8618315216d21ae08692789073047c38e8332873f0e7c2ea88388d571ab435786ab02fe138a430c00d17851d962f59180803f007c2dd47198f461d9238ac7150e3216ea42dc6571081213e01e83b080e301c41f4484d8bd21bac2dd484b807601ac0404849875a133a41cc61f0b7520b625a82a301a520a60358024904f01a4012482583ee32b2410c7a70b151ff62eb83ac8ff713140ae476f8f4a0e2a0d4c5cd035106660cc8e168e4718ec8f446778f36116c2b787fd0ff21fec43988890ede444c391867684c701cc131481780a6205a40cd07903c5203e40782a3051a38e23ebd14700ba1f5c88d87a922d2196410e81f90481205e2fb83c690271bbc272480f9c220a3c759480b8b5a16943064803a0da09d23f7c50f14b11f5e67491468fa3140c28d47cf8b9643523e5ce911cee0fd474147c99eda3d5c1ff8db88f6f1adc35987888f2f1bac3c486b709cd023e13380b3011e090a12ec26503ea1f94401825c8d5b1ab435587888f230d7c88d423981b603748b1408d811a08e23c2c5cf0c151db622c879d10ca443475047698c7a42ea3b2c55f0b151d8612d82088e5b117432b87a70d25007e00f83e88e0f137402883c88d8f1b1c5948995049e2cea381d32725a91b8e2f987888d9b349430546c18b4a16cc36046c78d8e096c128898e8d8f2c9c12989928d831c3c87246a7a0de00948b180470489091e0d58246870306541c04679832a1e74353838084bf1e5412f46658b5e4a821dbc3b71e7e3dbc25a8e2e809b0f24026884080b3012402c42b9968617f45a0415d807a0eaa0adc62707c504c60ae815b026103a6419882f102a207c07482b88ca315943ad464f8efa1dc43464635a4c6430a312c66d1e5d184e30386092201036601b8ba881a7036400080d28c1f02b40558f928c033f4c1ed8fe88b53172c44c40e184a603821a7c149069d16060c793248aff1bac934457385ce45ea2b8c6f324b115662e38d568a9f1c4491145198de644fa28bc5f721710d6e1ad85a88a2b15c428b40d5815a0352182c5cf0609140602490be89fb10ac50344f59e523c842088daa88bf37e422f840308160fc46ed44e989d213d4201840b1b8d13d66e584111fa513a67f58fdb080a374223fc40f0802372a23dc6fd0dfe3dca1a8c351095212ac719445f88be0fcc202902a88bf378c1f68df08887110c80f83d52061110e1ed83cd208d11060248a06887f0f341ed83d7208d) (ReplayFast.packedGroup 6 0x3bd414890129103127c33d86a490e732ac1ed807690b3216414f87cc90b3216470d82891c15216614382a11d85210e26a8234907f1d1c39f8788907b146c28792dc832306442b6482ba236119a413c42504cd20663db8488901f17ac8ac480b8f4e46223fbc14f022a48623fac5f30de646023f9cd7f082232e2399c33f0e651ed620883f91ad518a6314832304311c7e1ed91f88ce7148c38f4671881e0fe46b3466d8cae110203bc80f00ed186e30d861d0f11183e5968991049e2c922eec5a324150966379925484af095c12c44278baa1b5212ccbcd084e26e212bc25713660964596425784ae096c4c845c5941e09546304327858a0c9a2e0cb0b144e033c52e439b8cf64aa41cd45a18b4a47da293c989049e2b42060c0c1216d0e6e059824085af0e6c16b82df05b22f32292c35d226912ee1a98ba6894b1294339908c894b40c4338904085af297416b8a8c89430b645b4442784aa2cba1f3c67b01650f961a68c1e87c719b4808439d8efa09021cdcbaf14da0bac5fd43999cf212947394395835a01241ce8033104d0b26117861719c6000c10542c38a4215a2134c52109a109962638f1080a316cc028424d849a0994125824913c909964d482551701090e76486f91d99084e32c8022840b4ccc11541e181a22a120efc7730f021a4a0dfc6430449035624a80d4834f1d2c96f41a587d611740b888410c3e42c2080c6f323bd02a678f828b1c6501de2e08ee280a3084c865400980ee104478c80511e06002405482651d6502a60048411081601dc7c883ff1f1e1f843f8882b1e16460c013405180120ffc20880771f1e102c7c88169004f0f547c6400980ee10441ff8f8f08163e440048f0308263e547cb810100a217b4317807503fa009c00a807303be0e6c12140278152009a031c6270a4a0fa2013c41100ee3e5c0048f0307fe3e3c0fe85ed03be0784013806282d3109440b40a980ee104400480471e05018e13186a107c9009e208807707fe3e3c2098f9508163e447cb810100123c0c02885ed1c72009c8fc8d230a26148429285270c1e3e4c03184270152119c344878905863de430688731d66128434e816910b20812054c5ed23f2348c2c285870f12060c16481fd1dd1018e29385250bda02cc954846308c2090c344858710321e24164818280a338e40be804b085204a413d85211f1a3e4c23085530aae138426c8495160a01ec4f7400980ee10440808e39004e102c7c884131f2a0ffc7c781a500a201b4214812907ce02cc29085ad1e16183c7c992a100c60e647c6804100121fd42ee4051882201dc0288f8d0082069c0548f0b07fe3e3c2098f950c5601cc69b8f93083a179478c8eb303ce15643f087b109b20eea054c411081601dc7c883ff1f1e069c213841d00a23e3402085e5072a06940808e39004e3e5c8fc8d2308263e5403182690d123c6441587f5107a00241dd80a90c1e135c29081be84d3104403b80511f1a3e5c78c882b045e1fcc853836703ca106a0dfc7b70915069e208807700a23e3403b841107fe3e3c0598f0b00c601041ca81a5020238e40138f9708263e5478c882b045e1fd43f98009214e183c1b3852103ca202c1f1405180ee10447cb840b1f2247e469184131f2a0ffc7c7842504f6005402883e50a4e060c2c384ba8203104403b8f9708163e441ff8f8f04d216842e281011f1a109413d801507c904a6036842907c9040603b84110b423c0c209841100ee3e542058f9123f2348c1ff8f8f037e16142e2816102523e4c26c82631e16069c1f185ad0b4a04020d3c0410bca104403b841d0776069c42145dd90563c622e2c0770822104c7ca81bf0aae017a2d0c1bf046912ee208840b00ee11847c8447d8b5e169c30541298f6e04a2134c41100ee09a47cb415b8a4a056a1cdce07044d0bd63158226837f104420580771f22104c7ca83ff1f1e123426384bb1f323e4c2e2869d056e3e3426c8f19037e09a478141bf8bca0e641ff841100ee3e3c0df841d01661fdc7854269806a011c0fe805a837f0ffc20880771f1e179402083bb108620fc17a87b5105611b4785851304c5040603b841107fe3e3c2058f91056e3e340598f0b1e32183403181e503fa3c0c7598041045e00a408041a79e320bd44154077882601dc0d38591037e459c72041bf875a13142e98fba834f0f5403b840b07fe104c0d381bf01863ebc3fd8e3e837f38ec3fd8f9c834f3e9c3fd8e3c818706fc21290a5001600348ea83c680ef102c1ff8077001a069c06190a50ba63e7c7d881bf1f51030e20983ff0816164403b800d034e030c2468027018a42942ec847d04d206fc7da8eb919c20e6a134c48d04d23ad466e839a88fb009c45b8eb687371be434e87ce8187429406184b71f363eb40df8fa48187030c7d741a7834e11f42c8839b096e01dc006848d004e0a8c1ea88810d3a22ec28787ce834f11f42e28591073612dc1ca8077091a0ffc75d8eb7015a1a7426c807308de3a6c3da9167034e185c2d085dd1d7d22062648fb688fb16441cd84c322ce0f547e143a78bb242921cdc4132152174c1ea8fba84d33e742618fa080ef2b64854840b07fe17642e980771f563ed47e181bf117901de2c885d308160ffc2098077110209a425b8fbb07aa030a134c5d31f4a3edc0df88a081873e9c0df8f9c80ef0e6c2c883a70b56))))) (q (q (q (ReplayFast.packedGroup 6 0x21c077810320de08fc3c0864901061ffc0df892e81df007c07580a3010e096c0d781ad1e360c3478440878f3e03ec0d6811f02f6021c19c833f067a256c481812d044a41bc8ff86490a9e043c4a94087810e065c0d581ad20de08fc3c086490efa05dc0be87ff126603bc16f88f681df1e7c1b4883b033220dc2998853084610841d983df09ca14bc4a889530dce03bc28a40a3803e03ac05181af035606b483790eb047e1df49468938823f03ec0d581ad21d62532051c0fb035e096c05184bd020624d408f89490a7214dc480835b129d040e12d8678814703ec0d68339020624d4096822500ea18bc05140eb8142007c07d894b02f625543258575035e06ac0d6906f047e235c08387810eea1df4041817702e21ffc19b8931126e0db40df893b071e0ce447a8957124a063c3ca812504c23c3418980ea837f0db40d781ab035a096c3ce81951e363c24780830f06220ac4159911482f706ac0d690ea820f028400f80fb02f6041c46b417b8142007c07d845b0892252a095ceb91d8e0a0470a4107888a2352081c1af035a0cbc19881770efa091a07dc0970cc6091a050c01f20de06ac33d81ad21d608fc0b887751781007e081890b035a007c47f818b01f6028449187930696088c0838075122a047c15a89088143028407d81be820f06b411282230c5e01d43b340fb803e16dc083892311fe040c482836501f6047c48a41078142190c95b401f8142041c48b801f0a66202a083c01f0a66028408385450a6a248c48a87a10c861c443ac4107803e0d8c2a28922803f05ec484801f06720d8c49189050e120d044188887226e247a00fc17b12120284081890b035a23340ca801f122e1e7c229858310da221c112862f0c861ccc491401f8026040c48585b90b5616d42d88011101615842b1855712220ec44918915003e0cfc22783a51fee3fd422e83e1121d028609588ff12360284083834312120d8c18b890505b2040c485833b0a82158c48b8451033115060d78455a0323b4c1468f86862f041c09588ff062e0284083812b11fe0d8c22a89110a6a245484b891309e6247a22ac5430a76245c48a87a322b904ae48287cd020e0d0c0958908868706bc0d683590af104ae081890b120a246c3ce8455020a4ab403d88cc820f0284081890b12460d0c47f834b120a0d0441b882f0faa207c07d8915023e24241b28bcf02560314147871c81f7040c48581070a8203ec472412b8206242c1a5818b020a04ac03a812c86870b641a144558206242c17588e48687248c48d89050206242c1a1845521050d0e319817b12121c24081890b067e1e74418888712be1cba050c0a1068511560ca88cc868716e42d586d68683040c485885511c905ee0d781ad06ae22e2050c91b014223fc1a183590e9a24240828103121605ec3ce88e5068201d495b43558a8e12f21a1c0a111fe06bc0d685791212041448d817b0206242c3ce822300ea23941a0c1031216062c3af812b220620c41bf82eb1209028648d817b0206242c3ce8363119a096c1c088370f7e040c485825b035a088c03a8455014105ee081890b035e06b419c857902f6242218bc469122d05ee19d89048207040c4918317123605ec1a1879b033e245a18bc35f037f06b40df417b82f6242418b88ff020a23341a08343033e015448b434382061d8c49143178206445c491410385b20d544838341068605ec48485b9035e16ac39087090fb223fc0cd835d240e246c3c786330e5e22cc456880d103e24141308ccf21423e2c18b80c5122a1b74081855b02a51f663ec890485b30d5448382d911c91f66472818706aa241c0bd8909128e4a2a16cc2d912090d5647281af0356040448984fb123d0d0e1aa834182f62424482834106861f644914355920a0d54491895f8d86247a1aac3550fb3445c47f4355920a23941aa89230246008400880c901be1f641af8e0e8fb306bc1af87d8928f14cc2a48845122d0d5648f86c3120905ee0d781ad06aa23fc482817b0f9b0324472471d835e1f3476a417b835e06b41aa83530af20cbc0b6817702f6257c491871d11fe24141a6894692bf0dc40088694928f16e42d586d71cd11c7647f8905069a06bc010801111ca037c06487d91c1d047e08f871c8ebf032448244958ebe124424a8e488ebf39442558fd48e6f06742b081508e6b1cdc3af873480d701ac8ed493f8cfe1a1c35648d1868a2f4238ec1af035a1c7419b46c7831a151c22988d0849b0934363493d927a0d241a38b0e927b2f841a58adc917f36cc79d84111eb11f7e3ce87de8c8f173c323407780ee3024655486590ca462c45f481b90361f8a496c71306b2453a493d0871b9924867b686e51ead24666af8df3205a0ffc6f248fd99b240247ff83f5202d23ee32b868c8f4b084c346435586aa22e2177c2ef05f6146a046c1bb01191d8e3d2876291e70f7481148f18456089c1a9821881f70d2c6d680fb10a923b624a84ab1ff122a61f088a891d705ec3c448e78b9a44f245cc115065d22de45c88b6821300a408448e389a21d3c26641c98bca0722470c77b0ea923660a584d0871b1f643e6436183360d841c648d387ee413a087c535021d234603d909e919f05d40b781528037195c21840138036004c02b48cb812e41da45ec6b7090522ee6b18da491730d2c41148b790462bd48a148a19fda) (q (ReplayFast.packedGroup 6 0x11fc7f384051b9924567a383cd1e79244e1b9818292230f5c1e88f38921f37741e68de6921700540ed432d86ea03e43798183065a16ea2ffc5ff0201242627892c7102e0402483ca2d14620bb451a49058bd21bd2481cd371ed1078e40981e28fff0f747a047698ffe1da414c8e8a920303dc0be88408f7715f416747958f76039a064c0c917d512862be82d28337066c67242db8f2a0b6c17984a085b70b6c52548ff948e2e3c5cd471ba47e284c0678a36866f0cdc38b871a8daf174435386d691ef134421e80d091eb1bc474948ef8d4e1aac26840c18182430a475c5eb102522ce1b985bb0c27184c45948e98f0605fc272462d8c5a0e9246fc77b11bd23967e986fb20690fb61f68dec85b70b6c51c48df8c5a15f2064cab501922c6238ac7a10d191b762ea87150db9236e35380a491af1aac8a041eb8ee207aa2e0cb0b0b822a8246ac77b063e0b4a466c57d0b75005e00a801691933b34757828f1c19211e76588471cad22e611e82d2896312c411d48b7847612d483448b38e2e0ac200bc00b002d1b1e38586ef0561058e0b186c6855b0ab46ec83d51bc122a676d83dd1dbd0ab61ed82ac9133226476b83d51dbd22661ed8f1689a7134c2754199978e2f840cc8bda910f13740c1486d92d6143c4fa471b8e360ac242cc3b324e121569558e82909b362c6c983f71b191bc625584ad094e40fa376c423078d15f637886ed05610e4e1c9857c8c4f189c2dd484785163e0241fc70b1669143628d8a570a1a2f6a41dc62105611d263a087490b7520c61b68758905f0f6c7e3481990321bfc37e901c90531de43c3868c904b20947fe83d51fe520961e683db2005207e1c4838b02e2480240ccfcd0df23f2a40ac0b308bd0dbe0dd8cf30cf20b1c30d82b0802f005c1b7480d82ee20260b881529007050c09c8182800b001406b47ff8ed238523edc2970f891f667e682a31c8d09c613882b08ebb1d7480947d58e861a9a3e6c1f923891efe14d8ed48f6f02d401242478e4a1cac79b40a98152091a219c0430865032e3db80cb12c2033c4ae40cb819603344bd47b792d626d406489828f3f0f546d8479b85b21d4a3cbc29705363ab23cac51b250628da3c4c7730f021a423bbc0172189048609081828ec31d8402280568ed30a5c14d8ef48ec30b442f4860a84ab0d9490c424b849609545a840a9854602a23afc5cb005a1f6a3aec2a31cc11cce33c82768a5314a40e0472f8b761d4c1b983648e471c8c14b827f1c7d1c8e727828b1ef51c762e79178883f3f4c07f8e6e84071104101426f883e09bc7ac83ed1e8511c6326825304bd0e361c684711c1d196e18d90dc8be31e8c8f6457782ee441c842865b086d04ce099818281e7138c07980e2893335441468d1e892f00d42f8423b8476125c74784af1ce1125e24b84991cf108ee11d8e92884f130421345418aee1502211c57708450c662bb83188e2b15dc49f47098aee200a30dc5770c351b9e2bb88188dc715dc41f43278aee0c9a330c5770cc10a9e2bb82a68d9b15dc3cb46b38aee336a356c5770d991aae2bb87b68d4f15dc35646958aee349233cc57720d9197e2bb8776817715dc05d464b8aee44a22fac5770be919262bb8cd0861f15dc18746138aee438a2f8c5770d2902c62bb80b08b7715dc3c441838aee060a2dcc5770f6e3b622dbc57702661a522dac5af0d660b4c95d91c48b5700cc5d44583808e07f48e044ed89fe13b45f1457b97b613cc5eb45778aee15ec278457d92e225b427989748af3002c4dd4575806a037a1b5c5cb051a0daa2b7c01d0915158e151851a8a3b198c2be837710290e0e971831307061a44303834283e31e8428e41e983d207c22abcc7105464b4a2a0c033230906662a281988a73174443a453788263d0a297c2a31c69145623a84e08a1738cc711828d1c110ab61e68de8837f0ab40df44bd8532146a20cc07b083111c676a828f1d61116e04a802488a301fc03e82b28633187c2eb85eb214a002c00683c907d20e941d98318864b0c941b24449852206ca223c5530b1e05bc0aa444586c6055a211c5ef0dc5004e00987688843004c5ea4051802601421f0c01310510ece0098714874b004c426438f802611c21c1c01311310dbe00986a68473004c11c41138026044a1b6c0130c250da600991dc8687004c3914215802608521a0c0130cbd0cf600988468663004c6ad431780264592189c013145d0c4600990ca861f004c3ae42d98026440215ac01321310ace009909a804b004c01242b1802616ea086c34b2216043439a424786de3a720f8ccf319da07c466f41eb8efa1a4a0e0c17911d503ee2d380fa837f14f445441a986f222da0cbc33910b105ee21d81ea825b15ec35540858e220212092c0310351047e35b8808821f17341c141078b862092081c1950ec1007e009822d003e458a04dc793013503ee2d7929281df0de40e040eb8676471a027c5f1009d028e3d19176814312a43e74019906e0df2008c0190022015a043c7a721c1020e70c82811d81007e041801f01f602840bd84648107007c0758083020e047c223817b11b5020e07580831192143446f4083803e03ac04180870a1623ba043d06f035a06ac11f81710eea0e3c043908f11d1021e3ba85b9035e00842d5801116b20d7c06f86d719c1020e075856f003e03ec0d581ad0146) (ReplayFast.packedGroup 6 0xff61fe840f1fe9082633a820891231dcc448494fa16e24a2448c77b0f0203122a1c5430a762f9a22ac94f08a919d64488674930f36241fc8e5e8ebb1d7445449858056367a4a7c94f1df60a147df43ef8ef61e043c180c485e30bc48fc40718c3e01c205ec0bd04ed03865f08b5315ba2f7407089b487db0fbc1f6434595c22fcc1a28bbe87df0fbc77a82a11c2925fe1fc841120b125f628d8a5505f22f1247dcb5117060bcc51e445788ae1a3a298c3b30a61115e47d846086930d2414d82831c6d0d2673482811f150b7616e8d0681db0d2422b80ec92f302d435943c3954607841768a56818f0f0c1e285ad018d25d67908dab081e3c92449c8930792005404a8619108120c6008883092c70db486749578f3235624a9d0f3066924ce79b8f350e4a3cc241cc07310710b9e0a491da81db2634076898081df03bc5738a1b05ce2bf2036c06d03052466499895312322a2a4a9c2f305d6316a475c8eb12a6103c2088fee92a737442068dcc85130a241508e349267146c5e582f914b524661768ab6866b24cc48c840d066924ce7ed8fef07ea3f9246cc01123de236459a483fa3e220fa279caad157213cc55f46f589a2137437a436980fe01f41b449199fae0fec7e848eb9fb63f5c2098dc6874b23ac15883a51265120e35584828af72cf41278b2a8a0f174c427404d809a224a276c51b09da15ea27fc51b09fe141c52d481b9176246437e84bc85ff10e423141b785fe206c0db494187ea3d62497c817125d24f62f584388af715ec28d49398d2a0ac2497c519078633d42f982d08deb134426a84db03211b3e2dd84230de91b262be82cc89f713ec64a45998d9e166436447d9853e3f2223fc7d91d8902e605c82788813102423f8fd2924f0d0421846f1927a24e45e343998de20e62483c3d712811d761ed8ef28cd33e141458e6087df0a7c99643ed8eba3b420bdc9a102f619a481e840b1bbd05161f683ef028a241a1c6d035051a3e4218ec2bf063a060a0cbc19707190f4e3a187391199051620783d2828305d44a9413b828a04ec0c14137828204dc0c146238c4611ec28d48df8f02237a395c5a322d91b36292808089671dcc1c540b9817224ba24dc72b1df508ee366823b0966126a489d07f11760a5c4264877a10e249c4b183f51b91215672a8ec905163dfa426c84d10aa0ffc2088e6c8f2f34dc2d988768a5314a405d40bd817a02e448982748c471e5c74f8e2505463caa1c2c62307d104861b8838506a6048229bc9571b5e14dc79f495792ae10342078dbc92af3db42088db8917f255c45f44a3894612ac717497380e6089a4b8ce9f1c4a0a2c78a426984d21352313c35323dd188e311862692df168496f49079bba0ff481247978f2e382414c8e3285d30ba448386c7251e2cf23ffc96f0ffe3cf24b7c3d712db0f6c7b04969890a10f24b2c94704f124364a3890c8a17159426540a98152142a177d1a905dd0fce4b2896907e636f24b4c40b07e236ca4b2cdb51ea60ffc7b143f387e63d624b1d0871b8d257e4af8fd9079a3f7a4afc3d507b63f3a4aec8e9018923361ba88cc90730e6c41c495792ae48546de495787ee255a4add1410879255e1ff8dae9073098c41c91ee88f711ec79386f91e55057e2d9815e92ab38c4755828b1e390af615e86790bf1254e0b7814e87db10ec1f6447188b211c22dac6bb0b691086837842080a3169402841a58ca6069207dc5b301f50cc600883308623004418844898a4212dc2d283e9003a169c24445f5837617d247cc8f92571254630f851e90cb093c432432786ea0c9a0d2c7a7034908560d782148bf319040088343062617e247ac29d053e3962138c37b04b9046608c82708de3128c47a43998de20e6249dce291d460a2c78c48f5895223d21a6c76920ad0d2649d834d06920d2c56f494f853e0a2475e494d881a3d7a4a5c2cf24ca0ad23ddc7bb03560b2a1f7c3ed209e37d41fc902e87db0fbc1f644b1844e251c10c449b893612c481c4949929236f48c98db49293252479e84111ec5252620584051e85251e113831b045524fe0598226869b2f2c1a68af892772c7462e834717dd24e6626834d15ed24de85b84f084cf099c3d7801d217913ee27d8c8286d349941b448e386b24374471493585e6312a48ac2ed05d62a8a204c47f122a10246e349338d56138a468c8d1163a152c584493186b2086219ac3f71fc509c60088271066924be05e8182924b2494206840f197924966bd84111969248e68c891f8822328a479c8f31fa60f347ee491588fe3f5a468c54d0aa231e245bc6e9060d20a603a882922e60192138c21704e20cca1f2c8d1176906660cc893d178d03ae07583e485670acc271406f830601bc10c46cda0d222dc81b823a86530ca411140bb81761b9a31fd1f90ce201921f6c6cd225a0fb218bc63f0f420c5c16c870a8d8f0be492240c58d8e16ea054c0c5015124464888914863f0c7c359491b8d4e44ca48bc77d0eb118b63bd862c91e70f5c1e88fce90274abc40945f599e617d2409d26706251b36817912d1bbd019e033806487df10241f784011bb5110e8d58488887f110c21f83d111e50bde20784051add0bc61eb83db1ae10bbe366881305610ba617782f705d20bc454742f785ee146a46cc6eb1165159e37785f885f715a446c856685ef0bec17b8a5288ff))) (q (q (ReplayFast.packedGroup 6 0x23d62eb807691cb02e416942478e52091c7ba48d59eda1c9c7b747559e5a0f54799426984d2098a312c7750efa1d521f1c3e30c4922d638987a30ea9108e21183c8874311f489942b987420ae23e2c7390e861b3a2abc5571f8a3bfc1458e988e470a743e2412b8e4604aa450c81b20fd218e4bf83ff205120ee03b8226847f08fc6f08e03081a37fa11fc23f2082103c835423f8826104481d41a9847e3ae40d48ed084973be4748828b1f79092612582488b7316e45ef848a837b27240de89aa904f10047a141bd837a265a411c40d07ee39fa403c01d08f20aca399c1cb0cf50bde17b8cb5080232c22b7c56f07d1084610887328fef05bc1d247419256286a1c9c7412579058e1f7839312b901560b180548f7f190c2b347b788d2017a08cc01d0232086229fc53f116a2c7429e8b128d6f074c2fc467390321f6428d460f81b60c3a125c24b0c1d09264c889b30492266a2fac6b70a35178e5ad824f17a116267d7900d050a3bc2135c26b0b1116de4c38e5a85931b4439c87430be905e60bc85b683df07bc16445478bc60a4a1f0d18707c114fe2a3853e863f1dc418f461d8c3a19ca028c01100a106be0d787b68deb06b441d462d8f0218b21b7c1af06dd16de0b685b6863f1df418f454387160e243ba8d0a85b7037406d8024822f0a8c6cc411182a6044408b848a80e30b6c8648253219901b6038806d0c3114d62a1853517b514360e5851889ff13fc286430f837633cc187447f8dea146a14ad1510fed0a4e23f880705261efc7074293852a0a4c70d447f88fe23d476682a11c190fbe3b983ee88a7246422991448fb31f64450829505323b4240cc81926411f6645087d91d8d206637e86ff20cd201e14b8291053239a23e6c8e520610d2628d82cd86923dda165c2cd05961dcc90240efa37201ec07747ab9032146a3a0d315173d1bd647d82f9146d1ade56d82f9142914fe2a8853e8ceb175c1d683e48bdf106441b45c584b62b222dfd00f0df2404a025d0911196012a2c4c91d0049159e43480768a53218c2e28b4a89fb46fc03b4443900e36ea220c937060d0e1e0e6833c812f3ccc37c8f3680ef33a4037c05d012e01dc037843e84a30b84128917d25b22a3a128c3870a1e13e45c9825119090e1e1c384f71496094455d438794860944554407780de0b8422184fd076a0c041b8844100de008c41583870e6601dc28d850f072113f61da803501be197423344438882110a22dc13f026a192a221c06f23860b82220c06f087e07e42b343b5801e44c2087c675021e3b8c2df8ede87271adc26f438d8482091410f814e8123024421b435d9cb60a8c80043259072088a188c38d1db508461b9827280df01bc2f784410cc61f3405389930ffd057e108801e814f012427e4097812e25ba037c09712de01bc02480972182431402b8035014e057c4a885930bba0f1c1e488410dea0d740a7415f8b2608d2053c06f060e029c8e187fe814f2204049820f24c6029a090c8230726094c63f40e186ca0dcc192406f8092015c01a800f00ba07e486290c108ce025c2ee815f08c6209c2b383c9085a02940378311060e09dc1b8819f0cba1eac43980e11dde1344383812081c314a421e80e086230dd43fa810101f242d413c818311aa16241da406f8446354c90c911b0c420c1c03790b709aa110a178d19d0445025e02e81f90c7a191417887a30f22025c3be8787062210fc024842313320f22188c4630856198c01182e0812f01740fc82f10f221e8c008863d0c8a1d0422d8311012d116e4ce843e812f430423491991aa61e443d180110c7a1914231809724321c4c062875716be15544b583e905c210e4381804312d2015a178c0110c7a1914233844d05e210fc0248057006a116c4c988ff92da3cf222dc8ff10861ce43a187d508b525a6007803512d11d0631e86450e8219a21f0c011246e0f824cec7a30b1642b40b988fe895312a48fc499984b20c1a47fc01111fd26560fc805c93270174220867b0045263e02490c492d7012427e88ff8e7e1d1c06284232301235e04991a4872329744b08253146d0c960c183250b750c461e98306813b02744d640938d42024a04bc3770022191431e87a308c619ec3318097039e0cc416c87d50eae03142aa839081270c4440b85a3012517c63d185f10e2205cc34a453f8a7e3232411c8ff25d6142452545958b2a191a404c7390e861ab2334c8cd060d15de21b857710110f9e1f391ee847f19a414e82851c7d007e00f823e8ccb2a844b5825b03c10cb664b8c6304b62842037c0f90b0a161c196806e8acf19ec23145178d42098c465450b80fe009222dc3d311ad111624f90b723490c4635088170622199411f43e58aca11121e5c3cb232a3d7a1e5c3cb1b5e10046da42878b421284183414f82ee05c40a741dda1ba2e9c2858bb283b70afc160832b0382060a0d4c2871c2903ae1f28823035203aa025c51703b60774025843887cb06a41f288228123024422d43b58c360ed42dd43418682159a4c6c437012218622b3c3bd0acd17d62fa801293173eac1fc8dc493130a7414f8e788ce71cfc35b86728dc717a437148d7818a1b3a443c4a9092235da294c5290f02136c46b45298c360ed446b8529110d0cae0c1832b017122f638888bc8ceb043c2e585c3208514ee2a5854d0a762c5a29ac53517b1) (ReplayFast.packedGroup 6 0x1a14341867d054a00441c186a70d56459c3b283b5086e02440b8803519ca10f447782f911e503be31d80070cfa1a0c050868500ba00441c186a70cf2181c2e7889110b201368608384800f028433e86830d0a017400883830d5618ec2e781ad22ce1a1402e86070cfa01342e7864301421a0c00883830d56001c353867900da03bc110827d0a3625ac3ee40ef82ca13c48dc91bb089e03bc487400780221ba4672859302da001a0d6c891018e137a0d1c98d0f5d01b60d1805d0c0e028434286830cfa173c008863b070615f446686ab0cf20b3c07a83b3216e05bc878806c8347004433e805d0c0e028434286830b9e07ec31d83830afa233412c867905a60ecc0b7889300db01b48568908825b224426f40a1a2ce1a143418173215a060433e91f9014210dc83d83cd1ac1028640786070d0a1a0c33e80110686068c34b886903fe47e469e8ce700620f346b08765025a35cc14c86fd0141068e008860706861a143418173215a060433e907b086e00fc1eb91f8818f17ac0268901074900fe2f585cf214a46fc005827b079215fc0be817f06322102003c5310ad1000e0038fc300060f747da40078512000c1eb8fb480073c7c16c8f051d86079c1148fc5007e3eac00187e1024a15647cc8dc522e6030c4604003807e3eac0d18ec304523f142e382d91e0a079c3f887ed10ae0d9c7d080c3230610947cc8f0f0062185c6a1820b1b8a000c003910901d2144c063859d09ae11cc7dc8521081a3efa01fc1a31d8608a47e282d91e0a079c0d68dc507ee3e648b9803b1f8608c43f087ed19c600fc02b423184523f141fb8f9907f63efc76185c705b23c140f391230ff639120d6c22907fe3f120d1c2291f8a068c0048dc483470b64782822f1e1e068c7d5821b1071068e1148fc5059a3f0c33782d91e0a177c1178f0f04623b0c2e381e7034634d469883970c2a0fdc7cc81ad0fc21f943f1887911061ecc31b860507f61c143c686e11f7e21f443d91cd0ff61aa4456848d1c8a02b4398850f0e4506b603481ad1d8608a47e285c705b23c140f38d33224639142c88ca102f20b6a166c2d91e0a08bc78782291f8a45cc7cc821b10720fdc7d5422984523b0c16c8f0506d23e6409287e10fda1fc416681e7043e3c3c117836711623e8415b8faa86d32ffc166c3691b8a0b644c5840f1f7e0b3430f87c10ea20c921b4c8691f310d8610f809285b30b647e28047001243146e242d990d23e6415982cd87b63f0a159c1fd00b90a268b38f9884533f0c43483db1f3105e62bc8043001605e409e864a841b031421140dd870a0074373407d8452037403783d306c611a4106807f00fa0a2441180110216256415982cd090211e41dc8952859b0124012428988d213c2135c25b0ae6040a106c06f041908a606e806f07a60d8c23486510eb643bc2a0892909fe09ac114801100fe01f40a482b321b60b341448f831cb109ae437892881bb0d84895836100de0f4c1b18011088e159432886d302160ba407a836903a60b643ac80dd00fe01f4307894b224200920eec47f11f60bb41758a4a81bb0d8c037856502160f4c00883e521120374167826b03b90da61b4908905a1111e234823485f30f0c17c891512690be628d82f9178d08a683f8ccd0451069e0088451028101be234864308ce017432183d3009e01bc91284690c86017422683d3009e01bc31e8363088e00d40ab81a70ce5111e037893887a7111c1068f7d06c608ac1b186610eb5054e3128714809f0d8c0a9804f0eb60f4c330c1430ec60524877865108d213fc0cb8293062a253c18343d386c6054c11541c1853a4af2027c5d1009e182c2f585e906c611a40e083d32112250a1e9c56507410706234804f00fa01fc2e8860b0bd617a447c4153809e0d8c00884690c8a18f433a874b0e861ce4233844d088e25b41b0878518a21ab42f4866107a607040b9837319e634f40a98ba71a22349c15589448ceb013c1b1846908ce1134223896d0fb219d2223c447237d19d6234883c8aef15dc87f45418ee62382223cbff0ce90d763cc870086b726241ae432786c61d6c0a4822a809f1ba4321804f03fe0c2a027c363088e1e1c48b804f0456050c09c8540809f0d8c3128653122e159432b8659044a08ac1028219028604e41ad86b12266080404c8327009d111e3d08363002201740f8868d045620c41b6814910521594223914e9047159411a47cb8f96208c73983fb1cd9267e0f2805c8487090c37f86fd1df9267602e8939996608020edc58709a902f60ed80bc8c731e842e887390c7219f43ea893881e3436c5f280f0933713ac4ccd2630201265e22e90b091cb197c472458d8b1a163c3d38462810f118404384628fef07f433d468b88ba1a2a0d2c7a707d6424c0d287f70d25264e32d81008f6b11a47fd46a38f6a1a8c6574991994e103c6a04987a06640941fd902e91a71034469497fa2ce24fc45f49178eea245a223c681123510c62a98475088e163c3bd91bc80db10c421b817d00d9140602b850109d5122e35580c5091525b632180768133010c04c496ba18a46640228043100646224b4c049118d0ef61de84e492bb312c485c50f03c1145e28b890b07d1187626a861d09a125468ed82e7231114fe23a853e926f0fb441e42b5856a0c1a48ec23525de13c229ec53d18ea2c1a1aec35d1d9d)) (q (ReplayFast.packedGroup 6 0x36ec335887f10a6022c192814c81170f7c20e91b317fa02cc045820b1b510c96020805d03f2369a0a6c4f7077503562e380d4829305341fb83ff029237841b483250b8e0dac3fd8d9086d70dac1b7c88f1c090dae44680d5065637f20a4c14d07ee05241b491f9037905261b4814920e236040de414986d20c940a48591096e0c7c6ba81bc863f171c18f414986d2052466a81bc86d305341fb83fb20760ffc6ff91cd029a0fec1ff8dff07ee40ec1f8906104624664862805d010e010c465843900463daa069c7e90f8e48f40694325864a05341fd8ef6869f15942ae8314864b05341ff8da319da06f20a4c14921a505360a68def0826415431788630ff60c92190c49306410c96317814d1bde218c20990551d023bb42e3832520a60cae25b8590864b1644261905b063f0354446414d829a40a420690551ad206f20a6c14d1d0205e60bc88c6829b3bb48e69199029a4154091831f1efa416a18fc48d0e4a0a8c44687e90fce1f1c44b80d30a1e16620a6c12320e212dc0a6905b20a6401c39385a91dd903563f388970fd200b4151869d01aa01b20bcc03902f10c6620188d2862f003c40342c983560b22178c77f05e10b9e3d182e6861b1e9c4cb40f78f0203da181c6ef07790bee3bf831e8583190447a4133827a00e4099428790ea0a1a15ec2c105790bbe47482ee85e31ae419542e78e224bc2172c693000e1a4216ec7a108ad0b6e100824885b3193c00887a10ea61b441c742cd8eb60ebc47e4187830e06240c589668513237415881d304ed09a6003841a84b3138c27085f3078d091e72d83d91cc908a6246895a840708ac498822681db03b494a41c98406072474b8229046300dc8fe4203840639e2114c3d51cf9080e0e483db1d2d07268b38e7903920f5c74541c98392459c73c41c9840601740f281fd03fe386c7198e1f1cb204943f087ed045239f41b381c9045a0aa403842298406012415b85eb218a3a146ca83ff0f0a3a62101d1671cf2080c1e68e7c84071a1474c82b707ee3a120fdc42523fd07a6342859a83c71e9c3d241918b9e314430586e30bb903b600381e301da084c23540ed800e21a421f866d0d261e9c32180ed10d210fc0c88049218a21a421f896903f2088c1da891d060e13c41ab8101057e15fc13c41918e5612e4952918081db1e9c43481f90c86001c10f821d087e25a4076819104d205ac192419190d2001c21f821d043e1e9c0ef8643032200fc3958936832301243d3885b02fa053c0c883c90e562472076d07b120e03b42ad814f035a216a0f1c869000e1ffa0e3c5e3137906f686291990086011440141b18d26195c101415182ee05c40a841ad84c60bc20d2d0c306de14620bfccc7127a182a0b9d1a503c50386499824711a902be206894080d70c04259894a80c32bec2e28980807343ec01c837306ea01ac2a3806102fe1de40b987830b1e0d3c28d84e30fdd01ae0b9877900c2051c0bf878703021e0c1b8858f01c2230c788406180ea01ac0e191f9007205fc3c381810ef205cc3c18371034a052405791f5006201841a7888701c21c8468d8d05133e344c14681c680c30694030817f0f060ddc1b890d7069e138a057c1a5069e33cc0d6806b23f201d48fa81250fce225c3f088570b9a00c40d28149038600e40d881bd00063544057830d1a0648848f88d8307ee35b20dec5cd006212740de829f093106f634e83210f9e1c842b4851309ee11b20d8c06b23f201d48fa81a50292070c01c8d771a520a340d883db19d235d20d8cd4b1a5233cc69f82ab0f8506b601c8d1b035a01ac25441ada3ea00e468d807500d6070c68281a5029201ac8fc803106e60dc44cf8d0923961f9c44b836b0e4203aa0d2c07500d6070c8fc8039133e47d401881a51a36341468a84af23961f9c20688971a320dac11087291a1106960d2814700721dfc3c387790f060dc4110872e834b00e40d2806b00c201d40e1845506ee0dc495e41a58ef200e43bf875700c20ddc1b892cb0a8a02720b6cd4500ee360a035c15d02fe1de40b98783097e1314271858f09e101861b8806100d643d467980a183760802035c06100720c0c0f48cf306ea0ddc1b8919f037a15ec16e406180ba0794050917323f247d40d887e10fe201ac030853302d90186679806107ee35ec68c82e700d23264680406199e635ac6b38d0f05ce01840348cfb045e34e2035c06b23e2051c112416d80ea47d48fc81b10fce225c01c81c3081a360c69791e506d61ca41fa8d4f1ad6051c035403980ba00e426084c702e61de42c7817f0f064a9a01cc37506e20c1c01c805701ca01f467981bb0f0608042e886d50a0105968628047218d04b62ea8639101102f633c80bc81ef1dcc1608210818f18c4172406d8d3a3272026cd5d05c100fe6ae843e800f1a140368007009a13c402e860701421a0c33e801102ca00fa026c593060d00fe008805d0c0e0d0c026867d0022017430380a1062e001c0fd86850d06173c2d986790d4e1c2c375812d076603dc01f80c7034a467417d8324809b19f4008805d0c0e0284341804d02cb1aac1a1404d8cfa004402e860701420c5c34185cf009a236c077404d8d0a208411a400780ba181c05086850d0619f42e780110c760e0c35586790d4e001c07784eb11222164096804d018d03be42484ca800f03bc003805d0142) (ReplayFast.packedGroup 6 0x646002819086d3001422d420d800a08321a4c00511c90cde002848a817b001405e431d800a0c72197c0050f890c9600285b8864300144bc4319800a120a187c005123502e600280b8860b00141c2413b800a04ea09bc005026d02ee00280ba857b001415e42f7800a1d2216dc0050db9031600280c485a7001447742cd800a236a155c0050dd90a9e00287d4850b001424b4249800a1c22123c0050c3508f600286e6846700141534211800a1aca0fdc0050d5507be00286a683db001434a41e7800a19e20e2c0050c95063600285ba830700140c1415582aa11d420a412f8a9206346a69105025d033e06786c50391070e13f82971c8106f614c81c88377003495441b9a67626da0d4c2330c09061e3bd8612803b003400e8126827b003409e418186ae083c112417f8c76190432c8011041e473c8758177039e0ac445986b5066d05b6862822282bf06742b0915102b2142c0ab413d803a057a093c387084103ae1a69153025501de03b80ea81bf037c71840b1800a04f48f783e7047a02c41874125863241441fa9062821316240d482cd1b3a0a147c8840d1f65031e0848e65018e459c72d410982120f5472e4109818e08c472d40c7818e042208cc6f90391031e1598e1d018e399c71381191cca0f3c72e8e0f024a0fdc3f08e5f0fe21fb40f783d91c42460c73041238fe21fb40f7411999d204641e68e5c823338747138e4703da383c09287e10fda048c3b2805d0bd6146408c860900e104660638e67044a08ac1028395023218ac1fb8e5e8233004415882190e2e0462091ce1d045a19ec1b38d9b1cb904261ed8e64818f21a472d8109018e398c20783f50802362472f8e61233a0f8444f8466818f001408480c70e7e1d1c32286ad10d2048c1238e60824721a47328e5b024e029c0914127800a004443480c712da1d2c72381c91cca1bec1a4863d0c8a1d1c39f8e5b119a031433c86cf02470f3c72e41098c86031e4348e5b018e398c20783f50802362472f8e610c3e07ec3e08e5d079e3992063c8691cb6031c06b8d890b6e101430f87c11cc1035e00281bc818f399443483db1cb502ae8ba907e81130d6445a4077841e0cbc0bb80c680db08143e9822a80cb1f9c44b806c807313bc6434005800a33cc0dd805d21f6459c100402b830e16043a040058e3e47e41b98377000a01940158cb907f200e46b440658056019400291f906e60ddc65183f90072343a032c065005600148fc837303020ddc111822b23de173c003860300cf05fc231406580560194002837706e2070c64f8ca504560a1400392bc80cb00ac00291f906e60ddc65483f91a9200e68f78222805701d4169400580ce00e4002806500ea47e41fc8cf306ea0ddc1b880770b9e02240158007128a0aac4c892131a75022603a81b900ed00ae032807500ee47e4202840f005618fc3018751060900ae2e7802b1a56485c693402b8b9e1e1c3bc83750422007430c80f10ea200aa03bd1f906e60ddc04440678072001403291f900ea10144918d110d0a02aa01cc0050072019c65180771a32001c055d1f9081e0fe468a8d0f0ea21c7203bd1f9000a019c01c891e80cf00e48fc80670a6601dc492868505ed01de0338533007248bc8fc837506ee0dc44a2840f124a01dc67981271949019e01c91f906e60ddc03380070113089c8f786a280cf019c01c922f23f233cc1ba837706e24af44a280ab0822035c155816d051a33ac0448cee81af48bc69780891a5502ae6528c9f051a32fa044c37306e21dba033c03923f2099403385d1124a19c43a6802b800e45e2002d1f9064200140158089081e35e2015cced1b0200149178d2d1a2e33cc0dd837706e20a3487d82da800b33cc8fc8d1719da04943f487c719aa0c8403a81bb06e60ddc1b880051b02474469680ab05160924100802b06ca25b43f9402ba3f200ac09181c501ad001667991f91a2e33b409287e90f8e079c66a8321005601d40dd837306ee0dc415184b504921fcc100821d12da33fc1b2822f02460014084432185a632e2033c06705a700e4032420b8d121a0436b4161896a058208fc48d023e10f20e2c4ab23f105862e480ab0d3e071206ec52102c203720dcc00700ed057648183b6829b1fd416940df81be0f6c71440df87aa08c4715408b8d622eaa000c0010826022c06f888f2095037e0a480010816022c20980c3111e4182045c0010292104c205814d01be022c0ae87fb2095057606187fb20c1037e20584130292057418f80de82bb0574061904b01aa41220aed06101aa417a0a6d0670186413206fcef301863b9a045ce89018639ea000cda3029200046fb84071bfe022c6fe80d5891212dc1d8800d001e1e5a045c0011bee101c6ff836f01160c7c6c8408b800237dc20387fb1bfd000665c81490116364401e83af1c0a00041468299053e370c6e78dd501aa131425f80df01c7169c85440df816a0bec36f90b5174a14b409480df027e0c7206ac3af1c0a0a346e180b5007a038a000c0c31bd203541d78e0502ba171c24684c5097e37fc6fe87250d3a0c8444a889b10ae1fac23780010371035626b84d91bfa12fc24385a7109d022e2c88149018637a421d85c7196e32ec2468b311c0a0a8c44687e10fce1f943f887b1112e220c06a8dfd096e37fc39290810b32167c2ce869b0d321bf437b86371b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x85a174c7990f26325a16cc5eb042d0b0e8b3879f1b7509662168258857714ac67c884a81730c7405c42b785423862158c5af04f10a7e14e829f03910a163d3868a84f71e8c3a5858a84731d9c5dd42178c1a01cc30541f5807602045ff820483d700cc11541b9806a06e20d4c1f50b8606a20f4ca5d0c6629820c9d16702eb00dc4ce417382e607ac7248175111e07220bac1931cae05cc0f58e4922ce16440ba84b703d2361a0f5c1eb0326395a0f5c4111b0e035c0b9c1731b0e394c0c984131cad05ce0c98e5302e639242068e5682e7394c0b98e4d17fe0fec72b417382e6393c0618e4b22e60f5472a417387ae39240b981eb22e6361a0b9c1731ca907ae0c9840b1cad05ce21d817283d31afc2c880d7099d064e0c988691c920f6c72a41a5827a0e6a0c9c8691c92064c72781e9079a392a0cdc8a50f75064e1eb8e4882eb39541ff8411081639347248e4f01860f54725417387ba393a08ac00b215503d64d8897b136e064c4de404b8a2e012a04cc115042e0b540cd809901ea1a1c320867f2256047e28c81d3034903d611c809905aa066c0b2822b06ae09ba04cc21705aa066c11c84f10f4e02645fc838322d2194c0b990c1218a2cca04cc1150cfe18ec32082d5042e08e491284f10e5a06743d3819b0022013c860886922560b348eb857d01ea233404c88c7057605d46788737023e0be20b9c0f5225504560b9811509e105ce10b8239038a1e9c98582e5237e06c208ac2d5042e08e40e281eb002209ec08a81d506ae0ccc100804711ba231c1a181a703a605ca13dc2d503360b54137c635225508e616a807303360ba210bc6e905d1082e039805c83e301cc3218715255e0b620e2c0730d1d06ee7a186e51e7506e605a833c8343431409bd187008a04da0c6c4a3094e38a20c3ca0704f61a320b1c03300b1054e895895e81cb010c21c40d380e6431a055c94706c901ce30480070c0e01cc06980e503fa0eb44a488bf02a6058c344867b0156236411340ab815613c20b1c0d3015601cc0038461127e0fca0a9c0d300e6001c340865712920fcc0dd84c881cb039405586090c0e004427881530f020c4c32b925682a703948b380d300e618240038607129222fc34482d305e10396055823481a702ac11a8609216608e40558073000e181c06b81792332431418584d5008a010c024868908c207bc21c8b3508520dd2055c0d301ae02aa069c073000e0c344bf40ab8f4e01cc00391892332459c29b407383fe034c06b9167000e08ac069807308be22843a7820a80e7001c11380d304c601cc2ad80e480e700443038609000e089c13183b3166a01cc055821302a61a2441f82d309d5054e113822b09d207c44578365128e083c229812b0a3614240dc40738156001c115822701a6182430381fd04ca052c45083e700e60e6c496832306a6054c161832704de1e220a9c1a1050902ae0698007061a089c059822b02a645d4928881b0155054e06987a7000e0c3411380b3113a08ac10986090c0e00442b0855f06ca061c10b88cd2256459c83f40d3a2ce07fc06940e5846a089c18680b281a71824303801101ca05e406984d5038a0ac417a823481a7084c0a980e502f21824069834f07c1034e0728179091a001c0f287cb1b3a0cd407f829701a6409a072c00702f61a240c680bf0c12181c15b80e509aa058a072c213118e0dbc1b680e486df231c1b4822a86db03bc0fd82f082c7001c0bd86890426182400884eb06da16cc0b1436d800e02fc304860705e10bd600387a72312466417a80be838b084c3048007002216cc42187a72312079c0fe86c9233207121b1c06f10a10d3e0278850831b001c0c682268473001c3ba86810cae08e2193cb350c5612c435e4137808604da137c429013106f614b81bc84730b94348929904dd04960928986838b451c89588ea831b001c30385d10a6e05ec05f82130d1207bc59a415386de1b620a1c5c5261d04e610792bc821339cc73b84131b1501f603e835922a501f6084807d0da613aa03ec07d0d621b6c1ac8ba711c5042685b835921b902c65148a1b05da285203ec6b106b209e400783a680df1d1439e818c809f01f402783d312da0d8c102822b00fe04e40a18011038a1ddc012404f932a0f4c4b6806f009e0d8c48b871507a6054c0088469082e090433d824520fa203411c80b1174e119483d854f024a042429a902e80df0d8c1e9806f12da013c48b8715222e11a4966430b86163d8c4138f6c86170c2c79e84071e7d0c2e201894c80df01bc027846905ba11a423383d3009e1ffa0a9c07d06c6054c3df822a82a70d8c0a9875b0ca20c9c88b8469060e13fc0cb834f129d054e2b386430f420c2c008815312c60db456b41538f42054c892868c864f0c9c3fe896c8617445c185807c872b112c22789f084b309641e24387800e1e12099c7d30266231a18cc12d0b29055621887730ee20552178cb35044d056e212804902b504ce022804302650aae1f788aa82b711840ad858505550aee3bd82f1059d08ce1198319085e118c32c82bb17be12121c2d1ad044d0e0e3d3868c86ef39ac1ea8e7486eb04dc11242e584260b921b9cb8d0a1e29021b8c78f166d0dbe3d0830e825b004409640dd919203740e4836b8516000a06ec28d0a5d005e00b8056800b001406e420b800a082a096c0050259) (ReplayFast.packedGroup 6 0x190c33f82cd123900760bb801d0ace190c16d867f0d0e46fc31d82c1002210f40fd83990ad6148c06283b5045100762b381770d0e10ec32182d50c5e0344086801d13ee260c4ee89f5261a026a00ec1770876159c34380d1021a190c37882db0cfe46fc31d82c100ba01cc0828533066a0c9c0db872d023a02a4127837302fe00740478365018e0ff43e981168153004405480f1119a42f41339237055d04762b3805d00e6190c19a872d036e1bc48df811d06e6093c79b8f45081e08846df411d8ace190c02e817f011e0d9480583f5200104160bb843b0ace1a1c068810d0c861bc416d805d05aa18bc0c6818b0392067c03d819919a604741b9809b0209067e5878af70e6a065443541998de201ec4ab8cd2831b159c321805d0c5e2c346258c7d031201ec3c9885f1ab2309c0bf83728317159c321805d0d863134587879900f6356408e8373020b04140bf8c28821b159c32186f100ba0b54317851b178e2f844da8add0f32062c2a8807b1ab2043442f923902fe2eda068c5670c8605dc16d91bf00ba01cc068872d1239034602e80d10602159c321817705b619fc34391bf00e6118488d8353049221cc82241778ace46fc02e807302ee1ea40cf41778ace06640bb91bf00ba01cc0c687a7033f0b940d841998ace46fc321805d02ee06643d382e506a106662b68398831b159c32183350ada0b541ca8cc9033105de17486d882bb16bc0e9829a828b017c0658172824b067c87e412186be4472075c05b21fe14da059c77105f60ca410840af82ee480a040c4a3031a3cfa034c2530665019e039831880b702bc49040518c5a237c482401780a2016c0338069006643148cc8017008a010c09b819d0cbe089417a91f280d3016c028877501ae46248cc405b80ce01448b38ce9056643040349147045619ec19f805b05ea080c23e9171114213d40ae851f05f1016e1158ce9228e430419f92bd05ea12c4101805b01b901a611384631029019e95880510b9e16543d187850be217a40c882f70b1e162c0d6817100cd01460908069043e01448c3826880a3119c226841b00b207fc0fe80690242013c3238179063201442928221057501a6090806900ba00cc0ff90c10d9901a60908033089a119c8b380690ba2016402e81fd03fe05e405980eb065e0202075c34d00b203ac3de92bc816705e41a68059257a19ec0594069824201a40d0822481d7089402c8385024a06941ab80eb257901a60908467089a459c034821b0fa60bd40bc8217198e17ac06b857702490486233844d00ba01640ff81fd22ce04842e78191028a06a40d292cc835319dc0d4412188ce113402e805903fe07f48b3845f03760e6c27481210a3201c20ddc97308bd02be05781ba823b1e64176811c828716942d9861f124d018603081430a4d09b640a82268167035c0598124843316cc1368218832f079c0cb84ec867f0ed446383690ae903260648bbf15c226e48f18bf2864f31d41934135826a15e219ec5eb070d0a0e2f483868503331438a40dd81ba0a0414c8282866b21c446842d9831201ec16c43338e360dca18bc72b0bd2179c0374185830a0c5a197ceeb25990c5e5e6833f177d009601281cd084100c6310803085d3190c27e429b8b620a6a144c79d05d100860108316835706ac144432583f60c92153c2a7065d0a6e2d1834085070a0c14d8e0a85030724001828101b90c9e29d853d161d0c8e233805885d71b1c55f82ed14c10b66319837085770a4c95e4269844205b20f1c195031e2a320dbc1b70aa2153462641b795fe152c57b418b831606544bd41a982f645e40a240e594520bac57e40978e5a08d2048c17d1171022e4b285b3096100c6315845e8053022c01880291bb9022e4c28eda80db01cc0f1405b88fa45c2011cb31004605e4072402390d2164402d802310ce01b2011c8690b22008c043806c80b7008c8b388690b22123483d8461018e0f8c7689013201e0fb42df8059005a06a42ce87ce804742a42d280230b2203940bc90c5233208c4860804501160fa428a889f09e1008e854866300b610ac02e85d300461d5202dc03701ca02443c087750efa198c85985d3012e06dc02d802300b20f7479941b7802a10cc18280d70575025e2c880e5036e024485985d30cc6195c43484b700ba189401183e3012e038464b4091806e08c400883b5012106de7be80e590d208aa032c0650ebd022e02480e480b301647b28b310115058e07f87da811723fc02c8f650ba20b64488405980b2022c47f891103fe058c134894880b3022c79e8ea90b96016471682a3005a12b479188ff0dfa03fc4cf875f036e1fa43f389110f8e217444b8765105a166426b834b06aa1442045d1671ec21be402c8e2d0ac63aa202cc0591ec20cf41ea82311e8d01661938f5d00b2124424783331e7901661938f5d1d520c8c7af8ce91e46022c19a8f650d3a172c37e86cb113600d48b387eb1e7a239c48881e500b10cd619a833d9e7a0f344b48f46866b0c8c7af84c70ba2213a045c29904fe0a447b28f1b1e5e1744263808a8667455c7af4323a33614cc1914327864e12fc283432792d22442191c17907950c7603e85388627017c6698172861b18041eb83dd1fb10c2e40f8070827f032c669825b0b8104d609a813f030505562a9815485eb16b42d2821685e3013c5f941ed83da)) (q (ReplayFast.packedGroup 6 0x9fc16681c900060c840dc80b5035502a60068461228e451204fc86900fe001c21f407f801a0174069805d001a001c00885f70686127c04f81df00fe08dc43480a922560c32054d1eb01f216d485b409f80ba0034008863b00fe1904003867f0d0e034c2fb8053093e205c1a1820d023e1cb40f787170a8e20f203fc00700fe0174006849f040101fe02e80070152027c85b807e815300340038200813f001c26e85f7001a190403f863b033501fe0068201043a235a032c5cb00c901e6107839d03a901c6105801680933be46d084111db901062798ac109f500b629f8334803f007c02e4029806a06ba00fc01f005200b43fb8d9a805b010476d8029005a0a64148827f206a3fdc18e8f90805b0164014802d00ba01cc95e402d80ba010416a802900b201cc2c1802d00920cfc20f404980b2010401480731db60e4414c8297052209fc81a8e6f1fee12ec7c84041805233a47e9402d85aa00b2014c041005201740e2800d1fa6190c00f8edb0402469424f90c302d61f3425e9034808300a402e81c5001a3f4c3339031003e0164116809306c208746ee8ff704e23b6a014d031003e01640148041094a00347e98093043a3fdc76d829100f1010602080290092003422f805d03f20692024c029003e40c40208ddd1102017411680591fa6143476d825d06f20b5a020c98f003d00a60248ff700823b6c02c8029038239ba014c029009201ae1028133045501260208edb00520164024817b08be089c8f789471f224af4145831104ca39ba024c0292066017402481f904363c4c76d90310b7a079402c8f0702461f848919199028e39ba024c0411db601647e992bd052e09fc0588e6e80833b6c02c8029094a017400f804103f246947e986770a4a451c0248227044a01d41a9806b05320a5c13f90351cde2e9c7c8406b977e2b845f9812f17d5012600f80491db601fc7fb81eb040a0a4403582150689010602e837900b200a4252903303ca40c478380411e2601c403fc6270436117a038c01f009207ac02b4041a44e048c400402d87160e2403f80708053003402e801f0402469424f8029001a01741008edb005a003476d8fd300b23fdc14892bc805b00347e9801f00b24af414c8297206a39bc3a68427088900a601483530c6900a6006801f0402469424f90c3102e074c0248edb1fa600447fb816d0a860a448608219073e02a200fc05d003e01cc21f401f805200b47e9801f00b24af421f85831db60a5c14c827f1cde40d47c880350ba21d84845402980523f4c016c1ff087d00a621f82d5003e407c02c85831e0e1794020802907160e2403f830a80533b6c04f85831e0e0b548a385250cee079402c835300520cfc7374029852e00b406480e904a608bc07a401f80ba07940148edb045a407c0598fd302ca00cc1da809f03fa007c783821b06ce3fdc3f687e1089102ce674843e80531844014800d04d900a602e8edb1fa600a480f843f00b207cc116809f036a1f843f6836703fa3c1a04fc5c70b96027a058d0d11f2102a63e6851a813f40d40339032813723ac43b82a5013e23ac2048877002e026a04fc8eb081221dc212868512bd026e152842512bd020e0418eca812f0a5c13f8e42811f003411540878bea02c417980e480ff1dcc974401988320062031c35d114e2212018c5d1062e085a010c031044d00761ac81d6802b46c4550400f80be17040b9400d801e00342b3801d0dd20054043809f060d0056434856700ba01cc21f800f801a205c00e804f001e087c10e8015118e0f1c503838d0e560a540ce846120f624da007c00d0ace007437483070d4a01241da816d1aba17fc1ab82b0801b003401a817900c50036010800d131e159c00e86e900ba023c32b80630d0e008400682c1002218ec00a820d001e02cc3bd81411189018e00a805680430884010400d8ace00743748011001a025c0b79151056900362b3863b003a195c04786870dd20b04008800d00fe055c0a7843900c619a204bc2c10ace429431d8011011e1a1c177801d0cae0174039872d0dd2013c166809706860c1c2be86b6812f0b4c0cb40218ace008402e8073012d00862b3801d002a023c34382c10c76231c1ab8657009e00444348021119a0b3430e408f811e02a42b3801101360d0c02e80730e5a03e40ec40a98ace0174039872d09e1026e02e808f0ace01cc396815d09e1023e2b3865700ba01cc2358306802b005400e804f0ace004402e807303f2010c022804901ce04540108301058218ec143857d094217e410c86bb0ae2088c09a813b09a5008600e88b70acd007600e803515c500764348021003a159c32182c101da0172010c09b0ace19fc343801d0c860b0402e807300420b3404780a90e5a17fc434929503b613442a983248153159c33f8687003a18ec32182c100220b340478307223621141a9855310d20ed4268861d066d026e2b3863b05820174010809b060e1f5c047409b802215f40e587948043159c33f86870022017403981e7068600840bf8309039e039c12490dd02fa096415e40218ace19fc343808f00420c1c8a482488043159c02e8073011e1cb4343867f003a18ec16080110afa233415e86a50042026c5ff80b28137159c008867f0d0e079c321808f003a017416680730e5a0af435283430782076c05e92a300ad023e43485670d0e) (ReplayFast.packedGroup 6 0x2312026c06d00e602d432a872d0099024e0388193061a004c4af805d040205a44c7907e800f1e9c00340778a36143c529401b851e006a036c00300d9019e0018810800f000c0034055801a2592025d0910095011e0068180807f45140a240138026000c00b4013807e019c00680030026146c03b92bd08f5004e00680670026011a01fc0670026003401f804784fa0cfc06e403f80ce21a4087803f00aa003400980030a36090c049847b04ae04e48eb821d03ca08043d581b3008e025c3f087e90fce17f440287c7112e44ac4638fd91fe23dfc0b08172812721a400186a10126118c21f406780ce01de02a803e80cf21a403b863d0baa0034096803f04f6000c23180130e961d0c2c7816f0f76054c39c87430baa10ac03382a680ef000c4b7401380260ed413b85af001a0e1c8638013076a09dc2d78ad5070e436c006803f228e44ac00180471dc2231c24a84d10c460054436825b12b901560069146802701dc02382c5058e00fc006805500ba231c8a38e8703a6026c31186b10026029204dc003238501de006803f218e0156001800d070e0a0c17a85ed05a205bc323819121f100fe001800d00ba00fc2ea85cf040211342338047118e20641a6851a807f017405c8003001a02ac100803f0cee119c64788d702ea10fa01fc00d00ba02ac10080a30172000c31784f1046a4b340e781cd007e235c10e86f50afe11dc0ba88c7034e134407d82c900ee015201fc00301361194770803e8157028c02e800308fa0a0c19e80ab259a250c0be8330817302e4001800d017e17542eb844d08ce431c02e8819061a074446387690a3502fe96380b900060034497805d0402475c0e98445093e1c1c86180c109b6066c35d82470c7a187c23387ad22c2150a05cc33d258d02ae17a8003001a19dc32340a3800602a204dc00308ce184203fc07f002d025e0c282f123a5023e4bb850f14210126125808f00920024208828b0211023e6e08d8f05163682041c4692331020608c8e30802300440af406f80221e6a033c0110189004e008801280cb0044089405780222562021c2a300c900e62cb8abf007231f201bc847012e020a012c025006e2cc40474037806e015c021804500ba00940fc884500220c1c8cc804f2312067414387730b4e0d2201bc025006600dc047402580de019c012884500ba026c016839280cf00b400b8175218e011c4638081108a0094033802d014625bc16482f8814705d429b409ba3ae44aa033c02d002e0592012c05d032600947928f2101360594033840d1e51009601688452386026c01683b521820174008803302ca4b24012408f801a023c19f822a811f01740ff800d108a03241c180a3017e163c3b9808f02fa0544115800d060e02ac95d408f80ba07e40ff8245011e1b641b183070e5613342d380b9257604043838250817f003402e81ff01920e0c0fc884502de05c40ce8245011e0c1c0558101029a0942051c00d00ba07fc0648383108a43043d1858f02de05c406880a3017d034602e81f9048a0034860807d060e053417f82270c56080a064c00d108a1e043ba822b0b1e46240b78307257601f405540bf821602f618280be816b000c1c140ad86ee0f341ed8e7a80df00b400b40558132008c02a80b5018e02b43578099004601bc0598fc70dfe03fc0fb8297020e1f9c40e82fd07aa0aa47f990c70baa46942fb86f5012502ce1ed8098815b026401180ac80ab02640118055015b0034037c3db1ffd015606380230132015405688ed00de02cc05ac3db1d9d02ce2e181f702c501be011882f013101561ed8ff880a3082c027918724a6014402a855f239a013c8c38003050a1e84036818705c10146027918724a6000c028891700e61c52028c06f00e61e8400181f10e2a1b0432b8213016a000c03780730e2a195c94c821b016600ec02840b5800603aa059c06f00e6000c140406f826e494a028c7a10022000c2f085d910261b441c7805100dd02c60018bf88153113419140a788820c1c4c984f0813302640118ffd015210440538dd48133008c7fe80a90132375405883f9200e056c41240b1a02a008c7fe840f1ba902a60118907201d029e04c840d01ae405204cd01b0006003410f846310563ccc35092250499015600182dc805f19ec04f402d80ba00b400180d7005e4b5c02a402f80ba01cc00180d7005e05d483f815b12bd015604a805d00e6000c22b87a90f160264043891900aa4512016c07302ea000c04a809f0cae1c540e2820102ca011c04d80bf047e231c04c842507aa0f6c2788235099a00b4810409f88c201fa04ac20b005e064c3d3800300ba01cc34680a704260b8203fc20b005f000c347401b896a00ba003c07322d1000e001843b013d000e001865700fe006c21c80070d0e00340b890fd00060254342807f10d243144af82ad0132451403d80868037190430f80110006001c22e807f046a13c415590c10c31001e003800300fe006c32b81a3086e05c40088143087e175c1d483eb055613c2001c09f0d0a21a403f800d12be0b8404f8685001a059404f868510d201fc44c809f0d0a017432186410c7619fc343800d0402000c0548461228e02c48db91472182026412a40b1801a11848a386870cfe18ec3208643002205fc0e3809912fa021c89581dd037e15f412790df1791000e0238299052e))) (q (q (ReplayFast.packedGroup 6 0x4a491b884c8037006c00ecce90019006e00c8011003605ca00cc4690022032c04a800d0bf6003c2aa80150b0e10ec3d1804d00321474199864d04a6007416a879100561f7c669401d88d200440658095002a003c02685870aaa1e8c00c851d0666094c3268315046600342fd843b2186451c04a802b19a644ac3ef4019802211a4065800f002a00348b385330876010c033850f087a0f0c00c401b82420be200cc8f70102078452b8a1f00560062006c0110b220044234801b002a0034041804d003a0254009805d03f219ec03488be803b003c2aa826300e5006e00780150026020c01c884d02b602b2006c01b02e600540078533002210ec234800d0a36451c01f8087005a00743ce825b068e17bc1c0401d80220be42828a8e801b006c0b9800f002200343a7888f223a0be492e802c803700540078533002211a400d812119a5006e04a80430bfa032c21d83791256096c287801b02061f7c28188370ed6295c50f84190542018a00dc50305f1003e00980a30026003c4ca800f00222114183801d1335003e00885910052003c00887a30042006c00f884505f1006e3d1800f0036146401e4021801e006c03e87a3024a0b2c895400f8036004400a84690672003c0a2835f0626096c015837d106a222c02f8173009a19ec19984710085006e01482b30066008402087a30ea61c4c3868039006a073c13a87a301ba049428d801108d2009c00d4041805201040b987a30d7e0ce40088015087611a4092802b0626022c007837d0f3a20cc41a88a31116010c12f85fd0ed61c02021ccd70a3501063d18033007b049489540218066008439e87a30c9100863d187530e1e0b9c019804b004100ce3d19205006500d63d185db00dd00ce01982cf00fa00d401982cf00fa00e43d181d300de0acc2ed40398022164201ac2e70f4640142d580d9017900ce379801109d500a63db8011802200542af80248023004c234855f00421e8c2c7817102de1d4c386870f198a0b8c0428011056600a4019806f09ca08c42ed40118abe1e8c2c78171002a11a4860801112a2046c0ed4033893e10e41f4856f10c2133a014c5a3060617dc077856f087100860268014803f1d4c45e823a802b004c234919921821c64444859108be00841f440118eb61d4c6628227048a18a2006c1730dfa0722005c07f1de6002c00f83d504623b92005c3a300fe1d72000c04f00161974008800d142200f46318459002a09ac282807518fa15840004015807a284422c82d505be017460b801518de1ccc5d1864d0eda21942fd80a0802b00f45088459031e13e487b8c870f72143428c87f9011a2e8a006c50f002100060008537001a25d2008c00b009e01144bb845900b20134027865d15220bac005804f008a25dc22c80010cba2a440ca8abf0bfa1f7c104864d0a0613dc3178a4d154a2ab4350856102aa098c02d400b8cba02940278041005200d4005835700660ce402082eb00ae0c1c04b808f02e6096c04d804500860dfc07e826120e5002e032806d033a00e400a856121c200440ac87750016049a01cc065018e0dec19d8173008e00ca01ac013009e019403680350072052c0284039a3121dcc3ba812701b602dc079803880a3158489c822a8053013c032806d039601e44cc80290ac200e200ac01504b625dc06689f6802b01140668014808301040284029827a46243b9877502ce090412280910052203410d8150814b013c548850f00ad01a603480ca8147020c115409f8ba207b2001c00303d1027600191c2802b000c00a400f8006003a04dc00303c5025e0018288812b000c2e0408b800604fa040c0030cc901ce001883a80db000c294406780060e82032c00301390186001844c80af000c196405380062972028c00317e501360018462808b000c55e40438006305201ec003192d00ee00184668003011401e803b00e201340008d97009a110c6df899f065601940218db68003102c02c83ff0076013400080510656014a028c051081601641ff803d00e200ec02b8061063e01963fd80de80c33d440ad8f5a80af00ec02683d50001014e7aa80c307aa3d22028c40b00b20ffc01d804d00020f5475380c31d49013683880508003000401ec88f007500060388dbb1d56267c2ac87e110ae00ec000814901aa3d9c7b9831f092638c4660803d098a10d478e403ba2ce013401d83a700a101360268db9080e01641fd8db301860b0a026c62f00990146001803b01520eac8528179034216942d381f50ac22034467819d21c2133c2c6818302221dd403283bf015d013600b841308161f247b5805901860f547a540458026005a00dc04500360b82022c1f908f5006e23d80530bee424410382a901020d4400182b91ee63d0478e850f003500661a380188083096c4de40338006307c4ec825b187900be00180a8805b000c6be4027800601843818b9f019e4af200bc0271ee2005c11883d51e9d009e8b380179e86000c1ed80171ee1001e05688990516009c7cb400380ba00b400380d7131e430402880730162000c01782e11efa046c0d080e110160102016c02d000e01cc058802f806643044c78056805b01b42784007808a001c01681f9005d01160168003008a013411581f9044e01cc03380a6809b195c04f804580e602c400180b50ca6013404a8ee121820ed4022808b11e2) (ReplayFast.packedGroup 4 0x4c1af872b0b4223c433d8d5d026210fa003c1a10022265400b83070202004c674800d067e000c00a8007003210342088049055a1d3c3959180800f001c440809c802b33a400a800280330f6c74a401592aa0f6c49d4011802e0cfc0018011228e0052008c33f002e00640098003006e003401880110cde00b40494019800625c413f82971c45003600b833f000600346748872802f0ed400b81a10026243200bc33f076a017400b801b0342006200dc30106a609ca00cc013067e005c1da80f7132a43041838227057e0c6c32d82790b5e086433d8d5d09ce13442754017800606f4049401580c200ec095400f8522003a008c1c310a9003e14b80c6801b037400140058526000e00787d10006146c485883d000601dc77780050c6620f400180770a361e34006911b0cba0ce41a9801103120b6403d82388023146c2878a14800b20f4002851a8007000c28d4005800a143c53040038a1e0034007825b0005003e28d850f00a500368228960800700bc00280130006005a002c015001e161c3da800f0f460034002873b013d001600f8019003a05cc00d800f001a00548b3801300221e8c21e8005109a003c0098555002211a491b8121011209bc242401f80360064007800d002a459c00985550b0e00443d184690f020c3c21e80bb047a)) (q (ReplayFast.packedGroup 3 0x5e0ba81650402000c009801102d2244a005c00b002d0056012803a80170f5c00a4005800a002a00bc0050eb9005600288a88023001444c400f800a22ea006c0051dcd002600282b71dfd001e002872709350016006800716620012003c009001e001c674898f0159001e674800700060a744c78824801f000c003800f02e60a74417807101310016002800d82f200260098007045500160038003053e008c1ad800519d202ca003c33f000e2cc40038869000600342ab801103920a3400481a11b090026001828d00110046151836a801b068400388692152169c4a383b504f1001e0d08011000e2654674800d2182) (ReplayFast.packedGroup 2 0xba000c000801300d5000e19f800180e20004002800307ba0f4400640038462002c000c0030026003c0088f7d007647340d081f5004600042b0800700110046007898f0021003e0078017111e005200bc00f0006005c1da823125b6038c02a400f8026089c0089183001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26925 : (runProg 6 (evenMask 217) (s26925,get4 s26925 0) p26925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h68 h72 h76 h82 h86 h88 h90 h100 h102 h108 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26925 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7696,(R u1 Z5 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4895 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1935 38),Z5628,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u36 Z2666 36),Z7032,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3794,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1291,(R Z5001 u76 76),Z1291,Z1291⟩,⟨Z2122,(R Z5858 u124 124),Z2122,Z2122⟩,⟨Z2891,Z7149,Z2891,Z2891⟩⟩,⟨⟨(R Z586 u4 4),Z4158,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1425,Z5168,Z1425,Z1425⟩,⟨(R u44 Z2255 44),Z6342,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3093,(R Z7313 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z754 79),(R Z4757 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1630,Z5461,Z1630,Z1630⟩,⟨(R u44 Z2466 44),Z6706,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3257 127),Z7576,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,Z7737,(R u65 Z31 65)⟩,⟨(R u86 Z1122 86),(R Z4915 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2001,Z5683,Z2001,Z2001⟩,⟨(R u113 Z2733 113),Z7071,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z376 u4 4),Z3858,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1307,(R Z5039 u76 76),Z1307,Z1307⟩,⟨Z2146,Z6042,Z2146,Z2146⟩,⟨(R u49 Z2926 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z669,(R Z4364 u124 124),Z669,Z669⟩,⟨Z1481,Z5191,Z1481,Z1481⟩,⟨Z2326,Z6410,Z2326,Z2326⟩,⟨Z3177,(R Z7502 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4802 u72 72),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5507,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6913 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7604,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,Z7766,(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),(R Z4959 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z2034 38),Z5728,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u86 Z2792 86),Z7104,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R Z5071 u124 124),Z1371,Z1371⟩,⟨Z2172,(R Z6102 u82 82),Z2172,Z2172⟩,⟨Z2977,(R Z7225 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z711,Z4544,Z711,Z711⟩,⟨Z1506,Z5295,Z1506,Z1506⟩,⟨Z2358,Z6478,Z2358,Z2358⟩,⟨Z3212,(R Z7528 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z935,(R Z4831 u72 72),Z935,Z935⟩,⟨Z1811,(R (R Z5530 u90 90) u124 124),Z1811,Z1811⟩,⟨(R u49 Z2544 49),Z6967,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z7630,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z194,Z3735,Z7827,Z194⟩,⟨Z1236,(R (R Z4978 u76 76) u90 90),Z1236,Z1236⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5751,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2850 127),Z7121,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4044 u72 72) u124 124),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1401,(R Z5112 u90 90),Z1401,Z1401⟩,⟨(R Z2237 u108 108),(R Z6190 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3019 63),(R Z7255 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4737 u72 72) u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1542,Z5436,Z1542,Z1542⟩,⟨Z2387,Z6574,Z2387,Z2387⟩,⟨(R u63 Z3234 63),(R Z7549 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z967,(R Z4854 u72 72),Z967,Z967⟩,⟨(R u38 Z1873 38),(R Z5571 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2606 49),Z6998,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3488,Z7660,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7710,(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R (R Z4899 u72 72) u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z1939 38),Z5643,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2686,(R (R Z7039 u82 82) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u15 Z314 15),Z3826,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1295,(R Z5007 u76 76),Z1295,Z1295⟩,⟨Z2134,Z5863,Z2134,Z2134⟩,⟨Z2902,Z7155,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z630 15),Z4322,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5174,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6358 u88 88),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3128 63),(R Z7404 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4765 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1653 u88 88),(R Z5486 u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2500,Z6890,Z2500,Z2500⟩,⟨(R u127 Z3263 127),Z7586,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,Z7745,(R u1 Z41 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4919 u76 76) u124 124),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2007,Z5692,Z2007,Z2007⟩,⟨(R u113 Z2744 113),(R Z7085 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1341,(R Z5044 u76 76),Z1341,Z1341⟩,⟨(R u44 Z2150 44),Z6058,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2935,(R (R Z7208 u82 82) u88 88),Z2935,Z2935⟩⟩,⟨⟨Z690,(R (R Z4414 u90 90) u124 124),Z690,Z690⟩,⟨Z1491,Z5219,Z1491,Z1491⟩,⟨Z2340,Z6426,Z2340,Z2340⟩,⟨Z3196,(R Z7510 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4810 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5514 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2528 113),Z6943,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),Z7609,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,Z7784,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1187,(R Z4963 u76 76),Z1187,Z1187⟩,⟨Z2040,Z5735,Z2040,Z2040⟩,⟨Z2806,Z7108,Z2806,Z2806⟩⟩,⟨⟨Z471,(R (R Z3974 u72 72) u76 76),Z471,Z471⟩,⟨Z1387,Z5091,Z1387,Z1387⟩,⟨Z2182,Z6122,Z2182,Z2182⟩,⟨Z2988,(R Z7235 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z715,Z4630,Z715,Z715⟩,⟨Z1513,(R Z5310 u124 124),Z1513,Z1513⟩,⟨Z2364,Z6502,Z2364,Z2364⟩,⟨Z3218,(R Z7533 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z941,(R (R Z4836 u72 72) u124 124),Z941,Z941⟩,⟨(R Z1815 u100 100),(R Z5537 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2549 49),Z6974,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,Z7636,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3756,Z7839,(R u65 Z226 65)⟩,⟨Z1260,(R Z4985 u76 76),Z1260,Z1260⟩,⟨Z2084,Z5828,Z2084,Z2084⟩,⟨Z2860,Z7127,Z2860,Z2860⟩⟩,⟨⟨Z512,(R (R Z4066 u76 76) u90 90),Z512,Z512⟩,⟨Z1405,Z5123,Z1405,Z1405⟩,⟨(R u44 Z2243 44),(R Z6210 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3042,(R Z7264 u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4743 u72 72) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5441 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2398 u102 102),Z6618,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3239 63),(R Z7556 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z972,(R Z4858 u72 72),Z972,Z972⟩,⟨(R Z1922 u102 102),(R (R Z5579 u90 90) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2622 113),Z7006,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z7670,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7716,(R u65 Z22 65)⟩,⟨(R u86 Z1052 86),(R (R Z4903 u72 72) u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z1943 38),Z5649,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7043 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1299,(R Z5011 u76 76),Z1299,Z1299⟩,⟨(R u44 Z2138 44),(R Z5869 u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2909 u88 88),Z7168,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z645 79),Z4342,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,(R Z5181 u124 124),Z1465,Z1465⟩,⟨(R u44 Z2265 44),(R Z6374 u88 88),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3153 127),Z7440,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4770 u72 72) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1657 u88 88),Z5496,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2504,Z6898,Z2504,Z2504⟩,⟨(R u63 Z3267 63),Z7590,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z7751,(R u1 Z45 1)⟩,⟨Z1136,(R Z4926 u76 76),Z1136,Z1136⟩,⟨Z2024,Z5699,Z2024,Z2024⟩,⟨(R u38 Z2761 38),(R Z7092 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z5049 u76 76) u124 124),Z1355,Z1355⟩,⟨Z2154,Z6074,Z2154,Z2154⟩,⟨(R u113 Z2947 113),(R Z7216 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z697,Z4454,Z697,Z697⟩,⟨Z1495,(R (R Z5233 u90 90) u124 124),Z1495,Z1495⟩,⟨Z2347,Z6445,Z2347,Z2347⟩,⟨Z3200,(R Z7518 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4814 u72 72) u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1763 u102 102),(R (R Z5519 u90 90) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),(R Z6950 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,Z7801,(R u65 Z129 65)⟩,⟨Z1191,(R (R Z4967 u76 76) u90 90),Z1191,Z1191⟩,⟨(R u38 Z2044 38),Z5740,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2826 63),Z7112,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z481,(R Z4006 u72 72),Z481,Z481⟩,⟨Z1392,Z5099,Z1392,Z1392⟩,⟨(R Z2186 u108 108),Z6146,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,(R Z7241 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z719,Z4682,Z719,Z719⟩,⟨(R Z1525 u22 22),(R Z5420 u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u38 Z2368 38),Z6530,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3223,(R Z7538 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z951,(R Z4844 u72 72),Z951,Z951⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5541 u90 90),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2569 113),Z6980,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,Z7644,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3761,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1280,(R Z4990 u76 76),Z1280,Z1280⟩,⟨Z2108,(R Z5841 u124 124),Z2108,Z2108⟩,⟨Z2875,Z7131,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z550 79),(R Z4080 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,Z5135,Z1409,Z1409⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6230 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3062 127),(R Z7274 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4747 u72 72) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5449,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6642,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7564 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z979,(R Z4885 u72 72),Z979,Z979⟩,⟨(R u38 Z1927 38),(R (R Z5584 u90 90) u124 124),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2633 113),Z7014,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,Z7686,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,Z7729,(R u65 Z26 65)⟩,⟨Z1075,(R Z4909 u76 76),Z1075,Z1075⟩,⟨(R u38 Z1948 38),Z5659,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2719 49),(R Z7051 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3848,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1303,(R (R Z5034 u76 76) u124 124),Z1303,Z1303⟩,⟨Z2142,Z5915,Z2142,Z2142⟩,⟨(R u49 Z2914 49),Z7172,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z656 79),Z4356,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,Z5187,Z1471,Z1471⟩,⟨Z2304,(R Z6394 u88 88),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z7491 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4783 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5501 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),(R Z6906 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z7596,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z7758,(R u65 Z66 65)⟩,⟨Z1154,(R Z4953 u76 76),Z1154,Z1154⟩,⟨Z2029,Z5704,Z2029,Z2029⟩,⟨Z2781,Z7097,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R Z5053 u76 76),Z1364,Z1364⟩,⟨Z2168,Z6090,Z2168,Z2168⟩,⟨(R u113 Z2956 113),(R Z7220 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z706,Z4502,Z706,Z706⟩,⟨Z1500,Z5264,Z1500,Z1500⟩,⟨Z2352,Z6454,Z2352,Z2352⟩,⟨Z3208,(R Z7522 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4823 u72 72) u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u36 Z1772 36),(R Z5526 u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2538 113),(R Z6955 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,Z7622,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3703,Z7815,(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z1201,(R (R Z4973 u76 76) u90 90),Z1201,Z1201⟩,⟨(R u36 Z2049 36),(R Z5745 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2841 127),Z7117,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z485,(R Z4036 u72 72),Z485,Z485⟩,⟨Z1397,(R Z5103 u90 90),Z1397,Z1397⟩,⟨(R u44 Z2191 44),Z6166,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7249 u82 82),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z723,(R Z4716 u124 124),Z723,Z723⟩,⟨(R u86 Z1535 86),(R (R Z5429 u90 90) u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2380,Z6554,Z2380,Z2380⟩,⟨Z3227,(R Z7544 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z962,(R Z4848 u72 72),Z962,Z962⟩,⟨(R u36 Z1830 36),(R Z5567 u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2575 113),Z6992,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,Z7649,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u38 Z260 38),Z3765,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1286 u90 90),(R Z4996 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2113,Z5849,Z2113,Z2113⟩,⟨Z2884,Z7136,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4114 u76 76) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,Z5144,Z1413,Z1413⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6310,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u44 Z3085 44),(R Z7288 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4753 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6690,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z7568,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4890 u72 72),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1931 38),(R Z5596 u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2645,Z7020,Z2645,Z2645⟩,⟨Z3536,Z7691,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z7702,(R u1 Z8 1)⟩,⟨Z1023,(R (R Z4896 u72 72) u124 124),Z1023,Z1023⟩,⟨(R u38 Z1936 38),Z5634,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u36 Z2667 36),Z7034,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨Z1292,(R Z5004 u76 76),Z1292,Z1292⟩,⟨Z2130,Z5859,Z2130,Z2130⟩,⟨Z2896,Z7150,Z2896,Z2896⟩⟩,⟨⟨Z618,Z4178,Z618,Z618⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5170 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6346,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3124,Z7322,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z757 79),(R Z4761 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1631,(R Z5462 u124 124),Z1631,Z1631⟩,⟨Z2478,Z6710,Z2478,Z2478⟩,⟨(R u127 Z3259 127),Z7577,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,Z7738,(R u65 Z32 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4916 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2002,Z5689,Z2002,Z2002⟩,⟨(R u113 Z2738 113),(R Z7082 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z377,Z3860,Z377,Z377⟩,⟨Z1308,(R (R Z5040 u76 76) u124 124),Z1308,Z1308⟩,⟨(R u44 Z2147 44),(R Z6046 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2927 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z671,Z4366,Z671,Z671⟩,⟨Z1482,(R Z5192 u124 124),Z1482,Z1482⟩,⟨Z2327,Z6412,Z2327,Z2327⟩,⟨Z3185,(R Z7505 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4806 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,(R Z5508 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2525 113),(R Z6914 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z7605,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,Z7767,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1179 u88 88),(R Z4960 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2037 36),(R Z5730 u124 124),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u86 Z2794 86),Z7105,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1376,(R Z5088 u90 90),Z1376,Z1376⟩,⟨Z2179,Z6110,Z2179,Z2179⟩,⟨Z2978,(R Z7226 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z712,(R Z4545 u124 124),Z712,Z712⟩,⟨Z1507,(R Z5296 u124 124),Z1507,Z1507⟩,⟨(R u38 Z2359 38),Z6482,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3214,(R Z7529 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z938,(R Z4833 u72 72),Z938,Z938⟩,⟨(R Z1812 u100 100),(R Z5531 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2545 49),Z6968,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,Z7631,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3738,Z7828,(R u1 Z200 1)⟩,⟨Z1248,(R Z4980 u76 76),Z1248,Z1248⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5752 u124 124),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2852 127),Z7124,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4052 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1402,(R (R Z5113 u90 90) u124 124),Z1402,Z1402⟩,⟨(R Z2238 u108 108),(R Z6194 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3024 63),(R Z7256 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4738 u72 72) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u86 Z1546 86),Z5438,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2390,Z6590,Z2390,Z2390⟩,⟨(R u63 Z3235 63),(R Z7550 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z969,(R Z4855 u72 72),Z969,Z969⟩,⟨(R Z1918 u102 102),(R Z5573 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2609 49),Z6999,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,Z7663,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z7711,(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z4900 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z1940 38),Z5644,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7040 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1296,(R Z5008 u76 76),Z1296,Z1296⟩,⟨Z2135,(R Z5864 u124 124),Z2135,Z2135⟩,⟨Z2906,Z7157,Z2906,Z2906⟩⟩,⟨⟨(R u15 Z631 15),Z4326,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5175,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6360 u88 88),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3140 63),Z7413,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4766 u72 72) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1654 u88 88),Z5491,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2501 u108 108),Z6891,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3264,Z7587,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,Z7746,(R u1 Z42 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4920 u76 76),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2009,Z5694,Z2009,Z2009⟩,⟨(R u113 Z2745 113),(R Z7086 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R (R Z5045 u76 76) u124 124),Z1343,Z1343⟩,⟨(R u44 Z2151 44),Z6062,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2940 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z692,(R (R Z4415 u90 90) u124 124),Z692,Z692⟩,⟨Z1492,(R Z5220 u124 124),Z1492,Z1492⟩,⟨Z2342,Z6434,Z2342,Z2342⟩,⟨Z3197,(R Z7511 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4811 u72 72) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5516 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),(R Z6947 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),Z7611,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,Z7791,(R u65 Z126 65)⟩,⟨Z1188,(R (R Z4964 u76 76) u124 124),Z1188,Z1188⟩,⟨(R u38 (R u36 Z2041 36) 38),(R Z5736 u124 124),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R u63 Z2814 63),Z7109,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z472,(R (R Z3976 u72 72) u76 76),Z472,Z472⟩,⟨Z1388,Z5095,Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z6126,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2989,(R Z7236 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z716,Z4634,Z716,Z716⟩,⟨Z1516,Z5311,Z1516,Z1516⟩,⟨(R u38 Z2365 38),Z6510,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3220,(R Z7535 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z948,(R Z4837 u72 72),Z948,Z948⟩,⟨(R u36 Z1819 36),(R Z5538 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2550 49),Z6975,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z7640,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,Z7849,(R u65 Z227 65)⟩,⟨Z1273,(R Z4987 u76 76),Z1273,Z1273⟩,⟨Z2089,(R Z5833 u124 124),Z2089,Z2089⟩,⟨Z2863,Z7128,Z2863,Z2863⟩⟩,⟨⟨(R u15 Z518 15),(R Z4072 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1406,Z5124,Z1406,Z1406⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6218 u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3056 127),(R Z7268 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4744 u72 72) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5442,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u102 102),Z6622,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3241 63),(R Z7561 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z974,(R Z4879 u72 72),Z974,Z974⟩,⟨Z1923,(R Z5581 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2623 113),Z7009,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,Z7671,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z7717,(R u65 Z23 65)⟩,⟨(R u86 Z1053 86),(R Z4906 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z1944 38),(R Z5650 u124 124),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2700,(R Z7044 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3837,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1300,(R Z5029 u76 76),Z1300,Z1300⟩,⟨(R u44 Z2139 44),Z5870,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2910 u88 88),Z7169,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z646 79),Z4346,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1467,Z5183,Z1467,Z1467⟩,⟨Z2295,(R Z6378 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z7446,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4773 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5497 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2505 u108 108),Z6899,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3268 63),Z7591,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3616,Z7752,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1141,(R Z4930 u76 76),Z1141,Z1141⟩,⟨Z2025,(R Z5700 u124 124),Z2025,Z2025⟩,⟨(R u38 Z2767 38),(R Z7094 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R Z5050 u76 76),Z1356,Z1356⟩,⟨Z2155,Z6078,Z2155,Z2155⟩,⟨(R u113 Z2952 113),(R Z7217 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z702,Z4458,Z702,Z702⟩,⟨Z1496,Z5236,Z1496,Z1496⟩,⟨Z2348,Z6446,Z2348,Z2348⟩,⟨Z3201,(R Z7519 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4815 u72 72) u90 90),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1765,(R Z5520 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z6951 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z7616,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7805,(R u65 Z130 65)⟩,⟨Z1192,(R (R Z4968 u76 76) u90 90),Z1192,Z1192⟩,⟨(R u38 Z2045 38),(R Z5741 u124 124),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2834 127),Z7114,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z482,(R Z4008 u72 72),Z482,Z482⟩,⟨Z1393,(R Z5100 u124 124),Z1393,Z1393⟩,⟨Z2187,Z6154,Z2187,Z2187⟩,⟨Z3008,(R Z7244 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z720,Z4698,Z720,Z720⟩,⟨(R u86 Z1528 86),(R Z5424 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2375,Z6534,Z2375,Z2375⟩,⟨Z3224,(R Z7539 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z952,(R Z4845 u72 72),Z952,Z952⟩,⟨(R u36 Z1824 36),(R Z5562 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2570 113),Z6985,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,Z7645,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3762,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1282 u90 90),(R Z4991 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2109,Z5842,Z2109,Z2109⟩,⟨Z2878,Z7133,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z551 79),(R Z4092 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R Z5136 u124 124),Z1410,Z1410⟩,⟨(R u44 Z2248 44),Z6246,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3063 127),(R Z7275 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4748 u72 72) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5450,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6650,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7565 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z981,(R Z4886 u72 72),Z981,Z981⟩,⟨(R u38 Z1928 38),(R Z5585 u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2634 113),Z7015,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,Z7688,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,Z7730,(R u65 Z27 65)⟩,⟨(R u86 Z1110 86),(R Z4910 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u38 Z1950 38),Z5660,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2727 113),(R Z7052 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z356,Z3849,Z356,Z356⟩,⟨Z1304,(R Z5035 u76 76),Z1304,Z1304⟩,⟨Z2143,Z5951,Z2143,Z2143⟩,⟨(R u49 Z2917 49),(R Z7189 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z657 79),Z4358,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,(R Z5188 u124 124),Z1478,Z1478⟩,⟨Z2316,(R Z6398 u88 88),Z2316,Z2316⟩,⟨(R u127 Z3165 127),(R Z7494 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4799 u72 72) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5504 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6907 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z7599,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7763,(R u65 Z68 65)⟩,⟨Z1155,(R Z4954 u76 76),Z1155,Z1155⟩,⟨Z2030,(R Z5705 u124 124),Z2030,Z2030⟩,⟨(R u86 Z2783 86),Z7098,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z5054 u76 76) u124 124),Z1366,Z1366⟩,⟨Z2169,Z6091,Z2169,Z2169⟩,⟨(R u113 Z2958 113),(R Z7221 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z707,Z4538,Z707,Z707⟩,⟨Z1501,Z5265,Z1501,Z1501⟩,⟨(R u38 Z2353 38),Z6462,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3209,(R Z7523 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z917,(R (R (R Z4824 u72 72) u90 90) u124 124),Z917,Z917⟩,⟨Z1791,(R Z5527 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2540 113),(R Z6956 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,Z7627,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3704,Z7816,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1202,(R (R Z4975 u76 76) u90 90),Z1202,Z1202⟩,⟨Z2050,(R Z5748 u124 124),Z2050,Z2050⟩,⟨(R u127 Z2846 127),Z7118,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z492,(R Z4038 u72 72),Z492,Z492⟩,⟨Z1398,(R Z5104 u90 90),Z1398,Z1398⟩,⟨Z2229,(R Z6174 u82 82),Z2229,Z2229⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7250 u82 82),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z726 15),Z4726,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,(R Z5430 u90 90),Z1536,Z1536⟩,⟨Z2381,Z6558,Z2381,Z2381⟩,⟨Z3228,(R Z7545 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z964,(R Z4851 u72 72),Z964,Z964⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5568 u90 90),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2593 u82 82),Z6993,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3463,Z7650,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z3771,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1287,(R Z4998 u76 76),Z1287,Z1287⟩,⟨Z2115,(R Z5850 u124 124),Z2115,Z2115⟩,⟨Z2885,Z7142,Z2885,Z2885⟩⟩,⟨⟨Z568,(R (R Z4116 u76 76) u124 124),Z568,Z568⟩,⟨Z1414,Z5145,Z1414,Z1414⟩,⟨(R u44 Z2252 44),Z6318,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3086,(R Z7289 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4754 u72 72) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1617,Z5458,Z1617,Z1617⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6694,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7571,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z1005,(R Z4891 u72 72),Z1005,Z1005⟩,⟨(R u38 Z1932 38),Z5605,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2647,Z7021,Z2647,Z2647⟩,⟨Z3540,Z7693,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,Z7708,(R u1 Z9 1)⟩,⟨Z1037,(R Z4897 u72 72),Z1037,Z1037⟩,⟨(R u38 Z1937 38),Z5635,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2669,Z7035,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z308 15),Z3816,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1293,(R Z5005 u76 76),Z1293,Z1293⟩,⟨Z2131,(R Z5860 u124 124),Z2131,Z2131⟩,⟨Z2897,Z7151,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z621 15),(R Z4314 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5172,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6350 u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3125 63),Z7331,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z758,(R Z4763 u72 72),Z758,Z758⟩,⟨Z1644,Z5463,Z1644,Z1644⟩,⟨Z2494,Z6888,Z2494,Z2494⟩,⟨(R u127 Z3260 127),Z7581,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7741,(R u65 Z34 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4917 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2004,Z5690,Z2004,Z2004⟩,⟨(R u113 Z2739 113),(R Z7083 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3861,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1310,(R Z5041 u76 76),Z1310,Z1310⟩,⟨(R u44 Z2148 44),Z6050,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2930 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z677,(R Z4406 u90 90),Z677,Z677⟩,⟨Z1483,(R Z5208 u90 90),Z1483,Z1483⟩,⟨Z2329,Z6418,Z2329,Z2329⟩,⟨Z3194,(R Z7508 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4807 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R Z5509 u90 90),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u113 Z2526 113),(R Z6915 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),Z7606,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3671,Z7768,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1180 u88 88),(R Z4961 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2038,Z5732,Z2038,Z2038⟩,⟨(R u86 Z2797 86),Z7106,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1381,Z5089,Z1381,Z1381⟩,⟨Z2180,(R Z6114 u88 88),Z2180,Z2180⟩,⟨Z2981,(R Z7227 u82 82),Z2981,Z2981⟩⟩,⟨⟨Z713,(R Z4546 u124 124),Z713,Z713⟩,⟨Z1510,Z5307,Z1510,Z1510⟩,⟨(R u38 Z2362 38),Z6490,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3216,(R Z7530 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z939,(R Z4834 u72 72),Z939,Z939⟩,⟨(R Z1813 u100 100),(R Z5534 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2546 49),Z6970,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z7632,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3739,Z7829,(R u1 Z211 1)⟩,⟨Z1256,(R Z4983 u76 76),Z1256,Z1256⟩,⟨(R (R Z2080 u72 72) u102 102),Z5819,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2855,Z7125,Z2855,Z2855⟩⟩,⟨⟨(R Z510 u90 90),(R Z4062 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1403,(R Z5114 u90 90),Z1403,Z1403⟩,⟨(R Z2240 u108 108),(R Z6202 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),(R Z7258 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4739 u72 72) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1549 u90 90),Z5439,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2393,Z6602,Z2393,Z2393⟩,⟨(R u63 Z3237 63),(R Z7551 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z970,(R Z4856 u72 72),Z970,Z970⟩,⟨(R Z1919 u102 102),(R (R Z5575 u90 90) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2610 49),Z7000,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z7665,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7714,(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R (R Z4901 u72 72) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u38 Z1941 38),Z5647,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7041 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1297,(R Z5009 u76 76),Z1297,Z1297⟩,⟨Z2136,Z5865,Z2136,Z2136⟩,⟨(R Z2907 u88 88),Z7159,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z633 15),Z4328,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1452,(R Z5176 u124 124),Z1452,Z1452⟩,⟨(R u44 Z2261 44),(R Z6362 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3151 127),Z7416,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4767 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1655,(R Z5492 u124 124),Z1655,Z1655⟩,⟨(R Z2502 u108 108),Z6893,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3265 63),Z7588,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7747,(R u1 Z43 1)⟩,⟨Z1129,(R (R Z4923 u76 76) u90 90),Z1129,Z1129⟩,⟨Z2010,(R Z5696 u124 124),Z2010,Z2010⟩,⟨Z2750,(R Z7088 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z415 1),Z3873,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,(R Z5046 u76 76),Z1344,Z1344⟩,⟨(R u44 Z2152 44),Z6066,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2943 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z694,(R (R Z4416 u90 90) u124 124),Z694,Z694⟩,⟨Z1493,(R Z5224 u90 90),Z1493,Z1493⟩,⟨Z2344,Z6438,Z2344,Z2344⟩,⟨Z3198,(R Z7513 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4812 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5517 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),(R Z6948 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3316 u124 124),Z7612,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,Z7795,(R u65 Z127 65)⟩,⟨Z1189,(R Z4965 u76 76),Z1189,Z1189⟩,⟨(R u38 (R u36 Z2042 36) 38),Z5737,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R u63 Z2815 63),Z7110,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z475,(R Z3990 u72 72),Z475,Z475⟩,⟨Z1389,Z5097,Z1389,Z1389⟩,⟨(R Z2184 u108 108),Z6130,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2990,(R Z7237 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z717,Z4638,Z717,Z717⟩,⟨Z1519,(R Z5418 u90 90),Z1519,Z1519⟩,⟨(R u38 Z2366 38),Z6518,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3221,(R Z7536 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z949,(R Z4838 u72 72),Z949,Z949⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5539 u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2551 49),Z6978,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,Z7642,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,Z7851,(R u65 Z233 65)⟩,⟨Z1274,(R Z4988 u76 76),Z1274,Z1274⟩,⟨Z2104,Z5834,Z2104,Z2104⟩,⟨Z2871,Z7129,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z519 15),(R Z4076 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1407,(R Z5125 u124 124),Z1407,Z1407⟩,⟨(R u44 Z2245 44),(R Z6222 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3057 127),(R Z7269 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4745 u72 72) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5443,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2400 u102 102),Z6626,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3242 63),(R Z7562 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z975,(R (R Z4881 u72 72) u124 124),Z975,Z975⟩,⟨(R u38 Z1925 38),(R (R Z5582 u90 90) u124 124),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2624 113),Z7012,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,Z7672,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7727,(R u65 Z24 65)⟩,⟨(R u86 Z1057 86),(R (R Z4907 u76 76) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u38 Z1945 38),Z5651,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u49 Z2706 49),(R Z7046 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1301,(R Z5030 u76 76),Z1301,Z1301⟩,⟨(R u44 Z2140 44),(R Z5871 u124 124),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2911 u88 88),Z7170,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z647 79),Z4350,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1469,(R Z5185 u124 124),Z1469,Z1469⟩,⟨Z2300,(R Z6386 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z7489 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4781 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5499,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z6900,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z7593,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3617,Z7753,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1142,(R (R Z4935 u76 76) u124 124),Z1142,Z1142⟩,⟨Z2027,Z5702,Z2027,Z2027⟩,⟨(R u38 Z2770 38),Z7095,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3877,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5051 u76 76),Z1362,Z1362⟩,⟨Z2156,Z6086,Z2156,Z2156⟩,⟨(R u113 Z2953 113),(R Z7218 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z703,Z4482,Z703,Z703⟩,⟨Z1497,(R Z5245 u124 124),Z1497,Z1497⟩,⟨(R u38 Z2350 38),Z6447,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3202,(R Z7520 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4819 u72 72) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z1770 36),(R Z5521 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2536 113),(R Z6952 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z7617,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z3688,Z7812,(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨Z1199,(R (R Z4971 u76 76) u90 90),Z1199,Z1199⟩,⟨(R u38 Z2046 38),Z5743,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2837 127),Z7115,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z483,(R Z4018 u72 72),Z483,Z483⟩,⟨Z1394,Z5101,Z1394,Z1394⟩,⟨(R Z2188 u108 108),Z6158,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3012 u124 124),(R Z7247 u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z721,Z4710,Z721,Z721⟩,⟨Z1529,(R Z5427 u90 90),Z1529,Z1529⟩,⟨Z2377,Z6538,Z2377,Z2377⟩,⟨Z3225,(R Z7540 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z960,(R Z4846 u72 72),Z960,Z960⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5564 u90 90) u124 124),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2572 113),Z6989,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,Z7646,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R Z1283 u90 90),(R Z4994 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2110,Z5846,Z2110,Z2110⟩,⟨Z2882,Z7134,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z555 79),(R Z4106 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1411,Z5137,Z1411,Z1411⟩,⟨(R u44 Z2249 44),Z6298,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3068 u124 124),(R Z7277 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5452 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6662,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7566 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z983,(R (R Z4887 u72 72) u124 124),Z983,Z983⟩,⟨(R u38 Z1929 38),(R (R Z5586 u90 90) u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2635 113),Z7018,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z7689,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,Z7731,(R u65 Z28 65)⟩,⟨(R u86 Z1111 86),(R Z4913 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z1977,(R Z5661 u124 124),Z1977,Z1977⟩,⟨(R u113 Z2731 113),Z7057,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z369,Z3854,Z369,Z369⟩,⟨Z1305,(R Z5036 u76 76),Z1305,Z1305⟩,⟨Z2144,Z6030,Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z658 79),Z4360,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1479,Z5189,Z1479,Z1479⟩,⟨Z2318,Z6402,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7498 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4800 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5505,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6909 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z7601,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7764,(R u65 Z70 65)⟩,⟨Z1167,(R Z4955 u76 76),Z1167,Z1167⟩,⟨(R u38 (R u36 Z2031 36) 38),Z5706,(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨(R u86 Z2788 86),Z7099,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R Z5055 u76 76),Z1369,Z1369⟩,⟨Z2170,Z6094,Z2170,Z2170⟩,⟨Z2961,(R Z7223 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z708,Z4540,Z708,Z708⟩,⟨Z1503,(R Z5266 u124 124),Z1503,Z1503⟩,⟨(R u38 Z2356 38),Z6466,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3210,(R Z7524 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z922,(R (R Z4825 u72 72) u90 90),Z922,Z922⟩,⟨Z1808,(R Z5528 u90 90),Z1808,Z1808⟩,⟨(R u49 Z2542 49),(R Z6957 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,Z7628,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100),Z3730,Z7817,(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100)⟩,⟨(R Z1204 u22 22),(R (R Z4976 u76 76) u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2064,Z5749,Z2064,Z2064⟩,⟨(R u127 Z2847 127),Z7119,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z503,(R Z4040 u72 72),Z503,Z503⟩,⟨Z1399,(R Z5108 u90 90),Z1399,Z1399⟩,⟨Z2230,(R (R Z6178 u82 82) u88 88),Z2230,Z2230⟩,⟨(R Z3016 u90 90),(R Z7253 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4733 u72 72) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u86 Z1540 86),Z5431,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2384,Z6562,Z2384,Z2384⟩,⟨Z3229,(R Z7546 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z965,(R Z4852 u72 72),Z965,Z965⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5569 u90 90),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2597 49),Z6994,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,Z7653,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u86 Z281 86),Z3773,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1289,(R Z4999 u76 76),Z1289,Z1289⟩,⟨Z2116,(R Z5852 u124 124),Z2116,Z2116⟩,⟨Z2886,Z7144,Z2886,Z2886⟩⟩,⟨⟨(R u44 Z569 44),(R Z4120 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1418,(R Z5146 u124 124),Z1418,Z1418⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6334,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u44 Z3087 44),(R Z7291 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4755 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1627,Z5459,Z1627,Z1627⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6698,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z7574,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4892 u72 72) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u38 Z1933 38),(R Z5606 u124 124),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u36 Z2664 36),Z7024,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3542,Z7694,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3555,Z7709,(R u1 Z12 1)⟩,⟨Z1038,(R Z4898 u72 72),Z1038,Z1038⟩,⟨(R u38 Z1938 38),Z5639,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2680,Z7036,Z2680,Z2680⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1294,(R Z5006 u76 76),Z1294,Z1294⟩,⟨Z2133,(R Z5862 u124 124),Z2133,Z2133⟩,⟨Z2899,Z7154,Z2899,Z2899⟩⟩,⟨⟨(R u15 Z622 15),Z4318,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5173,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u44 Z2258 44),(R Z6354 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3127 63),Z7355,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4764 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1645,Z5484,Z1645,Z1645⟩,⟨Z2495,Z6889,Z2495,Z2495⟩,⟨(R u127 Z3261 127),Z7584,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,Z7744,(R u1 Z40 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4918 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2006,(R Z5691 u124 124),Z2006,Z2006⟩,⟨(R u113 Z2743 113),(R Z7084 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3864,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1311,(R Z5043 u76 76),Z1311,Z1311⟩,⟨(R u44 Z2149 44),Z6054,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u49 Z2932 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z683,(R (R Z4413 u90 90) u124 124),Z683,Z683⟩,⟨Z1490,Z5211,Z1490,Z1490⟩,⟨Z2330,Z6422,Z2330,Z2330⟩,⟨Z3195,(R Z7509 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4809 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1758,(R Z5510 u90 90),Z1758,Z1758⟩,⟨(R u113 Z2527 113),Z6929,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),Z7608,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3672,Z7779,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1181,(R Z4962 u76 76),Z1181,Z1181⟩,⟨Z2039,Z5734,Z2039,Z2039⟩,⟨(R Z2800 u102 102),Z7107,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,⟨Z1382,Z5090,Z1382,Z1382⟩,⟨Z2181,Z6118,Z2181,Z2181⟩,⟨Z2984,(R Z7231 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z714,(R Z4548 u124 124),Z714,Z714⟩,⟨Z1512,(R Z5308 u124 124),Z1512,Z1512⟩,⟨(R u38 Z2363 38),Z6494,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3217,(R Z7532 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z940,(R Z4835 u72 72),Z940,Z940⟩,⟨(R Z1814 u100 100),(R Z5535 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2548 49),Z6972,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,Z7633,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3741,Z7831,(R u1 Z213 1)⟩,⟨Z1259,(R Z4984 u76 76),Z1259,Z1259⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5824,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2859,Z7126,Z2859,Z2859⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4064 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1404,Z5116,Z1404,Z1404⟩,⟨Z2241,(R Z6206 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R Z7262 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4740 u72 72) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1553,Z5440,Z1553,Z1553⟩,⟨(R Z2395 u102 102),Z6614,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3238 63),(R Z7554 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z971,(R (R Z4857 u72 72) u124 124),Z971,Z971⟩,⟨(R Z1920 u102 102),(R Z5577 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2621 113),Z7002,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,Z7669,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,Z7715,(R u65 Z21 65)⟩,⟨(R u86 Z1051 86),(R Z4902 u72 72),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z1942 38),(R Z5648 u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7042 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,(R (R Z5010 u76 76) u124 124),Z1298,Z1298⟩,⟨(R u44 Z2137 44),(R Z5866 u124 124),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2908 u88 88),Z7162,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z634 15),Z4338,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,Z5177,Z1464,Z1464⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6370 u88 88),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3152 127),Z7422,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4769 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1656 u88 88),Z5495,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2503 u108 108),Z6897,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3266 63),Z7589,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7750,(R u1 Z44 1)⟩,⟨Z1130,(R Z4924 u76 76),Z1130,Z1130⟩,⟨Z2013,Z5698,Z2013,Z2013⟩,⟨Z2753,(R Z7091 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z426 1),Z3874,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1350,(R Z5047 u76 76),Z1350,Z1350⟩,⟨Z2153,Z6070,Z2153,Z2153⟩,⟨(R u113 Z2946 113),(R Z7215 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z695,Z4438,Z695,Z695⟩,⟨Z1494,(R Z5232 u90 90),Z1494,Z1494⟩,⟨Z2345,Z6442,Z2345,Z2345⟩,⟨Z3199,(R Z7515 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4813 u72 72) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1762 u100 100),(R Z5518 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2531 113),(R Z6949 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,Z7614,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,Z7799,(R u65 Z128 65)⟩,⟨Z1190,(R (R Z4966 u76 76) u90 90),Z1190,Z1190⟩,⟨(R u38 (R u36 Z2043 36) 38),Z5739,(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨(R u63 Z2820 63),Z7111,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z478,(R Z3992 u72 72),Z478,Z478⟩,⟨Z1390,Z5098,Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z6138,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2991,(R Z7238 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z718,Z4646,Z718,Z718⟩,⟨(R Z1522 u22 22),(R Z5419 u90 90),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2367,Z6526,Z2367,Z2367⟩,⟨Z3222,(R Z7537 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z950,(R Z4842 u72 72),Z950,Z950⟩,⟨(R u36 Z1821 36),(R (R Z5540 u90 90) u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2568 113),Z6979,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,Z7643,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3760,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1277,(R (R Z4989 u76 76) u124 124),Z1277,Z1277⟩,⟨Z2107,(R Z5837 u124 124),Z2107,Z2107⟩,⟨Z2872,Z7130,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z531 15),(R Z4078 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,Z5127,Z1408,Z1408⟩,⟨(R u44 Z2246 44),(R Z6226 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3061 127),(R Z7270 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4746 u72 72) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5447,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6638,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7563 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z977,(R Z4883 u72 72),Z977,Z977⟩,⟨(R u38 Z1926 38),(R Z5583 u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2632 113),Z7013,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,Z7683,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7728,(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),(R Z4908 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z1946 38),(R Z5652 u124 124),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2707 49),(R Z7050 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1302,(R Z5032 u76 76),Z1302,Z1302⟩,⟨Z2141,(R Z5872 u124 124),Z2141,Z2141⟩,⟨Z2912,Z7171,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z648 79),Z4354,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1470,Z5186,Z1470,Z1470⟩,⟨Z2303,(R Z6390 u88 88),Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R Z7490 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4782 u72 72) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5500,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),Z7594,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3618,Z7755,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1153,(R (R Z4952 u76 76) u90 90),Z1153,Z1153⟩,⟨Z2028,(R Z5703 u124 124),Z2028,Z2028⟩,⟨(R Z2775 u22 22),Z7096,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5052 u76 76) u124 124),Z1363,Z1363⟩,⟨Z2167,Z6089,Z2167,Z2167⟩,⟨(R u113 Z2955 113),(R Z7219 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z705,Z4498,Z705,Z705⟩,⟨Z1499,(R Z5256 u124 124),Z1499,Z1499⟩,⟨Z2351,Z6450,Z2351,Z2351⟩,⟨Z3203,(R Z7521 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z888,(R (R Z4822 u72 72) u90 90),Z888,Z888⟩,⟨(R u36 Z1771 36),(R Z5525 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2537 113),(R Z6953 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7620,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100),Z3697,Z7813,(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100)⟩,⟨Z1200,(R (R Z4972 u76 76) u90 90),Z1200,Z1200⟩,⟨(R u36 Z2048 36),Z5744,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2840 127),Z7116,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z484,(R Z4034 u72 72),Z484,Z484⟩,⟨Z1395,(R Z5102 u90 90),Z1395,Z1395⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7248 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z722,(R Z4714 u124 124),Z722,Z722⟩,⟨(R u86 Z1534 86),(R Z5428 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2378,Z6546,Z2378,Z2378⟩,⟨Z3226,(R Z7542 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z961,(R (R Z4847 u72 72) u124 124),Z961,Z961⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5566 u90 90),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2573 113),Z6991,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z7648,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),Z3764,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1285 u90 90),(R Z4995 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2112,(R Z5848 u124 124),Z2112,Z2112⟩,⟨Z2883,Z7135,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z556 79),(R Z4110 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,Z5141,Z1412,Z1412⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6306,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u44 Z3083 44),(R Z7287 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4750 u72 72) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5453,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6670,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z7567,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z985,(R Z4888 u72 72),Z985,Z985⟩,⟨(R u38 Z1930 38),Z5594,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2636 113),Z7019,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,Z7690,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,Z7734,(R u65 Z29 65)⟩,⟨(R u86 Z1112 86),(R Z4914 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1999,Z5662,Z1999,Z1999⟩,⟨(R u113 Z2732 113),Z7067,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3855,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1306,(R Z5038 u76 76),Z1306,Z1306⟩,⟨Z2145,(R Z6034 u82 82),Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R (R Z7203 u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4362 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,(R Z5190 u124 124),Z1480,Z1480⟩,⟨Z2319,Z6406,Z2319,Z2319⟩,⟨Z3175,(R Z7500 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z794 79),(R Z4801 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6910 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z7602,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7765,Z88⟩,⟨(R Z1176 u88 88),(R Z4958 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2032 38),(R Z5707 u124 124),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2790,Z7100,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5056 u76 76) u124 124),Z1370,Z1370⟩,⟨Z2171,Z6098,Z2171,Z2171⟩,⟨Z2965,(R Z7224 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z709,Z4542,Z709,Z709⟩,⟨Z1504,Z5267,Z1504,Z1504⟩,⟨(R u38 Z2357 38),Z6470,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3211,(R Z7527 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z934,(R Z4827 u72 72),Z934,Z934⟩,⟨Z1809,(R Z5529 u90 90),Z1809,Z1809⟩,⟨(R u49 Z2543 49),(R Z6958 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,Z7629,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100),Z3733,Z7820,(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100)⟩,⟨Z1235,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1235,Z1235⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5750 u124 124),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),Z7120,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4042 u72 72) u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1400,(R Z5111 u90 90),Z1400,Z1400⟩,⟨(R Z2236 u108 108),(R Z6186 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7254 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4736 u72 72) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u86 Z1541 86),Z5432,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2386,Z6566,Z2386,Z2386⟩,⟨(R u63 Z3232 63),(R Z7548 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z966,(R Z4853 u72 72),Z966,Z966⟩,⟨Z1871,(R (R Z5570 u90 90) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2598 49),Z6997,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,Z7657,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3774,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1290,(R (R Z5000 u76 76) u124 124),Z1290,Z1290⟩,⟨Z2121,Z5857,Z2121,Z2121⟩,⟨Z2888,Z7148,Z2888,Z2888⟩⟩,⟨⟨(R u44 Z581 44),Z4130,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1420,Z5147,Z1420,Z1420⟩,⟨(R u44 Z2254 44),Z6338,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3091 44),(R Z7292 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4756 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,Z5460,Z1629,Z1629⟩,⟨Z2454,Z6702,Z2454,Z2454⟩,⟨(R u127 Z3256 127),Z7575,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4894 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u38 Z1934 38),Z5607,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2665,Z7031,Z2665,Z2665⟩,⟨Z3543,Z7695,Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26925 ok26925)
