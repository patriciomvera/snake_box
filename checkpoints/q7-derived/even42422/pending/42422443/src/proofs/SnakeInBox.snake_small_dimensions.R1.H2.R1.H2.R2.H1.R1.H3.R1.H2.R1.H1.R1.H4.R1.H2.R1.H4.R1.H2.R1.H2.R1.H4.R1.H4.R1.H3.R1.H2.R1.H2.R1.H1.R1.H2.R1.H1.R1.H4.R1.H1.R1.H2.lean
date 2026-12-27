import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s35309 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 8117450179329202356244) (lf 90117)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 1080969471201902644) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175145129) (lf 860290894866645042) (lf 16175145129) (lf 16175145129))) (node (node (lf 9731940485) (lf 3506545) (lf 828760191729549360) (lf 9731940485)) (node (lf 62125695688721) (lf 1080966172666970136) (lf 62125695688721) (lf 62125695688721)) (node (lf 63228026183699) (lf 8043744303011894837332) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662515) (lf 945870277333106768) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 89620667432988) (lf 9003002001051137835064) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 7600923335263932383260) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 860280996711710732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 101166210285606) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414155484147122316) (lf 702640708586242064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 8855419032465845207080) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 105015977410596) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 114362765934666) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3227975) (lf 101158828245028) (lf 1089541)) (node (lf 10920724719606218145828) (lf 756690501989793816) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13624713357) (lf 1135026961187029044) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441600868458) (lf 1004418177973239864) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11745239183) (lf 3506557) (lf 891820483057057840) (lf 11745239183)) (node (lf 133603213631667) (lf 981902372551442456) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 1135039055815114848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676543674628493180980) (lf 1098999268176199772) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642899) (lf 95668451147822) (lf 8560280153176907939914) (lf 14429642899)) (node (lf 35737953443865) (lf 8855419025868775440412) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398278219) (lf 990896930777956364) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 13556596784) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269903) (lf 6862891436130552741904) (lf 1269903) (lf 1269903)) (node (lf 141300197728441) (lf 7084387489496965791790) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 134153237332004) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 666609713886167052) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3293523) (lf 909828284765110308) (lf 11208417415)) (node (lf 12550758539) (lf 954855485616750616) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929432590) (lf 8855301948771138011194) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 1004413780731969604) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 89619861766160) (lf 1098999263142838320) (lf 114908697059469)) (node (lf 64324987412501) (lf 7895963154052764991516) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820693) (lf 12819300408) (lf 6241820693) (lf 6241820693)) (node (lf 2023639) (lf 9396125708) (lf 2023639) (lf 2023639))) (node (node (lf 14698127515) (lf 1080963977066709046) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 819747494782468136) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956382669815962) (lf 860288693830090772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 134152364916786) (lf 974959) (lf 974959))) (node (node (lf 6509830169) (lf 8855193839290336739344) (lf 6509830169) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 8043735274921919152174) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 1004410480452206634) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 801722100888141844) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7453250302387237781643) (lf 3539297) (lf 114356457701412) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 102258474123288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965263) (lf 9298113881832055013440) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541480) (lf 936857580520210502) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013756563) (lf 105564055535640) (lf 9002947954557074407474) (lf 12013756563)) (node (lf 31339772698647) (lf 864776894657495068) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 14764728412) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999134904) (lf 9932996628) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 85837127663781805736230924) (lf 113260637192270) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 837761896110571560) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 990873288258060308) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 120958896275516) (lf 1958079) (lf 1958079))) (node (node (lf 29139809902597) (lf 963849490866274320) (lf 29139809902597) (lf 29139809902597)) (node (lf 1035945575395639430) (lf 963870381587218484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 122608834625584) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 6789203541226405904404) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 8560226080294565445652) (lf 155659)) (node (lf 8486322021408760414342) (lf 9298086833846011674640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 1080977167783411764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 1004410480989077554) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246853) (lf 3277173) (lf 990889780730806320) (lf 10537246853)) (node (lf 62126769446929) (lf 963875879145439256) (lf 62126769446929) (lf 62126769446929)) (node (lf 102158438020455122562727954) (lf 981901273442500692) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 1099000918584492112) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 92369915904040) (lf 8560226102284798001212) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 864776896805077020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 860288693293219852) (lf 6510272597) (lf 6510272597)) (node (lf 70926889558125) (lf 114360350015526) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221207) (lf 819734300642705424) (lf 221207) (lf 221207)) (node (lf 516143) (lf 9298239969427482083368) (lf 516143) (lf 516143)) (node (lf 843877) (lf 122608834625572) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 115462680232016) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 114354578391076) (lf 2483200005)) (node (lf 127555698237606) (lf 864776894657298456) (lf 127555698237606) (lf 127555698237606)) (node (lf 14832771213) (lf 7822284278442500816950) (lf 14832771213) (lf 14832771213)) (node (lf 7584211051) (lf 909830485197799484) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3408255) (lf 1044942872669356080) (lf 11745222791)) (node (lf 1089971177395601554) (lf 119853210615832) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 9396019212) (lf 6241820755) (lf 6241820755)) (node (lf 139104664576213) (lf 81373255860236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870385950048390) (lf 100059182432291) (lf 9003002014245277368400) (lf 963870385950048390)) (node (lf 12953526441) (lf 9298239962830412316700) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357895706) (lf 76973062479884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975676) (lf 884784) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564823) (lf 702640713149677584) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151776) (lf 837765194645454894) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990891) (lf 1004403883113906214) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 828739301008506892) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3490139) (lf 101162317971492) (lf 1138699)) (node (lf 12684976269) (lf 1134999473395925016) (lf 12684976269) (lf 12684976269)) (node (lf 131405666967751) (lf 963872581281824826) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 945863680263340100) (lf 1974385) (lf 1974385))) (node (node (lf 936836693155233932) (lf 927831143100301328) (lf 6936804531906789441586) (lf 936836693155233932)) (node (lf 31339638464533) (lf 9297915703657241051164) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045637) (lf 13154115652) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 93468420816916) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 954865386523361338) (lf 14698111115) (lf 14698111115)) (node (lf 138001260044443) (lf 963862685005807656) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 882786897200971796) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 111063023042616) (lf 2105591) (lf 2105591))) (node (node (lf 10805813393) (lf 7084333429808762830864) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 963865984212058158) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 990896932791222314) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 936830091722522644) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1206973497100812292) (lf 3211625) (lf 134148204101668) (lf 1206973497100812292)) (node (lf 131403384971431) (lf 119852807651352) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 9298140903429819285568) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663492304) (lf 1044943972181205062) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1220629) (lf 117658683621400) (lf 8117414170323392626744) (lf 1220629)) (node (lf 65424633258023) (lf 981870486713958428) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098995421161226388) (lf 15571083368) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 11945787428) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 116559172075604) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 864783493874843688) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766813) (lf 105013293449236) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 108864805060676) (lf 8658067521) (lf 8658067521))) (node (node (lf 88255274414891845003001860) (lf 7084369458605781860368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047012421) (lf 864793387331960884) (lf 7047012421) (lf 7047012421)) (node (lf 16577781927) (lf 122609505796144) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 9002812830075578630164) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 9002956945263654748180) (lf 1204357)) (node (lf 31338833174565) (lf 9298113855443775946768) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772377291) (lf 116554675683380) (lf 15772377291) (lf 15772377291)) (node (lf 16846250187) (lf 1004418177570586674) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3309943) (lf 990893079265738800) (lf 1171471)) (node (lf 32439150206995) (lf 1135012667535654936) (lf 32439150206995) (lf 32439150206995)) (node (lf 118211795902611) (lf 1135023662652194900) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329415253) (lf 115455969452114) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 116558702747780) (lf 963862690173468712) (lf 9003002003250161090620) (lf 116558702747780)) (node (lf 31339772813353) (lf 927827291588378652) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272537) (lf 1004410478438940684) (lf 6510272537) (lf 6510272537)) (node (lf 68726792364093) (lf 134151559610406) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778255) (lf 963849490866044944) (lf 778255) (lf 778255)) (node (lf 1564847) (lf 963865983540690990) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 114355585286180) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 134154378182736) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 828760191729549348) (lf 13221601413)) (node (lf 32438747488267) (lf 85768349646872) (lf 32438747488267) (lf 32438747488267)) (node (lf 114362766885004) (lf 7896161326730020814902) (lf 114362766885004) (lf 114362766885004)) (node (lf 7449927727) (lf 990895278490615868) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 10939293748) (lf 990902974870536240) (lf 1187857)) (node (lf 31339638579237) (lf 138546787385368) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995625029) (lf 14966489108) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 97865930522636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946378259) (lf 113260637044788) (lf 1044956067077619804) (lf 1946378259)) (node (lf 32439015923739) (lf 7084333443002902364200) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139083) (lf 81370236092436) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609204125884) (lf 107764085456946) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8191210140627507527822) (lf 756683905725431824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 7896071250339426730030) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 122606687453222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 846753699786522636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033517067) (lf 3293533) (lf 1098981670956531748) (lf 5033517067)) (node (lf 12617859212) (lf 927837185984806936) (lf 12617859212) (lf 12617859212)) (node (lf 131405532684431) (lf 9298239979323086733370) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 1044942872669577284) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 89619862126608) (lf 8117396152626348228658) (lf 5570207763)) (node (lf 64325524299813) (lf 7822203199355556839452) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206611) (lf 14966898758) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577896633) (lf 103364025614356) (lf 16577896633) (lf 16577896633))) (node (node (lf 33537319477269) (lf 1135009371618508858) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 6863008542915004121128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057749) (lf 909832138022010900) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 127555697705016) (lf 2056439) (lf 2056439))) (node (node (lf 1335331) (lf 8043564121643404345360) (lf 1335331) (lf 1335331)) (node (lf 5302181895) (lf 9298140893534214635566) (lf 5302181895) (lf 5302181895)) (node (lf 7047274567) (lf 122607492284464) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 828743699055116308) (lf 3424553) (lf 3424553)))) (node (node (node (lf 86321394720907) (lf 3309933) (lf 936839987327270950) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 864791188308672536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192721) (lf 8043735292514105196622) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 945866978798223434) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496389) (lf 138549404860440) (lf 8117450199120411656248) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 7084369465202851627036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151175) (lf 16376127604) (lf 5839151175) (lf 5839151175)) (node (lf 16980599027) (lf 13288128548) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719763613) (lf 1080981569252753494) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472891) (lf 8855364989270316662824) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353181) (lf 1099000914557960212) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 13154222148) (lf 2105597) (lf 2105597))) (node (node (lf 56628540203047) (lf 7822257235954015617040) (lf 56628540203047) (lf 56628540203047)) (node (lf 663621) (lf 981886979388424244) (lf 663621) (lf 663621)) (node (lf 7584161833) (lf 127556167467056) (lf 7584161833) (lf 7584161833)) (node (lf 3359031) (lf 7748461254658811691028) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 801731996492808228) (lf 1335431)) (node (lf 31339370061861) (lf 9298140877041540218896) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027415749) (lf 1080981565829988404) (lf 14027415749) (lf 14027415749)) (node (lf 68727060930667) (lf 1098983324385181746) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3375485) (lf 990895278289027120) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 981901273039798296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 1135024762163822678) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936101522781798484) (lf 1044956072647655516) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 95661001654307) (lf 9002956971651933814852) (lf 3691192343)) (node (lf 31339772715033) (lf 8855392004271011168284) (lf 31339772715033) (lf 31339772715033)) (node (lf 696345) (lf 936825694683004940) (lf 696345) (lf 696345)) (node (lf 139105067245789) (lf 12348489776) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319055) (lf 1134986279256260624) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 1135002771930906670) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 120952655151140) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 15570141288) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 990889780730806308) (lf 4764917767)) (node (lf 10994736881380117200906) (lf 92362466721816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 1080963973644025910) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389090457605750796) (lf 138549404860483) (lf 990907372917112880) (lf 10035389090457605750796)) (node (lf 33538661834773) (lf 6715371533333206204444) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 12819152934) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 138549404860468) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 8043564134837543878696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 122605479002132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 115460666966066) (lf 1056863) (lf 1056863))) (node (node (lf 4362346525) (lf 7600815242275805528080) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1004400584847409194) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 7674674273965792755724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11476787339) (lf 3408225) (lf 936857579513495588) (lf 11476787339)) (node (lf 26941189316623) (lf 95663954444312) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 7896161332227578953792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 1098986074036666436) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013707411) (lf 95668450738200) (lf 9002857882564526833714) (lf 12013707411)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 13959422032) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443580601) (lf 114359142055956) (lf 16443580601) (lf 16443580601))) (node (node (lf 51131384569869) (lf 105564055797824) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 9297978760649094119464) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441861204) (lf 945860935041040404) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023663) (lf 108864268189756) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 819734300642934800) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 837769590141796404) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 122608163455024) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 990873288056373268) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10537246859) (lf 3408241) (lf 936842186350526506) (lf 10537246859)) (node (lf 26941189333009) (lf 1080963973643681816) (lf 26941189333009) (lf 26941189333009)) (node (lf 16174948497) (lf 981897974907617358) (lf 16174948497) (lf 16174948497)) (node (lf 7718199347) (lf 1044946171204460618) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801155093) (lf 837759151358033948) (lf 9002947957855609290808) (lf 46732801155093)) (node (lf 101717107859607) (lf 7896044218846057807900) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 105012755988492) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846315739) (lf 884772) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730829) (lf 1135026963804553306) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559197) (lf 9298113868637915480104) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 12818186276) (lf 778331) (lf 778331)) (node (lf 2105537) (lf 120959567364166) (lf 2105537) (lf 2105537))) (node (node (lf 96218610196615) (lf 7896071233846752313360) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477237857751449668) (lf 954868679756480564) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 15638257833) (lf 134153237332016) (lf 15638257833) (lf 15638257833)) (node (lf 3359035) (lf 7674692292762348781588) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 9002893894868871446548) (lf 155653)) (node (lf 6715398561535624495238) (lf 7822347307946563190800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 1135012667535654964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1080992019110461608) (lf 1004406082942500914) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537279629) (lf 3539313) (lf 882803388063301680) (lf 10537279629)) (node (lf 35737416572945) (lf 1135009369000722456) (lf 35737416572945) (lf 35737416572945)) (node (lf 102158438020456222141603906) (lf 963886874932985940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 990906273606893648) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 1080953531236483100) (lf 7674728343549600366652) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 7822284264148849655836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 105012756086796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 103365233573926) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615890572) (lf 756683904919994384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 532543) (lf 9298140890235679752232) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 107764957872164) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 127556905664586) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 103358119936036) (lf 1409392645)) (node (lf 10920940896786848227366) (lf 783712100156669976) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14832722061) (lf 131948912312372) (lf 14832722061) (lf 14832722061)) (node (lf 1639378441399517284) (lf 882810542942093372) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13892722831) (lf 3539325) (lf 936856480001851440) (lf 13892722831)) (node (lf 133603213598867) (lf 117654187327512) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 105013293342740) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936101521842143284) (lf 1099005865245966440) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12282159239) (lf 95663954616366) (lf 8117513262709334491216) (lf 12282159239)) (node (lf 106115288719529) (lf 9298140883638609985564) (lf 106115288719529) (lf 106115288719529)) (node (lf 67626206978123) (lf 990868890211549196) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224522429) (lf 13959299120) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 869299194305118368) (lf 7822257252446690033710) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 134155384815652) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 6789068428839538032652) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3293529) (lf 936849882931986468) (lf 13355901063)) (node (lf 15772115115) (lf 963862685005709336) (lf 15772115115) (lf 15772115115)) (node (lf 114912858300615) (lf 9298023806540972556346) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 936856481008582724) (lf 16040911023) (lf 16040911023))) (node (node (lf 114909770817677) (lf 819744752043212816) (lf 127550597431344) (lf 114909770817677)) (node (lf 33538930286629) (lf 8043537106642709839900) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852433477) (lf 12348809272) (lf 7852433477) (lf 7852433477)) (node (lf 2023607) (lf 134149814779916) (lf 2023607) (lf 2023607))) (node (node (lf 12550627475) (lf 1135007172595253302) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 837761893560385576) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 828743701672427540) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 103366441533496) (lf 909407) (lf 909407))) (node (node (lf 4362346513) (lf 9297915697060171284496) (lf 4362346513) (lf 4362346513)) (node (lf 15369674949) (lf 954858784957300782) (lf 15369674949) (lf 15369674949)) (node (lf 7852564517) (lf 891817740988891178) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 828743699055018004) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155085) (lf 3162467) (lf 1098992666072973348) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 105557411659800) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465169) (lf 963875879816708160) (lf 5436465169) (lf 5436465169)) (node (lf 132507124957392) (lf 1004417079401119814) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14161240211) (lf 105557613084696) (lf 9003001997752602951730) (lf 14161240211)) (node (lf 65424767508519) (lf 927827290380206108) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 14967079004) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135256306679992) (lf 134150351650836) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 86322065875085) (lf 113262784675918) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977629) (lf 8855274917277769089064) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733455517) (lf 1004423673115541524) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445859000902036996286) (lf 127555966140476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10773132748219717271556) (lf 79171280076816) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466157489704943750) (lf 100062001020980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 111063492804656) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 6936777493816350752788) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 936830093601931284) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 7896161305839299887120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 1135020364117164084) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 1004411580500721714) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3309941) (lf 1098976173398310960) (lf 10537246853)) (node (lf 11216124835161333678120) (lf 981890277923356696) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 102158438020456222074355730) (lf 8855419056655101018196) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 990907379560972370) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747794) (lf 819747502097350696) (lf 936852083834486844) (lf 116558702747794)) (node (lf 9076653868811560468630) (lf 8855301932278463594524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712789) (lf 860290892316508172) (lf 712789) (lf 712789)) (node (lf 68727329366109) (lf 120957419880486) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 837748699420622864) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 837765192095268910) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 111063492804644) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 120960238452816) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 120952453464100) (lf 4630683653)) (node (lf 15570641062) (lf 954848888546885656) (lf 15570641062) (lf 15570641062)) (node (lf 14832672909) (lf 864791190456238134) (lf 14832672909) (lf 14832672909)) (node (lf 7584211047) (lf 936852082962071612) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3473791) (lf 1098986069003108400) (lf 13892706439)) (node (lf 1089973376418857106) (lf 1080983764853276696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933445) (lf 14966423564) (lf 5704933445) (lf 5704933445)) (node (lf 16980549861) (lf 9395535884) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 100060054863924) (lf 9003056057440805912656) (lf 3825410069)) (node (lf 105565532897448) (lf 783718697629237288) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825607806998102042) (lf 1098983321835044876) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513900345000124) (lf 16375513136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826967) (lf 8855139796094808195088) (lf 1826967) (lf 1826967)) (node (lf 1153027620231119008) (lf 8855274920576303972398) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 1004410480183771174) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 1098955282677268492) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885787659) (lf 3178845) (lf 1098979471933243428) (lf 2885787659)) (node (lf 12617859212) (lf 95661001654296) (lf 12617859212) (lf 12617859212)) (node (lf 114912858267791) (lf 981886979791339578) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 1004418178778546244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114359947894926) (lf 954852740864573456) (lf 7231952437086679138354) (lf 114359947894926)) (node (lf 64325255864357) (lf 783712100559470620) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 14966882372) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 9932505108) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 981886984287633466) (lf 14698373275) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 92365419610152) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605909) (lf 1004410478975811604) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 114361557975096) (lf 2105583) (lf 2105583))) (node (node (lf 12953329821) (lf 7600842263873569800208) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 8855401021365870575662) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 990885382885965866) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 1098959680723779604) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1206980094371930122) (lf 3178861) (lf 801731996492890150) (lf 1206980094371930122)) (node (lf 131403384971407) (lf 6442876952) (lf 131403384971407) (lf 131403384971407)) (node (lf 7584096337) (lf 1080969471202164800) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 122608834936902) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 117660831105048) (lf 9002857885863061717048) (lf 15944596496403)) (node (lf 65424633159703) (lf 85768349843484) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1564780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615707) (lf 12348489764) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 1080980469741125716) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658900736126696767540) (lf 8855301938875533361192) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16980353237) (lf 81371108990996) (lf 16980353237) (lf 16980353237)) (node (lf 8657969249) (lf 114362363281476) (lf 8657969249) (lf 8657969249))) (node (node (lf 10773348927598900822020) (lf 7822239221555506102288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 663623) (lf 927843783054671924) (lf 663623) (lf 663623)) (node (lf 15503777959) (lf 115461539381296) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 6936804515414115024916) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 9003001981259928535060) (lf 1335429)) (node (lf 57727112241189) (lf 963849491537641488) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504331) (lf 1080980466318344244) (lf 14698504331) (lf 14698504331)) (node (lf 16846250155) (lf 990889780932476978) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973579) (lf 3449251) (lf 1098979471933243440) (lf 1140973579)) (node (lf 63225878454323) (lf 954876376337989656) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361361107) (lf 981902372954128470) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329415221) (lf 122609640243282) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 92369916264488) (lf 1044938474891575356) (lf 1237015)) (node (lf 31339772813337) (lf 7896161312436369653788) (lf 31339772813337) (lf 31339772813337)) (node (lf 712729) (lf 1004411577950584844) (lf 712729) (lf 712729)) (node (lf 114852675792889672658419772) (lf 101166478721066) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614215221262) (lf 981863889643962384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 981880382318608430) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 115461539381284) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 134154512400466) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 846774590507466788) (lf 13221666949)) (node (lf 58827831894059) (lf 1080949679992307736) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960239353996) (lf 954863183003811894) (lf 120960239353996) (lf 120960239353996)) (node (lf 7449731119) (lf 105015977803836) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854093) (lf 102265520676922) (lf 1044946171204288560) (lf 26939175854093)) (node (lf 31339638579221) (lf 1135039055815114776) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045651) (lf 1564708) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513980628) (lf 101164465455116) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959660571) (lf 119857706909748) (lf 1099005860212736104) (lf 3959660571)) (node (lf 67623924949035) (lf 7600842277067709333544) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 122605478903828) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 108863597101106) (lf 1056891) (lf 1056891))) (node (node (lf 1318945) (lf 6715371526736136437776) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 8043645202929371578414) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1099000915765919782) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 990868890009862156) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597722763) (lf 3342685) (lf 891820483057057828) (lf 9597722763)) (node (lf 1540236) (lf 954858784151683096) (lf 1540236) (lf 1540236)) (node (lf 8781650092566125297862) (lf 7822347334334842257472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184976) (lf 107764958199876) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570453523) (lf 1080953530431176720) (lf 9002839868166017318962) (lf 5570453523)) (node (lf 64325524299797) (lf 7895990175650529263644) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785941) (lf 13556768842) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577798329) (lf 107762072190996) (lf 16577798329) (lf 16577798329))) (node (node (lf 33537050976269) (lf 927847087293972544) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 7084369471799921393704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 909808494965243924) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 12348915768) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 783705506442493968) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 1080959575597514798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 105015708942384) (lf 7047274535) (lf 7047274535)) (node (lf 3506473) (lf 846758097833033748) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9731940491) (lf 3342701) (lf 1098969576328527910) (lf 9731940491)) (node (lf 1071961176664227982) (lf 954863182198259736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078771728) (lf 954876377143345230) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986896979) (lf 1004418179181199434) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004497941) (lf 756694358065217564) (lf 9002893914660080746552) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 7822239228152575868956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667591) (lf 16375513183) (lf 7986667591) (lf 7986667591)) (node (lf 16980599019) (lf 13959299108) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386137229) (lf 119857706958938) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107357) (lf 7896161319033439420456) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763703452) (lf 122606686879780) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050865) (lf 134153572876356) (lf 17249050865) (lf 17249050865))) (node (node (lf 88859811120685952419553314) (lf 8855274904083629555728) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047094341) (lf 102261024309300) (lf 7047094341) (lf 7047094341)) (node (lf 13282160193960349040680) (lf 127550328922160) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 8117396136133673811988) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 936839987327189028) (lf 1204363)) (node (lf 57727649128485) (lf 1080943082923098128) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832771275) (lf 1135024762163740724) (lf 14832771275) (lf 14832771275)) (node (lf 68727060930661) (lf 1099000916571226162) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3391869) (lf 1044938474622779440) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 116554675683352) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 1080983764853325914) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101522781798452) (lf 1044956066809110620) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838675991) (lf 95662008336430) (lf 9003002007648207601732) (lf 5838675991)) (node (lf 35737953542185) (lf 9298113862040845713436) (lf 35737953542185) (lf 35737953542185)) (node (lf 794649) (lf 1004417075508805644) (lf 794649) (lf 794649)) (node (lf 139105067245757) (lf 12616958000) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564833) (lf 6198808649475800924176) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288176160) (lf 7084369475098456277038) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990885) (lf 127556167467044) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 134155988795496) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 1098976173398310948) (lf 4765048839)) (node (lf 12550791339) (lf 819747494782369816) (lf 12550791339) (lf 12550791339)) (node (lf 44535523139655) (lf 7822284280641524072506) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849072140) (lf 89619861536784) (lf 1098993765584617520) (lf 82209907429036952849072140)) (node (lf 64325524299827) (lf 6862945485923151052828) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 14966636582) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798700558169410289718) (lf 114358605185036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 783718700582027304) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 860285395295158292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 120958225186866) (lf 1007735) (lf 1007735))) (node (node (lf 6509830173) (lf 7822176171160722800656) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 7822347324439237607470) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 860290894329774122) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 8117396131735627300876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476885643) (lf 3473761) (lf 936859778536783908) (lf 11476885643)) (node (lf 61026184060967) (lf 1080959575597105176) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092016033906830) (lf 8043735284817523802176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279994892218925104) (lf 1099000917779185732) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161191059) (lf 10939170840) (lf 9002893911361545863218) (lf 14161191059)) (node (lf 31339772796967) (lf 9297942725255005323292) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 14966980688) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248886969) (lf 115458653700116) (lf 17248886969) (lf 17248886969))) (node (node (lf 85835946946058649289785356) (lf 1080969474624847936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 7084387486198430908456) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839366271999406669852) (lf 945837291984273428) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023647) (lf 111063291478076) (lf 2023647) (lf 2023647))) (node (node (lf 1368227) (lf 864770297587728400) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 864791188308672564) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 107764957872176) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 1044916484390125588) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1155211) (lf 3441009) (lf 1044928579018031146) (lf 1155211)) (node (lf 62125695688745) (lf 864793387331960856) (lf 62125695688745) (lf 62125695688745)) (node (lf 131955422773392) (lf 1080977167783559246) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577896691) (lf 122609103372362) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465157) (lf 864780749122306076) (lf 9002956965054864048184) (lf 29139004465157)) (node (lf 135802102669479) (lf 837755299040804892) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 76972189581324) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 16375513124) (lf 16846315707) (lf 16846315707))) (node (node (lf 6936696433977169445004) (lf 131952334995552) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980123837) (lf 963862685677174824) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 14965669924) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 127556637229126) (lf 17248952513) (lf 17248952513))) (node (node (lf 127005338443943) (lf 8043645186436697161744) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 963875879145439284) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 134155384815664) (lf 16175145189) (lf 16175145189)) (node (lf 3391803) (lf 9002857866071852417044) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 7674755343157132083220) (lf 90119)) (node (lf 8486322024707362447522) (lf 927820694518611984) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328513094792527882) (lf 954876376337989684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 882810542271004722) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3178869) (lf 909824986230177840) (lf 10537279629)) (node (lf 62126769446953) (lf 927847081589604376) (lf 62126769446953) (lf 62126769446953)) (node (lf 102157552558725185994768402) (lf 8855401042256591503444) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 114356457824336) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 1134996726765027356) (lf 9002893916859104002108) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 7896071240443822080028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 122604942131212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 107763280150566) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 783705503086870544) (lf 270351) (lf 270351)) (node (lf 516155) (lf 1080956277062631464) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 107758515421220) (lf 6510321745) (lf 6510321745)) (node (lf 3293443) (lf 13556875338) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 107756703318052) (lf 2483134469)) (node (lf 128105521160359) (lf 85765396856856) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832771269) (lf 138546787385396) (lf 14832771269) (lf 14832771269)) (node (lf 1639378441600868452) (lf 882808887433527356) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745222795) (lf 3359103) (lf 945863679390810160) (lf 11745222795)) (node (lf 837769598262853778) (lf 1080981565829988376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 107764958093380) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 134153237332076) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642887) (lf 1080959575597105187) (lf 9002956978249003581520) (lf 14429642887)) (node (lf 12953526455) (lf 1080949679992864796) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 1044940126306500620) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664395965) (lf 14764703792) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826971) (lf 7822122127965194256400) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151800) (lf 7896044228741662457902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 122606686961702) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 7231790286609372577804) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 945857082320945188) (lf 13356032135)) (node (lf 15771984011) (lf 92365419511832) (lf 15771984011) (lf 15771984011)) (node (lf 131405666967755) (lf 954865382027067450) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 1004417079266902084) (lf 16040714415) (lf 16040714415))) (node (node (lf 87970662170764) (lf 837759150552727568) (lf 1099005860212703280) (lf 87970662170764)) (node (lf 33538930286613) (lf 756690505747988508) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704818709) (lf 14966784056) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 9932406804) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 864783491727261736) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 860290892853379092) (lf 53332555817045) (lf 53332555817045)) (node (lf 115457138689183988937637950) (lf 107764488110136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830161) (lf 783705503489703952) (lf 6509830161) (lf 6509830161)) (node (lf 14295801989) (lf 8855392014166615818286) (lf 14295801989) (lf 14295801989)) (node (lf 6778560549) (lf 1004411579963850794) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 846758097832935444) (lf 3260709) (lf 3260709)))) (node (node (node (lf 15944059559947) (lf 3309923) (lf 1044956066809085988) (lf 15944059559947)) (node (lf 91277957943849737030778894) (lf 116553870114840) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 8855401031261475225664) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541456) (lf 1004418178912763974) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161436819) (lf 116559171977240) (lf 7231970454783723536440) (lf 14161436819)) (node (lf 65424767508503) (lf 954848888547082268) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 15570821224) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753999036600) (lf 11140382756) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 103914386186389) (lf 1080977171206242382) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 7822284270745919422504) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353243) (lf 1044940126843371540) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 12617351228) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773348927599102173218) (lf 1080943082922737680) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5436399685) (lf 1080963973643681844) (lf 5436399685) (lf 5436399685)) (node (lf 16040911015) (lf 122609103093808) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 7231925398996240449556) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 9002947938064399990804) (lf 1106053)) (node (lf 1384489) (lf 954842292282884112) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 963886874261880884) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1004413779524010034) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155205) (lf 3342709) (lf 846777889042399280) (lf 1155205)) (node (lf 1466419) (lf 105559559241752) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 9298140914424935563348) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 990907373118521426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 837761900606865448) (lf 9002947960054632546364) (lf 116558232961156)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 882810539720867852) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366077) (lf 127554489745446) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778267) (lf 864770297587499024) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 864786790262145070) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 111057050353700) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 127557308317776) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 127550328537124) (lf 4630814725)) (node (lf 15570763945) (lf 963856087935844376) (lf 15570763945) (lf 15570763945)) (node (lf 120960239354052) (lf 8855301946572114755638) (lf 120960239354052) (lf 120960239354052)) (node (lf 7584211023) (lf 945860937725395004) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3506559) (lf 936857579513495600) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1135026961187029016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433491) (lf 12819005460) (lf 7852433491) (lf 7852433491)) (node (lf 16980549845) (lf 91268860657676) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825475609) (lf 102265520603188) (lf 1098992666073202768) (lf 3825475609)) (node (lf 1531963) (lf 6715398561528040243240) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 1099000914021089292) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 101167015591986) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564815) (lf 9297861653864642740240) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 9297996778346138517550) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3440925) (lf 801717702841729036) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033271307) (lf 3244381) (lf 936852081955274788) (lf 5033271307)) (node (lf 1540266) (lf 837765192095219736) (lf 1540266) (lf 1540266)) (node (lf 131405532717255) (lf 1080966172667281466) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 990899682979577924) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114359947894924) (lf 963859940119330832) (lf 7674674294856513683506) (lf 114359947894924)) (node (lf 64325255864341) (lf 6862972507520915324956) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045589) (lf 13289119814) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 97866467393556) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 102265520914490) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 1080956277062271016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 891794096455729172) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 115461069619256) (lf 2105567) (lf 2105567))) (node (node (lf 12953329809) (lf 7822203192758487072784) (lf 12953329809) (lf 12953329809)) (node (lf 5839118407) (lf 9298122879135705120814) (lf 5839118407) (lf 5839118407)) (node (lf 134155989721284) (lf 1099000916034355242) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211559) (lf 747678905225494548) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1206980094170578948) (lf 3244397) (lf 828753594659766310) (lf 1206980094170578948)) (node (lf 855780147877691534) (lf 131948911951896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223377) (lf 1135012667535917120) (lf 6510223377) (lf 6510223377)) (node (lf 7986913395) (lf 1099000917913403462) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 13087014936) (lf 7674728341350577111096) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 1080949679992504348) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653250196) (lf 884831) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615675) (lf 12616957988) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638229) (lf 117658683703382) (lf 103914654638229) (lf 103914654638229)) (node (lf 11658900734477227950108) (lf 9298023796645367906344) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 14832803997) (lf 122605479493652) (lf 14832803997) (lf 14832803997)) (node (lf 8657969217) (lf 115461874925636) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368103) (lf 819734303461523472) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 954865381221548084) (lf 7047094343) (lf 7047094343)) (node (lf 1908841) (lf 122609640030256) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 7231952420594004721684) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1044916484659019796) (lf 1138823)) (node (lf 31339370061863) (lf 8855401004873196158992) (lf 31339370061863) (lf 31339370061863)) (node (lf 129207314800843) (lf 1135023662652096564) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 1044940128856637490) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973575) (lf 3187075) (lf 882808885621522480) (lf 1140973575)) (node (lf 63225878470707) (lf 113256140750872) (lf 63225878470707) (lf 63225878470707)) (node (lf 133604958691475) (lf 9298140915524447191126) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329300533) (lf 1098993770618060882) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1677910035) (lf 1080956280485314600) (lf 9002947964452679057476) (lf 1677910035)) (node (lf 35737953558569) (lf 8043735265026314502172) (lf 35737953558569) (lf 35737953558569)) (node (lf 794709) (lf 909832137485139980) (lf 794709) (lf 794709)) (node (lf 114852675792889672658288700) (lf 114360618450986) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 79171279847440) (lf 1319067) (lf 1319067)) (node (lf 35738222010417) (lf 95663954493486) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 122609640030244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 127558113624156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 107762072780933) (lf 3490127) (lf 882803388063301668) (lf 107762072780933)) (node (lf 10994736881380318601250) (lf 1134992876326060056) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120959836651660) (lf 963870382258569270) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194347) (lf 103361341546556) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398541) (lf 105564055560256) (lf 1098989367538040880) (lf 44533509398541)) (node (lf 64325255864371) (lf 6420223628153316507676) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995624981) (lf 778276) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 103363488743436) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 10939531316) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 7822203205952626606120) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 120410684874907) (lf 860280997248581652) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 111062620389426) (lf 1056887) (lf 1056887))) (node (node (lf 2214830105) (lf 6862945479326081286160) (lf 2214830105) (lf 2214830105)) (node (lf 1614019) (lf 864786792409727022) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 105014769352746) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 1098955282677366796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10403029131) (lf 3318163) (lf 107759387836452) (lf 10403029131)) (node (lf 1433647) (lf 963865983540641816) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 927847082797678656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225344864161882050265136) (lf 107759388057668) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 7674692309255023198258) (lf 10134659219)) (node (lf 64324987297813) (lf 8043564128240474112028) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 14966931530) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985321) (lf 108861583835156) (lf 17248985321) (lf 17248985321))) (node (node (lf 51129237020685) (lf 963875884313002048) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 7822239234749645635624) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 1004413777510744084) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 134152767569976) (lf 2056415) (lf 2056415))) (node (node (lf 319523) (lf 8855220860888101011472) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 1135002771931267118) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798663) (lf 122607894986800) (lf 7986798663) (lf 7986798663)) (node (lf 3162411) (lf 882786895388868628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9731940491) (lf 3285391) (lf 7674692302657953431590) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 963870381587218456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948559) (lf 8855392031758801862734) (lf 16174948559) (lf 16174948559)) (node (lf 7986896947) (lf 990902981514461258) (lf 7986896947) (lf 7986896947))) (node (node (lf 46731190542357) (lf 89620667072540) (lf 7748569360841078079544) (lf 46731190542357)) (node (lf 101717107957927) (lf 7084387479601361141788) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839052823) (lf 16376389748) (lf 5839052823) (lf 5839052823)) (node (lf 16980599003) (lf 14764703780) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 119859854442586) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091067) (lf 954855486422417448) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 105014769303588) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 111063962566726) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811120682653817520134) (lf 7600923328666862616592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860229) (lf 1080966172666970164) (lf 860229) (lf 860229)) (node (lf 16175145191) (lf 12818677808) (lf 16175145191) (lf 16175145191)) (node (lf 3506487) (lf 9002839851673342902292) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 936842186350477348) (lf 1335443)) (node (lf 57728185999397) (lf 1134986279256850448) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027415693) (lf 119853210615860) (lf 14027415693) (lf 14027415693)) (node (lf 13429788193594314408036) (lf 1004406083345154104) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3416479) (lf 103361341259824) (lf 9731956875)) (node (lf 92487031319406406267060242) (lf 1080980466318344216) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206034056162730178) (lf 1135026961187078234) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936101522781667380) (lf 120959097733212) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5838921751) (lf 864786790463569966) (lf 1098986069003436100) (lf 5838921751)) (node (lf 35737953542169) (lf 963856088607408156) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054145634328) (lf 945860934504169484) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139105067049149) (lf 13153894448) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826977) (lf 6420169578360718196752) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268019740704) (lf 7822239238048180518958) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876163) (lf 12818677796) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 16375513196) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3227987) (lf 846777889042399268) (lf 11208351879)) (node (lf 11745452171) (lf 837761893560287256) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 7896071256936496496698) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 909834889686761540) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090458612408334) (lf 734172510832263184) (lf 1044956066809086000) (lf 10035389090458612408334)) (node (lf 29140480991253) (lf 7084306414808068325404) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820741) (lf 1564720) (lf 6241820741) (lf 6241820741)) (node (lf 2023667) (lf 120955675049996) (lf 2023667) (lf 2023667))) (node (node (lf 10537361547) (lf 927841589735833654) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 8855220874082240544808) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 801722103908155412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 127555295051826) (lf 1007727) (lf 1007727))) (node (node (lf 2214797329) (lf 7895963147455695224848) (lf 2214797329) (lf 2214797329)) (node (lf 1613893) (lf 927837187193028654) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 882810541734133802) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 8560280119092047478796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624369291) (lf 3490145) (lf 990906273405468708) (lf 13624369291)) (node (lf 25841409253391) (lf 1135002771930857496) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 954868680561950784) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 909835989198389318) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 100066497314840) (lf 7748569357542543196210) (lf 12013723795)) (node (lf 31339772796951) (lf 819740897712701468) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330671253) (lf 14094426194) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999134952) (lf 120956211920916) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 85837127663781805736280084) (lf 1135012670153392192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 7822257249148155150376) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441811996) (lf 1004418175557320724) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023615) (lf 114361826410556) (lf 2023615) (lf 2023615))) (node (node (lf 1400995) (lf 927820693310439440) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 927841584031383604) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 122608700391472) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 81371108605972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 86321394720901) (lf 3457393) (lf 7674692304856976687146) (lf 86321394720901)) (node (lf 35737416622097) (lf 954865381221548056) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 1135020364117311566) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1098989372571549770) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801187861) (lf 927831143905607708) (lf 8560280143281303289912) (lf 46732801187861)) (node (lf 100617327796375) (lf 8855274910680699322396) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 122604942032908) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 11140464678) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 138549404860512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 9298122875837170237480) (lf 16980091037) (lf 16980091037)) (node (lf 778319) (lf 122607492284452) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 13288439878) (lf 3219847) (lf 3219847))) (node (node (lf 100616656707719) (lf 864770299735310352) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979639883) (lf 981890277923356724) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388457) (lf 860288695843356722) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440955) (lf 7674728321559367811092) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 8117504222524730900500) (lf 155655)) (node (lf 8486285992611741450374) (lf 8855364976076177129488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519691862294538) (lf 113256140750900) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 882803389875388466) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187981) (lf 3228021) (lf 936846584397054000) (lf 1187981)) (node (lf 62125695639569) (lf 954868679756480536) (lf 62125695639569) (lf 62125695639569)) (node (lf 102158438002440724053245970) (lf 9298122900026426048596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 122609506025552) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 783718705078321192) (lf 8117504244514963456060) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 8043645193033766928412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 860285394758287372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 108862791794726) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 778273) (lf 79168327057424) (lf 778273) (lf 778273)) (node (lf 516151) (lf 1134999473396383784) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 122608700391460) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 134153975529546) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 111055640854564) (lf 4630618117)) (node (lf 12349415590) (lf 819740897712504856) (lf 12349415590) (lf 12349415590)) (node (lf 14027366541) (lf 1135039055815114804) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 909832140706365500) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3383707) (lf 990899676335603760) (lf 13892706443)) (node (lf 1089973376620322978) (lf 1135024762163740696) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 12818939916) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 134155384815724) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429905047) (lf 1080959575597277230) (lf 990906274479308880) (lf 14429905047)) (node (lf 12416639145) (lf 1134992876326617116) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961242) (lf 105012756578316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 15570108464) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237135) (lf 8043483056850111528976) (lf 1237135) (lf 1237135)) (node (lf 9445602264933595545760) (lf 8043618181331607306286) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892515) (lf 1004400584578973734) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 76969035464716) (lf 3424537) (lf 3424537)))) (node (node (node (lf 891803995751956615) (lf 3391835) (lf 990893079265738788) (lf 891803995751956615)) (node (lf 8633913991695749628042) (lf 1080956277062172696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300559) (lf 9298113878533520130106) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 945863686705791044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114358941237388) (lf 864780748316999696) (lf 134148204101680) (lf 114358941237388)) (node (lf 64325524332597) (lf 8855193845887406506012) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852433429) (lf 13154902084) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 91269397528596) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 927843788759089210) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 954855485616848936) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057755) (lf 882810540257738772) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 108863999754296) (lf 2105595) (lf 2105595))) (node (node (lf 6510092321) (lf 6862972500923845558288) (lf 6510092321) (lf 6510092321)) (node (lf 15369543813) (lf 9298113871936450363438) (lf 15369543813) (lf 15369543813)) (node (lf 16443580645) (lf 936842187357421610) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 882786895388770324) (lf 3309861) (lf 3309861)))) (node (node (node (lf 15944059559941) (lf 3342691) (lf 1098999263142838308) (lf 15944059559941)) (node (lf 96218744414351) (lf 117653515960344) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412305) (lf 981890278326222912) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731804368) (lf 990900776048754758) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7748434236364146507923) (lf 116561319460888) (lf 7674692312553558081592) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 963856087936040988) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 15570108511) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753864818872) (lf 393252) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 121506572230805) (lf 1135020366734786638) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 7896071247040891846696) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853149) (lf 1044916484390510612) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 134153036005436) (lf 8658067553) (lf 8658067553))) (node (node (lf 10773348921001831055364) (lf 1134986279256490000) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581701) (lf 1135007169977434164) (lf 581701) (lf 581701)) (node (lf 16577781959) (lf 114362027737136) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 7674647256766074994708) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 8117513229723985657876) (lf 1138821)) (node (lf 26940786663461) (lf 8855391997673941401616) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893197963) (lf 981901273039798324) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 936846585403932722) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286285) (lf 3252619) (lf 882806686598234160) (lf 1286285)) (node (lf 32439284441139) (lf 1080969471201902616) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092925651) (lf 1080980466318442580) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 1044950569250971730) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 864783498371137576) (lf 990895279363031100) (lf 954848892909928580)) (node (lf 35737953558581) (lf 7822347314543632957468) (lf 35737953558581) (lf 35737953558581)) (node (lf 794711) (lf 882782499154460684) (lf 794711) (lf 794711)) (node (lf 68727329235005) (lf 11140956198) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 188431) (lf 954842291477086224) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 954858784151732270) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 122609103093796) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 13959528528) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 134148203610148) (lf 10000375941)) (node (lf 1400875) (lf 981870486713761816) (lf 1400875) (lf 1400875)) (node (lf 990906280788394124) (lf 927841585239539766) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7584210991) (lf 990896933999181884) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 1044943972181000240) (lf 7600842263877932630150)) (node (lf 33538930286643) (lf 131948912312344) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704933397) (lf 9932890132) (lf 5704933397) (lf 5704933397)) (node (lf 16443547861) (lf 9395634188) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428900450345598996) (lf 105564055535668) (lf 9003002015344788996178) (lf 10330428900450345598996)) (node (lf 33539064487979) (lf 6862972514117985091624) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 105013292859412) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054572732) (lf 103366038880306) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1826959) (lf 6420223621556246741008) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 7822284274044454305838) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1044957720237375526) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 828739301008605196) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2885902347) (lf 3277149) (lf 990895278289027108) (lf 2885902347)) (node (lf 1392780) (lf 864786790262095896) (lf 1392780) (lf 1392780)) (node (lf 113813078204559) (lf 1135009369001033786) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 990899676537126980) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422724115) (lf 981874338628845584) (lf 7748461271151486107698) (lf 3422724115)) (node (lf 33538661720085) (lf 7084333436405832597532) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 13288333382) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896681) (lf 101165002326036) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286173) (lf 1080966176089964602) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1134999473396023336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 1004411578487455764) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 120958627840056) (lf 2105535) (lf 2105535))) (node (node (lf 105563922071696) (lf 7895990169053459496976) (lf 105563922071696) (lf 105563922071696)) (node (lf 6912860231) (lf 981880382721572910) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 105015306240048) (lf 1892455) (lf 1892455)) (node (lf 3375401) (lf 801722100888240148) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1206980094371930116) (lf 3260781) (lf 846767993437683750) (lf 1206980094371930116)) (node (lf 1071961176664260774) (lf 138546787024920) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965201) (lf 9298239982621621616704) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 936859779543466058) (lf 7852679251) (lf 7852679251))) (node (node (lf 46731190509587) (lf 131952334995480) (lf 7748515317645549535288) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 1134992876326256668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1826924) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 13153894436) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682645) (lf 117660831187030) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559227) (lf 927833888658145320) (lf 12953559227) (lf 12953559227)) (node (lf 139103053717661) (lf 1098983322371915796) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657838145) (lf 127556503011396) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239724216359) (lf 7084387473004291375120) (lf 30239724216359) (lf 30239724216359)) (node (lf 860231) (lf 963872580610506804) (lf 860231) (lf 860231)) (node (lf 62129454227497) (lf 120959097602096) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424565) (lf 7674674278363839266836) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 91262686642212) (lf 1204359)) (node (lf 57727649128487) (lf 981863890047156240) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478159274122) (lf 117654187327540) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126030764498567338) (lf 122607492759602) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 3219847) (lf 936852081955274800) (lf 3154255887)) (node (lf 92484965266054652776169490) (lf 963886874261880856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 133605361377491) (lf 1080981565830070358) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 1099000918718709842) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1677910023) (lf 1134999476013858856) (lf 8117513256112264724548) (lf 1677910023)) (node (lf 35737953558553) (lf 954848889352650780) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256153) (lf 909804096918732812) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672121417788) (lf 11945787440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319063) (lf 1080943082922508304) (lf 1319063) (lf 1319063)) (node (lf 96716463925156082222497824) (lf 1080959575597154350) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892581) (lf 120959097602084) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 14764834908) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3539279) (lf 936846584397053988) (lf 2617434119)) (node (lf 10994736874783047434250) (lf 783718697226534936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120960239304844) (lf 981884780768084022) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175194343) (lf 1098983325056270396) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035244966473436872716) (lf 10939531331) (lf 1044949469739221040) (lf 10035244966473436872716)) (node (lf 33538661834789) (lf 756690502795198492) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158341) (lf 1826852) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798647) (lf 107761535320076) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959644171) (lf 131952334995508) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550665770) (lf 7895990182247599030312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855771) (lf 105013292957716) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 114361155321906) (lf 1056879) (lf 1056879))) (node (node (lf 2214830097) (lf 7084306408210998558736) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 8855301942174068244526) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 860285396771553322) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 6936804511016068513804) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11476770955) (lf 3375457) (lf 1098986069003108388) (lf 11476770955)) (node (lf 26941189349415) (lf 981880382318559256) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 8855365002464456196160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 122608700719172) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403094675) (lf 92369915805720) (lf 8117414167024857743410) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 783712103512260636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 13960208464) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985273) (lf 111060607123476) (lf 17248985273) (lf 17248985273))) (node (node (lf 51131384569877) (lf 981890282822516800) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 819747497601056808) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556701) (lf 936830092729516052) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 107764756545596) (lf 2056383) (lf 2056383))) (node (node (lf 352291) (lf 9297942718657935556624) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 9298239972726016966702) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 105015977410608) (lf 7986798631) (lf 7986798631)) (node (lf 3260715) (lf 891794094777827348) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10537246859) (lf 3375473) (lf 8560226090190170095654) (lf 10537246859)) (node (lf 35737416622121) (lf 100062001020952) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448465) (lf 963883576398102606) (lf 14027448465) (lf 14027448465)) (node (lf 8255332403) (lf 990902975072010314) (lf 8255332403) (lf 8255332403))) (node (node (lf 29138736029701) (lf 819744752848519196) (lf 8117504242315940200504) (lf 29138736029701)) (node (lf 135802102669491) (lf 7822257242551085383708) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 860268902083624972) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980598971) (lf 15570108452) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 1080983768276009050) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 8855392010868080934952) (lf 139100906021021) (lf 139100906021021)) (node (lf 794719) (lf 122606955348004) (lf 794719) (lf 794719)) (node (lf 2105585) (lf 114362497499206) (lf 2105585) (lf 2105585))) (node (node (lf 100617059377319) (lf 7822284257551779889168) (lf 100617059377319) (lf 100617059377319)) (node (lf 860241) (lf 1135009369000722484) (lf 860241) (lf 860241)) (node (lf 132506789404841) (lf 14966161456) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 7231970434992514236436) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 97859890708516) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 9298239956233342550032) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832722117) (lf 1080983764853276724) (lf 14832722117) (lf 14832722117)) (node (lf 1639371844329750628) (lf 1004411580903374904) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731956871) (lf 3473789) (lf 1098981670956531760) (lf 9731956871)) (node (lf 102816619585683) (lf 1135023662652096536) (lf 102816619585683) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 9298239996915272777818) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724904574675183108148) (lf 120953527591004) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159251) (lf 95663954444323) (lf 9002947965552190685254) (lf 12282159251)) (node (lf 31339638497305) (lf 981870487116922908) (lf 31339638497305) (lf 31339638497305)) (node (lf 1794139) (lf 1004418175020449804) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 13288128560) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269911) (lf 702640710196887568) (lf 1269911) (lf 1269911)) (node (lf 106115557171361) (lf 819750796135940142) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876131) (lf 14966161444) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 666609713080860684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 882806686598234148) (lf 13355835527)) (node (lf 15772016811) (lf 864783491727163416) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465358) (lf 864793389479493690) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 909834883244310596) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389090458612408332) (lf 756694357259911184) (lf 120953527566384) (lf 10035389090458612408332)) (node (lf 64324987412517) (lf 7822176177757792567324) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852499029) (lf 778288) (lf 7852499029) (lf 7852499029)) (node (lf 2023655) (lf 127552744914956) (lf 2023655) (lf 2023655))) (node (node (lf 12550643867) (lf 100066497658934) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 9297942731852075089960) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 1004400583371014164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 11946262578) (lf 1007711) (lf 1007711))) (node (node (lf 4362346521) (lf 756683908678221840) (lf 4362346521) (lf 4362346521)) (node (lf 6778691653) (lf 7896161322331974303790) (lf 6778691653) (lf 6778691653)) (node (lf 7315693605) (lf 882798991828877354) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 81367081975828) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13624500363) (lf 3514795) (lf 1044949469739221028) (lf 13624500363)) (node (lf 61026049810471) (lf 100059182432280) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223439) (lf 8855392024062220468288) (lf 6510223439) (lf 6510223439)) (node (lf 1153054011731804368) (lf 1004413780866187334) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161207443) (lf 105557411520536) (lf 8117504239017405317170) (lf 14161207443)) (node (lf 65424767508531) (lf 837755296490618908) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206549) (lf 14966997074) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153056760913526968) (lf 127553281785876) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 85837127663781805736280076) (lf 981897979403911246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 8043618178033072422952) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853205) (lf 990896931314827284) (lf 14832853205) (lf 14832853205)) (node (lf 1958111) (lf 115461338054716) (lf 1958111) (lf 1958111))) (node (node (lf 1466531) (lf 954842291477315600) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 954863182198259764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 108864469516336) (lf 15638257863) (lf 15638257863)) (node (lf 3408175) (lf 1098959680723877908) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9731940485) (lf 3482023) (lf 7674755355251759988778) (lf 9731940485)) (node (lf 62126769446959) (lf 102261024309272) (lf 62126769446959) (lf 62126769446959)) (node (lf 50033618231379) (lf 9298239990318203011150) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 1099000918181838922) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840614172431630340) (lf 981874339434151964) (lf 990893080339775544) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 9297996768450533867548) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 1004393985764278284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 97867675353126) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939724) (lf 1135039058432458864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1135012671898730652) (lf 981877084186689576) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827035) (lf 105015708942372) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 134153707094086) (lf 3227907) (lf 3227907))) (node (node (lf 100617059360903) (lf 8855301925681393827856) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081278475) (lf 105559559241780) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638241449) (lf 1004403883919212594) (lf 15638241449) (lf 15638241449)) (node (lf 3473723) (lf 7748515297854340235284) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p35309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ea8efc1cd23d546f634591dea2fb0eb48be518b8b7e462a8d6c385235945362bf91bc8c4b0e4431245698ad24532137c39104dd09d61c8827488b7160c22d45398afe14e220bc3b9082d45160ef914488ab160c22a44538b06114a22cc58308b10c161c7830486130e3c184430b871e0c2a24ec3bb09390d4e1c68352869b0e341a6434b871a0d2a104c1db041108160ed82048417076c10542a583be0a92154c1df055112961dd84a4893f0eec24f420383b6080a1f0c3b707c1141e2c085068a0b160428245038b02140a181c38f06050c1e1c78306855b077c15642a783be0a9a155c1df0555091e0ee824687c70edc1f143df876e0f7a1edc3b707b50f761db83dc89470eec25144ff8b0213fa280c5810a010e961c583a4874f0e2c1d345418afe150229ec57f0a7914ee2bf853a8a7f15fc29f5241876e4902910c3bb244145e62c09178a34b077c8d25181871e4602310c1db0c41494644e889b0e29493e2e3924a8f3b033c14c879d02011e9e44987a6a49b036c08747a190aa1e8407f47d191261f423f9c8930fe5492e31d8660a49308ec1a55247827e05ea922c1cb0751490e01e923f040d490602285eb07c548fe05480a5003d48f67ec909902a63eca91dc4ad098e130c7ff44a18776128291cc1b906b248de099815ca46b12ec88b5233837621840ae87b3902a1eca918c6f7069948be31b86350b6148b680184af223148ae809911b097244ba914c7490ea21c9a250c68b0941489e3b98728894303942505225877218542d8434f871a0d3a3edc8070fb5488e06d84a2a44315fc2c0849ca43f17a42f287628533076414c521d8776036c250521b8dee0d3a8d4c773235148661dd84a0a42f1dc48e68728a37f0edc2ef83dea2c7076c2f082048fbb025c1c3862f0ed611c48df865922c61f7290ac09704c50d461c68350a4270e3437b8350a42304fc0bf4273872209ca1d1c38b03960e8a907c26f241b190c31f85b0a417075c0258238a413105c2228436a40f457c3c452059e3202d475952038ea21d1c37252018eca1c528ffc38d0cfa1a041a951fd804e47e28fdc1d700a208e28fcc5bd0781207642a881ca34321543d047a3875a05548be91a1103e201c3d151f78b42168c38151f58b32166c38151498bd645228f9c0fd02b947c63ba872ca3df11c40e280970f2f216c43f8797017947b631783890502025c13051eb814203228f4c7750751479e3b48398a3cb15dc3b584710b0d478e0e683a890d316ec434479d819a1e728f0d1cd0ee21d8a88ec6d30db61d8a3f4c051046d033644a87e8818f03340cc80c6939309ec14289c8a0ab41542e185bf2239415682a85bb20ad477e07284a485e30e1c17851b1870646c28eec3b7007e02b41f151db8a222a7a8ecc58122a2007c09d81b0a3af20248eac8a70fb9474e42c91d1913a1eaa8e7d163105d473637986f10b61472e0e680a1019547263068646840f076c103514983b645221d5c38b0ef20c941d551c787160eaa8e2c18b0175470e09a8528a38318bc13d8658a37f18bc0f7826288af160c0568456a37b1be4249853ca377028406351b98aee071c8d88587236f204442ec85f10b946d63bc86f10d4a46ce1bd8728a363071c1ce51af805e459c00f51ad8dde04e419c51ab871a1bfc8d4c6350ec5469e2bf838d0e021d8a8d2c68b01ca0aa28d1c0a1030707340624181830206540c151918b2a464431151a18582133c0678100a33f18ec332519d83a6466e16881ea8dcf00bc0b981068dc71b9c3a486e2a3331dcc393519790da1f0a8cac70b0c45464e10d81e6a32321ac44a8862a31f193430f518d8e161334350518b83a600940f551898c96461e303861ea30b182430f51838c4645fe40c886d911e21b23ead17f0fa91e0e3c188890d4146063668127060d2096412917f912a205a8bec5c10056133c1e0517b8b860b540f551798d9a049c281517782021f143cfc8750f3d45d641288950f1145ce36786d50ec545c623a916f8c7219928b6c199032e09cc3ac83088c4b18ec13941118dea14f2085c1110022042a310c5e1044a0be402082088b1718942c586208cd3459c08346638cc61d2c334516b8c0e188a8b4c5b10c8e19f43b1516781ae03540d844578c8a115a138c39104e11cc62c1864508b51cbe39787470e61444e0ef9112a2cb160c22b482b90561f528b1c8a710ed458644a8824a2bf22543ea515d8c124572434c70d0c4520fe3c1883e8efb1df443447ed8f061fb23f5c827111e20f23e6c7cd112e1faa8aec86b0c45456e3119159904a20ae44a886a8f971d9432c426d872209b23c3c78710550f2644a87ca876b0ed41e45157817e455642d915390fe1e5a8a8c121024a007a8a7c123023e007a1d4c38b0751453637a81410a79452e04b827d01794526022820887370e0c1cd514581b20aa2889c0d90d020aa20f3c1d303cd434e0ed85a30542082a157c2af2226451482882b121b10abe86982c7055e0b0c81d5141a2820b1c161902ea28f1d3c3a3813f069d451615a82cb2065444e88990d3a1a60aec1689030a1a7412c15b90d2a28709fc14489c6a28340841689092a22740f486482bf21d5426e889864f0c96426a889d09d0ca2444a89fc03d008206c289ec02f021d44ee25584bd201d44e689b8ec5004a3aa289bc02300523aaa89ac1c70731) (ReplayFast.packedGroup 6 0xa3c19c47f7823a1fda98fc0d905494c760938504a413482438a47f78af60e1435c828f05e21fdc448520f8ece483a98dd23f04e54c4e989848d0ea214f298cc3bb077214ea98bc0ad04e54c5635c82f0a627123429d850308264542988c017020d4c3e20587470e964c3629f930b83424592984c323238e1d243a592f8a60f157c93953058f6220023efc7fb0fbd4c0e3d987148f5715543d55301847a09c297fc3850ff21e1419c8113051a0c1a97ec1a10a7d4bee031824ea5ef07dc137826d0eb24bda97cc1f704e64bde0d38308a5eb12348bc52f38fa2088a978c5eb008a0f82977c1ef062241b23c0c36f0f014bb611d9255815a4952975c791103d4ba600587d8826303b409852e78dfe090c1a8527b8dea49ea972c4e1076949860e39260a5c7036408652e1908e216296fd26923614aee3d88810a56b026405d47ed8ee6467a3c0d2bb04760ea40ca81992569045e0ff829f003d045608b811505321fb43c052b382664aca09ec13b027a007a959c36125654b760438252a3d307348f452db87de196296cc2fd05511ee68a987b8a5af211c41852438be2490a96ac7490ea21cb2969c62325a31e4443952cf8d8a1d8a966c633087d4b2e3428762a5931dec1d442618c66098295bc13f256d4b1e3098246a58b123429e87510a054b0e42b91d523da08bc12852c186ce1da41cd52bf836e4af4318c3610c614af62aa87670b0d4aee11d87470e960d440d09290a57308ec12651ef850247ba95bc23b256b4a443a98350a5671bb419d52b18b960ed2957c39b0e2e4ab6444880aa557050493d408b811604140be52a987f610fa953c7c9103d4a968ea8792a54708fc30b52a1a29e0c2294fc09b08814a763808540826304c40ae46b780fe01cc00f46318dda04cc1c285550ece06ec2bb885710b21fe48e8888906760ce40ae815f0e2e1c548b6804b0c1219c4067861f10d6457c0668595046e0a6435b863110c54a6e238828924c14a66066859505321adc3158862a4bf18b492f529784fa025c94ac39b24d202ea451c62f04fe228a949c0a1252308ec13848a3a4da220c32b47b38f66228a947c1390dde0cea946c1390a514a2e123824ea51308bc127520fa41e161a8e2d1c502bd4a1e2f08206a50b050429f5283891a14e2940c62d087d49fe09a854f24fb1bac294527b881614fa93cc5bf231649de8cb8622a4c706ec931527591021962939c40b24e3052c380853e8e6f03d40ae465b810e032232ac65b0e6e1952937c1bb0b0d49b60dc926b8eda0e6a934c7991021499e0508270a4cb1dbc1cd46b18d621c9a931d1e523a6057a930c76f073646de8db8586a4bf026421f525d90fa1962441c8131105496e3858f28a4b3217444052578c7609c292ac64504e149263198262a48702f48e18658a45b20fc40d52158dd6149a907c7172413222442c47978f2e47923edc7db0f7947e60e591c6a3cf002c3dd515788e2455c8f24865832621928e1c79b110546e604c80bca35340942e0902ea32b18ec1375193900621828c6c0e50d160aaa8bdc00d002e043a8b6c7150b761c5a8a5c3b9241144d61c8920e9393076c92148afa47648b23eec2870fb922b62dd918c915716ec8ca48a9870646e2453c38d2491229637991a8913b0e2490a489b850e272244bc38323cd22561d691f88f4700ac3d147e98c161fa2449c77b0cc9223e2bc91c290ff066c8b6485f805245ea42ac5b923250a5e0ec829683c7074c0f1439d87060e72130c38904c108d60eb82348473075c11c423783ae08da204c3b1081121260e1914a8b0f15dc2c342f3870e0bca0fac1d503e907ce0ea81f284c70e24131440587621012177c38705dd0bb61c382ec866f0e1419b4265871209920f4c1d303d107960e981e483d7074c0f5429d83b20a7214dc1d9053520561c1913487330e0c1cc439787060e5a1e0c3ad0781121e1d9848687a70ebc1e944838766120a245c3b3091512161d984848a5315e4294443f8afa10fa3dbc8150f6d204e40a88129007205440147f7902a1fda3f2c8150fc91e6e40a879a8327217c0c947b190be1ec241ac85f1069208e42f88488f33217c3cc480790be208a3e4c8070f911e46403879080172154005485190aa2142421c85510851e3e42a878e90832154420487d90fe21f2419c87f10651f8643f87e08fdf224c3f74889913a226a423c89d108d1fee44e87fa90c7229c4314785914e1e12422c8a7108920be453882e8ff3229c3fc47f1914e1fc243ac8751111213e43a884e900b21d4402484d911e2132413c88f104d1f9e44787e68f1b223c3c64839912e20e22cac8950b2920ee44a883a8e8b22ac3a24891915e1d12433c8a90e892196456874490c722943a246bb91221aea2cac8630b291ef643385948f7721942ca41938f76064a3dcc7b903251ede3de81928f6b1edc0c947858f6a064a005c78500151e063c0800a8eff1dfc00547ab837615dc2c38859113a1eac099815d11361bb438a8857114e1fe41608338a4a7105c918c443086d466e0e985bb23350cd61c2833486730e1419c433b870a0cea295c5790a55149e2bc8526888315f422044038762100a203c3b1080d10061d8840089130ecc244513b898a44ea912c38d246104462bf8110a4470774912521b871a486a8fdc3bb244547960e291e4a3631dbc8d851eb8c16)) (q (ReplayFast.packedGroup 6 0x17140168d351cba35a430285990b5207ac3e1886d10d2188c9d88d6e9b430adc3ed838d07220cbc5c582571a6e0cbc1c68a6101ea023c56f425b90ea21ba12cc7db0702096412d88649b271484607479f82021e7c40d83c09a5f34bc2678da09b0718143114d818a4212226bac513090d35660f98591053115be6ac93a319f24f146c1838d071e0e441c582a5263e0a9c00d8d2f0b521a041238da11aea15bc6c9837f02f236046cb870b1b39364e6d08d831a5e1c146c0cd9d0c12500443886228adf0e342d48391048e35d46d08d931b0634bc25c87db1b020b4c2b782571af115be1c6839107162e3c5c58b8d09d60d6c1ac8b990ade2b2a9f2c2571bad4e8e6ac93a30b82360a9d1cd59071a0e3c9dd8da09ab30a346ac85c50b864f926acd3a3277a3562a02c20f1a0535666ac802d278a1f6ca0284cf05aa45f440f881b0f9221d40f4869f041e19bc6f55405805a1f6c26283c1103e1f249ea81e7041e37e2a01c3c122fe187a6acd3c51ab24f546b784b71a6e00b43ed820f27f5500640e917ca7f7377c0f353d5871a0e3c9dd53c980360a929d1d3bd278a0a343ed8e471a8e00a49ea93c9274607a49f5c20f1bb54e8e33784bb27454f5616a93e4a7930a349f253bd871a0e3c98f423383e208cc2ca4e5d871a0e449f14ddfa7921f1a6e1cdbd1a03095c6ed4ceb8c1222aa672c04d0a42101a65cc1e5194f465c30f47db994e32cc3ed85b919724f546758d0103ce33943e18ddf10da4ef430486071b864f7472e4d018fb632cc10d8cbc99cb0fbc3ed4ccd80da153c8b54ca79966009401687db19724f546538d0119991f6e3ed8ce49a03331c1f6842719ad337668093dd1a2932b61408289149d1f6e6598cb927f60e3c1c89163044a1f6c65685bf19d51f6e9f587db1a820af46fe47db85921f6a656c38f19720e448b193fb195a083466e81e8995b00a46564cdda8024fec65c838f07221784105800d22c608949ea87c723423334656802919b933c633f921899bb33c42e38cad19820f9c66383b5094e135466e812b01a203faa00c74f0eba0e3c65c839122c60894a0053fb8e9e1d741c78cb90722458c11293fb28031a3c37053ff8e224f429fdc38f19720e442f0820b27f633c400b800d27fb138408653fb998e32e49ea83e719991f6e15893eb1a75182e30587db23d54fe675284c91d394fde1448281175d4fd640d867127e721d434f5397a72e2d029f8c5a304094fbe33f80db09b248629f6c00d002e04329ebc38d071e0e441018205002e4f5a9f5c38d071e0e449f4c2a7054a168c9f3c01704154f961c6838f1cb24eec70253e380ae091a9f0c17904994f7e0258068a7bb0e341c893db8c2a017c12353d98c1216529ebc5a305594f561c7839127a717ac022820aa7a316fc0f5919722d54f3e3df87c70f8645843c7886d080a01a4234861ea79b01349e3405180a2182c20353cb809a01b29e4c81d07814f1e3e3878f00d91a6e3e288750d354f161c6838f2787039434582aca513018c94453c1a75e01a29dfcc0104fa2e5a9dec5b3231d4eee34082a6a7730d645fb53b7a5a201b29dac04b00d94ece00d810ca7631c1435953af8f1a1f0a972c03325c94eb62e483b48f8305d489e477d95c22b7c1ad8aee8be71f043be87c310da16e4326861f0b1e17ca9d5c5df07c14ea626c93a781b60432534ca6b14d2151c53752e58b964b929d2c1eb27471a7c43a87c4a7431c140a7837ea73f00cc1da539d8ce21a7a9cdc67f23f54e6628a8b46a72f4e5c18a831914c54e5e51c831716894e561c7838b06554e4e356837ea7230d9444b47f186b6047435c828f061e0bc444b87f110114a563b681c305124a529c6c5a307be4e329c7c1dd03b609ba9c6c49b0a0d4e2e3bb86010cc14b2e34492caa7131bb438b53879fde43e416a9042a603007c91f9300a70b00a40f1538384e209cc11f81fb0b614e06317846f050219629bfc19f0a814b3604d92cca6fb1d243ac8660a6f70e440d852098a8e1bac3b381bb257a0da4904537982961c0429e53778ee21ab43705375813a027c00f5373a4d20e729b8c13326df1bb419c521386ea484a9b6c6cb06154dae3b385470b0d4da61bc83a8a56b071423392b4a6cf07349b2c32926bd4d8e3f987fc8ff71fec43353618aaa2de29afc779238d4d7678c8f5104363baa3d7c87d0f5d46be02b81dd235d4d6e2a7854d19214d662878a42a6af049c2834a358a8e28d29aac6eb241d4d4e07180df03614d4624684fea69f153c203534d837e0d943b4831d07314d2e1c6813f03614b6609f8350a1a7434c96c53498ada022c09d801ea68f19140568458a62b047498a534582da459a9a1d31f055d4d063fd880aa4cb071c932528d8dde4a3299fc37d267b023c129533b827e486a99cc1c323da1db48ea880907394cde09a854d23e547160db87990f62471299ac099036e119c95e9155a2aa02ea3fac11d0d72064c3fa82f08f7302a40ff82728f6b1ee405d47ad891a140a059c133070a06dc3d6815b01664cd43da47ad8f5a4cd63d3812ea6574cac0a282a4a62f191498b533384da4cc60d3830aa657469499582a6a65f03cc0da815ca60b4c140ae532d857e3caa995c6890a794ca6419885aa423023c1b99210a64f15b4047813aa64b19640f685ed045104ee09d810302f94c8e14791aca643) (q (ReplayFast.packedGroup 6 0x333600883b48ba716042c185d30ba236ac9208e3a8a4b33346d045238a4a148c4324d398b02160c6d992411cd934d62c0857f1a6933366668ce91a7238bc2e5939e9a7334746b18d551aba35b42d9860719ca45844358d38999b38f46b18d55199a35b20a8c52102a1333602684a719d216cc3038e471aba13546a580270782205c40f881922c21e444368ccd080d391e3038ce919ca458443586070b6634e68c78d389c7b13847174e378d0238ce06c82aa999b01346664e2f80c610d21b6c68106d938b69da92eb1129389e3bf88270535388e41288949c33181c29084009c0b135468e4e018f06206a6fec4d7093d377e2bf8b1b191a15246484ddb8afe160c6ebc05f0c2a105a6e1c7250ae536f634082aa9b77143c5354db790ea1a626d0c74d0eb61b726c9c08f02f9360e2a38a8a9abf15fc6af4d758b0215fc6894d6f8b0215fc2c183db07ba168400a8416955b00b49fd491d923a35bc5548555155935be2a4854f1561357e54c8a9b0a9228aa130c09b04c13566068866f23cd351e69d839c9a8b1dac23891e524b219626a0c89525d60e023c6c78d0efd34ee92e880e9a6b036c2524d2185ea0caa24fc5810afe127a68ec67f2441127e06d849e9a270eec8de4cff9a26490467f4d159636342e2a38b149a131da437592ae9a03181c67bc5bd280532961ab82c1235928d60ed8228923b28bc51a8a30900b1ddc37247e78c0618e488e47cd8bc20a2a3dec7bd057e0b0476247bd9d9a0b5477447098b26122233bc04d0c0e4f3a33ac645015a0bd4139461d905a45843e4886b03ce187c10686490c05163e19e82f5054916263bb86dd0eb2197a202c5a304110f2621c829a87030134034436d867a0aaa14dc04d0c0e101214bc60924150a2e17a820884bf0bd4154425d8d9a4d5a12cc04d0c0e456c20241f5804a3ada002c5c5005a341c00282b70562342c68481f31a4212f40fa93fa8467171401681e683eb0e3c1c5820d065505e610781e6800b05e40028d0b03e634840fa8cdd097a08ca0facd210eae068c1fd853f273634742588d9283e70e341c5817703e1001600283f50db23492002c02d0b8a07ac3df915f019a1f1c40e81f32812096466e916107921f6c68482db0422097c14c85930b2219ac33c81f51a3a001412e425f8fb6002400380d303ea34742c7867f04bb47ec28f840684b30cbc8f58d15097a12ac6908d1d0cfe14b48fd42398f8e207411ac02d0b8a0f020f9c4a7078103fe3b78586809f32cc07f804f0ade07cc0bc82971a760b5470c41f3894e05e42e2802d0782207c3e4823504ba34ea0bcc5c5005a129c9d140ff809e129c659856f0fb60e341c58e051a1a351c01482bd019e05e417382e903e608e472981eb0f8e4684080814f01fe4e4c72c40ff805215bc70280cf057a34341248dbd03d61f1c8d0810101fe06d43e187e70f8a21d43df80cd0c120d5465287db03aa0e041c8838b0ce20a6c35088ad06620ccc384836d02be376c12c891d0f52083c94c828a83e738146a382bd005207cc0f582398b7e394a0f9ce231c0a351c06782bd0052129c3df87c70f8a20ec8d08875020203fc0ab8e4d03e639642e1939c83e7033c25384d11c8e19e46ba41798fb64fac06782bd0052162472c81791c46078c06784a70f7e1f1c06691a10532040433c81571c8e1344726417980520af406787db04be07ca027ccb3009e08e40bc45898b8619c40f4829906d703343df41f386d61efc0f4858d0b120a643e681f286d70f240668d5884bf09246e141799a1a15bc7028d47057a0e440bc8b8f049236f468087da82f3351c26384c11cb205e47264239809e32cc2b7823919ee13142b78d07057a171401687db1bbe50140f44239847212f411c84c51abe05e42618d6e8473092411c8d350492097c6db423986d61f6c11c8d3b1c320b541c88dcf04ae2e3a1b5c23906d50db614c829b05b60cc40af92bb112d0daea048297857e0af46b74235857a08d212fc5c5005a0af49d142338b8a00b41d682328473171401682391a76377c12e415181a6054212ec5c5005a1f6c0f581e70562084c6a086d91ac908e62e2802d075a08d415e823383d608cc3df42358b8a00b43ed83c1103e1f240f581e70592084c6fe86d91c2905e61c6838b02f207c6392837e82a319e4244404f996615bc0278e011c463514685802d0b8a0af40a887c7103a38cc44a8e33005a17147008d45057a05443e1886d0972133c7168e370cfe07c46dd93dd1cba389c2cc93b122d507c66a2802d0b8a380415e81510f7e457c3ed81d503e2389c9f287e884671f6c0ea838d071e0e445ef8bed171e0a5411941f18996108c71741518fb607a41078dd6809f094c659856f1b42351c2b78e05056e1f6c1c68391009e36f41978d011715013e0678029056e4f7472e8e3d1ca618142cc85a9076216fc0f587bf0f9203340a88705009d05463ed81d507221acc72c86710e1a1ef414c81f11731013e01482b7194a16fc0f587bf0f8a1f0c8af80cd100a21b40278dbd1b063972027c0cf0fb60e041978609046a08e414d836b06da0a5c30e825f04ba013c33a86770eda05441738864a8131714a03c02d2747377c0f54da1871a3684a038d3b056e2fb419793a2a80f0e341c582cf17da2fe41ac808f15c936866d084c51a75500630486229b430adc6d084c52747) (ReplayFast.packedGroup 6 0x53263768336a87b1fcc17850778436083c786505fa87a417c1079076a87b086ca1e54c78a36293aa5bd4b7149d1e363c6806ca98b006c00b80aea987049c18554c1946e146c59d4b19a9822c6457654c181e603d46094b1981f22c62919d2330b0d51b656e80f517bd503ea0790631f920b0481b47bd8f7a51b279ecef7057e3cf2a5fc1c911d552f609084a2a9773e3410d8ef2a97314fc29c8145243146de3b791b710291fde3b287f6a96f146c5da4c858a223212a5ac02d078152ce2308c54a96302048a754af81c206c2a56c7590e961b92a55c3e71eed52a60a581430945529e0938308a94b00b40f4546b81c251aaa51c1b906ce225aa50c8471015527e9a984a2a93b28fca4dc51b16d14f7e01293af27bd52660128001275f4ebc0f354979dc20af479f549581e604ba3dec7bd29273b8c15e8f40a9233b7c15e8f3ca91f0b54a4741618aaa4af48e98160a91f133ca0447ab8ece1eaaa46d24123ba09b2a45c3df015209b2a22d471008a5112a44cc0913ca119c6115487938226e4a42c465137d520e02082089dcb171c3704215842a3b92a40c3c30b9951fe8c6830aa8fb2a7428d8c8ea8f7124400f54798aca1c9aa3bcef307e23bbaa3acb850a36291aa39c14b06a551c60228206a8df3b9410b8ef698af315c22f8c6aa8b70104a2d546d8f7a3beaa35c33f055551a6611851b14d944ae2af848d09c51fde37687f6a02b44ac326912ca0134024328864f20294026805864d2011519e1f78ef0a8cb109c0655463a0c60ad481b54618e961d64370501985824062a2fd17f11295176224847aa8b70be41045459a63a0caaa2bceef07ce3bc2a2ac4a70215514e224804507bd51463ac874b0db9513e0d380c480df07348e3406ba6a61292000c06f000201aa6a0c0271a8151360e480850189512e050826ca89309a43235447832a068406254458c8a507aa21c449283d5106080943f801201b2723c1c901890a66067829885170bd4723828aa87b085c80d53e588de4f9265cc5bf1971182e1d8860aa6034e3c9805383a41a4e0a3fac57b0fe9045e0ef8116a29718348a540058ade00122f9c21b0be54d562a39354a1a7010486948a38eda228a94bc1c3252d1eae1af87aaa2ab07148aa52af8a924abaa1dc02503cd46f601491bc9b0312d46c05439804e0f02a1bc5bd22d546262d99188a6b715249ad533985124ce295bc373256d022e2b6808a8d6315ac358529b838a4a6aa1ac77b238d506e091941a83eb00b40fa537186c24dc2960c1b925814af60dd92bca4f7159493d52ab8ace4aaa8fec3ad23f91fa60eb87e890bf074c42f48158ede20529cdc4d9273515a62bf85689b5f463c6d754078b8a132ca035433a6ba086410f8ef6a863012c3048236a85f459c087542d881e029c22a531d8d9a4c72a15c5db0bba1d8a9b4c1cb26d14ca62c39329088150a60a0853ca84f0b241668efaa84b1d643a9868d245d508e02183dca71b067c0cb817c940f005c090938c940b281c502846308de31ea502ca07140a118450d54218c1a105a503c46d08d6117c503541f8bc60f7aa0ec03f0361506e0fe8308a833118c62a54178a2a146c4c754158a2a146c5495413a826324428c8ab0a827145428d8a9ea823072404f81b0a73350449cc8f6b07da3dbaa08d3991ed1503ea0782bd05aa4382a07d00d057e3f9a9ccd3991f1a0fa47bb539987e60f947bd4d0da7322d2a002c0051a1950363ed820f1979502e96582aa91d7160c05181b091d323a447585b0a80b213441e5403a80650145fc80f3150d501607e80f514c5500e5148ae101f22c0a9fdc35706b22baa9f5c28f05ad4f9604c93dd90224f663cc80bca79f401c82e82d5225147a61bd91e8a76318f42d853a38ea645928aac281012e11c48aa91e491531dbc4545393813211a43168440a6af1d2c3a98726a5d71dc436e465b88ee028c0e6865aa55f04d494cc1bb02bd373673f8ddb1b990a663388298a4bb0b541608d7c9b0303446c052598cfe1292910c2870179484e340825ea2ef00a48bb81e89a2b345458b51bd859207a263acc75191e119c50747098a421c24672518f87de380a8adc23b2425352e2c085831a95455e06c810e9cf700341da4e5388be308a726cb8508be2dc2723c0170551387e6088e1d8a223032701c5810b0633449208cba9b5316042c18e1f248236a267fc5810b0633fa6ffcdff05620b0c7014dff9c3a0adc6ff4e4585ea0a9a6f2c177021537660e291569bab075c2d993d89b4b023c89e4da19cf6148474945d38ba62ca26b1cca108be31fa6aacd631c89348600d810e8ba7327c2a48ca08a4b14946ed92fa8a4b33a42928cb11ca6009469088550f8e1e3c2e98e7b009a01a405a8e87084a0fd472b45d399d2074c2dc802510aa174c66a4d218a4a32c4729802519d216e40e98de51bee174c6908dd91b4239346fd45d38c0e01346aa8e47094e137426f85d29a4306743a68355075200942dc81e72316083410e8213056e37546d28d211ba1397606c810690ab009442a4e5987824bac0364e539962149472680631b4636841294e4d8eb61a3c3a686dc8ba70ec43df87c7103a0f047258e5b0ba619bc2ca4e478afe1f1c3e1878f10da01b43118e3d829e1c142b94e2f8b72079a6d0c1770afe137c6e14d6387e6336a6aac4d3093d352e6b992411b11)))) (q (q (ReplayFast.packedGroup 6 0x48ec26284ab202132166428c8eabe7067c29e4535909a206202ec05d0a6a0532af8c02b005a3f22af7c277050a2f1285bd029216e084c8384b5f826a04cc5af55ed81420312af5c5e5040932166428a9d2b9314245524c858a2e321208dc119023630d2adfd5bf04ee0a145e95077a0ee5722aded5bd16d157a65238a3f04fe28daaf3c50d16f551262f294489e1f3be47a982111e1d57962f184490c8d195e32b926a9c9b3934230846b16dd195e4418656abc712bc260912ea01f131c25f84ad201d57867858ef504263e52a37c03b23cd3ab675682131d7d41de83b946eabbf2cd45b2827f16ed577647789710a2225ea488c8d71222144448955d99fda3fd425b8ff09e1b10ac393421dabb208741088f0cabb357647a855db8bca081aaecc2131e0146a68d485c30b8a42aaaebc4fd0a815756aea84cf097243eaaead0f3097643baae9c66f0ce23ce2ae8c6710d41573e85584c71fa9573601784d32499572679395c91dcd572e793821d1dcd57261098efcab8f19bc35055c59ec63bb41098f02ab873c8c1f88f1cab8309ec52755bf98d609ec5da55bd970a09fc59d55bb889a4722ad9c4ab09863e4aac3d41f2b72005c25152d38d16561a034c60900964b4c03450af8b7a4152854d5b3215e0f9c85455b387de0fd4850553dab6654f269dc76d1a7649b2a9ed5512a7956e63ac85e329ce552aa59d00f096e400262bcc5708d652caadbc76d0739195e3b68656ab6b220c93554b18e760cea03ac075296156ceaa881bf037228c2ad8c0e509d156be11d813f06e60d423d9c6eb026a153c29347178f661c5aad6c0db0d19464e95e9193256556863f793eaaacb1d843af860f048e559402c81b0ab03568414495808ac3158439354cb906a532aad5c37b04a553e608c94f884970774125425da31a0972ad4d3db049d56561b29594ab4f32b428d8bca8e6f155c39b49a19342268c1b089ee961b0d741af8b0cab4b0da462749a186b60d9c4d051338ca2193c89955a3859e4032acfc28117854fde9fb959f18bd5686ac0827d17ad567e13e8bc4ab3b06d40799304ab3727dc507827f13992c1e2a38b06ab332ee45c6835f174143267f590c9057a40f2abcd5791401565e1bd91f0ab2b0d7c620559388ba198aac8cb950502308aac7c0d929e9563613f899cab170364ac4c08f29e9561e07284a2ab0b0dfc126558385022b3aac0cc6f05022ee2994c767265155fe469827f118d55f6abe89c4808f0f5c02353bfa77e0a241408b8caafb279413f89daaaf3275c13f8a1e976346348bc49cf976256044e74bcb979655e25d8cbb1050209f46324bcbaafa0a24abf4bb197620a245e55579aaf2286aac0c9f904fe2852abecc6b04fa2f4a656d57d195a263413f8984aaff0a045da557d951e265c13e8a5aaaf7117c5045419a83227f2abcc9d304fe27f2abbc24d0752015c0ca9554aaeb036c2715573a31a38dc272546daa1651b2ab8d1c7032e0c22ab7c45f13b955b62318960aad7093c00a954c8a0f1d4c3ac85069973181c65c5305851e4c12a70c02529c1550614785552a8152be3b0875f01ba52baab4c24100c1559e3b68398aacb016caa655638c9e44c2870d0e1056e418aab0d04d21aa0afc886555f8bc60f8a884d10b0c9a4422aaec27f17a9556eaad86510c9a3e3aaadcf8d0c9e3e62aacc6810551555e0518454aa5f54bc6008c4106ba2c2aaaac75304920d3caa655538922140aaa8c1c703760704514554f9ec60fd47ab554d8c1e091aa99d5331611552e2f183daa89f065ca275549813e048c023554798de2c2c1b08c40aa8b298c51483691521550e5579543151931a6586854918d1550e13f8a58a9bb5394a6e4aff86ae0d8c1b28afeaa8303cc982553f849e094c1b98246aa7b2a340da8b08aa2b1a04a8a553b83ba093aa9cc6470c1e093aa9bc087018d54d6128834f048d11e6043847882c306ec0b05533964a09fc56b44958ea61d642d6868d092a007aa98cacb06ce2e62a97d52f15da0d645fa552f86c60d5c57e552baa5609fca96c36306ca2b6aa95c36306ca2ca2a8ec7610ea61d7c3a5951caa53308ca93c27f1729452e8a5843480ab015402981b0937326fc22f89b8aa4b038419f82a4aa4700fc1ef552180220a92a8fc28f2629547690f820aaa3728c407e8a6aaa33138ca8bc0db020d545698484e8aa2706841a9551183ba077c4ab94731289543e2af8538a9e3052ca78550d8abe4de2a85c0f301f22bcaa84c0f5168d53c62af914c8ac7158ca78533383ba076c0ef9332a66f0d8c99b54538bc6514aa83c5db0c0554160ed8226aa07125c34655018b4616a432354ff860e0c1409182068d531aa4a6d54fd824e0c2c984850288f311e406354fb90020ce2a7cc35d016553de2478502a99f155ca6754f5805e041aa79c1db03be0c12433c84710cd4c169b8836102664c129d8c641276153c62499428a9df07dca76c327044d53ae35386e0a9d307dc11554e78a0613fc09283dea9cb0eec1db84fea613077c1dd868b0b6121fe191930903ee21faa71c043061553862df81e6a9bf07740ed944aa9bb454428254db8ad64d5a057c0af036153662b2853ea97b1414a5e84fe8a0f15040cf8506a9af03e455f54d58a3614645e154d381f203d456554d18dd604d4a67c7150f671ecc0ae54cd82322d4aa65c3fb2599) (ReplayFast.packedGroup 6 0x12341dd83f72d0a59e41da8013004216c4302857d0af2334c6738cb519da18742004493acf20fac667808108160fdcb42845d26fe0f84006803f076a124c8b2537f8bbe339a747c081081615ec2bb937f01025a14679845d2d5a3a3c2a081a122ca124c6418697182d3a3e22e8081261615ec2bb937f12da25bc1fb968519e61d4cb5484530bbe3a3c2af8c82a747067c0d393a30a814dfe040845d25765a2c3ac8753089a4dfc281568b88ba0204b4581a72d115a2e22e92bb0102140c3a8947b2d13102c8b2547b8342113c2a052bb8a0213fc0d3875908b1020674d80810af215dc2bd8c930d82140c4b9857d18f225d4b3c92bb28f6107c273547b8066103c8a852bb8af215dc2bd8c930afa31e404086c10a06069cb42845d22ca115c3a58639179e590464d969d18ce09fc65f4e9b8af215dcb594e51a5760e6261bc3f707e23942040d68519e615f42bc857b0aee11746498c792d5e0f5c1ea84fb010206b405180a7089e285c2378c9b186e3a6c04684309d3715dc2bc89730af6324c1dd8575003e126c24880db0b62322425f88a52d1210c40478572986f15dc2bc89730af6324c1dd8c3728f60ed261bc5790aee0f14019968b191102062be85790aee31e422e96b522ca15ec64996af09f60f541eb897307760fdcb428cf30aea103420785b1091e1a1c24d8c89003e3a6c04087770c021d8cb2f8b7f07221f6c61b81ef179d02062bb857908ba326c2378a170102031a74dce9b083e130c72856b58af215dc2bd8c9312e615f463c83bb2d0a5ad2b5bc51915515abe2bb857912e615f463c857b19260eecb42845d2d5e1164b5ad3b1091e5ace55496b18a323222b57c5770af225cc2be8c790af6324cb42845d034e40d428287590d8a114cb51c40d0b613a3e2538e8f096e12ecb5156ad88ba4c2c2bd85770aca326297ec45308aa1d4c97e530b8a7214ec3a9930a8cef19dc8c5529d82964a72b55c55f12d1124e2bd857712da15f463b8579192625bc3a993b10926543a283c50708a55aa637c86fd0b615a9e31c91649cd3170c259870f05a2571a1f2ce6907ca3942b52c0a308b15a762bb85790afa31e422e8c9b08de285c05193670c06541cb4e4e9b9d36132426696a39ca24e7c6b356a18af215ec2bb8c92ad3f15f42bd8577081631dab4ec5df08b15a6e009801d021134860078d20ad33177436285b0ad2f1dcc33256958066135c1da569387da38e2b48d67102aa20a4427855aad1f00c41da568d833e140ab45c4c7195d5a262638d60ad0f09549e95685acf217241fb8ce6acdb59ccb36967aad0715f42bd857718ee18e4b0656818eee5902b3fc2590d2e462ab3ec1732b1d59c62be85792ce159ee2bc85772ced50162bc857b0cde120a2acc5790af619bc2598559280a120a2acc5790aee1c2c2598558acf30fc466456758af215ec25b866f2cea2252b3bc70b0ab159d69168482ace715f42bc8607080159c60268402acdf15e42bd80d1090959b68b0884aac4315c4b10566b8eea0e92b34c01703fa0a92b33c607080d05e62e28178accb15541b3929aacc71dac2c351b7838e46dab30c6a50d564ec2b2fc38f0d861d8ab2ec2830eda58c2b2dc0452cb544fe2fd85f50b613f9689f820a9f8f3f1c16a82bf1fc9596e2f583deacb33bdc77783e91de140d636485049f8f3f1c1609034acaf4b2c153565587ce3c7a9d2c5c32749594e79983e71e61594600a80a504121892341c6870d061d8ab27d1bf0bbe548c0228624ac9b1784104564b8cfa19ec3b156498206041491f4337a6820cdab23c777233d492604d9248ac8b18cc0f7889cac871afc35e85b0a6e7070c9b956418d821b72b1fc1c305064dce9b980bcac7b0a24adb563b8ef201ba7e6c1ef1f9958563a987752c294dee2c180ad26f558e63b88726ac6f162c9688000ac6b1a9497544fd89fa010c1f056338d821412b18c62f012e490a5b5c03127592cf62cb859b29ce52f4251801707bd26be4d78b3d138209f45b5559ba18212f485553f7a7ee566ab17cf2707ea3c72ad4c3db2a9655f62f38762a77f56a421a4b31a77e55f24d7cb31051209fc4d74b3196620a044db5489a5e209cc322954a84eb076c13a49dda91211bc23089dcac5b165c1da525989da4964272562b86be0d9461d562983860e6a9f2c1c30eda4f941cd5627ac46114ab12c5a32a45588e1f0803f22c958861be872eac3f0de48f1561d850a18b42308658ac371d4c3a38660ac3315ac397547f824e4c748bc931928fd585e0478180a0df07bc8375097a136425ab0ad6110cc1584e3a987470cc958462fd85f5239917de2fb85fd2399463e8c78ce8ac1f1804b06c7770ccd582e2ef8602ac132ad4563827f1579581e0aa81591fa557e61db95f8ac0b2af45b6836116b5580e1ad8b28ac031dac3b38c6eabff2c24afecc6d0a9e319aafdcc9b1942153c59255cd96fe56fe5c3854f158956f6adf95bca9ef17c432a50d381ba434aa24c60f2891529e0ba95cca8e31b14a7b529f8c664a7a503c6c5140d158e37c8562a6771b34a5353198bd651c21bbc377267518762df861c8a4715e429147e78b061f9a989d3192625490e2379242822b046408a54458bca5112afcc5e30b6157de2ed85c90c0557d6297814cab9f573c26184c51fbd48ee2158252a16f088c3e8880ca0bf417c85b48af915e)) (q (ReplayFast.packedGroup 6 0x1de48b88a9308ce51ec8ef8a65064a29cc94c8a4128de28ac47288e7236a492c3308a9f14a657ac1b4827920dd46d63bc9615236a489c3558df2a5332a6c3ff8a9d0ef2180419483a52b2651ea3ffc7ff15351cee39d83388fff51bc5158265131e06dc238947b23e24a64b3180632586294c532878114fa51bc5158265131e11c43d58a9f06ba51ec3bc83a50ffe0c941478a72a8f751bc515837b06de2a7c53287ab14f94a66132898f08e251bc51581b723e2598c8aa885914a647443c08a7d02664a641ae8a64a3e31de4a378a2b0aaa47c454f5263882252e28f8c5430a922a6437a872ca3bf1dec1d247ffa8de28ac54d8265131e1ffc2a1854923e21bd454c47ff82664794931885700c61fe4128822f06691f861bd966a8e83596c98e42ef858240ba132c265045e0bb6043824e84cb09940e683aa84cb09948f48a9e84cb29cc0e6946f14561de49b391e3238e2904532836f061a29f4959828f0ffa1ffc3f987e104ca021c52991df08ba464c54d426583de0bb4177818f0e820992a37c77926d14e8e2cb85a30d654dfe0418252a61f02b4341949ea61b025c317889d254a02f2108c2111e314c2e19286c30dc919de2df8676a5fb5754aec52bb8b4216a415594fe994709dc65152ab8c02198a93dc5f90bfe16c2002c00519f1436e7e390db057a400a33bc0250ced09d60ee8274a0db45e48a44fb1a63a4c6499d4fa18d860c1a6f9d22f0cc1350e2df8ca729c1333e00d800f020d328e18a81ef20d930deb038fa102ae3ec261ad2d1276903260648a0492eb0754a374969810e28124b1c5810b06052238fc75f0e9a198233dc6ad25d5141e337848889f71dec3304493ab421ff2217d319015a596a1b8c3712435105636084fe88031abc35385b087cb0e443218762876f3ac476182bf1d5505262ef83da828b05240a24021acf25a1422e8021076a00c406383b7199e5a1401083b5001a46fca0f845d2c1a2812010c577076e15f4b42896312c215ec63b857918f2008426d848d078a3a3c98986c9033e1eb21ddc37925910edeb42845d076e0f941dd8021261e1c7c2af86b287cb0edcb5083bb0e9615e42bb845d12ea25cc3bb8c9b2d0a11bc50b80a324f65a8c8b243bb877600842bc857715521a9c2bc85772d610eee010867f076e1d2c3a3845d0816114ca3d9164876f008422e842f186a0edc33f867b07760f949d1850287cb00842bc85770d4e32221ddc021076e19fc61a857508ba14bc22692ba877303cc60843b7ad0a117461a8401076e0f9421785750aee5aac20a43b787760ee41db8506882b4ec49bf84932d5216c420a9165035a13ec3b1440187ca30d421780210af215d42bb845d12ea32244b984d125760f54b4293b10b621b0428181a703524594308876287cb30d401085790aea15dc4b4897512e630dc1f283d5089a14bcb4296a287cb30d4010845d07ca19fc95d43e5986a25a42bc857707ca30dc4b9897508ba4ec422c81a7081a10021f2c0210b960f9261bc9690af210bc2bb8c8900421a9c4b48ca30aee15e44b98975276230da651c02108ba172c2164c378aee25a42bc845d2d1645924b4cc35085e00842bb845d08164c2c97e83bb0cfe12341ea8969186e4c3437e950f085930de010863d2bf2543c61b4c35986a10bc2bb857b190615e4649802108ba102c98584d5085930d62bd8577085e320c2bc855f192515a60a58701069d10be217857b0aee2a8c21785790aee15ec64980211a862c7460b80f91be632642b493ef194630d26f9c57b0aee10bc0108c171a862c742bc8c931be60d7c6248e918e024aaa6f9c7050af615dc2178021182e03e46a18b1d0af2324c2538df30d6619f49554df3804215ec2bb845d0b96171cb418c971be639546b58e3527de05dc74884b11d3d37ce327864b1be5350e2bd8577182e15ec2bb95d718c60e2c07a814f094e1a3c39f818d030e1ce40858c3519320da49814c358af615dc4b6896f0af2324c2ba86f52cc2597c3b18c350da20c4c6a155d781ea053c2bd857712da25bc2bc8c93094e1cfc2ba818d030e1ce41c995d719321bd4b308c1702160c746518d430da21d8aaebc68f26060da41b38bfa885f575c21785790aee5a2e0518a1708de45c464d44fb8ea213eca3d55d7abae1174205845307aa0edc21781ad0aea0084b2584a70d821d8c37e950f2cf1575e21781a70eb2114428253038aae4c0c39b550f8b960ed400985b087cb171c1f2527b8c820f5422c43e587ca0fccb49442f8af215dcb5b845d085e5a22297d64b0cfe19ec0d48502885f5a14010845d0a5e19fc3ac94e50c7a190421785b0986f171c61b452f8eb24aec281844d274510be3a9845d085e067c20595d708a910be00986390ec21d64253857708ba1414281844d076a25ec23788d124f623ac2978087085d49ee2d784a70042065493d86b2a6ff168c2d383d5092505160a2801e804300846674e8fad5202042d884110a71333e1f58cce892f146454a4081892e3a3a010c08100413a3e36294e681030fdc9bf40218aee15f4010857b18ee020430ec6c129cd1816208950e81030f7c00680812d0a12341da967889274ec42298459082a069c200d0350b61008674780810926125c24683bb2d0a11740108401076a102c00993b108a510061f583f11c710086040840b09260f547478081092e) (q (ReplayFast.packedGroup 6 0x236413a972f2e4e2342b97c8d904ea11c42348960ae5b40dc82182b31f915cae46388c506b222f2b94d29b24c25c9e23288c8ac7f15549304ead9d5a3aaa912c35b2c514446190963e84eb02b43228274a1af47444058396a09f444482782bf21ad24860ef81dd06ea489246cc9210a362362125c08f04955c96031953aae470decb90c1dd04991cee0de812e85e31cec17856af82965abab8fc1c708ca18b46a3571d8ffe3f62b8bd71729570fc4a55571b8b3a1bec37f913eaba7574c7a086791f255c6615f93a49ef33e2c1f58f78ae2f3da41f58f6aa22f130c2569116ae2b12fc25e84a9223148f62a685570aa6327261bcc3724795c4e1b08c02ad6f06ec0dc81b713f95abe0ef81dd0e020d4a884c1b9036e231a3f8c8c3118e230446a88c50fe223324d7c89b135d2c6e884836506c62c6a884cc1506ce2b92507ca0f22125adc4dd4d478eda351ab01d6af2c055c467ab83e91ec55c3e2ce86a70d5e4e0ab86c3290fc108a6194860104515c2e3bb924aae133d1c1f48f50ae0f1ddc300924aae0b084477e52a590924a9444e57038d860c22a72c77906de0e92a1ec1c9010657b2970c0a125c147062f8846b2381490e1439242a46f0d8491b50fba87a1ff25f2c4af222d25be14288a891db12a47ff48e997ca130c25590fa8b5b0f3494f45ab84a6093c1b782468b4b1db413f86588b3b1694476859c8b4b143c2ced4e512de16b42ce85ab0b4a146c47448ed8a2623b2b80c6c30dc15bfe1078f16adfb1bac3b48714a6834d049b856fb834a1d8aa52c5c529495be63618304adef209414d448b8af615e424556f58b8a2ab29dcc77923c52bfe9dc8afeade71de41d256f189be10d2b77c7510e8e1b82b76c6df1fd31d443944fe39fc63fa2910c1bd24415bae0e59364add3018c96152d7a0ce40e415a9046a113422486082bf20554a060cc92568c634af43d58630911f4a0496b888ea9cb1b04a7256e7845e464ab72c0fd0d2e533a9c4c36127114ad695a92a504c11cc60568730adc736f48c680e102215b8619283a4adbf0c943618307032e0eaab6ec5970b4617d46f956db8d0e1272b6cd149262d4ee61b3877c95ff1df457f93b8a46348c421a56d788ea596ab6ad0f920c60b0c88643378dda0cda81dc28916d10ae615c82d11fd10ae615c8fcb05763f0215cc2b905a640eab69cb4b0a3628e2b68d317283e09cab67c51b15395b361bf8252ad9734046c556c98d06128ab63d3db08695b1659d827d16d1491e1b99246920f241c5c25569828e55a2b61c1bb0a9248cab60c51b1491483e2aa81bb241d5afe28d95bca0af184c1a182468a6714cc2754fc79f8e415ab5ed6bd16892d4e18e831316a55af65a6827f16554c4e2af9312920f26fc1408b3a815f243c45f827d120d015602a80aead732d144d8827d16555a0e51b8281130553f6b4183a88d9b1b34a7e4c5fad72317ab57d6af050e0a144c656bb8cfe1aca62fcc0118be2792b5cd6b913b60a1c5a256b9850a0a244d84c6f943e0a0c63756b7850a27dab5ac28318d55ac658c8a3301fa29b2b01d6b1148d551e361937698a31dc43724afdaa8e580c57e836718a1580e1ac960296e32dc42338b84935726ac13e8ad8ad27436c415c0e522f11fa68c2882b0fd129e653c9693062e0c4c60056b38a2e325ab58c99705062a3ab57c983147e0a2452356ad82424d8ab55c67f0945554e3609552ad471a9435585b087470de41d1530b8ef24c2ab4eca9106be29eab49ca6d061e2a3ab45c40d22c9317e1418b4c96ef45241394a0f941e317c5bb4ff7ad163fdc2618ffaad171314263910498bf0a0c62f5109850e0a245b24c4386d2310a84dd09b221130b63a9826e97cb43bc25690f294f32f9453c831d18595a1680184bf200159e62f386c107c557be2b584eca6c71b042814bafabde2ebc13d8c5e939b273413c827713ed27365d7828313992ede2d493629137226cb3c8bb6ad070664139567984f209dc4ff4bb793aa0a0c5db56158ee6199ab06c0771a41581e129805704992a1e1328a86abf346348c055d98c72557aaebc0a104e5149e37581350a4d35161438d44ab4306ec2a48586ab271004b2054c38a36298a86dc6cd2985422e84582bd1fbd415e86d90568a5b14b4969550f84861bfc1a95363847e44d298ac35f051e4c8c9b19314a0db41b4920550d8886596aa4fc5fb2c8551ee1049163007a09c29bfc44307bd43662e586b29fc70afc16882d51fc53fa67f482bd059e43627f4cffb056e3fa2970c1f704e549a693480b8a59f0d6493652c382660d840af425d84ba4602293c1bb0a92598c9708526a55316642d486b294030a244ef49c39402270c1448b6c94030a141438a00a53313840854af584ae50c23bec77d15fe2c3457a417f811e05fa90bc811106a11a431680992552026423488110f3202ec0318432866b4d0419a51f18b024b3a8dac42904a546761bc937ea0df1234a8648e7a5960ab235dc00b0d750eee0e583ba91cb459c08641858b86467205fc377069e1bec35940b98172061405f47ff898212fc7ef45298b0e4b84294426595361ffc54e877904ca263ca378a2b0716239447391711526119ca3d92c923be47c40ce8a6520de17ec2fa86d9236a0da490b8a9ea36b17d42fd86d31eba3d8432e911d23c25aa42b9506f8ffe2a7454d8265131e) (ReplayFast.packedGroup 6 0x4740ef81db12b2258449f876921b658a44adc96d102220d42d6493386f25c82481d7211266240c4ad837912e1256eb90896506f2256a4b2c97b12ca24dc4bf972106aa047493292611022150c2a88547106a25ac4bb92cd02820fec29d848d2bb924de1be972092670474469897b2e420d5449b893312fe5c8c4ad9739a4ca253e4088799109124ceb9083550aaa49844ad836f126524deb90897106f60dbc4bf8933926e1eac4a748f5826606dc2be811d012e5c841aa838903a202ec3da87930f2a47543fc882f23a209849249371259a4b0c0ad8231006e0a442a780fb0eff1dfc4138050815f047412a8279015d19b608e86330afa23d40db89392e420d541c4837f125e0cb4b57827d0ed24b0449988111012202c375854f1a12208c41a91d510c6222438a85bb24fe4a7c13085d50cda075ab9bc31d26e55cd63178d46ae67171c359541d80865072937c76b24dd487e0f6921f0bc2463a249c493264540ce82882c120655cc6055801e86671bb419954a9811201dc8a8521b8e4a19fca54921aa94304d490a94a129455cae98c84572cb514a609a81bb0a511e5e23881c50f2d52162349484ae4f13fc98e86c505515c664208870adf71d643a586deadc300cc06d84d702195b762f081db0b8e1b548b9964b2d47184c2d8557d8bc655f22cec59d2d455aa62ce96dca637167498d549f8b3a527a5dbc59d176d564e2ce9592a4f7167493d44018b3a1002747c59d1d1d5a662ce96a8acc31674b4c4df38b3a37ca0a2c59d028959262ce9648827b167409e45f78b3a17dab08c59d2c21590e2ce9642a5431674950565d8b3a598289fc59d227d01d62ce8074a76316749d854258b3a5092980c59d26014dd62ce9374a70716749c153498b3a4d228d7c59d235d48362ce920c822f167408b46b78b3a1ada4e4c59d139148be2ce922ea26b167489a51e18b3a47828ecc59d23b147362ce91cca2d316748b4514f8b3a453a8a8c59d22a1007e2ce801e8b6316742d856458ada4842b1ec35f264551fe361947e85e3203440487f30ff20bc2b1ac64f1a0158062ce91730c261002af1c70b0b1555fe134824e9157164c45542ef85de407aaaac6d92a2b076c83b5513ae4224841be88f8aa2300a4a6cc6712e3140660ef81db05aa4062a68c373020d523634b85510e29512e3a98666a81b068cb7d47378b361cda9f2c28927c948963b49224a22f12fc88b45a58c5e169257fc39315fd0ae61aa82b88423083c10840818b460202297c5810a5d158637a856082f300b40bc533783865972999c2792c89015e02b9554a47f1de4b705233a81a32ca90bc6f529b106160128184a3af1dec8cf50d5838658f2843c6bd2c6941f63b796009aaf00846ab4e438042390a66cc02119b13a0e0108e829c1f00847074dc78042371a6c8c0211b2134660108d189d0b00847424e6f804239ba740c0211d0139860108e60a0f3167412a811d247d41d60dd9232892b16bc24a47378b4654520ecc54f29a104560ec81148c1706d439b41d783ae182a838c4c72bc52c361ab8b0ca0bf06e499b4efda4aa5232715d7051dcd25c608e897104fa0a044ad4971aafe047249ec0a322c924260f78efc91ff076c11548ef803a004c08348d9a4ca475c13147f5872e0c34b7c4387928a04cc47d438387060e1c47f47f18a9e4cba35cc6e90dd61bb4a884523804238aa21fc02727690e1e2a38900870715542a789728663077c0ed833086ef0ca4b79433382665b92198c3252df10ba62cf85a70c050b9e41a929e823b23640ed81dd2896047213ac26d0e9606648e3424b811e54ea08ec8d904ea0474b98847a823b2364198811d29be5c9c83884672e62234a08ec33120be236408e81df03b60774a6f938f232a09b445f87590c4e1d4c4698091034206640d3933306a64d943b588c7038e2314461857704960b9c19988d511821fc418791b70a8e15441744333838e0e1c1be88c1117a0c3c1478133236e1fd42a98549119a0ba646587ad119d0b9e1c381df03b6077486a907d05ce41d2125c35504965caa08ec11d0662417c46c81df03b607749c7826d0e961d4c0d0819906a60ba4486890f075224249b4837b11e61eac48b42e991b20cc408e82e9065f146c47042e983ba076c136819926c9047619881c5016215dc46c827503b607741bb811d05120cbcb949265242e4e3c13687590c4e024499982e912790cbe46c833106ee047414481df03ba421c1979078823b07748389731066602640e281db03ba4e3c13687590c4e1d4c0d081a72666250408e831711dd04763b78383102a46dc4088543106a110421f83cb07f6141429f897112ee1ae408e852286ef2364198837703be076c0ee938f232a09b43a99513129d41c613a81db03ba46544b24377838a09d40ef828920e249849329217128e5abc4af85490a8e23f41bb8966a42f150c1449216a0e30774199c35504990cc646c827512c2417c489973112f618b42be81df03b60774a6f938f04da2344b9387590ea602440d0819926660d4c49f894d05d24d944ac42e9870e077c0ed81dd05121db40e1908720f241c4173c33106660b9c1748864ae63076c0ee9194a0bf23640ed81dd232a236413a94df2e62417cb9388d308ce259282fc59f0b4e08340ed860320bd5cc646c94df12f6234414397271e455cbe04c9372ae4f))))) (q (q (q (ReplayFast.packedGroup 6 0xe5cb90811d070622fc13b88c706620de41b79723118622ec45e88c511aa06d4aa040af81f60e5cb90811d038a09e41c180af06620de41b797231216235c479890d2a82245a1cbc11d11a209e41c1891283af235c28d891281f7002c07d815b8eee45c207dc15b0706075c1cb891501f622fa1cbc3830b3e169c301951483af5c8c1c1815b023a077c0ed815f2a2a55542f696f903ae250446189430c5e025c3b2865911021e6491088dc82bf245c45f891502be03ee07d890e82bf5c841bc836f1226057c4794387865254121c1c1db04560cbe36c822685d744ec800424b881610ca118c76b0cb108a62a794a082b71174005815b03a218e4b0741d183a2234c236897a83a311bc23588d082b7077c0ed815b03a2545436c86cf060a075c4a088c308e224fa0ebc11d03b64bba0e8c915117e11c4489415b88ba002c0ed86390eee199c36c815b1c5611b445f415b9226056c0e8831b12b1074648995150db23c620adc00b0ef645ba01ccee7265a3c5a01bd06b202e0afc839400b806e002c236800b2ada00de00588c908be2342005d72106aa0474005803702b60a040e89739007107460e280970502075a01cc15b001600e41149393006e0474140876b0c5e074444092da845308a4b9041d183a20472114c96706f6254a0e8c1c5012e0a049ec415b80725c8446a815b06f6231a0adc03911aa232401b811d001618bcb90835504fe5ca493281c70cae2044404880f106a475443e92cd04c216942d98937117a152405dc05122c2457201cc00b006e1dac2bb811d0c5e5c841aa83890072232405d827f2e5249940e386570aa2151c38388111012232c4678863106a1ad494f83cb09e64d4446640bb918e24cc45e80bb11821eac4624039806e002c01c815b023a1554b92915482bf1eac486415b823a0a0431780970ed6056c0af9275023a0a0404b81c503a2075e41b879b017907461f7939282bf07149ec415bae4223f41bc895282630a040e280ed812e4f7201cc11d00160a0401b972106aa5ce201bc11d00165c841aa88d1012e00dc01c8958806f00dcb908379120100de468972101da0dec08e800b050200dc0a781df0032076c2d380fb128a254c49788ef02623f3c147893b21b60f8c4aa83cd1fad04c607988e081f7047404b972106aa00e2076c00b006e25844be811d0502253445b88f480773f7c7e782bf1f7d00e6b929294806f002cb908355006e00e41b7892112ba4f944b34039ae420dd446a4037806e230401b8705029e5c841b7866d126100de00587652d5e0cb408e862f0c925c841aa838906de25c488480371192233c463857d013604d4375854f1a120e6c447861b10222024411883523aa218c90a929f04c2175401d4037ad5e5c841aa80370a9e255c9f2895e806f047404b87652d5e0cb4317972106aa00e445a895312ae1ae42be8135111e0ffc01b939301da4cbc47040ed8eca0474317972106aa0e243d487b123aa211443188a123da48542ea916d007719cc0eb4037826a047404b972106aa0e240e88831106e20cc8e888470fca1edc3a2813102be485413180370bae0bac033867309f21aea01cc11d0eca5c841aa894f2c51002eb90811d1206092c01c80fb00162534480836f124206dc4ac897d126a09f41cb89648017047404b972106aa07140ad823101da5c8c1b7892d128e25443198555257a4ca442b885923aa20bc8e892cd026200ec4868279266a49240328067001500ee0ed8228801722cc08e81d103b600ec00587d923d6098413c8229121903b60e28577023a025cb908355071222d44a989450c665abc490895712ba19b409a8549257a1d9c35c80ed26a908c6b908355023a09f43b7926124ca4a5c2a185550a92154c4088063106a08c44a389511296252496687730dea15841fd843509aa14e2118d6af124225e20add72106aa047447c95132d5e0dbc48288fb070609f493040eda652482442b85292d86181c431869501d903ee01c824b117a234405d88c481db1a4c80c83ff01f603b42ea897481775abc4678549026a5c841aa836f1242231c46a88c10ede46dc90482cd2d8500e6125972106aa04741c4832f007222f446488d1037604cc4b5857d0136231c93292611022150c2aa85490aa620d40c988d5119e232c966929f09ea1bd41fd9283119900e6197824b12065c841aa811d0712074404b87f50aee07141c397232a76018c05d87930f2a454c8ea882f23a2216c3da813311624af4957878502b6259c45c80fb01da4b3494f8261007208c43bf47b58726047447e88f126660cc447b43878fea07142bb811d012e0cbc196824b2e420d541c481d112720e1c47d88b512a624bca9d806301761ed495a87930f2a08c48ea882f23a24924966815b255e00dc07d80ed0efd24e608e972106aa1dbcb9292968feb0cbc125972106aa077c0ed8961120206dc49c8959126a0e5c49f87f503b6077c08e81b7072e24fc86d895a872f047404b972106aa0c3c1cb88110f325c9405d4939916e5c8c4be88f5926a5c9447a432f8496240c08e81db12ee09e413e88f1065e244c114895891e3076c47d822911e50cbe4bb832f2e4622c43d5851b11e122c60e8893911624afa197c977023a09f419749778496240c08e81db117a23444b588c704ee22fc4b6c601045525aeb9188c10f5623524b2d72106aa) (ReplayFast.packedGroup 6 0x205c34a866b0d6919ce0f482170b9e0ebc0e9817f094e150c34a866b0ce642bc3858db31cb61764a5a88170d6b165430386091b9919ce0f485cf07ce395a2e7c5cf1ada37f474984f10ce6368420c83eb1d0d173e3a687550a861c9c2e78d711bfa3a5c27886730a4239fc1f584191d1119ce2c0857f1926146c55045cf8e1613de2c084f71932146c55344f78b06143c1e68c7c842f07a43a687550a861c9c06485810afe368c6b98d9f1a661c2c10b89631b120f9c6c38dfd1b2a1aec2788c94842f368c6cf870b09ee16ec10b8d6f1b11085e10b81d50ce507a60f48da31ae6367c2dd81d50e16085c35a85cf1b1e35bc6c48673875e17648c845cf9b461ad40ea8d9f0b9e19ca35ac66f0ce21e546ca45cf8b02160c2e785d907b63622339c3b1042e368c2dd87bb0b2a21044428d81115a36546ba86b4842f181c3048d8f1bb635da0f4c1e90b7e170c75341e981d203240f482171aea1ae46ba8e1b019e00a40bf84a7281207ac72d87c712c64684736810102aa34b421383eb1d11085e074821683d303a40bf854303d211f427341e985aa00a40f48dad1b6235d46d386710ce622b20f4c2d502fe129c0f4820f1bee1c2c38f86a28f3716042bf8e0d1a2639ca38fc2d5005219ce44687c903d507a60bf82d50052129c0f487c50f8621d443686730e164e7432c467382fe129c35085930ce2188c32cc5810afe385c6898e928aeb0b440f287c50f8621d443686a10b2621a2292d4b5254e529227bc66b0cde34d46ca421782fe150c27340c999d219cc6d7817f0a8613dc06486590e3e085c2ba8d8719fa149407487a309d61e566ba8d7c8aeb1e542ba8d108f2b33a40bf84a7296a207c3e4885519551c7e674817f094e35ec6ee8d05042652d4292881f05aa1f24a5246598e3e36bc27b80c919d219642c18707810e11ea32cc58312d23552064cce90a861d543a6857f0e3e032421387270cb21c1c743864d0e16328464f808f0a922ca2383c58312d119662c18de91bee192c3858d62819333a4339817f094e16042bf80c91af63414109852502aa0b548bb80cf01a21c1c6e840c98e3e33a43398543033a069410b80c90a4a0554074817d0aea150c3aa874d0e4e367c326870b165103260d7819d0b060324062847a819306bc0ce85830192346a2bacce902fe129c292802502aa215416a87c722ee1e3ca1f44f799d219cc2c18dfb1b46086c27b8e5b0e3e15d4696852502aa526405880b508f63a222bac583084e25a474444f7843605fc2538aac893f26b44d38547135110f64d78a051bd10786043818282ff10f40bf858103c2127c0858cb101e610ee21d8b16847308e4a5244f3996204ac662449f887a05fc6af447f8cb231ca21ec4a9087a34740bf847f1c96132c0858d5c88ff10f468e85cb09824e7c6ae443d8e9a1d542a1872702fe11fc21e8dde88ff15fc91e847f0a8a152c593447f8afe48f45918551163d10f60bf857f087a342c58b443d8afe15542a78c888877143c58941e182fe15fc6088c0f0a922b920bfc17f0a8606740d28d9282ff05fc1be849f02fe05cc07481e1087a152c21d847f184a0de468f852509e6388425f86d91d2d13ce636831d156110f621d81e102fe150c0ce81a50afe023c1bc837d02fa3074633843d063a2aa221ec57f183a327434b849f01d212a47108d1f1d2e1b64292443b83c205fc2a88545087616042bf837d192910ee28481e18b0215fc0f08c890a1e32020f0c17f03c210ec21e858123b6321a21ec37d02fd10ee1be8c9083c305fc1aa814f0a8616040ce81a50aea160c2a386eb18e6320c047921106f205f46228c1118ba03a424f838502721da43ca931518661ed40f6924103c213dc17a87f1087633fc2928d4b057e1b6469c443b89e210ec279843d10ce14aa27bc385035615d43ad8e21060e36a4146843d09ee1fec8d641e18f3616042c1924103da127c0748c110fea399467f8e630a42149472f82251bb610645ba8d4b1b8a38ec73581e11c591fd62c08c830b060f3463947f19c2213c470547b583561d6c185828d235a1fe4404934d15351e6e2c08c830b0631cc0d5875b061207b41e68da88f2b0c7454d417f8a8606740d2817e8eff31f42318a1c88ff16042bf8c99193a11fc648474588d231ca383cd131bd91aee6c785211b291ae635a8d711a660afc69f46b5a4ba386c15e8da28d2b13b469a84e28d2704c461246738b6a16e46d1466d8ad61ab491445338c8a160c1c8930e8a6314c42994667a41a4c6a32cc46708d2323a319c38b0ef61a0a2ebc27d05062cea2ead319263914a62ed85c92a960f7ca388e7a890f034425c848689f31704264870b1c02225227ad727024214021c3d1a5253904c6575854f183900de23881308017002c49a851b11b5002e01b8777001618e4332803708ea002a198c2d51fc1074637a947882bf1b0437040af826a1fc201bc15f11a602bc08e81df03b622ec01b96f911860c4c198897104f60e1c45f403782be22ec46980af023a077c0ed81d1117e09ec01b81ef1186436c466851111a10746186815f11760474469862f065225c446381bf11fe17b40e88d46872f3e9c7d682bf1f6900de0ef81db006d057e0af8971015e077c01c415fae420dec1c3859f03b6169c3019077122a11bc0af433183be03ee8499021057e4202057c0af01f6)) (q (ReplayFast.packedGroup 6 0x25e64bc897b130e03f44c0497b81ea03e44cf4979931e277c07989a492ef36ec49b49759b7a0a9c08f970292e31dc44b5d1cd0e4d25a616482cd205d259e2d482a692cb051429e49638ee21b824afc07b0866017c127495d8486185a4add6990a7125663a487590cc9255e01191a10f1e51024aac14d0361254e06e812892a31684123494d85920b34831494ba78e078a4a4c7110e1e44b246ec9e711ba300a4a3c27905062e324a2c9d304ee27f24a1c2d5211525068cb81e6927f465caf1493b804a4ebc49949398c02281249bcbfb14ce0c5c5f04935a2a21402499c025070124c63038d42925f100435a492d8c6a1992490c28504f62ee248bd4250cc9244e31295f704e52446ab789e2921f0b547fc490d906e0aa2230c90d08c2394a486cc0908d6301a485c02529b124162898c989207184420b45378a6e5032480c66d0f6923fe85b839c8eff1dfc236957a91fb5a6429f43498692091a47dc38d2e361d6a47cd27106fd23de5468a77148a328c52c44f7809a13da47ac2cf05a23f7a479c75b0e4e0e341bf48f191e20b241588fe691e33fbc15e90cc91df3ea482381551f85239e31c950691cb144c5bd48e19372118c2368b6e91bb0a0c5a7828904fa309cb838b9891b7029c04e847a91af3f8c8198fc491ab5984a6e48d387b602046eb48d1a44610c2302c48d0c09233e795821b1f35233619e918c9197010401e81b091930394345825e890f19bc24348c7a6da047c252429985820a62431c86302c606c23e0c4df0f81231628181210219230e46188c5202213247ff48c5896212cc80148c3a966404a460c05b036122fe04c862d248518ce1c596df10ce20dcb5140c9819218ca45ec0c9283922ee06496dc91730324abe48b78192580245ac0c92cad0156064805491670324b6448b181922392456c0c911cd0f9606483e4914b0324a05468381921a0a447c0c92c95221e06495a890d303247f248678192597a431c0c9285d211e064941090830324a15483781924b2a419c0c9268920c6064934a8ff703248d747f581924d4a3f8c0c911491f36064911c8f6b03248f0479b819245ca3cac0c923551d8e06491688cd30324334475f8192459a3adc0c90ec506c606481b08eab0c34a1995ca8e9b06e41ac8e5124711c7e0dc836321ae417a035c0c90d0601aa384ca8d0a122a2235dc6bb0e122dd42888b728e13145caf346bb9482290c2848a448d6b590c37046a1819250741ef46958c9646122ecc367236d165628b8c168b07465c8c3458188e22dba27bd18b004a4f02279c50f0a36299a10bc5a30b36180a0f4c5d90b2903260648ce3042e07a46658ce9084a0fdc66d41e989ee258c27981e919a1085e1de83e7042d15fe09a96c28a4b142453344f78eaa085a279c0c9084a338a16dc4dd1bc9085e3508ce912c633420e9c2250f9906ae2878a96834b003498840cb93120c3c4c640c9819603243a6875b0dc906768b0883b0e1104c609885550a8e2ba20bfc5df07c5032e3ad80c90e9a1ad4370817f0d2a258c06585f50c0206ac27084f726ee06746f084f303d106763af874d033a03248e385430b02069410b89110b621994213817d035f094c127824306fd06ae06484f703a6085c0d78d35198a1d6c064874d03561b820d7c1d309ee05fc2a185810afe4964272801d1aea06bc2d841d38eaa37820d7c17f0eb603243a6819d238e4ddc0d2857f042e543c993891d06fe146ca2b8dff169506ae064875b03560c240bf854309ca444c0d781d31b1106be064875b03560c240bf84a705b638ec0d78e0a85b716041f38dab1c12392c16d82b109e22f8221ec313185506be2e282b10a49032e35a81af0ebe09cc3a6819d0192471c2c182270d76032c21e46bb833a06bc2c1847b010e031235ac0c902fe1d343ad81ed0d6a1b849bb8e0309e703240ce817f0a8606942bf875509c2109c0be84f312391a562e386948d6b07b40f48e0289ef03240bf874d0eb653aa064c4f7019207b470144f781921ad438f86bb09ed1d561f38cca8d2b05fc2a1859b0b921a5238fc5430eaa1d3439346bb99ea1c2c67746b98bc2180a35ac1ed0db2463a0e9c3e71b0d03260e98ce90db203220e9c0c90d6a1a8470283f707de074c66f86b919aa10646b78e628d73148466d84270a860694074819d02fa15fc6558155145d074e2c0857f0a36144c64981d31cca398c29084191cbd074e6b781d28d6b03240bf8cb109c21a861fa8cca8ce7151c5614659804a4e92283c5c3057e149210bccb7041e32ea0f4c3eb19b5074e66f852119a9032606485810b06074c0f481491cd907a60e9821703d203240bf84a70b86196433989631a9e39ac6fe870b1cca19bc34c8885110e458441d886d0d42397c29096670012141a350cddb19d63712339c5810b06052471d465983a603242c085830cb21c2c0a48e6a8cb3085c2e1817f094e52d440d8875077a074c06485430b9e138c2c085831aea052470545cf8b860afcae841d3842e07a42e786730d6a0ebc0bf854309c61a5423e8d750cd6074c2ec8db11b56369c01682bf09f1074e2e181d302fe129c32c94b51cae382415f86a1110a165430386091c82376c6e046598b86074c40b881b0b2a21d435082bf0cb2181c304879b1bb636e235ac1e9042e173c1d781d302fe129c2a18db31d4e396c2ec90af296a) (q (ReplayFast.packedGroup 6 0xab634482aca2d30484aa94fe19fc2002a8b3d4df001539b60f68e6ca2bb06d4981515586d25b9205fc13f017d447613e92a48fd316f43f450ef8be25872855c2872c610a8e16782d11fe9050e0a182a29bb712f46ed4cdb99b65a127f8cff11fda12bc8774ded88f2002c6f64ddb8986376a7f8c4ab098a3fc2841c9cd210523462d488d0a10744745b25025a156420c81295111fa925364a69386a23b26ec13e8b34a23343b47f784cf21f14426218841721e3157c21b5095a12a4286850836506ce2baa81cc2d1057640e2875c31f17fd435e8578a8d17fe0c7c5b450afa15e0c7418d8a44a15f29ac1908b4a9bff0c1ca79914e860737fc0ed8302a15b093c85182469a7312d469c9118a147093c19e8252a1432ffc1b48b08a12b2c9c63683631849422e6308369160541cea7992a0a0d31a0c281435384820d4a21ec43d20bf417c535830f14ed417e18b831d17c50d461ba824685475c84151835081c303840d8505387024b448c350518a1e2dca81aca21156e0c7455e5033a06640d45ff835d187d40d69fd836317e540ce58493fb15f540c6194837e940f0a9450382a6a0333244622835b18b9405e5a58b8706d22b12809ca8d0a26318a58eca310a262c72808ca310a322c5a806d54d002a5472621c6011fcd0a8e12182a3069d2fa6b898be8961b2c346215003a2a2140a6f6d22f1bd9400628d8fff8a2a2a1a7fcd7212c221b649134fe78ee65aa433086350b3a51427f2c05b048d3f8e74b8f249a6b48ac69a923511853f86043953a9faf2bfcb024fd3aaca093a3fac7f511653ed682b824e99331ddc3324c098d8231422fbc5f70eb528d63008a350ee632649be96a918121fc42ce4fada45e1d6a364c6c90eb53e9eb0887cc9f3f1ddcb5442ef81d20bba7b8d4af05493c2e1088eea9d4f1dcc3964c2bacb233441678c2a9c8318ecaf54211ae0a084410c8f009c770d04153407d9c763902038c07100fa007a74bcf0b041e3bd2749d02328124252744d141211a25a47e94e878ea61cb270dce1b1eb939fe340922e9ce707b41028e6d8fb6487a735d3190bbe538c1f045d58baa436a389c7690e264ab49a64e65ac8213549b14145828a14ea731d361157d01860cf8061229d0d1e25088ae855b0d1c07082ac869b0d440a1890d06990016002804e995732ac0d84b21908e2c8272fc511150d396e54c8a9b0a8e2a7a72bc5530aa22b223aac75526b9394e0158f9e9c97590c47d4e41a15a0f9c8514e3b87e20fac8504e21ae4216743944b238a8a2c8a46ccf4b1e8a0fcc7a8409b813623621f6cf8f1efa0fb47cc4e179c2e3bca70dc3eb1eb1385e1f58ef09c2300cc1da84dd086538361f583f120a5382e1c785b1199620dca7f4e09a8a21982701c7770dba1d747014e059692143c5a54e038eee1b74b408751110d1d063a090da9c033f4c16a909e962700ac7df494d96262534165900c935306f44d44dff99960c1a6fec1a70c4209ca6fdd3591489189699886249b47368c6114df799960c2a6f6c6170b6137a66e882269bc32d843768b869bbf534c51180fd149534762e085c5215e41a237dc3530df634726eec4e9115e09926edccdb202537462f088689b9b19fc30e4dc584d2089a590c09d2691174e2e985550a8e2c826e0c6fb0dfe49ea415c82b230136e69ab87b49b67177c81a4d33871a1d6c3ca8d329b631d740d485049b5f3dc41f88f8e9b5b3d146d5c3f11e95369e3a88da6960f155458344879fde43d487c90ed22fa48b42434da98a1e2a226d3c6171995368e55780f3164936863809472995700546554d9fa3024bc26cac6832431364e20791649b1f066c0d680c49b131d1ca254b1996325ac454e4d87abf245e26c0c329045935f646582029af707240be4cf5a7ce0aa2061c71d19e9030606180c1036135dea5c849c9aeb1d441a083069ae70e441378271007a352a6b8c03d041135be336867a9adb412c81882c11f85358e98b83de9abf1dc44334d5dac861b726aac2670615353e31d8255023a0e443bb96430eb5352e90f82089a7f0bec3ad44f5a34a13d269cc4cb118534d646184cf245510f65ff843d151934ce37d85b08d9347c436485b093b3276c4c3831713b11c263848d2d950e31642888c5c8e131c2428b850d18c5347e34687f5091e04a268ec6ff0b61346e1c888b923b9344650184651419342e0958ee09a135a64a814d058ee2074267fcdd70aca10da67ec7f5243133d6391875a99df15ac21a4ce982e2073a671cce3099613348794ce3a1e2133c8804cdf89923fca66dc4c5098e130488d4cd591720f7a668cedf1da60fa476a4ccb8d961b1c2d84cc5ad32051429f4cbb84aa0474321863f08025142308c6110eb532de36886d70eb532c61f78eb89957006c0944aad906605b40b28aac99472c64b588264993f548c1394c998e9e1d843304c959ec63d741f68f5898575c447ac4c09adf64e2a5dcc1ed0fb606c48a7886896df1dc43944b3b841204f48a781b093eb506422f89f48dbf1d443a386de96533bcc77783f31ded2c4e4a68fc895874c5c23d4aad825206c2521d0eb05aa3faa517c39104d217844dc42a3854616c2487c90f221926e6b2187b4935b1dd4a7e49a7911e16c24cfc2f527a52626166905092ff487c105497d81b2007a4a1c70b0e22427a177c94305dd25ee2e584d52d75) (ReplayFast.packedGroup 6 0x8446fd86c10dc2124c297865d084e093c66091408a5f11e40058f9f0eee19948b78dcd245d124e3bb82111bf61b04370868f26765b4c2fd847900163e7c6d6845d0cba14bc47d913f054e2edc51d8f19092623dc8419169116d3406a088f44916f17ec23c800b1f3e1ddc32488b71a023d4a45bccc7207e432c45b82bd049e09343738fec9a0333047758611005a34047a4449388f2002c1c587e123be0e8c3ad938f06aa5a645228b7f158a2d840798492946f28fc13e8a36aa07086477954eb811a00d2a71c1032601537e11f947aa9a7005485654b58b924e7a49fc5bf127e079a9cbc3e1029200fcb454315862a4e5aa59d623029151e600b9478a853137ca14879aa72f2d4c9cb5473a8e63c62a11c6130e054336b2d942294e329c486654af89c25bc28a0c1dd116d408e3a886bd1bd925de8a089772046427a45bc8b7285d3c2eb7796389c575934108421581564a1a108ce2b1e16084410a5205a40a3d2aa52c86722c51a8e3518fed098e43caa50c4d30869508e99d83db2846179c184549b8d820f82a3dc5e128f5526627484ed0abe344aa46c42b09cd521e70884309bf737ec28d88e4947728ec28d8b56a90b005400b95f5117951e600a814d119551ce0958ecaa897172435c5441a9fe458a351c4c3098a3fd234ec60f0c261e6a2c6c6a30b1a1a729d7c1bf2b6d485616890e697b7151c9b5879710ae062c422921496a72d4c9d74a71a1f20afc821431594e22f6c531831514bd2f6e190831917b543ae85790eb15194aee9438017257550fe8a494832c6550be36a86cf0f6a223cb99542b8a9e285aa14c67d0e325ccaa0ed179229213fc28085e9290550461f38f46a6bb171c35c4fb188ee5a92699c6cf0daa171c28c85130a360c4c5ba8b7b16ae1a9c8b48fb123024cec100920d1b7a34cc301513b863a526a53bca7714dd42367a7870b1ea536ee2e4960a97c32f846dd8a6697c3144c18c8be094ef146c6124311863e0c4453a850f14ed40f615a901e9487290c81e50238596408a845c0e1055525de8a0908c926f24dc28989769cb70aa48d296ac97cb4ec42294b23a47a15445914b1b97e60d6c61248ed9636422c5fc42eba2760bac26088ec85d744ec5f282ea9bb74de49ae4c819902396a66dcddb19b532062888c80a817146c53253fb987e0d7c63653f585a2568a487c90f209928268c682b888cf133c831446588ce119450e846918f9119623284711411235e1148b7e9187128446142b98572235a67fccff0861321e322955e9903321c2a38c80a04b05c40b481b096274094177803b28122c4a9f3d72102e65a6a9eec6e30d821054628897aa78f5a6429e531b8c9642fa7eec64b1fb9369e3ae874f0db931fe3ac8da6943f0aaca8088a488cf287c650846718fd3efe98d8fbea78357a49e08a5b04ee2a3a69cc01f01c303740704d358a362e52461cd351186133469c53c1850a5702842d08514894ebe51d830f147d4e4e5378a25232629829c7c51b210b42145104b97972e5af29c3d2cb08014a861bc8180a10b28e451e87ab14912d4e18f8b52990b4a8464249e193c6261c28889e09833308c536851118311fd6127908504a514de29b87f4a6b34d645325383864229929b0d271231925a64b490211fa20b54849495587160e7c1b78954a6bb50a41bf4a71863e0c6c1888a70a6b3146c6084b97972e0a1413d8b8c948f5a0c5235355849e094c1ba93daa6a71a04359534b97f229941908b469dcb1d643a58ee52a0d4d16200859d0ae54cd684784c51fa14cce8108fd1057a4202997d32f0d654cc61b793daa65f540444746118c1a1842996c9b1169a11c45a5449989324d8a994c9032842219a7efc2a5281d25a64b48fbf05963f7a98dc2d3205d491e0e49246a3530aec1689036972f300413b8b96a16b46a48164d4b90ce352a842c23b06fd38067009022a04f409c84282bf21694c4606c95b0a61f4c0c5a689b105022caa981d30304f20a1c5cb530393ca09ec4e245958a1a16528f0c7790d864782977d0a305554b6e3d3873aa597184c3078cb6a57f428c6de52b5919a13a2941c31b063e2a1a8d4cfdb05aa4312177d1a9250600ee177803a9f4b00b47d2472b8ee21caa6d8cdb10d91486eb6c9346a423486c90882852c114abe90c88aea3e308fc8f852ad8362099cb8148d18b42166446852a78e220564b1b52a58b42166430152a1a542572455752a18a1a5aca94bc75b2bae415a916c28724592ebe5d795de9ca7009c7294fa5804a00a47d25295827e3f92941d02528120f0481793f5203d49d63a887470db9486e90d8b0aa4bf1d643a9868d27610dae30a843485330dac14c5249a4922db292ec5551455492613f8b3e91ef145428c88f6a47317c4b8f52358b7252625b8cb712b3548b614289fc96e3130c25f90a68fff1ffcb8e84c721811d1623887448b03521c5b89487290a1602915d20d04e5487e3dc9300a437582413b8ad8a423582413d8acea3e308042d851eb999641ca895d12b0e053bf698c85eb1df90d1e2538346a3c30c94ab848d38b46234a47dc77711f51a562d9869486670d7c19951db8ece52328d7d1672e1d46ae2df9400a323134490d518fa71e4c6a5dbc599176d43be3b690ee9c5b009c71647378b521cda8bbd167270544d68b391349c771a2471d46058dfa18128b9c46924bd)))) (q (q (ReplayFast.packedGroup 6 0x18ce3bc86329c1b1ddc7254bb983b62ee2431c02f10c515d62dd85749a2b38347794b278ee23882389c3650e252c8e68a8b23164d344616590e498eb4384608447f98ea11fc6884fa39f6e05640ab8fa29fd7012c9da9207046d11fe238847e929700944a54fcb820a040c00f4fb79fd643a40aa8fb69f8b02d475e4fc382563b620e0c1c120251b1e2d186c729fd290e906827093131ee40ff875920e50b4e14089ee85470a8c7fd82d313123f12169c2c7058a3f2a151ca430546412c1698fc2ab371d24acd5215a42a5b5416382cb20994856b6a921520853fee16482c305963feab5fc0e105494b6e3b6839d222220340c792daad770fdc7b156b39d965ac616a8ee6ad531a2c07296a8ad5f09a494355b7864e08ac134951cab070a24ac14afda2921cc4adb445788ae4c6457e56a9aac24ec48b24c6f88a6115401e951c845311f411449c3938631bc5c444bba1723f6425d90c0ad4b105430e83d71b2556960fc95a4ad4707e4980569dacb6115caae569ba602082ab45c0db1269597eb2f803a867f0cfc1bf56858d0e13fab41d56108b12796b4189e508da308ab41c46f08d6278ab40c38d0549598611e961ca207440cb7a904c9b27007cab08d92acbf0dbc15349cf939e2f2a34dc69b03c95966b2d822aacaf5afc9e0565584fe2e3ab25d13527a55906b2a8f1cab03089435c557989c655d4252548b9f223dcc1f98f9aa9135604abc5135a4aa44d2054d489015202b41ee42bb9e560aec78b5135a26a596c2cb948aac6f3dcc15f8f30a0bf05ac82f5631850e3062950c56d25410e1e1c382a6ac57083c7795575aaea13b2b12d07705ea1ef2b11ce571cc5587683c826cab4b09a498049e793ce0d74ad24ef584363bd2b07c62f1729582689a9318a3bb47741395605953a263c1448a86918f168c68988c6ac0307740fd8269137157e6115832727a557d65ff82891845538e08294e29403304c5008bf89a7307b43ed81dd04ce07e411e8d38abd301dc044801eaabb4bc48bc93d295770d5c55d4fd797f230ec1ae8b0299435574650474d8eda1d3257ec45508a602acaed49a195fa3f5c4e18287134144d692a965b226a589413655e7881647daaefc20b064e081aaeecbcb195a273e28889ce82f706640bd55d183da1f6aae5c22b064e21a2852c4a9214957269fb8cad0a2e2f2aae0ccbb04dd56b6137913504da1d643a9907901b256b25f4d4bb1e452c7665d907904e12c369d9810d229e0364185416f82de2c341fa8f6a961b05bc7c6421384260b447cd421385a2084c7884a83ad3a0d5c1b28a828efb2fa43be8aff161928b658e851b0a1e28b2adbd319040657ac01e845a97d32bfc5f4877c938311b423589c0ab630f5498e55a98d16138a0f7c1ef13a54fee9fd875aaac3029cb984c1b807a11625f7cc4f0a122fec5f7835b18355406acd85028a4b145c2925067a0ce55820b7c3f107ee3dba0b3c16f02ce06c29d9c00f27654fee7368646a7af130c2558e94a3534c7c8a2868925b144be8a7830aa2371bd4b6d504fae2a413a870cc150a8e303a623d62b18c20d5c62345458a8a15446104c4fa1c24fec1b28357189d398e7318b748d931d24364511798ba2c5c1b38c90a1c72984537835b14c5438658d8bfea09f445c88d84ab225d2c9e593854b163d0ab69eb82aca0731bdc45a46c98ea21d643644efba072413a156c2051afa0ab4736405d81c60172774cefb05763ba257dc2a72a0222d24f3cb2706be2bea3eecb9913ce309c61287dd17cd419e8d490e0a07340e483382b721c5568e6128aeb06c22fcaacdc7510eb21d7436453f5ab363242487d3f5121d566e6198c83188a4c5464453f5a7ea418c1698fc8aafb2d0c55b835916891506b4c8540aaf7155c562557186ce4982ab7c76f0afd55b600b93aaaabf47343945555917a06c435080a7003d517ea2f858a91830164460555381b22292065c0cb13b1550675f83f51d6d544e5818c5b0a9e3182a6fd7091e89526e5ab8b4b06262912a08c6bf29354bf6253921925f94e3e5b48365170d4c9e8b28be501560f8284fc3452845408e35f9022a13b1ddc23c800b11f622927fad09f213a1c2c84c4047824a011a7f6c609194d338e16890f2808f02ac0234cdf99c63fb466f8ff499ef009c67b50cb8c1233da030c1a700c141a60cc964902f9417e0818163117a007a81fc1b71329404e0e281bb130139fe0168eea8ce715543394311844e0c426d4d0130a3636a26e6d05f09e6146c2878a75861e29d2188c3111b674df44024d33adf20c5251bca37130533066d985b12cc241a2653c5bf194e07aa5f0cf5505aa3b3a5a9c683093928ee31d921e916f22dc16582b51dd122de7a082b11df514be12185b0862311e40058f9f116e0c42249cb4b169e2adc8c98b428623124c3bb852f0cba28ecb7786e110ce1b046fd831117c128ee249852f0cba117423c800b0d9e23ec1088dfb2da64cec5a987e1074634cc842452f8bf61ddc4ac86e10a5e23de1088dfa892711e40058f9f092622de51d865d116e23da51dc5fb08f2002c7cf87772c8e2564332916329fe39fc37048f78eee11e400596ef0dc2219ca4f94df040922de32e81ed0fb617ec23c800b1f3e1ddc36788bb111e50bc47d87b528f644fc95d92570332069ca1a8fa11b7a4c9cac244938bf611e40058f9f0eee) (q (ReplayFast.packedGroup 6 0x41dc8328492a48f00bc1be50dd8026007408650bf89a64e9a7d2d4f3060a1a042d84e539f4a394a858d341258129d613f95b50b49299e53a8a66a057145428d8a52910709fc2d2888324c91a6e2e1869a848b183c12292969f6b133c11c4fb38b8607943e288750d3e4e7433790dc9f37093cb03824106fd3dfe66396f519653a1e84796f52041398e84790212122424c26496f497071d2c74349ad86f626b25bed2471cc52dee5be8ac5170e2dec24694c496fb3dfc2aa854916fa12345c14f7f95822b2424686729def19743cd49bd88f226fc3bb800b1dee26f42d386610c6a564c28a89ba9ef711e40058fe69def11e428789be9c8f10643984db98bbe4dfa258c4b1046934fe3ad82f71169306e9e98c1b0415309e0d0968098330f9c7bd4b2185f60812503cf9b07de3dfa2c6d4671ded096e385858d04b645aa27bd02b217e42c427b8fb292a34c5c3228d3e921b0364486409ba5ba021c503809b2c420dcc7da409b8136281c04381c92bda0594a268373013a093c4a895ca940f021c04d8ccf021654dca238477140e08942fc86d30db6093ca93929729b63ed2503c09b021635bc9b3837f0136042ca9b8477010e513c1aa830d04565204851965b2c66281c22e96e1084a4de48328b212db63c92590c479184e4c6c9454a0788f242a48328c188e9b513ca2381c91642391a1bec37904a5026e96e93670136021ca9b953b08ee1174a238355044a0c342fc85ff064e1b4c36d95271f6a0df46dc81d10a8610942b5874d2aca46dc6d48a070f795596a9e90112b76559462e55bb915e46343de556588f232246198c45191e2a6c09a8119051e0bc4ab3474d88f24a2c3a691b714c6145c5fc474d98222ffc5358bf30e9a2baaa93c24f08f2428c120823b2a1e191c94b4fb5849e513c81881c91c8e50f4ab28fb50f994c6ea938da8a0731dc4394903916dd026e04d953692ff10ac39746518ca24c6a2f1d2710647178cadd409b81360c8c0e6822b010e511c8d180c504a6232c7da83a112fd59a679383ef1e3d558e36092ea85df1d4c12492668137021c12982ef01351686273842509d10bbe115824f0b42428c1bf96691c8a1dc4adb88368137026ca2785a1290257e4b1984a72272511cab1803b05de10642128f251ade49d429f96db89e61a4aa40c24f045608fc11d837f29025802ab1d44f08f257e4b1987bd183336a460c952789e6549a945cc01236e308a04dc5a1049e5b6c04d823b06fe109494548f995d603d4535409b8b425b6c1aa822b03da11e4ab18477084a1064792928b11f2026a945d22925d51686a2381c91c8e50f404e928b0b42572ab6dc5cd049e08ac0ed83272db607ec11f823b04d226e41bf56dba7a6558c854474d81ea1d32ab1d6db08f21ef460950c78ca2558a650cca118d9250e845830a8e1f1c3c4a190c6a18342fc38690c0984f04c4613509f906e427c3ad57058a4202eab78c0231d955b962dd85b321895b76b168ceeadb711e4b2ac5190a2a550ab16c1d112061c9a945ce2125151ca63a587530e5158ae19e96bea24b12a425f9124a4ef58ac7844d5d8b9a357284dc5bf24ee538284bd09b212d544e3718c510d65269e2e586d72596269aa06c8b907c14fc61fa8ef6a6db436c9b683e29f6b02747da4f6d895a3db21a4c6f716dd016e02d940d0c260d2282ac3dd07b60034b164de984d2487a12fc2f527e2097a609cbf92caa304a638cc71182134766f4822c9917347482a4c7188d6304a5e0c1db008a007a04dcb2326b648f45e08c8b18e23224a89862f013541468288b74adb3154c83a4ee99dda3ba4b6ac2b705a23d02b64c16f27565c5ab61c6ad2c3144c6b2093ab2c5d448679490299e4a1c2c795501b9f223bcc15f8f369de3515cb1b83e71de1095e80e901b04ae40a27cac47707b523c6478972c8d3319b49bb45b58b6a1a6277acef51f29309e5cc8c2704fe300a778d1211de141968988f3c9f7b41947de4f3d9e7a3e6a898c3ef28ce448679982bf1efd4196832913109ee44826bec38b288e468c6be4967a146259c85656b98d6e513ab58d46501895a1635b80c4ad03069c0739560a98b153c2aa8b7ea07f06d481f49c5848609324a3c947138931a6948837e80d701aca6284a493db52141f141ef93da07bc4df4b07960e31a2782cf1d1dde083c78244918036124480144f5a63a13d2b11cc111c3a2992aecc1f7262d55ee76596b11e55540e5fc88a918212436b40890c9f5705940834d1ba4ae35c413748cf9a3609ca091c75921b60c2c09195d88d97233c7d543e58d960f9281bc8f11f920acc81b4db1ab365a146d8538f8aee15ec2be8c76a6873c8c950d5031e95491eb11957b170d47fe8ff837ea45718ecaed52078b3a590c1f251c19cda082a2a5c54b188d3f969c78b4a9957091c7f280591955251e4a396b8938b26c44ed827713893f167c58fc51e4943a610d8ec4a1cb51cc5324c75958a145c5104c3d96862d3c1ad8b44983b2c141ae8c3c8a97313c28b8a828a8b31d42a28c250a963072671c2c319c543861518e33055d38362fd8e0c8aeb1c342ba5013a6860a8a637c73118dd3fee04792a09f3f459c9154e4b8ed64702710c083248d126609084988b4f169c7cf4bb7a2ce2eda4bec1df12f9245600584791229347e0d38d1e92eb1a044ba4b3b83b62cea517c1db145d) (ReplayFast.packedGroup 6 0x7cc6938cf919723372002c005277a08e43a74757800a08e46c793bd07220e2c598874f83e6341c67c82bf1a5507ce6638005246608e464581f319665bd42538de483e71d5c1c687610e9e1d741c8838b11e6365c0a792d1049e4f6c73a40058472331c3ed838d0ec20e44806800503e6365c0bc87bf22be3a7457a96c71b9107ce663923303e65bd436c838f071635fcb84831483e712f46634101998e04046d381f31d32366c91984bd2de904063ed8cc71be2366c0bc87c723423594692838d07163a9475193d51c2a033c15e810106fe1c94a038e988203331c013814f075e0402752ccc71b36523c6b24d259d4a3492002c0051d4b08e402747af836e4614a188297087e50042ab8765246e1ebc9c04d699d4a523c6b454418bc25102a92c1db245e18ec3638e40a967511c6bd5467aac2115205fc681017d5196acd9002a8ab05547cb4efda83a3bf2015c023005550a621b843508ea375a015c02b1d6d0ebe2628cc683d30ebc0f450eda1da3bca57dd6c1170d23ae23c82a52a4a2bec06e88ea84c718bc131445788ae2812001c00303d514deb5691790551068e0d1853690c708e443153fd80664ff281fc1dd28cd1b162de9186873b06fc1ce4491802212422d7c5af0d8940360f994288ff708e43fd435384d240320a3c14706a53eb60dd903e9a3f11e400581ed0fb61dcc7d64a438412168c0ed85971486080a0d4c1a91a3d50beadb822ca5b70a1496d5327a7624c9a5edc47117b550ae2e3942ea5774aec8b1495586f2255282fc02f20bd43761c89600961b437458653f9abf208b29cbc5df272d0d361c6834c8a6f065429b52ad87224ab2319c1dd0c654f5e0ef96a88d8b168c36253cd8bbe52ca875c20d21d545062e39140a3e307748f84ded8b3a58e2208c5b1082237b238bc5550ed604d4375857f0c9e1c5a8f9c6ad2c7139460df8363063a39448f951218aaa4af48c98859045e4744b74824e9fa70dbc7e94ff3a24230527ddc03309ae4932700c09b06552db67008b6d169e0d8c5644fb78bf208b27d1cfa31f6e3eec0a98ff2a72b02847cf5339a19a4c72957c0a122ed140628196790a014a8e667897ca1db00a476c50e387ee3c9a860cda92182143c28d8aa514aa4ce44c850c19b524f342898bc914264ce464b50a587ee3d42840d0432dea43b27fac4a7255d0d461298351049d3fbe20d87309f730ac47a04d0987aa1052541ca8321c51b163628d0892232444231846d180d3dfe0d0819902f93c367dc81551fdd3a860d383071ae1174e2e995fa80f300bc00d8079020d3a562aa942a9d17497c22d470f9fea1c3c8604defab3e323a6f3c4bd2149374e31f92a299af1ddc3704b0ba5aa2e0c3da456f9616560c4d145078d1a49ea258d4552de911966fc84b71bd508e611c846519661f6c10784b1198e374ca5393d72de908e62328cc71ba608e42618df8847332cc6e98df900c611942b78dcf08ca331c15f9233047112c603184650ade331c6e99233196612c46fc8dcf1bde132428344b19ba612c475084652466331c0178f7f094e12dc74544b188ca331c9198cb31ba61f6c0bc87c7103a00bc7bf84b1094e13249d38e9488cb11940d6819b28c9119684083910716335c4d78dd3084237e43ab8761035a1d3c7868427085637d46f391651bde1c2c2324cd79ba61d840d6874f03361d7436e842708425ac48b2893919ad420691986491ba61d843a78665084e331c6598c8b04661f0c4368429083a5bd49fc91870b1639f43858e749ba742041c7838b062a42049ca9711010e1d843a783910716374c33089aeae23021c840839107161b64b8789af19795c3e3ed81ed062137366e68da8a1035c2436c9080ae131f6c0f682269d174e9c74556bda25e0c2c03f944e9cb3251c23c96bc8f3f009c72c44f580561e7a250c4f509415bfe135824e9fb3131425e8fd8a1b3136c86c53b7941a49844fb51a9a30e01349db434b827e46a41a54fab81524d1a06bc0d71f5557fe7aa82bf1e59546604d822caa135464af754d181b2534498f4b07960e57faa6bd50929ae2adaa84c0f32a112c863a887491cda2c82b6dc779064a5c0250dd22d14355a060318252a16f06fc3b685f1216e0e7271ec51f1c79306e9a38c1a8d931b2427f4f1f87d63c7aae8c7550bc20842ae5c225289556d627092e2aacb049cb25555f884e093aa93c5f310a9160e2df858302f14d3ea7085bf0c0e013496887bf213645849a747df8fbe22727dfc4270cc53806700836906ce2d12700cab706ca2af247ace0111ea3efaa62c8cb2c99483e3768361241d49a6144926921a9520699d931904b94a8e37992a2a8cf4834aa653cd932a2a3452c9339155d4ed6b9087710bf217fcaaf537f8d4a49ea7f4c7491fd1489eb099226a6831a946f9532b88f2002c98dd6112c354be639392f90de61bc493d4e539ca60f0229ac53507814be636f8726a5a300949e6943aa5174ed49689400a4ef44fc93a5219894e48648275081aba208aa145c59b0b2e0a2a835d1a526f24caa80fd01f2dfe41aa5d8cbb121b5250e41889429f5f49dc79147a3a1223f447d7908f21021e8c84952478d864be21cec28506420e7249ac9351bf509160e6877907524d9c01783251afa491c1c59447289e23ac063845d2346003c00691e9049e16ac4b3836f048a08bc96586d32cf2))) (q (ReplayFast.packedGroup 6 0x2f1659a8b750a3629025e1c1c7037e2a6a5dfc31b27052e765ce8a73061e29925ddc09b044d2cd6529943d16692e7618e831717bd2cd65298b3501421fdc1c98b9d0bfe08948bb85a91776021c1298bbf06fe51849484bbf945e093a5ddc0a10bfe45dc2fe8c8d010e511c5d1d1ff04a52e7652987f70726378c2fe80870fe92e3e11d824e966b294c3fb839304562cd419386d900092cd605095d71b8a09b2568d25d153d294e529851b17851fde74c87792c3e3a8c5c78a871d324d9c59a831f0ef211e45e281cd15a2018cb1d83ab07520314a278b9d1afa028c04f907717761b4c8df862d0a0a2efc8f4836f178e1fdc5d14ad19d462e3c5438ad101e6042c0438ea89d473a6405081e09d3b22c401780c49d33317473ec51b150d39d655f8b7516ca17645bc4e539cda47042d8920d0c2d38f6838900f1dc535b64369188866335b4a4982bf066138062df8e009c4f21ac8af94311e25385677094551d8138062dd904a9bf346b419c8133162937d617a8e3a897712ec25a84cd217537c63b29154800b001470048eb800a23aa6f5c005297d378e00295189617001458548c1800a23024a1c00512851b2600286c89ba30014a62409b800a026a6e7c005207134fe0028d3e9b930014a064951800a25423a6c0050e9936d60028ef69b4f0014b154d9d800a427a68ec0051a39269e00289a69b3700149c34d97800a5afa4f6c00513d901ae002806a995700146554d95800a417a6c7c00527f5059e00281669b17001484e4d7f800a554a660c00519812d4e0028b529af30014aaa4d69800a50aa6b2c0051b293546002908a9a970014a3c4d37800a5212697c00522811a76002869c81c300140704d2b800a4092693c005259533f60028cfc943f001450f4611800a1842692c0051a9533560029296996f00147d340c3800a030a641c0051ba12ab60028aac818300140604b6d800a335259dc005196d24060028900937300144dc48cb800a232a4fac00516751a8600286a0917b001445e48bb800a22ea45cc005117122d600288b480ab001402a48b3800a22ca458c005116122b600288ac914b00144524683800a1a0a447c005111d221e002888690d300144344847800a211a420c00510811f9e00287e6906f001441b4833800a20ca3f8c0050fe11f3600287cc8f6b00143da48ed800a47623cdc0050f351d8e00287628cd30014334475f800a1d7a3adc0050eb506c600281b08a17142c28c85131905142e551850b15351b361bf8ed08d8f1eb424695f2832b11e43bb916f017e591ca5b81950cc61804a4e82791e45065623c89fd0a3626320a1c6cd065502fe4fa846d2831015e11685c72d1e001405f85c703ba1a7436a85f924f6223c33e867f0d0237149f180570492050c2b48195033e04fc1139365227a0c0c9e983b18ae60bac4768464817f171cb4782492de60ec436a80bf02165ccc33e867f0d021b1c739831504223fc45b690c9168d02fe00285c704920ec434e93e3017e5cca646c00504d222ea1d8c1dd000a171c9d183b128552c8e591935b247a32342aa8c889a0f15540dd92bd23a64b0a1c8c4cb0721340e1658ee299f306f405e49c1938226fc2378b8499974834933492192424922663c16f2c165c5a44dc00f198d0bce40688090fe61fe4a5882f28fb721648e888570ff21f6c96145fd8d561a9495745f783ee2edc8b3863b113617dc2fe8cca99bb1b942ff892e998f006cb304cbdad46463a65cc94d277623c22ecc5550bb132ce31d83ab0c664a024e2c6c10f5923ce00291670c763e9c3f0489ba6fa17de00287730bee198240cc005265d1f6e94492b28f8318ecaa647afa3e61ab437a86f12af11d86a988b8c8ebb4f6c20e82508eaf102c22d474f8986131477144f581b21f02232cf5907ce3d5a21fc2171f3e26ba203d2f122d22f021d8c63b0c050ebe18889ae87231324771438f806639721c6c35525b90e2e01285bf251508e6019802f086d07ce214825083df1df41aa85db049a271411d86468397072c19541ad84ca066e51080fd147105e61d8804d1c4d040620c845a800b00143b0938b0201001665e923307220e2c0028a370fb60e3c28d96c503dd001600281ad03365ac2080ccbd000a06b40cd839107165ac4ad34005800a0fd4663404f86ba27ba002c005009e08e4129404fad02013a002c101000a07cc02780631b1e0e341c8838b049e4f6c21f89af02f21f6c0f6832e82f3013c0318d8f19161194645804f00c610d46638d2f1ad20ebc3ed8cc702f21f0c43687bf22c2129c1c8838b1136013430392d1080e38f4a1b4465809e018c1c8838b0862226c6638e532dea205c6ce8d8b22c20f2423d443f87220e340278063049e4f6c66380270fb6192427a8c8b087e394c2328819041e21b46ce91871b1513d636c970e88cb5bd4b658d9c887f1f6c6978d690b060ebe6a884cf1cf907ce0028d3703e6331c1c6838b278a4f546f584651bf203442e0917d103621d41d784f52742571a1d7c2d51af107ce6638dcf1af20af41d79408800b04040028df5198e04040028d790b8a48cc11c8d03004e079c3e1886d01d20e341c8838b03e636d49ed8de325a24e84a1b41f38b8a009c0f387c7103a47f43e1886d0f1e1efc8af93df0f5e10fa002c239000a150c1c68391277d001691982390eae1924002824f045e) (q (ReplayFast.packedGroup 6 0x34f441d82971ab5187e088857d19b211d42bb86c91622125c6c28c0701fa32ba088c84d19b215f42bb8477152a213c63e861f288e0442427c57d0aee1b24588883f092e17041de81850d1e1cfc0c6873922ba36142728c72909b336423d85c1077a102c21a483f892e32a40a981591ac120b624b8ca91ad6055474f46c999b2053c2e085790aee1b2420d85670ada3224414c4c50e8f125c65485c1004e12dc6a946c999b21b2424b85c1077a4e3421a84432c6620fa364c6c90af215dc2be8c79271e125c66c85c1077a106c3a3848d09c91d1e2bb857d092e1b2466c841b0b8231cc3a384bd1ac11d1e2bb857d18e62a5407c8c068d9315e42bb857d18f217041de8828892f1b2424b85c1077a1d1c08588298ace10d23a3c497295e0612364c497030a52bc74d46058746042a2dac7eb052d125e2bb86050afa16d4639857d0aee125a302c1850c0a102c9cd460599b2110c20a883e8b6b33640c284d9107e16d422184148b6b1d1c0c284d9107e15f42bc857718f2258430288290d92566c2da8cd9030a1364416883f0afa15dc4b08c7b0af231e48bc8c2f0b825434adc847b109a315403781cd0752091406b9312909b15f42bb8a95062e213413f95d7177921360108743030e0fd46a3482d905a20feb4f96a0905b11e4005818509b21d1c66c857d0af215dc23a8c790c0a20b42e38e8f0bbe1b22416c5770afa336423a87470af231e43028479001620a4acd961b0d8d20a635781848e8f106c66c461f8a3236122e7c3f50b8332a46648cd90832061497285c10a6b354c6b585351a6117062128ce1098239dc6cc85351d3d16d63a386c6896b12d4b3745358afa0a6c8b0886b105a1f243c88743030e064439c85bf29c224cc9219186896f59c48ba93ca89174b940c242978cf2034c24541858b6a12dc0c285351a520a5c67984250832348cb368d168b6b12dc0c28535052e33cc21284bf1a4514d625b8427052d148eb398e3e896f12dc14b818519e6148c6878e551c9e14d4b368559883a38fa29ac523096e3dbc727452399e6130c29a84b7052e148c74f8d99005a133c2ac4523996a33cc016852319d914d667984b7030a348c2648535005a33ea2acc41d1ced148e2e085228a6b33cc2e081851a52348c291c5352cf5133e7119672896f0a5c0c28429083634a46878d172ce6458440b8f59098633ca14bc18519e6346414b8523096e3a042ac8e43099e529c6ab4559830a34642158296896f12dc2ac4523852e061468c85230ab310ac7214523852e33cc74285bb030a34646c8802d0782205c8b09673084639ba14bccf31d0a3a0c7b782971c8659ec427881b1d490a5e0c28d191d063dbc7428cf3084259b4737418599e60a5c74285b51d0636442ac8e81097e59ec429884f10a21f24437888b030a33ac62d85231b8e233470745b5852e33cc7428d910b6a390c26180270b760f0440f87c900c63bdc73785591d02217c8c58d57057e134c77045b5883e39bc6c8857d053620b43e487910ab23a04012885f27963eec6ab45598b6a390c2e78e6f0ab2107c74145cf8afa0a6c414883f280a3e9c6c845b5804e59d214bccf319da16ec7f985b5004e59d41e088251036213cb3d82971ce2106c74642979fe616d46798ced052e106c2dd882519a50a5e01385bb0782206c427967b103e1f2440b915f1b32462c0c282bf1c62384c8c688cd065a0a5c6e545b59fe633b4679861f0b9e106421285b501d236fa2daccf319da3fcc30f85cf084a106473b967b10a2222c427886f0e1621346a984d7296a39e445585b49b7f363473b8d532cf63aa442f484d8b9e187c7f98ced19e636fc7389405107a2134b3d84251ced36fe20c85ce9b0b15f42bb938f091a31ca2e7c61f1c7e3fcc6768cf31b0a173c72485591ed1173e20d8e4f0e1659ec429884f10a21f24437888b030a33ac2e78e251b7e2334703461f9fe633cc67685bb0e8615f40c381910e72181c14d882d22c21e443e4886b201a361449994e12486187a806c4250afa0a6c414884f2cf620fca028e8d1b3215f414d882d0f921e44012885f279635847ddc14f1f753fce6768cf30afa3dbc7f984c31c9e10646cc8fa71ced3fce6768cf3098610947f9841b1c7d3fce2be8d851f4f0a6c41687c90b7659fa7b7c4bf19e53da620d8e4e9eb308d467d4ef79a32390c2e084c3104933862bc857719a65a446704825ace22094a1c4ee18a5a383a754c7c910a53a9611a8d908baf175c5b48279176931867d083148357146c0d54c5b8e1612fc2e74c47988e2fe45f6835b182930ee01d8ff298334f841274baf975e0fd460c4baf9ed20fbc7b749db97f2318462c8c5b18764c54614404f9346013c4ed4a0f975e283c751c2550fed3a664f889eb142228342aa9304978f03cc5ae94f916a92f1610b86bd19ad2efe93d9202966b0c341d14ad1917a46fa54fc7f714a52a4e09086b68fef2a7c59a8bc50fee11e408e80872376117423b8bbf15262edcaeb90770eb21d2c3a986432a0e16745938ded03a20d542a18b3d236e142a549c1ed15a22f1c54e8a93050a48e25e3c1ed0a362b461c98c8f153643ac14290b687732a6c1dc8b16953f0284a268bc50fee11e45e396cf050a146c54f8a2b15a211acab84bc797860e4c23c8c8f1536445c142926b101e21f41908285216e43bc0f6931718e5) (ReplayFast.packedGroup 6 0x6743c493ca8afb3e443858f8e893f127c74a8a190a9228722bdca6b04a6093c1dd836f045e4e4a2bcc83725dd15de0e781b08ab304c446e413d92d2423c81090931f6a3f4203bc2c91a0501560fb808900ee002c0fe914f027a015229aced307ce3b52291c4752d4d006600c800d0b92177c6dd83b50eee5184b77815f125e221c23a93968a3b560cac6404f86aa1404250952f050e0a140274501a57226ba250d57d09422af41ae8b5a89430d8c55d436d81e60d8c76842f7810e01f4129429fa2fe46aa0efc01b053e091a060c2f705fe089a03ec68128d61c94390871b03be47cc355850110ce48bc9d8920d06da12848bc95b906ea0dec71b82ab002203741da82eb049e0f940608a9f190a1c2413f807c894303948c684a10bc6128a1b6c681067a0db400d903e8a030dd49dd44f5881a2f9225ccf0d21ed0f961ba83e4896f171c420860287cb12e425b841d084e09241bd86810556005c15387210e360f9427a82f71a7e510c28089af0db242a2280c1df0fe218dc2ce43e58e421c6c34081df226a374c1f287310b62493c23d44f58d020aac00b8975099f39b410344b9a67e1a04155837b054e047c00b946b0e42133c8b885f70971133e34082a7099e08ac17a822c899f1a0425b841d04920a9c0ef85c718fe0efc9d8847a896f4cfc34082ab06f60924153811f002e51ac0ef84b70b96108463f83bf2762047425cc1cf00a912de34082ab00361c94b7182a703be10b4390871b10ce597499444b585fe17a41048017115912be22483da892f11e4005922e89171c2421e831d173a1424533411d84aa04749064007800e2f1a242c00710c902ce00380b28907001c97f4193800e064a204c0070f090fa600387b687a7001c44843bf8e421c6c3ad4297967608b20c6c97d1bfd061e3b892f8830b490446741759e563b9c78b816b92163aba0b1d31b10cd04468809047057e434203cc50107b901c63bb86ab08f2002c9a04053840a0c4201fc2f51ce500862e3888f0b6100262ef861d0291001e65a8cbf000e008466182c902560024262857b0aee08649c287c710861472010c02119ce1b640c2402187ea002666480070042109c010842b1d0615f421080091d0a39bc70c87eb0969001e010803f030e00fc003802102d6014c0c24007807e008403c8185000e014e9728e43004200bc0c293a91cba392470385b50221001e0038021005e06142be857702e605d4b908d95275222c42458e491c86393c22584a918e5001e00380211c72109c730403f831a32bc010818509b2036c01f816302d644f201fc021030a136433f921d00e2002c06d939b005e001c0299561003e361401f84bd1cc210a473341638042061426c8163033e218a0b1c021030a136433f921d00e2002c01781b12c1a4542038c0db005e49349f3816302d601c49ba81250361063665a818d19b200b4010841d19a6133c6764191805e005c0838043002e00bc0b1816b1af1063601084ab097a3a042148e8c800f001c1f38cc88223008420e85231ca9001e0038009830a172c010968f084e1354740400787ce008400384a9095e063400482970222109c2148e4e800f001c004c83d104e0f9c010857d1992109c2158e851d06108470c8e6e800f0f9c01081850afa15e42bd966f090a120c00480070b2616441e98821104e10240c692e50ab2390a0c6c021030f35242138d56822300840c28e0f09ea3a0a010c4970b8232a40c2857d0af215dc3648111163e00841df84a7030e06346e185730e0a06440a98d5304b235aa0c8c57d1c6a0964714418d830e17041de8434830f04442bc857700421b2458f818701ea2aa20c3c021022215e42bb85c119b2106c24b86c90afa31e4206844308ee285c0c381910e861ce423a8c9b24862dfc2538973030a35346b083e916464dfc6b340218af215dc08886c9163e15f463c849719b217046548743030e064439c847708ea285c64d92432dea00840c681551a6100862e081110af215dc66c857d18f211dc50b818703221d0c39c84751936490cb7a8497004234c20c6ccd90af215dc2be811118f2110c2e0841b07ce399a010c5790aee1b240888b1f1952054c0aa8c890b820ef40c2868f0e7e1ce42e78cef004232749288878804315e42bb81110afa31e466c8ca90b82009c0108743030e064439c847708ea285c64d92430ca65bd42678d8c8223336465481850d1e008439f857d031a061c0c887390aee04442a1841b0abe15942db929d096e14d46398c910b16311423b847502a6283438a88a111321e643fc833b045e49546f780bc896f16dc088855f19b2106c3648ca90b82009c2bb8b170e8e12dc25c8e708b6f04442af8cd908361b242e085770b6e20a458b45b7830a04442b2855f19b2106c2a18ca90b82009c34780210e861cfc0c381910e7215dc29a8d85192211dc23a8a0d191e490cb7a858b02a61c5444f887d1b1a133c41285b70ca5162e24b8ca90b82009c6a984cf1ad514d60888cd90836125c6548535098a1702088c1110c921b2424b8cd90b8232a42be85790af615dc23a8b11105a187c2c591fd19ee205c2c9883b0906356c0aa8e8c8b17187c2be85770d92044466c8475162220b441f8649092e17040c2868f0e7e06340c387390b1631f4a67855709723a322c5d3790afa15dc0c287050b16301cb71886b01fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c45a87cd1bfa53f489f96992c660d540648a2d23ae117423c827b01d2046c2bd891d0e423bc208dc5130a36284c624811b016509ee22e87bd0b4215ec2ca962280b701bc13d877926d21b6436983250bf611e400585a71076016c33296131f5e18d49178911092a02343de91a50bc628b407980fd1bba52341324495849e094c2d59331073e0dbc0078015118201642188f7103520ed202dc6d3064a17ec23c800b0b4e1de4003865d049e094c3e688fb00b60e7c3098cab0d42164489f427b8ef24da436c86d30bf611e400581a50216333c13d80070cba093c3e688fb258d09ee23c800b0cca18d491785ab011a25f424a406f841a1de49b4806f064a2094952827b034a333cb26883d0b56021c413483d864a083441e882788f628147d7427b80de209413d8827107520f63bc882d277120ee762820f1d8d209eb2d95cb0a6909ee03788250db2083410b83250ef24da413d8ca3104e1ef4a34482785520a9c8d29311291a428a13dc06f104a1b641068217064a1de413d882727720dbc153882d0f7a34d4525482d839a472caf681f304920bbc6b9482780de209423d8a051f5e596cae59716904b209c4124829a1d23b7a413d07700de0c9410681cd010e35f2412c47b140a52ea037c77900de208450292a0904301bc23d47f7884e094a3f5d3b32a7d1ede893870d22511d8e003824e8e9b5c0c18a46b19b82480a323c5d7128a26fa2c7c10b006915c606c858e89134cfc08743b189c200cc34091570ae24362001c2d10b8619bc7348521110a223441d87c9000612221c1cfef08f507ce043814683df5124127414788f2051ca30809b254a085c2ed944f0f6e1d6423b8647234600140f781f32afe0c2a0f9d46105ea07ccb4992ee83e70954a4c83470fed07be0a385db08f2026c95284770c8e468c00280a1289a541ca2787b70ea61d2c3ac84af034a1ac4a2181ef2afe0c2c2da8464828f051c23c87530e9612dc1c187b703e60ec4042c0850e990ec636c87590f6e1d2c0a381f326ee01bc04381ae83e718340f98087086907ce954860f0e4a07ca0a3c4790ea61d2c25b83830b8e176c3ac84010b6219fc1d884af028e106c214944d288e15049a244af8216072474e43b188f2028c0508762828f11e43a9874b096e0e0c2ed85c70f6e1b6404385b10cfe1a042ce84010e9601bc3a99447289e35ec29e9501095e0ec41bf814722951ede2ed874b0eb211e4afb84270b921edc36c838308ee1fac3b18dc5049d1fae307955e8f6f1d643a584792bee026c3704795894e33f4457478388f21adcaf695388e87513c0928a928d0f105433f94bc8c4b4b1c6ce8624842b116c398821480d7138c3419578800f1ddc23c800b011e023403d85a70e8618042fd865d000e1b640108d2f0d9e1e6c37e806b0eee1e5430092bb062101ae3bb87950fe2169c3c18d1a800f1d0c32e807b011a023c20e84750852109c00386010d0e01ac36186d30f0b458c188406b8eee11e400585fb0b4e25ac300875b11f61b84a6e9699258e09341bf96db073e458c45a806b09c6413c0858b2320a23a5c61d46878c021ddc23c800b0bf6169c4b5878511f61b84a6e8687049a346c192837e8d0f11e400585a70bf61ddc3ad969912d6092411f8d9d227e1a1c271904f16463becb1147858bf611e4005949f047e408a3c1c5a70eee11e4005914f1f4232cc6ce95848e8f081495d8e0a8e87109c0038bae8e7f1b0c73947399fb213047ea4191a83e46fc330400788ea596c21484270eee11e40058311000e380c2fa85fb0cba46fc0a487cd0da6539cb4c8017116606442764007884e11d4b2d8311083a10a422e86d900e21cfcb2d83110db21ddc39c830d08f2002cb178df30cc241dcb0d924b137a1abcac3954b250a3434938908528fe14640038abe8e7f11d4b2d83110db208aa384d3f11ddd197e3bb873908f2002c01885cb076a109c210922f09aa197c9e693630bea148a349c7510d8237222f3c6930bce1c243bb8e0908f21ddc00585cb1be61ce6447867f0c7256e2384c6930d9332c475f46938eee1b2439c865d0d261c24329c65310cd1ce675d83eb1d711c2630086c90d264c746fd84790bea1ddc005913f004220dcb6d8da91d5e0edc14189e08d27180423c800b0bf61c24b2187770bea0084370832b0d9244fc2c88dfb0eb61be441b89b91c1a179c332825328de0e7c34987211a965932390c4251fc51a4e48e851b076e1a4a384c6010bea1ddc127823f0c2634bc8b187cd02be23da364c5e70eee45c42fd852908f217d43bb800b237e0f6c02186c119821d6c329c613049d14a623c800b245e18e48df80430a5117de23c800b0bea17ec3bb88672d321b0c3da86010c26367489f868322f239ac97891dc8bcf3adcaa083f107ce3aec75c865d0bf617d43bb8479001617dc361886702c65a6432986d91d86130c1278d9d0bcd194e2fd86010eee0c44370861f917658222fbc65d0c021ddc23c800b22920c4436c86d31d8623ec26188b50bcf3b0c75886711d560edc0fa93a487b3179c1ec8491003d17a601782528bc711e400594e72006103ca738503034e5a9a2e7c2530b83093c1b981772d8d16de8d284e68b6b428c1bf4523833e065c0d385230d4116462d48db080d711e400586830b625a64309919500d5162e3e285930f0502260448034833b) (ReplayFast.packedGroup 6 0x1a7e3108d00809307940208621034e065c02487fb1a02078eab292f08093079410686e70c423acc0248eeb03ea170c4a581e3029e1f1c690881d094e0f047a241e5841a1b9c31085c925ca52d4b4a84a71eaa3bac2e181e50f8a21d434f939d0cd619bc86782fd22891b9e45580410c42069c0cb819f0bc21b9c17e80e1234a0aa41528d1d02521a1411d925529cd1ade35b95ec8dcf23cc2e388ab032e069c37380c50c0218840cf85e112164d9448693331266233c49ec1a7032e067c008801b076a46bc5dc49338c4223cc4858d00921b188406a93fd1a01242e02085e1275613f48bc884e91e71884473d5ff1dd51b9e31088e70662035437348e78c42239c00885e1032e069c0cf801b177204842e392f111425a3c68048ef92f2500c1448b1891cf22ac0cb86010bc24d940208621033e076c35b95e929ea4ccc467c8ad195a21a409389ce915b171c02081a703ee45dc094884f0cfe1052373c3310dce0aba455c8ab0c423baa455c8ab0bc2010410482fd0c4222b44678ecf057a3cb2467c5e10082082408f92871b4a323412748ad8bc2010410482fd0c4257fa455c5e10082082417e86212bfe010494381a71143171c64686a7113f0474138489982ca05b40d8489182163b42446c27d2c511f2e4f18b95184a308c53580970f96470c67c43a58bb60e92445d1f7108122163b8856090f32a9c2878ab090df513cb19486588f2026c6dd48639dce3caca6c8f16909f4f4c646964a80f3112c03c484d899e41da328c6512179210e3ad8341114920fe16782d11dc520f601482cf27fd209e1658fb8904b552408f96b88f73304c872479da24a448c25691288eaf2dac2108031084e172447385f7127a45949e6800b0ead1d8e885870b220d1d5e8b495608ca74bc411345f791ce114a132d1990dea50a20b3c08f049d02962d083b480b718ec23c800b0eee5c2c2fa85fb2c8e001c0b3805b125e194c412405b82ce129cb859647000e17ec2fa86010eee18ec23c800b1bfa1b4c36c87cd11f6029419283bb1a3622d43098cc10bee0694b26931702d6016c6fd416b84ca3cac0b58ee684cb407c6fd40a5ae1611e4005863b0da623ec65b9647000e5b34b85863b0f9a059cb23800708f2002c13287b929c617dc30992570342066405293488bef5c2c23c800b0c761b640b396470eee44fc34185a084cb5c2c300832a82cf18ec3bb970b08f2002c41387cd0bea18040b38d1b0c2644fc34186d311f632dc2fd9699045e1b64b23845d0bee51bc2b98b23021638f4132875700de3c923abcb5d16f2124c55f959d16a918966a582088bef5c2c41386010656059e413832505b25c2c2fa85fb08f2002c31d87cd2d321b4c47d86d9196e37f4b2380070c021ddc3b1823d0bee184c6ce86250eae44fc1338b530cd61e7408594b502ce50a23cec79d084a38f43de96228f3b22bc62384652ca614d41bf9137029e1ef43ce47638ec6591a413d70b0bf61ddc31d847900162094361816310ce335c33e86b2904b5c2c2fd85f50c0218ec68d8d2f2dde08fc6a74757a63a50fa390c1a120d1196e28184ff024a46fa320c3672c7d178e61a91848b2b16fc9684495892a41120cec02302aa067224acecf01a2411c7d488ef2082008c0ce43e7a6120c0a1a2c6971dc50856061843481931b441df86a50d564832037c06f01920c94a1940c980b60834037907715fa032410a837b0ef239b41b795e6842b016c0379077041a452406486410ef20ea40cc845915fa107412940c9841a01bc83b805b15fa08241028d712906005400b921b01921d52037c05b0ef245c40378779068a471c0cc85e300b6083410a84592632084210ac05b0bc60d14106806f042a08421d2c5df10821d5c8fb4215a54a178498c9163040e0854b6f8015083a42b2037c3450bc6016c10683a508ea01ba1d2d3170bc249543bc91c70332065c1d2921b2d1218cc4338d7523ea0924ad5406f8f02016c98b85e10bc6495469783450ef247e424a820d2db6057cb2688b500de06943de43458bc6016c3bc820d064a45c41a29317243649540568dfd2c9a2bf402f80170193107420580c8868b08349528495042e4c0c2f187cd0db20c94005805b0ef20d142ca85c91b762f94a1684210b550d169b4820d22c60d141f387bd084e333c2d543e7868a4da41f385df0cb61ef477481a502160dec1b7912b07c10d161538e3b068a093232dc20f1e220b5415f883b121a3bfa2f1c05b041a1de431c86450cb61124afb82170bc60c948b183e7a8ae3c1410783e71e0d178e3ac820d0bc5196e02d86450c721d6410687792bee085c2ca85e3874a08441b795db2882005c1554595841a0c948b18f0507e23eba2bdc6cf0c22008224ac65b00b509ee10290768237009c0168eaa80df58c44f0405b8ef2083403785a700b641dc3308663249608141038635000e534cb6f405b8ef2016c1d2806f23f2046c1b785fb08f2002c2d3820d0422458c94386c32dbe005c0d287471b7a19749a1891100ef09ec03b8be084f73baca138ec48237016c03785a70ef2471c0cc863b24ae34bc23c800b047e527c370405b80de17ec23c800b0b4e1de4106832500b639048b1964d0c4235c433287cd2ca2005c003969901932554129405b8db20c94186806f0bf611e400585a70ef24da402d91d70f0218ec479964f176e)) (q (ReplayFast.packedGroup 6 0x1e562cb85a30d7e544a3c1c5f91ad11cde08581c91161194686386508203002c080847a8dcf172c340849682231514a8140e781ce0442010c0211d663d140038daa80434bec03182530622018c373802100b64cc2373c31100c610c423a965b1a01008678c80550bc2180423c805f0c2a00848b190ad128e0c0c2e388e68043185402f8479001618ec11d837f2d2e1dcc23a841b004258b235bc75b240634bc370469f904a5c0a33ec6a727621e6a32cc0a32c75185e42e936a8c1b349c2ce41e18dda0a3c1af8338839b1d2cabb40a381464674306861726ce0c949dc835506de19640e68479010e07846be91a3013a41dc95285aa8cb347a45628b611bc22d5c0da8385026612ec08c81e1100202440c946178ef24ee419293670c2e028c5a58be300de17c4793882d22c624245ca4617814611e461193b906de0c949b3919d014611e46d18c4d170a30e4037828f1d963c5c1228e5c8c1b021c12980a3039a4d9c19281e1289e468c6be809d148a093c7e9907720ae1f32051d3b906de51bc8f484790146146c5368a6f144a29842a0c46b09a34af42aa81bb0fb5028e9dc836f0ef20c940e680870306513c8d180a3013e02744758fd3049e16ac82b87cd1a4e2db483244bb82664c82252c2bd1d95126e5028f22892b11743318a04890f114ca3380d924bd11565f284550cfe1a04613445788f6103c22d4101aac20402180c68100fa1aca0e9c04503a50b1e26e939e858b3f0c7a5425b84323c6a0d4d07708ae2fa2094c10b28063b3a08fd44f1f41039e186882725ad038e16382c51dc50386469922281bf038454e827f150d029606f80a5002e006c00881db0d9e213ca6e84fc81bf029402a85c7002e59342f0820b0022076c1da86d50d9e1a9c64684d508022284308920d0342185c0738dc12775029606f80e3023e04a47aa8ecf005200442e482d52a224e9433781a9014a43d20d4c0e51e5904a68259043084e10642129049208212548238e0104b60394198411f9dd6005cb26820d01be3b3c08f82d528123d1208fd6f521e5038e22e80df002e5934300820d0bc2082c00d801101c617241da8407268e54dc50240e39dd65bd47a240e1953e581206fc0172c9a17fc09485e1002e082c07080df094e59343008ecf002201541da95d501ca038c198811f033245da08fc1b1015a548c08f412981c2037c25380172c9a18042f0820b1d9e00442cd83b52baa039424d83312756047e66f838313ca4462070c0170b8e129c2f0820b002201540ed80e1241a047c4278ff10daa1e6cb19969916a5047e2e383b481c3129c2e380110cfe0ed47f840df802e59342f0820b01be171c05080e10cfe45da070c0df1fe2171c2538ccc81bf005c2f0820b0142129c008943d010e031c129818308ba0d549d684a71d9e575466f80e50a860cc4a0191b711f1015602080550c02018602d928680ab0484373805514ca01840938e1e80c31b9c0908055008218840cb819f2c9a320c9b2825500c1015602a80490dce010431081a7032e076c06f8127023e5b6c0708795178a07dc99a968516610386020811f0dce18840d3819703b6512c0fb96850949037e07080550c4201040d38197033e593464185ff22ee1af406f96ef0d19037e0cb80412c9a4d940cf8c830242015431080491d9e1b9c2f081db01be04a435b89e528c23c64b4d88ef295202249c68425098e43e2070c12100aa18840248ecf0dce01040d38197033e17840ed82fd01c20aa44a991a5054a320c35b866b0b361a24277878122b656bc18081a911de12ea0d4cecf060214f40d48b230052411a180c5730a82102c20d841f140a121a0d4c53d1646411c9d2910082431884020804902421784104811f05fa076c0cb81a72d0a4a1c37396df0352317c78c41a994760f14a7541218c021b9c0208621034e065c0cf85e103b64d940908869094a047cb424121835217fc02a8049008218840d3819703ee45dc35e8737024106a60cb93650bfe180402a86210dce01040d396b1094a07dc8bb81a90d16254c20a81e3078a34e20d4c6bd032e01043108121adde06a202ac6210dce01040d3819700aa0484180860111424d94b5884a596623c62180c8a1250d048602a86210dce01040d381970bc2048410386011e322dac0629365166104862f0812103e3171c0f2c05b0c05048602a85c70bc224f445640558082065c0cf8055024e0484b2688ad190501562e38041034e065c0cf80552c9a320c8bb867d0f36010402a964d0b8e069c0cf8197190645dc3538621032e010402a964d0e96471c0cf8c830252037c12a860100921b9c7f880619e322a7c50040558b8e067c2f081db023e01840f28621032e0bf42e380490dce3fc402a8a650e96471ca3981f10c0207dc3dc41f1aa4a283a02ac5c70e9618842f081db125e1d2c17e811f009201043108197033e17840ed863f0c7a183ca878207238e1e0c127824d00aa07c427241e58cfe33c426884a50b62183447e40618daa0c043ad85e103b600843098611023e01040f2801f00f601820f2d4eb0093188402080d5009207942f08209024e4bc468041e5a50e00cc98093fd28c1012602481e50c423404310890b1ea913f69d58d008093010406a862103ca076c024801f005e1b9c759868f0bc21a7c27e88e91e9a19bc32c47c5adea3baa32cc6591dd5) (q (ReplayFast.packedGroup 6 0x184113802f049e1f04133823f047607dc0f8822d04a60124009800f001a22ec2ff927b01f628bc1bf8fcb02ee2ab42d785451e491f06030822d001a089c2f0820b2302012441341f180c208b411385e1001a07c4455820a83e300bc030822d044e093c009823f11761de42ff86b480c301843aa82110bc200340179287002207c43e08bc525dd1f0603087550f820842413c0332261018603086128e97367cb7c4061805e093c00680612d5e0c447724061805e094c1aa824f009200cc008800d00c2085c97787c1104e1b543a5482780c217b407d8b4d2b8659043a5845d237e1de45a59317168a220c59547c1801a00cc024964d230244c2030c06106211d2e898964102be177c6974613809200ccb17460f8c1e184c3e640fb81f6209c81e902e8bd326d45ad828916c50bfe21b8db908690826300822c82430be413381b0823f069c6aa404985fe0124006811f0b4e016caef411f805e0bfc019811f00b6173a08fc5e9005e094c09082090b6a1fd486d802f04a6093c007905705fe047c1048033001a1ddc4338dc90cba2eba2f4c02f049e094c17f82090026003c3b983750f82058a17fc1210092082401782530bd20bfc46883270e95234610486c3005e1fd4024801301924baa3a5c2ff0e964c5c01785e9024200cc3fa824f0412004c008800f042e1b0c97796bd11d11d2e01785e9024200cc02482ff0fea093c129811f0412004c00882fb03ee55fc1df80c3086a54343a5859b263a48643d78a0e8e97080411f89b885ff0124019802f024208240098011001e003439182ff0e964a1c98c8bae8e970124104800f002600bc09080330bd2004439182ff023e0894085874b175e45e4a8694a08e974bc45d742ff85fe1b0cb5e4723a5de1b7e2d490ac85ff0c9c4d7412180920c94104411f805e01241048033001e0034129843702ee0c941278253023e428c11d812102de5b2411290da82431754b64411f91a210dc1bf824719fe1c7439189508093012408f8209005e00341d5819711561d643a58753061255fc2674049823e08240178011001a048436f831105fe0124943957f1b15012636f80490cc51b7e090802f0092031c08f803318be26bc36f939911b22ca489a82cb047638dca4546df823e00bc008821725dd04860248209006600348c096c88093047c104802f002600440078253049e1b0c47985e90216242420d861512160d448f986ad0ee258b498b82010ea61b7c458857908ee0484024490b84a61fd42da89af289e0c1a484c2090d8600bc129811f006633bca5787f50b6a1b8ca2096f891e7047c00683110b4e016c103412198be580c86b88b70802145c507411f845a18042f4802f049e094c11682270bc2082400985ff023e183c121863311a60dfa08fc22d041200bc11381f7001e18042f080130b5642b408f8fa102162cc40908401116d1a4e647828918b918166318289192d0e861448c5884130e843028209006600bc00783290d26180411285e90216569c5db931711e51a4e017824f041200cc34988f9a7f22eba349c20904560e84019802f0476099c349810b235e094c2e688eb20611a4e104800d285e4e2c2f44605841200bc007800d04a6026c12786d10db250bc59d83bf20ae0d0ca1e903087430824116800d044e1784105802f171e00bc1278209045a003411385e1041600bc129822d0bfe004c11f9643044e23ac6e286010bd217841bf87790d6d08260178011001a03a410483a1074624243f08253049e0d541b7822f054a23e430287792c76471c0cb89c109264214485890d0d26239c26c9362921b08bc48681190a3626fc0598b60921b2d5c5ac919316a1242e842849329360c4c5ac8b5123262ae2302c2090742181247cc3112c9a080cabf84fa8d272b142888ac0874300bc129820906fa042c47c83a1049e09140198013001e00345d7816f0d26510c36e875b0cc2366c26c905708f6342405448f9841200bc129836f049e003c47c90572a9a1f3247cc00d2c9a0824017824f06fa0914019800f047e4c5c085805b11e711ec88442098656082447c88f3135d2426715943291f300bc127823f0476082412988f9002624242f4837e92131dc438d86ab240d23e6008802f049e08ec15283150412239c4798c5e8413003419583110b4e0822479d65706560c5401988f322923402479c0a100660034b688d00915b11dc6eb45e9806600bc1be88ad11e617a2456c02f06fa23e44568013001e00347e58033005e094c6f285cf086e576423d48f9806600bc47948ad806600bc45688f3a87a173a456c013001e00347e588ac8bd3004c007800d1f9617a4456d6030a32283a2f4c033005e22b42f48177086d22b60178253006600bc2e78ac302da05940bb8033005e23e4641822511e6099c21a81b12a1a08940b6816519064cfc1b981a7115923e6019802f086a54345d748ad86fe05b40b281b10026003c0068fcb0066004415288f9045a0124456843d116e145450048f9862a3744a6f48f3801a08b411385e1041644d492a803308f65c5a475c23f21b923a623d8cfe91a71b0c2ff87b4919f1b6404d48b18ea235d46bf830691571de491f96df10ce0d046bf487597fa300c3d98ae090d35bdc8fe482d904e29c2412d5570016519a08dc11b03ea3bba3fdc40d08b51f6eb77878324051ee6085933f2551) (ReplayFast.packedGroup 6 0xbc6a3e8a0d074e31744f58c45162e30441788c331536042c18e80f31d9e0c9c5ba846f037d0bc61788a9a93e359741df49eba8fa0e9c62e8a0d0d2627ac5298c11012e11bc3b69737153527ae50683a70d2626ee9768446874f51bc4f5843b28de0e4c54389a9137627ac285810b074e03cc70e43a7a8fa0e4c54383a70652144455c8b72874f0e4c5438ecf074e144435d928318190e9e7678393150e0e9c529887f14210e9e7678393150e27c43f183a7142314446188313181927c604b828108e24f621d3d6db050218bc3bc889d03da5c0cb7c8197074e0c042ff930a93d751bc08589bb07262a1c4d4947d157e2c5c60880f313d63b3c941831316ea30cc99d887f03da294c6f7846f261927ae079832915722dd24ddc393150e51bc4d48a0d134a26ec508810b12f2277c55d8ed113d6282c1b78e99064a361a4f5c3931cbd26ee4f886f728de1de4085897913be5c343c089bb14a62ac49418a67064a27ac7398fcc93e351bc4f889a5021625e44ef835d06f63b4255fc3931cf92aee4d2836913bd2ae65588eca8e6b48a4370473382162c6476740b7812e02da178c133063a06e41b18119051e0bc41cc87330e6a43ec25d4ab180de283a482c3bf06fd02aeb5d8f5c814f02ac7bf80a71f9521e643c851b12092ab6a0e8dfa954f3bd47924a9da89e4d8a549c4ed19b62a7a18cca6b06322f8a4d4cfad038226a2544c30d00ed29c67798f9105aa406c8a28ed894df1dc49da96ec94cf042c4bc8ece9477026ca268083255226ae04e953e917b17c4b9a482388d246e22bec57d1f151f9e36c8cda80b3016402f845a8e732774791468d8ef21ad232dcfd90e72429a22cc9e512e911460f9953681c3177c07043e3917a11441f144118842109c229438788b2107422d408181020eec0d64081a8ea0eec48a865b064a104422e868d0ae6106c23a8dfb01020e1c6d090850ddf146c28c8b748d1b2df476e441196fa3b7432d85730cc617ec2fa96990fce104404086ba8cb7190c192877708f2016c34686d30db2183c2fd913f22e2238432d86ef06de4b240e6819704a6563c8d28503121e3812377c22f09264f6c12393e3290e006c7ef465b8da61ddc32e86830cb637ea346c6430eee169c330866328a2220c0d6810b16fa3b742128edf07ea3b4a321c37b1ff23f9a1ddc3bb28e914ae7658f17057a3b9a226c63f28c2190c200409f8392068404e809f1f9605f207fc1b90a9203fa09cc4432a6e110c09c955b1e4504e6227844d08863c8c331868d17d204e41bd83790cc62d8c5c48b4d158e1eac5c24139889e11342218f230cc61a341aa89af262e49541178be916c602a41fd840b17024a3c37781391002208c295847d28391a361b79291135d15be35e868c83ff003400a81ff20e514762b7851d135527ce8a18bab04fa27ca50ec4791d46304a50cc04925c51dd68e687752365073612981cd1125269e28d89a6854316a41508246942f11e400586d311f51bf637e846d08de2aba37ec99708d6265237cc6f90dfa2efa416c1330dda1212333c479278248440798b968337535c0cd45d3913206920ebd51503ad123eacd9465003a123c333433194e220b4a3142b58662174c16582b4835b535c0d64a079bbe294a4f0c7190ae5273e0908dd0936b3ca410d8ef8934f29ac512855514dd252eaca894a93131d8c88643ed940e385c1f68575192925d65988f2292e7001c3314245ab6609124b5c01b2d15258619d928f0dda32724aec6d911e920c64188d9692ab002c83c9561135e111a4a9c24d02e6093a4a8cbef188d252e600835b17e925162218434927b007c0fc918e92671c0c3ad41bf864206fa25dc35d097518360ee860c8e931bfc4ae40af86d202ba25ac749096924360068988910b16fc8c241e9a2ce332a0eac1d503d1068e0d081a289231ab4442439d8eda0e7200ec01d0921242e2b5950888233f842084717ac4a1d520ddc1bb0e2d24265bd8b7c837f06fc96d4903838a2f6a479c30d1a6523a60ee89a691a30c3481b4667a2ce199a441c1dd1b350b36552828915110ad615a82cd1f81174e7718f4105660cc224fc49f08de174a413cafd262d185e30b88008f8306940f892a28dbf096c77642e78c5e06fc9d78d4710220fbc17346138b8616fc89645c19ada1f0a2d7c4c51d9d16ae16482c31da115de6f390b90956429a122cf6d1ee508e62368c6a842b1fc41a841f1809200ccb17857700b600bc127823b042a07c41298049001a08e43fa9031064a0914b26849ba62e111e23d849a847315dc02d81f1005e094c019816502ee05b4a1e8239086a170423d84471bfa06c22bbc1f1001a184c0178253049e003c82b860f0b561f34369857700221c8c2d780490066004c08585c109a61a3493d832b22f244c22e0c033005e08e421a865d028e111423d4577805e094c01985c0842b07c42d7802f04a6093cad58375001e00cc02486df047e004c3b88d5d042a1b4c3b8933f006600bc008800f0f8237f43e680c30dea240c0a69253015a3ec42bb47c18c8a0744a104215802600cc2d78771005e093c007804903e2094c36f823f1aba016c10a86452dfe33bc21884af08f5085636982148dbf093c1a8860f2c5d16be0f886d90c2507c60f88061044e00bc008800f21460a9497781f70dbd07c6030802f049e07c46e287c083e3)))) (q (q (ReplayFast.packedGroup 6 0x42a2bec63d236a15f231ec581075255d42dbd58904a515d67c885751f1d160636c96f28afb0ea43bc924504a6042c0d294f522d25b221d4d23b075215f48ef86d9064a094c02d842716d616dc0e6457d8fee0ddc6dd83a90ef2478c2be946f0f024d1cb798253049a1b644bf822f0b022774791806f0925160648788f500de16022bed23b07521de48f196f30db20c942be82b9234a38f427383a68afb0ddcb79832524761b6439787f70ef2478c2f6863d2da615f43ee463d8ef2478c4f243a98ef2478c1bb85c92e425bcc36c832504a65b84213808f071e0694b2687570752245c0cc8a05088e244c833930e84eb09d413746399e460b14656461f8db25414174455b8ab62b84512831715b9156e2ad8a29061e289a2adc31d06262bc2294c4492b71098e0c987e304c5010e44c80431f95130636c8020895f17e436786d50db2077434e8cdc893f59743da44738a2a142a228c9e72b4503d6a8d80f501f22baa219c5510aaa146c515442f8c021b64188805b28810fae379879a87071a9408e87b480eb01d4a27419d83e219a20a3ced3057a3cc2068d2d50fe100860108f4b1e32051c06380d1033a10cc7a9864f240a3acc9728ecf1e9e0554000878b1072002c2e3858507d611cc7a384390bbe1b542bd85291409051e06880211e96171c210842b011e021c5b58f4f001613541f58f470bbe256c32f86ad093d03466d6802181a200847598f531a020b0430085df1e8a3c64a8283831e0210bc0a3945c885f009c6b48d2f094e3c4c44a87d515e90e0ea2983539176093a160c5c70bbe180c32e861f0621034621284191e9e03447a440219b5a3d142148f4f06a6171c0478021097a3bac16096f486a73d1410687c51e8a0bee25e8f4f085236aa068d2e5084e3b3c7598f530982008c0aa804d279603443c48f4d22c21354b3393ad0a3e0044b5542c18d7208420cecdad1e323d2c7a9864f240a3acc2e4841f290e3d24767802320a616fc77540d181a206720b1c1630fc24cfc0a182c1135e199c7678d0103e2041c0d2810b22d24eaa160c7e10286058c3b8933f0d320b043528d012a0a49ec3c1863d283e45ec7678733025209fc50342c18dc2057c35e8d0127560b04a3e8a5304fe04a20b1c699267e1f8417d835302c60bec99f87e106a65414228878286a711e43b882e9062a4a9433386c32a8e1b84085859d0bbe14d217dc6990fc2050cae442f1945a143c28d857f1541058e0b182268517050c2f081eb0c0509960ed85e1239a56041da8cb70d52347a0f5c1630237046c92a824f0bf61c1c02e411b846e0bc417d81eb0b92092413480c304ca07ac11b822505160dec2e4933f02360d4c08581f1020e45a43d74353844a1f9c2768a0f10c50bc60f58237044a0dec19542378bfe08da177c03d0ba50b0600b84a722f64bf211bc14303d60bbc124837b058208dc178842900b90bc692a877100aa4d5cb1c926728f611ec50288b1129a092a177c7710e6a07ac11b82550ee20b042e4859b0e3a0bc417780c703e602842b580c310ce2a7c25786c1014a3fd2178d149288a219a177c23707060172160c2c10ee25c02160c1eb06f617fc18a424b98be1ce20f5c72f236a01720b1c1eb03b6178402e816302864cfc125822526324a1c8b1828b28ae5904b6d9653034a2e5c15e8534849707ac11bc7710bfe088637082158d86458a0f5c1430bc2180c9da83750ee2076c4b887752b0201740b1933f085215949aa8cef049e07ac10593d306a64fa400b917b11660ad44578c132c8107ae0a181db0bc2180cac081ea82c71724212897080bb17840a181db00ba1724a2595cb0eea25c49da842b06ea031c12788eb27b638440b181eba8c2234a0b1d3d318de4fa43de89dd12e9017602e971702c644d411f85ff145d058eb8b92f100ba08949e9816306ea361a0b1c22514dd01763b8933f2e2e4bc48a49319085e0114a22972b1a4a1bdc0b1837b03d6049c0e781b100ba4d8a0f5c2ef2375058e397842304a5050e3008143022617840b187ed250e00548b1931908f2002c2fd89710d860854215971682c711e4005859d0c6a07820a1c479001658442fa85fb02c6044c3b986012d2e18e431a859d0d6a37b4593842b2e2e552c1bd814283c311e400596110f3506268cb81ea82c7044c23c800b0ee6467c33286350c6e1674a6d816326aa10c20b1d3ad001e25643b9919f042904de02a83068227197423c800b0ee618040b1805b196e1e1205bc0b7267e0bc205bca9b016e0e9c62e89eb19223114506869328fa11bc0748c11244a20243fc81bf16ea044c0c58097013207845298c732bb230ca089d22510221e640e180bc816f30441d38c5d141a1a4c4f58c451922489440487f910221e6480c82f1038651f40478113016e32941608c8926de159c0c580bd08ba092c3a240b7822603dc18e92251016222440487f910221e6440687d10dda053c3b681c30e261c5430c8543271a06249b794c9235a04dc2ad884b10a6457c3c8823700da02da0c4c28d051e0af461986c304423e82089c31d244a202c44488090ff220343f787d10f4e1bb43b681c31d9e044c389871505ae4fac7718543051a30cc368938d064e0c2c5ba81ed037e192c47f41139d9e062450881130e7506269b78189025d2846146828f057e30cc3618221864e0c2c5ba81ed0441) (ReplayFast.packedGroup 6 0x14fc554432f88f22abc546845d0e72296413087e323aa20d443b929f07de1692096c3ed045a0fb421381f3065e0d4c21383ed025a0fac19785f904161094a828559034a11dc21383ed025a0fac27893ad065e14bc21295050832511c2e485f911fa58ec2d08d13056a24da278c00d045a0cbc2fc820a87d70284a26842723460fb4a828425045a07cc2e483eb0fe90fb6096963b062904b623b8479219a1b0ca7983ed025a512c34f412d87da07cc97085ed2c7611dc99c842708ba11e46d48589025a146c2898c9709e22f222c4cda9084e11dc22e84790b12296454a8aaf154616948e785ac8b1311e428781c7154a2954278c25306aa29d21f6c6e325ca1b0c628963b084a109ca27808304a616d47d0421f87da0c3410f86e325ca342ca5692032c7610942138419288e14fc6bd8f97123a357c14b8314843f10941f6830d03e6172410f950507d611dc278858887d717e40c383eb13711626213944f2c6610941f6830d043e541420c94470b9217e447e85591f2e153e5168879123a15542a7851319251566a238085296a35ea297d65b10dd087e10f84791b76109c437421f9bf60fb41868479041a087ca258f0e843f0fb4794821f1f310fb61f68559084e10640588f9d1d823be47c285c312750fb629783ec813f172423c82e9042e1b4ca258425084e513ca5981c901464e7c04f8943000914be7a980a3084e14bc2e4847905d24a9410b944b0ab200142bad44f049e4e546fb81df83be4bba2accf53084e3b0436c83ed0db24b9421284270ab114be2978f53084e3b0421392e50db20834212855981623e6477c8e15246914be04d8f5289e3596c1974183a87a1fd20bed44f0a0901ce039809d03063e6a041c1c9289a020c0d0817c895b43f4848864d21fd1166360868687db26d47cc4299a3e2575a104d215169d04260b08f6b03960a64084820925ca0f7c3b142998212082497283df2219042608492e509ba0a62104d2e504121374084829884134b9408482090e5e48541138b4e821304241f6820904550fb6972820902120fb425384d71eba3c8c25685751c2d0fb601992e52dc2043497196ad20ce18f2084d2e5006604249d684dd2d860fb4886910b220e1c2c57d4109a5ca49d45b7810909ba02ac1f6cafb07bf25243db4109a5ca49d45b7810901564b942c486bb0d821b743bc83df2dc21e721efc30d141e2d945bc8b75129222a2084c033076a166c2cb92e528a25c84084856723f61aec9b1861d2d5a04946c9410982124934b5686ba841308241ef84d71559082610483df044a4b9426b84a704a61084b4e83ec881f516cb70936287bf094c047810a84134b941048299a96a1b8a022c0452d3a0f7c2078bc084134b9490a84d709ba5c840198f230d265184b7786e30e5614bc104953711ba116465e81f929c603644b28131053105867b581cb09e2058229ec14f0b2913c601992e509e20b6cb708aad1e461e7406b8225064e0ca404d92ab24ea5144b1c853d29a20a642b78a7114022cc40fc94e30ab113c697281db00661b8ca3096ef0b9217849d6852f2d2a13742788f0b0c02194c43c8f231ef254dc06b93c70cf603640818331026119ee0838cbd2dd65772310d2e50dc514bea25805b0eee5292132d2290cf617241324299a2520a6482e4161839605847b544158c9a51d20b0c1611e46198c115955b28e90a663ce90df057e3eca0b0c5c9053210540b096e1018e002c297862109c24a643dc87ea8c4300cc310895919ad1886791930f135e0cc41d18e5c8a5f00cc02d889b1b7624d20b0c355006603a4031967d02e6092494c8f232b5a0cc43218ab70fc22d2c0b08b4e89e317e4a3091692d491056113829985325b8479184ad0db2026c00580330b9252d42fc8329082a137406b875d1f564f1c4af95ad176e105c1249486895b1b6404d800906524c5c3ae42998db25b8414c8dbb082a14bc7c484ad01b259f497744ada0362d242789059223e12b47d9452fadc2085c14cc6db0b921b64324805b0cca2454a5a942509ba03644af967d0e45072e7b582991f5e4d0c5f486db041a5b8431085e103b61b642e480330396245ca2541cb81b20bd472e89c9039620c214cc299041a3dac5f48faf0b9217840f242999de608345f493431f5e3b6436c91631f220b6417a885f05323cda150c2a10a5e0aaa025c04b25d250c23d7c1f112f90ebe98c83ae8ebb1804ad3432f865e2eea2a5ce890eb90c162a58950803336ec00c941119ad04de09b83048f2f29241b28a388f17025c14087968f0b2c240798bfe8eeb360c548475d8e1e30dc5774745983e09fc5c9473b8e321bdc38d875d08691ce623c95428e274f0cb5682a485a727cc5d082d313e631021a2c0f906891aa69a5928314820c745b246938afa1b8a32fc74f222a131c7fe4643972e11e44a341ebaa761784abf81ea8517093c30786d30ee21b6412983752b560a2c4d78351000a031ca2784770036287c18541eb83d61ed22c0cc232c1e1f2a2bec2b92de50ea645784e9074d0ae60518325065215f42c083a9057246946e788af09d20e9c32492c90102065c037936312ba18f6279850a857315f42c082b9065215f42c083a90c7a129c321806f2da5190e7658f2b1e2e5444773463d8652028cb908d0d00de573c7948f2b1e360e9c3868643282515f63bc857d248a)) (q (ReplayFast.packedGroup 6 0x4b4c3a08b52840f081c04d933f03b61964009845d08f2021c67784350e66042c0948543115209fc3518a9e840f081c6eb86f5083658e2103c21f24ce081a10fc41b26ad081e23c870726a9076e009933f03b6060caf7801303e2242a0edc6590ee2026c99f847903a206cc0ed8a31151a29ac5578a451536081c55441db8cb24cfc0d7809b036605f4085877103a211e40eb81da840f0a1438f41dba8ea2da45a58b75158a2dfc5af876d0a9a39420ebc0870cb20014361809b08f23b2c414828b03d620ea0d9c771002611dc043856b2dba333c27641af86ea0d220c1c10b1d9e05f607a83b8822307cc3c1407f8a323172030c01300c201fa062c013175d028e0248e5c80ff01fc01a40a192421554908409f88f228cc55985d9151d02160f996fa8107147cadf86730a922b22009c42708f203140428013010607cc2e486d901364a9436d809f289e330204fc0c50146020c36c809b013e54f436d8085275a0044a5a81f30bda0c34212845d08f2359471e8a9f28fa283c3178d471b51020e0be80c501460cac08886d1014200cc212842708ee11e412980830456093ca248b3b068624120bec11101420f1c04280c50146109c23b847902fa1b5c0c1881882fb044404280c501460c3423b845d08f20bdc99f87412a7a11cc6428da9064e2a7c50788bd0d75044606280a3084a028401992752c72026c0078085084e020c3fa81af215a1ef410f8425084e106423c80b1288e14fc59184f7154e10547de40a1822202141da80c52562109420c847724ea166c2cb80a3000a1b0c0be8d771c7a4fb458687370142577a0bed1790e824d8459e4111810a0ed42cd8597018a4ac404d80a3061a109420c847708ba11e454f8a0f04aa05f4b2d8207040a2c8498e801705ea49d497594b9021a1ef4088417d88f2031404292b10136028c507947d153e0ed42cd8597061a109420c847708ba49d4b1c817d03664a1497191fb0c3a41546969065178622f45a341b3818a0214958809b084a49d4b1c817d084e52ca0bec479018a028c0428a0f28fa2a7c186842508ba54f473a95e1282610cc45e8c5c8027004c2cf83b4810b031404281db02fa08ac0eb417d88f20ba430f809a810b109421381b31d7a02140d980c501461094213841902fa1354356822924e21df41bf8eb48453109c54e854e82fb099404281b3018a087c2138477013616840be8d6f045213bc4848ead2cb61b220bec42704ca03142d081b30da621940be83c3013611e430195cb0146087c2138ec30e1621e424888c70009099604281b3078a0314051821f084a109c20c847925ca135c04d82652b961b4c1c78ccf225e0012132cd6f24ea08a429c941d123a3ab428d95cc845321e46fd870b0d9506ce04280c501461094213841903664b9436c86d70d5a09941148a2d0a9e05640aa92710d9909960d986a709aa031436b80a30db21a3c1e1830d084a109c20c847708ba11e413282291b5228b43b483672946176440588892dfa1c543748b3b0a72047463c8aa919360b9c5e7426583661ab406286d70db2109c43c8229a89e39920d9c0c5084a11e404d81dd036608a4ae58265018a2194051931d000909967f18dfa845307740d980c50136109493a822908fa09945538dfa84cb0cbc06280a3061a109422e86c10d8e099419d851b1442176451f433b958a235c5b4432f9ade2bec132c425154d08a6062809b084a109ca278aa726c637ea0eec1f328a106ce1e183c5018a1094213841908ee11e4a23944f0366596cac082652c6649d429f854e8367109ca2780c501360f0c0d98d6f20ee37ec27786c11212140a0d9c427018a026c05184790da61b6c10b92a5289e093c1298cd500364bbc6fb8004818b58ec062412d889a499a062d55f018a04b428d8da9018a077428a8a870d322a441e28479151e109c22e9447289e0214989936314522a2c23e8526825b03140ee812d045206cc1978085067604b422e83d914461a642ec8a5c87b309fc78c433b825a117423c8a330d321764559432f884a109c20c845d288e094c1aa91b7065e0cec2ac862101050cee28a8a2a865f17642a985492826485c54c41b384aa06cc28a8a9e83670284a268427289e0774096847708ba0f141e1823f047a06cc51686990bb221e2114c51b018b04b423b845d08f20cbc19d80c50a3231cc54f82e728f90316096832f018a0cec23b822f0a260774212842708ba11e41e283c3288e513c042869907d654cc65094a310121fe411492b304fe313464b8241048658cca3883d90b6108a65e492c526c608a45e743eba8e60fac26b936285cf09fc17343eb8a2631dc5e482e7192d0cee19781dd025a146462e86991b5210942139447289e02149628b092bfa3d3a062c32f03ba109c23b8255289e0cec0628da92c661464b2d8a9f089a575a19dc25503ba11e428c8513047e08f454f8c97078a0f0c0d9d6332cb6123a062c427014203140d99447289a0954197812d084a106428c8513153e0f1411d835306761fe440490332acd0d4e1428f18867708f411d822f03ba0fb419d8a2d07d62b1219dc35902664a3c19d83530dd214fa1f6cb6118920fae226916912790d4e62581330d322582197c22f025a1094213841908ee11e45468a95155e0cbcaf6823b287a511c0d98a7f14620d64099956710121fe419d928f0dd2) (q (ReplayFast.packedGroup 6 0x740439447289e211ca26801300f22eba03fc01d00c2021c015c17704a50076030841b014201fc32c8075003a00ac04f809b08f20214a94807f00ea026c23c865901420074015809f010a1ce4ade8477063a3b3c4678110814301fc32c8075003a00ac04f809b010e11dc0308543289e117423c80a1010a0bb4058965b2a563b448db833d061a089c63040b1802614d2042c0130109028632c953d08ba01842a1807508f241f42c38861102601fc04d8087289e0e348db80a1061a196423c8a2515da156c1ce827f061240d40fb8aca814301fc030854308ba01d41c691b7003a00ac32c809f0136021ca9d956f0142157c28a8a1c81430c3403a84790ae61d1411d812c80ff0184050807e810b08ec949913503e6334203fc0610136004c00e802b00fe157c04286592a7a01d423c8c67212a31ac5ff8b0918da02bc3b287a903b2211434787b308fa13a203fc061013600ac042865900fe0184050c09b0056146c042409f86fe1df476840858cb201d423c9545152228a45478a8d03762a2c2af8ffe8057026c015808700ea19643fa8666805711e4058802b01ce368c28d8087289e01d432c845d08f229b404f8a3315660c3453c87ab1f42428c540402b8cb202840438013005654f4030854300ea117423c808520fa161c42b8859105e2114444813d03365514514865911c601d454888df14c611e483e854308ba11dc2af8a8515164b3494f86eb0f6648241ff83fd07a20f3c8b68d5883371964a9e845d00c2150c03a8479010a41f42c38857108a0284043944f08ee157c0cd80f310ea11f4287850317f5066e32c953d08ba01842a1807508f241f42c38857105e021ca9d8b010a1e4a7c58283cb036504f65c68a4f01e62b3a073c65900ea02c404d827f01c60284043801d00c2150c22e847725ba0dfc08880e7172a292c09591b68223004cb2c8bae81cf54ec0f9874901ce1a9c93d40e7919e093c19e82b481c754b43b040a18142026a058c08700ea19643fa40a1810e01d432c847928062c6413f87f5140d026e00e8ecb010e004c78e80b1098a3abc7948d411e41007604d847700c2042c26f81f1217e041c00e81a50f8203a4043953b288e01d432c801308ba11e443c8da9145a0f742af81dd0ed20d9c2328baf05e20dfca8792932b7a3704283409b83e2041c085801d034a004c8984061810e004c21a819b010e0184a26943d135501ce66d8a0e80c3026c03080a1010e513c03a86590026094c12787f500e6173482b85b5115a07cc3e68c61288208447318dfb0d8e0442050c0130bfe1732030c09b0336021c03a865908f2171c129824f0fea01cc1bf9057115a0184116822b0dae076c8d34061810e026c12788ad0cb201d4129837f26f216d403987f520ae171ca9d847900c20cac59d96bd088a5122030c0750cb2094c2da87f5289e004c23c875500c23184a3a93a9095a3b3c5be8667094e3a1a04dc19b010e513c03a81d70b460bb402f88ad01361acc4e280a101c657446fd40e38b4622b402f80872a76196436b832b0aea179410091a7048d02862d180750d66066c95784af048e1c04116822b0bca2cea04dc1d70142026c7db40a183ae004c05085e10bd62eba050c65903ae0bb402f88ad014200142d1819b010e54ec2ba40a18b4601d432c801308f2038c8358315027a4e54ae894751cc6190cade80a101cd04f60098659062a01d42f2813d25260dfc3be8f42827b0c5410181a5056a5744321813c81c7066c043944f00ea196423c830306121f041008247067a152c32192110cce3e8c0718ed083d31b645d741d78336021ca9d944700ea19642d881d70cfe4f1c4568ba283af066c043953b0b62511c03a86590026075c8a688ad04a20dfc37d93090f8213aa0ebc08700ea196400984790216094c2da87f503ae026c66d8a0f1625076e2228d8e83af021ca278013056a0c1c66d8659002611e46098bf914ca2f7c18b87a28337021c009836b049d02163c28a8c80eb01d404286d90026066c5d7847903ae57941918d27010e10d4392825083af01d4042801303362cec043873a8337021435286ab00ea19642fe81e9023a0a6419541118cb211e408587330252283c7678285033501d60888659267e54f4042845d08f21aac35686a50216075c3ac8627023a01d476787330252199c6a385ed18a101d604286a50d56075c08e87590222196423c831503b653cc03e965d00ea0934a24874c83b70c543ac94ff0bca23ca0ebd33f010a1ab4088865908f2075c36186c1062a1ccc09483530d75075e99f80850d5a1dc400983bf0eb6093437986f50dee27840eb95d711761b920ebd3e32d8d044604295050d5a044411641b38e861412042c0851fd206cc1868962810b075c38e81b3061a19640428d5f01861b046e641d78ee206cc1868734836711dcb1081b3043e0d54b10820703b6196422e810b04520994a01828b03ae2d92145c65903b6588422e821f06aa08a400286c30216004c66d81dd018509960858087002611748db88150a865054408843529962a4a114c129236e150c785421fac42081c0ed865908ba11e439796190e52150c085821f0e6604a4767896f115246dc33392930941087e39785650a861ca4b0c9621040e076c32c845d08f21dc40d7821f236e12844b7952e843f1964002810b0026500c7688fd7115e) (ReplayFast.packedGroup 6 0x3c6c1268253077a02acb9080051ece1b642e386d50d3a11942ef82c10b3a24bc02b400583b63d94776802d077a00147a184650986536479796f503a6083c78140058b8a00b412d82cb04661efc3e387c322c22074436800483b702ac0038252800b00142c983c10d22188a002c0ab000a13e47b0842908f63ad421c841b05363d6a0ebc215288102ae77680ab1eae0fc47ae40ab84a63d947ae8f1b0c9e16fc0558f5d085610847b08f5b230e21c443988510f92076c7b386d91e86096c0eb91bd1da1076e42f8ed12dc212fc7af85850a4259da0ecc66328e9075e77686df1eba075c7b081d9296a138426b8f671ebe1c2c337869a83b300cc2e482b105963cbc7b3868101b2138424486b283af00cc26e81d90856107c0eb8eb50a7a3d6a0ecc42b083e3ad433b8f5a83af0ac48ab8f2e839b192406883bb021602020e4c777100a480c925873e81a3002cad54071ac362132005c00b0852050c331400b80164cac8cc400b80b6002c75380d10dee4f8c126400b8ee611e4005871b00e236d4420892d0b3901c638d847907ca01c402d81c90ee60c442678e73001a00549be8dfe80e31b6403841c98c0201c600380711b1258e2041c601010506ee20f8f488367430c862870b217906ae5ce8a8718520c4c5fc419b894e08d20bdc0270b7a0134b3393cb0702461ca1b86eb036e04d46f841418a5a10c209ed09728f904b614f88948223071496f91b881c334ac21a409b8a1611cc0d54083adae198a017d37d0dc90086041802f0042198c95584791e464d0c7d7805b0bc2081417a9067039a251a041c083005d014623c800b0c1e44fa017c051013600bc010890f2556094c913842b0335026e33192ab005e008423c86d901c1014601780210cc64aac7b580512dea026c36c91df0b5e3c8c02d85ab1cb1026e7b580512dea00bc3a74051a0c2008433192ab08f2014436c91df1e46016c1d78d1480a33dac017864900a2418c04d870d2be2517a04dc021209901467b5802f08ce3f22017c02104a6026c6d7809b1ed600bc21186491f021b1443987c9046651da017cf8b005e0424955802f0396008423c805101c3477c791805b0279014601781cb0a86008433192ab0db2243c0bd872f169d00be2a180210cc61924070802f00a21b640bd83912dea57c4a2f906080a303842a18021025a008401780e1077a01442a186632556171cb098ea7011e2df4272867f092e1e6a017c0e1077a01442a180210cc64aac23c800b005e04448ef81410b8e3c8cb09824d2c0e10b402d8ea70c2a191c1d793db011e235472b93ef220642049bc8395160d050608880e10a860084096c17b0e5e4aac01082088223038408896f51de504462a180210cc61b6439792ab00a2023c07084a716f903862a180210c923bcc016808302f63e3c7c884c928bd020e33186d92685014612980219de6198c028812d1d76038430981cb28761f1c01081bb02aa3e4416a84cd12ad008602880e10396198c096816100424f3c0288021255611e47e289b080a33e3c0288083049200847c58f15005a192425e90ca810706cc028cf230492008433192ab08f219247b581cb02c2020c830905d011e108482d80512bc6418c36c81110dce016c449813c80a34074955866300a221aa041cf6b02c243b40e58249084205047c74051a2c201440a18082828319242df8941028106ee0b090ed0396008432490071f92402c49f8ee28043072479181bb004219247c78ed902c2108c1de8f810b065c5c78494a72d3907260dd80210cc6192475d812d01c200943098f6b039605840f3900b0f8621b48c3841f200906ee0108fc902c206ce1de9476804303a4955864903660924876842b08463dac010906120b640743f4825504ae4c6468a40219ed6198c324948f1f1e3e4478a86d900420b247f641b39f1e3aec32480e11ed6072c20f8ef31a86181c7c0419b969e05ee1ef89888283461c442907e81c3198c1de85fb0eee45bc127843101c25c5a09ec2c5146d04b623c800b049e0444340869d227d04464ac842e81cf125c332408b8282271498981970115031e04b83d3090a1f94170889c818b3ddc1f78f8c81674bc42f581e32c960f9c28140b1802e45a41f040a18552396cab6409fabee514204ec967049e09049e4409b877a0422043c23b06e604fc95b834b02f50216214927080ff08ec61695ae80f30a3c1878357066e4e4203ac0f306ba02ca030c74f1ee6131c769401d810e001406340138362226419f830a800b007400286c10bba3e5400e80050da6004c680801d0d861b0432c8dcc800b00743ac8751000a0a5c6f14005803a001436887550d8237ea002c01d0cb21b0c00286e2803b021ca23944f003a211c6f5801300c207cca0f8bae80c301e400e8061010e159c2b6943d2a7601d423c80850eb601fc710888b23ea180c51d87da810b00740e48087288e513c6f5807915a254ec0d980610ada513404e884700ea1964009808503e225f40bb9147060a1192042c087289e196403c86db010a0c1c00e81c9288e37ac568953b0366211c0098dcd09f902160439447003a072432c80790db61b54a278deb15a254ec0d980610ada004c1a38d0115122874b204079803a01842b3856d00f24b4c00e8061010e07242b69447289e211c6f580750cb20314b2d86a126da4e8c002879480f3))))) (q (q (q (ReplayFast.packedGroup 6 0x2d2a03cce4d28c2113416285c7074e1acc21384290cfe0baa020c041005e4d72020c041049e01e4024895300f60694040c5e1031a59343d7808080f30104127811700f601e208bc02f046e1ae203cc02f04a20f940208167056a093c1bf808d022e593400b82170551010601783e504a2178411e823f047609a41338249032a0bb4a25811b0fea010415a84b5231a0a9c6a881ff02e20bfc275825d00f10106024889902da01044fa4251805e15f41f285012c0e093464681dda1c20a8c15790130d7a01240ff897c832b00bc10b40818d863a8203cc8c3141d01c681d824080a7014c0ee828504ad014e141828718c900f61838289157900be02d8079000e093c03c802f007a014c32e8a170bf6169c369877700a24f6c34180710a06148c2c84071807a37ea029c0070cba00fc3bb815f1bf500fe2d38d2f049d00be3bb866128a21ddc33086352e1601e400385a707b200bc9d9953f021500be0178079000e5c2c3bb86610c6a169c1ec803f007a169c26796df039a014a017c079000e5c2c3bb86610c6a00bc01fd0ad00364afa017c5a726fa5c2c01794ff00a500be2d387770cc218d41f683d9007a26f4017970b0c92020419584790baa14345b3403d80f2001c2d3877700de065413d970b2c36198483b80710c6a010401e864304fa00fc13c8251053e0f641f580f910510a7e03c800704f65c2cb0d877700e2198431a9077008200f413e803f04a201bc3de864284a3005c00a800d0ba6041c12892952a6909e60f98279149d09f6a19827b80b609ec03c865d0eee09f44339163042109f632e85fb0b4e1ddc3a883ff0b12084213dc0790cba285c02d806f032a0caca3f8da884ef169cb85827a832b016c141827700de087c28d857480f31ddc010919f22de01e4037819504ee0a0c14f845f059501e63bb916f098e0082017c77704fa00bc1828020805f016c13e8475166609f4595827d066a2cfc0038309013211740e185a70eee00bc2fd865d079a093c1178d2f0d6e167c3618243165a01e459743cd8cba17ec22e81c304fa169c1c9830d0f9a225c1e88811167221749b585d6805f0cd459f8777072600bc330830d0c4e225c408883508820f2c1e69459166d0cd60a18f7a86130e4c72c836306ca2ad499f8b3e860b1174231919f22de2cca136c307060a0c24099876d03720e641478334831b09b41388a430eb2063211cc239048d02ae05590f68cc70bb41c687fa8cb3419cac5890e8c8f2a34144821487d30e2404b83e88c7b3f74791453da8063f5c76844898a7a1224b5a4639a266405202bcfe100ad188e7f089f081173f8404540a79fc2029a00ec01d0efd126e00e849a87073f841c140439fc2010a150cfe10541032e00e80ca893f3f8424f43a9803a0ea22c0c01d0b010b4e00e82d28c3f007431c444d9fc2113230ac01d1351184e7f0868c816f007405b45fd803a26ea125c01d049517a600e8a66874f00741d345e59fc21be22eec01d0df917167f0896a8b8700744aa4495803a1252223c01d088d16d67f087828b6300742f444879fc2121a22acfe108a916b67f087da89eb3f8427a45a59fc219f2080c01d0201115e00e84568b433f84358459f9fc21ad20d4c01d0351167600e88ee8b2b3f84390457b9fc215ea2c8cfe10b2103267f080c8809f00740274501803a14022c4cfe10e8d160e00e89108aeb007432345739fc2394a0c3cfe1030d159e00e8ac2887f007421f40bf803a02fa28ec01d0a39159600e89c28ab30074860454f803a4eda2a6cfe11d15152e7f08b0a8a7f3f846e0453d803a286a29ccfe1225d14d67f092768a5f3f8492f452d9fc225c2293cfe11f9505167f081448a4300744f2450b803a5222283cfe12d0514167f08d9289fb007452344f9803a241a27bcfe12ac113c600e89c089df007450044e5803a26820e0c01d0381133e00e8a36898f007447044ad9fc24c9a247c01d2659122600e922c88ff007423f44859fc247aa23ecfe1200511ee7f08c4288f300748414477803a33a2239cfe11989119e00e89d888cb3f844ad4433803a24e2217cfe11201105600e897888033f8447d43ff9fc25c6a1fec01d2d6d0fb67f0859c87d700744e643e7803a580a1f2c01d18bd0f7e7f0959287bb3f8493d43d99fc210021e8cfe12d310f3e7f09648878f3f84b0843bb9fc2590a1dcc01d27ed0ebe00e8b30872b00746564391803a2f2a1c6cfe127610e0600e941686d7007450243539fc21ed21a5cfe111d90d267f091cc868f3f848a7433f803a11ea0e7c01d039d0cee00e898e866f00744cb432f803a271a191c01d13bd0c3e00e89e2861700744c3401f9fc2007a184c01d13650c1e00e899a860b00744db42f7803a27ba178c01d13150bb67f085b085d300744e842e7803a2672170c01d13ad0b2e00e89d2853f00744e54299803a266214bc01d14250a2e00e8a0284ff00744d24265803a27da12dc01d1415095e00e8a14848f00744ff4241803a26fa114c01d1305087e00e8984842b00744ca420f803a2642104c01d13d1081e00e89a2840b00744c04201803a27520f9c01d1319077600e89f883b700744fe41d3803a264a0c4c01d13f505360c491aa825b12448b4814c81574174164900680af1ddc6f940058156015c1de80052a9d00b6016870b099204b2002c0ab000a015e3fb8f56800b) (ReplayFast.packedGroup 6 0xa090c5a909e9047e2e385a482371b542bd41178b7e462c2c5927880ff093c03f809c821b08ac27840e1867e109c20c8f7f08b5035e46d845681970e2417182e504c502a6237846b03b50236271838f09cd02262b684e68103102c0a2407983e24b8a03ac1f1021901ce322951c80e3119c065831d06260822037c36b067e52ac0844061ac0e1eba029c48b0356149421e404fa01218f47ed403d8c9a3d8a017cbd515ae00141b48b94802700bc009965700de13f428d84f8802700bc029808100e200f4027801328a202a411f85cd077601d4046933f0aca018403c8073011245245d74073805e014c0408071007a013c0099451015208fc2e683bb00ea01cc99f8565011a018403c817102d2048404440758092023c129832b00ea05dc0b6813b243d004e017803d00a602040278071015208f499f86d301c201240478253065601d406b816d068e0f3c090801281c300bc029808100e201cc01e804f0152023499f856500c201e40b88169139e00f4027802f00a60204038933f0aca023403080790da60226054823d01120cac03a92b50a7102a64a98c1900e502360278081005e0232038c04f010200bc038808d86e61402038c02f0102013c99f856500c20014017803d0db2013c0298baf011e02a40b7845d067e4c5c056813907aa516c070406187ca252c1af83650b620a1c17b404f810200f402780610fea032412940618102013c3fa806100e2014c017808107ca0dd4af795bb141d0186129804f810200bc0278053007a018436c8005049244d45d74061810200bc1f2807100a600f403080799fee283c27483e50a022822030c073049202342148061141e13a403c8fc707e2503a03cc8c901ca5872039c4ed00e501c60d1803d00a6045c5d7807100f217ac77e8883021501e60178081007a045c038804f0da2014c5d78049113611f403c8cbb22f6321a03cc26f04762414002407180a62ebc040802f28a2046c03c906d0ee201c4137411ba8a249d40298baf010200bc98b9255229208ec6af811a822f0124040803d0db21b4c08b8645262e4954056823d023e042c2038386822f02040e7803d0da602040298116823f07ac3fa41178db201241958e5d020e042c0d2866922f255d408f817f049e035621497168103014c01e802f28de035436c86d305720e7c04085db0c8a045c1d48049199e035c334847d07c6063208bc0810c8a03542ed803d05720e7c36c802f0f0251bc02981a3022e06140b383a719b634dc8df4167891a27b42764117a8de068c01e83250f024f0c04086450c7e03542ed82b9073e0dec36c806f00a600bc312889b082e059c2188e4d00c6503c08b4167810219140b341a38092545a0c2c0810c8a0632040c03d01aa0ae41cf86d30db20c943bc878128de014c01787cd1bfa06140d69317015a1cc42f080811ba218941d48531034506b601e832501aa06140c6c05302ce5c5a0c2d1490bbe4c5c64f40d5807a0c943bc878128de014c5d79149176e4c5c03c86d101aa06143ad888f04e609bca7e89ad0e06069c12484990f5a163c8c74185807a014c5d7832522924c5c017806f28ea51bc65d81ad02160cfc80440d580a602a45d740798dba49d4a2886c1030901d619583e707ca4cfc2b28a0f068a012450c808f12a6043408f883304a501c611d811a80a700f403a832500a600bca3a8071005e00f403a83250a360f9a029c03d00ea0c9401783e507ce1b0c24480d51b7641dc17c85eb00a61c5c83b802f081e01e2029c5cb070625ec288936300a5035601e8075064a00bc24483e7263a01e203ac0750b920354017950681ab00f403a802f077a03540c693471bfa58cc1b581cb1bf50636ae5856680f31444029407580ea00bc03780d500f2391c017806f00f2059e017833e80f301e406240d5805e36ec8a4931720ee51d419f955a80eb0cac01ec02f007a01d40b3818d01aa08dc35784e104a245240ff93172b821de419f836b047632e41f24251846e035403a84d5031a45e4054423782ce01d401e80d50d5e08dc3bc930b03fd08de01783e707ca08dc18f913a846f00f47a280f987ea3d4206ac18d00ea00bc11b83e707ca283c07c82511d9e0124971810b27da043499f80d527463e848a48d6284a300bc11b8a0f07ca0f9c18f831d0a2e2da211bc18d007a1de48e38199295a4c2c5bb41ffa95a1b946b9823f0775065620c8731067d063601e8baf27ba1d546fd4167807a480a08dc4e501470dfc002407988ba4d1c7264075807a1b8a020c2a5054e005c202403d805e010498b803d07461f843c0877900de471c8f082751c9a0664117827309261d4c25b88211972028c198403d80822edc0178079007a1d642ed80750b8e3e941ec8315021616747674075a8c200f601783e700f20f94020826f04e608bc11d81a72e061d341089475094216c401e826d00ea0a24a66407f9b2e09ac45a407980f2010403f946104de09cc0d08199034e4ab418a802f07ca085c15388e680f3010401785c7087e069c3a684c080830944017804107461f843c0877900de471c0cb819900f208bc64682690492020408d80170af20ad424784928237010403c8c8d2db65932040c8ab0ba6593203cc0410ef2471c0cc819700de1e043f083a304a200bc92a824f04e2393484280790092174c6678080822f2d0c5a78ab71a0e)) (q (ReplayFast.packedGroup 6 0x15c99f83750ad619b46b781cf0ee2014c0e887cd0de21bcc1ee832b01ea333c08e806b28fe049c096937a823b109ca25931706a103d62b595ef09ce512c6dd83c5231a035c29c405d888e4cfc07f805d01e903fe02987712dde518434c8867087a060a07ac77100a6074499f92eb2ac651448438d6f0d7e48a424e80b70216589c20f88ae80bb014c02e93570ad603b628c80b680bb1b4c02b805301861f3437886f300ba0f7498b95c312be1d5c1a840c9802611ec28d83910192146c99f805301da06d41b5833f01e63b643e0901a81db015c1ba8013267e014c3b880ad0c8a576445a81cf036a06743de40c98a360322068d4ef0025032699f8b09066a0a2459240bb80a6341202bc05700a63fa49da92ea80af014cb0c805316de1bdc37892750de614d42be933f0026042c397933f00ae573c47a8ae517f22fb41ac8e9280af10942e48dbb083e17dc47a824a80a71dc435686ab0176014c064805717061cb42a585b50dea177c0098459223615dc5b5825280af034406480570d4a1aac36783bf023a188c03e86d900a61ab499f8447067e0dac0b183af0a3a52d45b588d10971034606486cf0c46015c06840c98192014c07686f52b2d03b6064805301da480cacb40ed8d5a1a9407692b10022128c064832900261b4402b86ad088e06a4684809a81db032402980ed017603fc19480f481ff1ab4604809a81a3034422340c981da014c05d86ab0d5a032438d80ff0026094cb47865a81ff1aac06483490e3603b402b805301761ab411581fb01fe5a3c12940c980a61aac35687710e5a0324094822d045639b4b47860d049d04a602987710e5a015c00981290da207fa094c6ad18121d5435d40c981da015c02980bb0cb6004c11680c901ff595432d40f58026196a029c0530e4a1ab499f810b1da202ec99f851501e90346b86801280a702ec28c805301761454535405381fe0d8c99f80d12a7a1a943558053092e04741c6854318ae04f40948a8e827b146405d4129951a07cc527876b046103fe99f86ad017603fc28a8a3081ff145c80840d18d4a1aac02987590e4a02ec356933f0afa544c19480d118ea1a9435580530e4a15f4985811d0eb21ab4a8983292bd641da068c35d00a61c942be930b0d4a1aac08e87590d5a544c19495eb0176034472d812920ee03fa094d1912d1a0dc207fca3d0a2e2d82068c0530e4a15f498586a50d5604743ac86ad2a260ca4af590770d75014e3928719167659ac068933f0d5a1c643b8875b0d822cec43380bb00a614940c140538d5a014a076d33f0d5a042a068c6ab0e321dc43ad86c10e4a02ec99f80d106ae0d8c11b80ed15f1034638c87710eb61b0459d88670e4a02ec35586ad267e08dc0688c1c81db142481940d18252156c1ae850d14f502ee35586ad267e1dc406880ff037202ec09e8725035603b411b8fd6835704f42a180ff0ee202ec35680d10f362cec433933f035604a40c185e9236e4a6c22e8208827b03fc3b880bb0d5a034443381ab01fe02ec59d87710eb64cfc35680d10372219c360872d06aa042c094818308763b3c40a80f3027a203454b87f32a3e0dd413140ed846e094205dc6ab0d4a0e3407f877103c2150c39683550d5a034408e8497077251f45298627267e1c14a9e847f016e1dac12180bb073603b413f40bb86aa15249368d3b1146204440485b3106a475412b828b259a02ec1304257929e49b2121c6ad0d4a1aac24b8e7d016d078635680d10d4a1aac08e8497077251f4529838d03c211fc05b878b0a9d078635686a50d56125ca3e811d14a60e34068933f03c209fc5818b0f03861db42348b17046347bc2c341e18d5a034435286ab023a125ca3e8a53071a06e41b1826518a611a40f080b6837303fc35680d10d4a1aac99f877115ca2fe40dc835506b22fb411b872d0a8608c211bc8670eb60d3412183ba84633044191838d023a125c2308a5328fa07868f7926e83731ab40688bf9267e2b940dc832301fe1a9435587710e0a304402b947d09de31c494d926d0a8615244088809101e1cb4607883523aa21f40f0875b0c46189c08e8c050cae08c452991730b6602ec8f641e18d82498c1dd40578d4a1aac24b81e100ad03fe35680ff18221ab406880ff17f24cfc57286f717da0d6437a8c0f0646152494d932b28f903fe37b86ad01a24cfc07f82511fad03fe356933f0e36224435680d1267e03fc3fc88090dee1c6c0be8237102a499418686a9146a167207fc71b0d5a034499f80ff04ad04f6a858a7281a303441d340ff8dea1bdc38d86e90d5a4cfc085823704a203fc768841504c637e4159813d21ce11c4a3e83c71b1104f699f86ad0dee1c6c11b825101fe1d4c36c9615027908de085853c81ff117499f86ad0216554437a86f70e361ba43b782511da20974131830d046e37e41cc828d1022217413580ff06da2a62135c6ab06921ab499f843b15e656c43a0425d82163b441318df9046e0974a368a7284c729f40798af684bb0a348c0809a84af317458b810b06da2a6a128c35706c62bda11bc4bb26462c52104d61528f907fe311844683d7111c2b68944836b57d418741ad864e491a0d4c6ab093d068e00885c482431664090418d802a24320c2c5e10b1105fe10681a882d30b3410741678c0a0a5a0a2c7530b5904ee0da9494827322dc47340038966) (q (ReplayFast.packedGroup 6 0x577c253816a810b056c02885f50c3a02540424083810600940099640812b1ddc01280b480a31ddc0128051012a02d602d803f044102560288777007e057c0288085804a23da01fc007007d01463bb8683000e01441274083800e17ec2fa815b0eee052436083530eb610041e880830d06508c1274083829217d430e401d800e0094a2281910246005400b87228017025405e4007800e016c00580252632004c78f8020801700840058025010a131c00e808312e61b641f88f0508563f8c05a925b1e5502d60128012810b25cc01287570026570a041c00706221ddc012919f039217ec8b181d70d861b8434080e680d35024773402da4560096955802d084e0092016d7070c0223e430085e7005a0fbc955820d0c9211d420c822b2cb616347ba89311ef9013620e8084805b18040128fbf0c021924106802d009a01a44988f9880d3009430092ab08323e0a026c6011d7d00b6300896d01061632012c60112da020c5d74019834601d2000cf531dd600640c1806900ee3d540268eb3004a00047a5802d1e8a109420c908d27a23d22034cf55009a3acc2df80011e9600b47a2806909ba135c7a7908d1e9a10647a4860719ca45648b54069805a3d1400c94b50ea901360008f4b005a109c7a2401980023d2c0168f450032109c759401980023d2c0168f45009a3d249a78018809b00047a5802d08323d1200cc4251e9d000622e8f53000203b2001c5b30b82079a000ceeb005a3d1402684c11eaa42342e4800300023d3c7a980191d6601a401984bf022e04e406c833d1c664c7c2d480b500be4f6c6f48484816b130400c8eb300d200b47a285c908ba3842034c04d1eaa42347a78f531d9e01dc26681168033000c1248000800701347a7802d1e8a3d4c7898eeb0b7e000c75980191d9e10847a490a509823d54b70908d2e0a3d3200ccf5308ba03d4775802901d23d4c2df8f13009a3d5403b908d0299000e7a98eeb0b7e3c4c0268f4f004a000c76781550716178c846864b1eaa13047a840039dd600940168f451ea616fc789860900020d540268f4f000617b42608f550b0a423425f8ceb00d249e484d886b10e202d415f820d22be2144b708019241659dc7a68f47235a19bc0ea92f30ff9000e7758025005a3d147a98f130c123d443258695194e350c4358e27041a08748af82552dc24c649058f4d1e8e0cb41d985d11baa19ac1498e331e59000607c8f55005a3d147a980011e9201347a780051dd620f476780032dc23d3207cc45d1ea603d626080ed9ea2192c116875503b10006002804d1e9e00b47a28f5308ba108475980011ea2192c0764001809a3d3c75981591ea61c4422e84c11eaa12fc2c2855d10a61e449028000809b00b47a28f53009a10ac2608eb31ea216cc32580f51d9e008c07c800502a646a40dd40f9805a3d140dd802d1e8a013426d85cb06023cb407a8ecf08563acc7a98eeb057a19da07ac02d1e8a03d416d800481eb00b47a2804d083e3d241d88f2d08563acc7a98eeb056e19da026c02d1e8a10ac026802d1e8a00cc26e80f525c604e207aceeb1d6600b47a28f530cee06ea026c04d1d9e00b47a28f531eaa16ec22e8eb30046107c7a48f19240a193c829404d805a10ac7a2402d9ea60ef4016804d1e9e3bac07a8115023900b6775802d000a0becb7a940905a2060c7aa402d9dd601347a782491e2600b47aa84c101f1013607f83bd009a04a40a18eeb1cfe3d5411a881f0f92466c00294092cfa04e2094c04d077a04a2026c163027a04b40a08f4b027a061475980ff09a647f440b881f083645843e48f49009a599c28f92d31dd604e48c54141877a04f40c280ff09a611740ce81411dd604e4a04413d88463d242148f4b027a067607f94a7025906161de868f028603d408e416389563d32096c3bd01ea130c08ec3bd1d663bac1888f5504221304a7087bf11b2537c8b0812d067d03fe1de8eeb1d9e3d140b180ff0239058e7758f451d9e058c7a784cb28125bd403b818389821d520b1ceeb1e8a050ca478f54828713047a88f4508520fcc7a5413d9cfe58d478c411589920452096c43908860a6c7a441299e8a3bac08ec0f5022b0844b7a40ff81d216bc7a240f59d663bac07a80131e3103d67a2820d29c25bd43df916101ea13042618f5481eb537c46c950d2cb60f247a440eda40a4a9a064c4fb0bc21dec36188672dbe17ec3198689113e0612046c3730ad101aea618bfe809715548f288591112474442b87f910c211c43b3838527124dc409992c30dda464c03287150ce204541f4804b0811017699f808d021601ac186805d00ae0d54029877103a203b4064814301fe03d445740ff94562a6c54c8a8728fa152494d40f582861774369933f039e015c029877119b6197c061833f0a6611241ca96408193014c3b892eb2ac651449148b530a8622bc54d8a87019211b445440ed8ee2014c0e8808d01da558c04d40eda67e0234085806b00ba050c36985c90bba026c07684251e46167476c40ed80a61dc4393852d0de2177ca5e408d80d64cfc0298771092215ac6b7866d066a1c9c9ab86f10de60f7419580ed078a0f0cae58dbb085e4c74463808d09ce333c29c40ed80a64cfc48581f12bdd032619a80de80970254025406b80a61dc40af86990135017619a80c90a364cfc029805d067e03fc076856b26ae) (ReplayFast.packedGroup 6 0x4804a18829527e61f5a078c0c703760ca49b281990ef246bc0af81448097479442c91d1038a012c0789236828b13cc00a40ed80a6061a073c51b0615031e28a8014812f03b428d8014810314ecb708434802b059c1868145036e064c6038a6b0102039c0b3830d0fc230943b281d115d606dc187936506ee1de40cc836f17e61bb4099801517c6031c5ca9255045e4acc40087b1040230448d7815f0a26305a00ac0e7061e21fcb6f91e1172a005414681ed0c5e1f7c9b8408182ce0c34a728a6b02ce2d2c0eb8c2506321b0c3bc830f01ce0a1c0e88aeb036e064c603830d02d62fcc22886ed0266076404b8b950c8a49540c696df115622948c68d9d1d960044040855f02f90766104922083a32cd40b341b7861e06f45354193861e0264073862d0872059c18681d917e6085c1d18aeb0fc23094228876503262f8c43f81d083271bb40998385036e0b9416f819329f506de376838507a606dc40182dd26e1085e18780e708722d2c143801c8413120c3c941d988721e040e8c015003906d63b681bf222249a400284c50126054c3cf41678002059c0738b4b0be20c3c143816b1e523c8c00e8f270db206d403581d7064a07446128827083640a20dac0e702ce2d2c2f8830f050e1db40e1933711fe07645ca4167800206d41948166836b039c0b5830f041201ac3b690d524d25cbc9b98063180e062c0c78097172a06d498b81e52bb22fcc0f68253045e2f8c1aa82f284130ca4000414594d6051421e8000828b01ac1048167028a05345ca4145861e039c0b5806b02ce017410481bd0c5e212488e879322a607b48ea880f2e0647b49358197045e0d5484a8b1b2c8a051496c4209a15e0002100c32d0e0a2bac22881330c15067e24689c5033e14ea0dbc1b7105907fe1aa805683af0dec02b412983ae04a20f7c8b9095a221a065c0fd2db1031e317809705020e2406580c683d72e5452c8313173d07a6222942083bf077c12741e78dc21b9435386af11423e7a0f2d2550039078621a840b004907660f681d4829b576400e40f783aa4954464888310c5011e07b878c808b3c8c8718f23008a1b6408a95c31e3e17242ef816b2af600cca5a82c70162257c27b81072b12010c1294045ab861724791814d058e5a54a5a803325ca04547948f1f0bbe40a429680b128c221e402280470a090536a39802080df2d140a68641156d001e003806e83af001cb2a40e1800e03820cac0070329027e003809e83ab001c24d41d1800e16020e6c00705a50726003861e8377001c1d341b9800e51f205bc007016d06d600385fc8367001ca3a41ab800e170a0d4c00704710406003810081af001c06b41a3800e12da0cec00703dd06460038dba830b001c6634183800e14720bfc0070ab105be00395ca82d7001c2904169800e142a0b3c0070369058e00386b882b7001c2784159800e085a0aac00725490536003848e8293001c46d4143800e0f9a0a0c00720f904f60039448825b001cafb4129800e0ee2091c007075d04760038394822f001c1c84115800e0daa089c00723910436003860281ff001c19b40f9800e296a07ac007048d03b60038a6c81cf001c61140df800e31aa06dc007154903260038200816b001c5d54095800e2f4a042c00715b1020e0038aaa80f7001c493405b800e249201dc007151d00b60038ab28057001c5eb4019805a138436c962f0db200ac01684d9001a069400c803b2b1217acb5683e08077003436c810b09c22eba016c00d02150066006810b0db2138426f80192c5e05bc21a950d005708ac009401989c207a2006c019020a040c047825306e60df44a992bf02ca05b4368803b00560cac006802d0a4d00ae0038d2700321b4426c84df09c2023c193802b19564f6c27f81eb085900ee27080130b9e00ae1e791ae803300ac047801880571b4400980492dd64ea4462802b000e3214003803b02ce1434323403b800e145c28481688057001ca3e80b701be14441d0825a803300ac97280070136111c9188018805b017ca57401f803a01ec0168421084e00c401d80db2d2a135c412801f0b360f5c90e403b884e1084791803b28a2104201dc0072d3a05fc086402d800e109c02d8031084210ac1da84e701064f5c01d802c8107001c213836b1e45016e003842b0ffe109c79184211e525b941e18ecb28fa016c328902d216606cc85a8029107a05347b1824920f5016e3258f2880a3102c00e403fa14600fa020cf2b1e0a0f04007881b0b2636da01fc2f5008100b62908f22804b001c19f4021800e177200ec007088d00560039591061d003e2de91831129003600a88cb0a71001e006800f0eee001c192802504ee19842d381cd0c6a0f7c6fd4007801a36cc188805b286a06642be836f000e00948b192872ad60322006c777001e1984012800f0c76056c0098777001a42a4b2d8311003a0caa006c00f0c6a18dc3a9815b0eee00845b683db001a0f7c95894508043003c01280132cd1003e012801302b617ec007865d004200b436c803f283e3c7a01fc0211e56160c24b86350c765acc00b8015001a001ca438417049e54fc9ed94f1021d00b6012865d0042131c31a863b000e0844a9294d30059003e04180250bf617d464c81e500a2109420c84650226056c30e800700261ddc01f824f010a1b4c50b87cd1b3a4b1c0078015275a)))) (q (q (ReplayFast.packedGroup 6 0x23c99f9179263a049c0068365000a0dcc44c918d009625ec3de404b809610da028c47100760a2435488a8807700ec8008078807701e405481c500a2050400980bb0a8600ec05f858710b6454c0e291b90a362a1201dc0bb0ada150c05680790152071402881410026527421c806b0b0e215c42d884522a621f400580bd0172062c0638a91151600ec46f88e31452240c93e80970be253dc0338d450c32021c14d40c78a3601e205dc0ad00a201e40098f250a361dd2056c55f1b521b049a892f5138a1b1c0cf832b024a102c8df9202815301e404cc51b0029014603c933f00ba081c00680bb031201ac07a876b00ae0d54028857e812f17bc30d8654811b43c42af81e0810f18ac0bc878709021eea03cc1db00ba31b403c814f214252741fe80df0eca22fc62a90ab176a19140568c69000901e606f8b09267e31b43b281db151a06f4a4e801300d636a42f888bf2156146462a8bb5016e021c186832b263a4bd41e58c6700f20d541b99317187e07b411187d30f9e1f4440387990ff221ec1fc80b9251e38b4a7b4079800a313c09f8078810f435c00040798cea229a037c0ef23cd01ae05481a880a303cc00a404d857a3cda025c945004900f615a800c806f25a400640238546003200ac215006e081400a81f3001a0d8c01e8021236e498403880d10239005601e8023042a00540e9833b03ae0a6437580ff0eca00dc102813503824554006403d802a074c01b82050a920852011c215004600540e9803701fe1dac3c0821f06de081401095a110b621f472583770451008e10a82f1006e0814011829900421342011c037040a03fc1bd856b001a58641ae910f0fc2426436c803c802b008410a8037040a02ec14c800d06d2005402584d105e2052c1b792e70e020d3c011833b0aaa157ca789271220e41ac20e81de809700dc10281f3023a1902011c4a701760a6401b8205001a105408583690f563b441b782f0802b005405d8298802b08540108037040a0054320802303e5005601b8205004607cc0a180150bb1008e01b8205257a21648e888570ff215540e082550f020bc4683920f232648dc9b894310fb2012c3d58023019e1e82025c0ff0eca00dc1028333001900de01b877926d200de10a81f3267e0a641c0804b004208540068365006e4982025c21507020854006946f03e6008499f829906ca050c08e8015236e00de2878547041e022c0e94015a9de01c2006c01501ce00dc006805c806f025c00a800d00d600dcb328a76806f0134028804b006e2b2a025c097001a01ac86a88110f3205ac4244037809a0034091806b02d60054454804b006d014601b804d001a005404b805115962bbc512855b0a221e2c57392f502610146028835526790146026800d024601ac00a81c5012e05ac94d926b10221e644248037009a0054025cb991496151c2888b9301162e4201bc04d001a01ac00a80c7012e1dac529804b182a599401b8ae5111a0d54623878b0a861514b0b80790119012e006806b018e025c00a8057267e0d545728099253500360eb8a77002a025c006946f009615543c5404b812e00340258015038a1dac8558ab6801b01340258013018e294c0288acb07460de47fd856d001a1c3a028c04b02d600542aa92bd10b6454c04b816b00263c8c7948015038a031c6ec8f252372106c2128f2110d23c72025c04d002a025c3b5816b28de0ddc1aa836f00a2246448d8a4b15962e2c2aa8133009603ac83a4051865251bc3828015012e1dac0b5805110ba269c8f24051850218bc3f18881264a2272026c04d010e51bc00a81d7134d013602e809700d60a24794808714ee1c4402881310fea05ac79180c7009a109c1bf8e9280a301ac00a8097051201bc0438543018e0514a058563011e16548bb83c300a210d2037c09700d60a240438543002a07143b580f1029e59942a4805d00de308445f8c0b24e62bfc05140f180ba03c40438145802a146c53440f181e2005428d8a2481e303c4045814481e3031c9ac4099818e025c00a96650a92305405d8c0e80df00540378b4e810f005404b808700d64a6c1aa91e510c2204c04c80f1257201ac04b8c3d073a2a0a043c087029a1de436183ab064a06640f3414d818e06ea078c1d7012e005403581ff25350266043809710fe01ac144814c810f02640438be703ae026400a809723ca2184409808717ce4cfc56e806b05124a6c967835525722f62043c09914be005404b91e5013203c4430881302ce2b74b75806b0512023c043922517b1059e00a809723ca0264078892b125221648e881c52cca01ac3c0837717b20d5491b80eb009503c6430881310b6454c00a81c5012e05ac5a0828714be48841ce91b9012201ac5ee878128de19145ec82712dce2b7204cc015012e05ac04c806b05124a6c4548355062e015c1aa824d04762a0a04cc0f10132075c00a809723ca216c8a981c5169e0a1c0b388231815059e04b878117ee00548f28857108a209c1fd928d0816308204cc0f128de1e0400a809723ca215c422885b038a026456f816715c6209c1fd840b251a2ba20b3cab7050e454c411409981e21e0400a809723ca216c8a98857108a0954063816b02ce2d0c0be8beb01324884530417d904e0fec205927f17e1059e8f288591112474442b87f9038a1dac37692c32712464c9b8836122da) (q (ReplayFast.packedGroup 6 0x2d4238855524de21649b291d1149a065c0578ba7005a14445d2402d938a5352015cb9b17422ecc30b963c804b146c07c402188d60322004c20d00125304010802506f60dbc1bc800d00560c7c07c801514ba288c0138a4c805700243bc800d06f253040098001073e0c940159077098255ec3e08038805700340098203055a0694295402788e21342012c0250042004c00780272de60022013c005001a009c76580f302a6055c07c8dd90029009e00687c100320aea012d46f00110086010800906de0de456b8ba9001a0024a60801314b20c7c07980011d960c9498f8b9f051e3c5a010c00928de075c0174009804200241654021804253042f8802500263c9a012c025029e002404794c1002600842378eaf267e2f547948619000e3c740138feb0c3600ec52c8321098206d40bf851902ea0dcca3f8712804b0084a60803b0be200240098f2700ba001c78e83ad08de247c56b8a5917aa3ca40df802501e601a2012c5f108de070c3b692c106ce186c30c85571022202c69d91c50f621e64444873d0c560194033800b017a1c540c5869100de0572010c095001300ec0098009019211b402e802b0c820214008c5150035002681584a70012006c007c51b1445002601d94c100120c6c0064009802600ec00484a7298246c4408879908e2190479481c70ede02e42f888ff00ce351c0f6862920ee003c0038f04801300eca60801308d60024173864105c2003418d896f0a9212441744009894e006a003c021000e1b6411386d50026064409681a3008a109c129824f06860092003c009000e01dc0064009800e00343de8011000e00245b5842709ce01148d28327002500260088009000e1724129824f2146183c466802d09ce05641da83272a41004600686d30db60024003842b00220c9c12987bd214611dc03f4011884a00340038191013e1ef470b883f1c36030c00385c9021a027c420884306820044072837f01120ed2016c2ab054e463400883b509ce10ac2b5856d0fea077a004c021000e002436c832923c215f400981592cbe0032004c0210b9200b41138008805b00842e482270fc21b549af857d0026043400e819906de0e92012c19501ae4b1a010c02502de001c011803d00424bc4016917926c6078c0d381971b4d00b6012800702de00f4010868b01421724003816f004a0084978815f0ef2058c0fb8097006d009601092f12cb617240b1816f109e1d2c8bc868109aa0e3496985e50f350086003816f004217240b1842501da109c20c824f04a6009425788bb0d3a32341808753027a0e3403183032dbe19fc6ed938d02522c8c792402581da00f4851803728c211740ca802501c2116c0cc93652a7a05a40e681172242060a010c5c902c605bc2f08007005a0164039879b0236179422981151e460b142e4816303ee014c0b78007023a0e8cb7996df0042247418084db01560032039c0590b92058c0fb81fd005a014c003816f0bc2385c0398113033a10ac018808f08e610cc00682c5123a02aa039c7530d9e014c2e4811f001a4d4c09b82b100bf0b247664059805a016402f80638ea61724039811f1cf5017e2e4816302de1784003819d16d61a9c219844d001a33d447840598b92058c016816f0bc2001c3cd811b0b4231bc2198cb9001900b60b79461000e00f42e48163005a5b6c0d681c9022a1044a168121215900b60b794610bc200b460d8114805b05bc1de80630019001e2e480070106058a004c1550c25001e01685c90012024412792e5058e5a5404d8007262e02a44af805f02920164ab4854d025a53b498f40a9849e183c85690570a5e1f32048d69500664b941de842708420244084409b801a00cc129842708421964048c4870229021e719958b214500b600492e528c200340198007010e0364113801301f500260c882270bbe52d40588033020e023ca3785c9058e4b94006969500124c5c048852f087206443e689530a7e4f6c04b802d2111025e08b851b023900b67948f2b072e00b481340918bbe52d405885c92d2a00240c8931701220c9cac4809c8123089c0c84083a96a1724b4a803325ca08942f09461010602c465e955c81074b941129461010600cc06c8007010f04042834083a5ca172411296ef2d2a15bc1ee80070bc210343318731034206640d38fa11905018e03192148103548c227844b086101b61588f3080c705844a64051802658ba016c5bb0e16096200dc01b0372146c287801508da036c00981b300764cfc016800d00da0c6c19588a925ea151c041401b813200ec028801b00da0c3414484711152150c3b7926926e6018c048832b22f24c7403c818109ae012a03cc32b024e4c748bc889906e651fc5d8965b0bd65bc407b406d801a4cfc01d800100da0c6c18e879680db001400083731b0e0c5200dc03b1bf6006c006806b8636000200dd33f10f200ec0068365000a014401d933f10f20a24238830d065637ec86a880f10fa025c04788a90a8e150c00d80e9020604140b68165037e06ac0d8834700d6143c550406b8826020200dc37306561b0c047803b267e053c1448471061a22a42a1876f24d24dcc08880930f3e072c012806b09da10d435386d7081a023492c801b03d224ca035c419227201b43c4916108063c82028c47100760a243b7809b267e504c02885430d5200049b980910656) (ReplayFast.packedGroup 6 0x6e49fa89db190219448db4015802a0034011803700321b640158005059e20a4765402b8016008c01b86d900560054a7492b9277500de00a803701b216da01bc0410019008e006802b002a008cb03824d04760114016c1dd12ed008e00a8037001a00ac11381f903ee008c88995590b560292011c061004500ae0168013001a00ac00a80510db23c6c1688f2a80a30034016802b002a015c06c801904be014c0284057805a004c00680151e360b3c76540538426002a028d5c5001500b601680d9002a16da016c00d0056005401686d9008320fc002402d801a00ac00a822b133e30aa015c02b002a4cf2015c015001a00ac009804512ed00ae00a822d044e1784006802b0d0233d4060941b00c216ac000402b802a08340068023005625dc06c823300921f1c087881d033500ae6718d11220900560158015263e0dcc016403ba28a168c98f820b21a60bba00ac02b002a006464582f50076004c794802d02e605dc00581f516e23f8c795870b0081005601d802b0f8200ac0f892e302ee254c0228014807700ac01681770076006406c80872b5201d201dc02b005a05b4060822728360bf43d788c112a500b63e0802b807600ac01686d900a1011e17a800e807700ac01686d9045637d436c822b2426005c17a88c90d021b5c59d85372382321c5d7402d80561a0403e803b008a08b4113802d0bc25ccc1b78dbd2ae602c406a404580161d54ae885c7021900b6015868100fa08b411385c72e660f7436786d5095e184401692f703f238ec2b9402d805601f4340822d2e66129c106800d2dea00b408e8fd50592423a01dc02b0076011400592bf2146093c10887552ba2005c9dd96af0b8e18ca022c045005500ee015800d008a00ec035800a808b01f4340822d2e6612bc1274037845a00be3aa800a80570034015957b0e9e5bd41068012805b00040958ed28057003476982d51ee5009e10c8000804b014c4bd402189ce38f40dc401b8c720b548044015919a138a008d33305620b247e7400fa0ee002e009800b00360054008800f158a00841868325001a405c5ab800502320dbc09d8de116c21e943fc84ba8043003c005800100362b1400a87790022003480b949b01e600141b7802103aa0794b6f8ecb04d235fa010c001293652046fd401ba8de005600980110016006c28d8b8700762b1496088110f620d9c00690af01e602bc5bf80a31012475440687ef048206cc00a8da1051a0b5c34b80b720de239200dc013002200847f2800b0a2e006a010c15b004200942b684a7011e00ec0d98dfb003a006c0538241000a000403c9268804b1bbc0054021801600dc01d4015845e08ec8f680088023002c0eb851b00ba0902007c51b0017002c0d98015148a11c40eb8a49001e288495e84d1147a1e048f78008801f51bc005c03b148a00540d9805d149259940088a208013003c0058009298d003e0058bb500130024a60802106de0dda005c0250016071c2358027001e598c4308813001a0d949a6929b0029003e00580270aa2294c2a38543005a4cfc0078373001a00bc01582e8805f009c1b2800b0a8e00b499f800f004a146c9f28a571d222942013c02d00164cfc013402d801600b40178045008e151c2a48ada808f002c016802f008a011c56d8ad50aa2294c837850f15a5011e005802d005e011402380252cca154c5e88a5320de143c5e6404785c215541734045801600b4017802508d6071cb31886110260114170800d269a0052022c00b004a00b4017839301c64a6a017c053035d00b6012800b08d61db41c9802d001e015c3b8805300ba0d541738133001a032c529856105d215fcad0854910ae46dc3fc82b3235900ae9bc808f0302135c046400b804a0b2c237802b059600bc491891f14b2002c0168373001a0d94002400b829e009414481c30dda0d6c912880d102220243d387990ff233e405c800b0316063c0498339001a0c741488047025d00de18e800c80570094165828903860e4c015800d2a5a49ac40887990f6200bc56b846f006e294c07e855702ba062c05e4037806e00b41c9802b001a54b4165802527ca2ef456b8289038649ac40887b1005e4c1c5e780af14b100de56b802505960a240e1839300560034a96926b10121fe4017800929821bb425d90b1173e0a3419391811792144c52c402f87262f54015c05d059500960128094801f003c013c51b14b9003e016802b001e032402d807b005d003e010802d006e003c0138ace801f59940074037805a1504173402b81320094016802b14a6154401b835b253500de0158a530aa2479442c8889005a1bb4010800d2b32476a015c009298211c401b81c5004200b4045800d06be00f4015929b0a8e146c52b403d864e361a01bc50f0a362952010c02d0042075c52e80f9002a51bc52c802714450086010851b00125304b868bd480430024a6096eb0c2a008428d8ad6804300b401b8765001253040109365001a065c19980f314a61de400494c10652144c5e4936302be27146c3939b03d63b3a010c4d108e2008201bc0092982032402d807b012a0ca41d1802f810a11b4318402d805e2eb4016800c805f0024a60970d00ba0cba016c0b5065e2ea4238802d17420734b32836524c22b342a8854714a62e9c045850f174900b600494c1065200b41d18acc805b2ea400494c1065e))) (q (ReplayFast.packedGroup 5 0x1882008c005001a003c00840058006004c0028019001e00e40064005800a003401b86d9002a086c00e4015801e129478b40058016000e00680030062000c1168227001a08340028015002e05cc258800d000e003c0368000802f001c00780170562006c11987bf0f8e1f0c8b0878f10da3ac479f83f12dea05ec79b84bd1e6a106c79d401b801e3cc200bc007001e01546808fa1109d0056001802f00190016006800f0271000e002820d001a000c00c80150092003cb1b96f5094e4e9c1224015801e00e2002c00d001e001436c87bc8007000c006800f000e005400c8f3c802b001c002c003003a0032001c0030bda3602001c003001a005c00c80150009005e001801b0019000e006800f0006005c00c83f52c6d005e001800d07ea00aa001c3bd0006005c21383f702c1005e00196e1006600642f6822b0b720034007801f057e3cac1db95d31f3a3e4c42a864d01a61efc3e1824f002e033443691871f0e4f6c196829d05b24f4c832401f801a000c00c800f00720edca938f3e802f093c13395a51066073c3af4003801a00dc00b842b0842092421380250b7217b40068003057a013c01080231d923b7476b918509525c640a84003801a083400780211d9a3cd400f80290005005e00680370bda08ac127801703f609a44744017841a44e471787c310da1efc066800d006e00942f6822b0b7200ec15e80211d96008c32691870cf2034c76b93db065a0a7416c93d307de005a01dc20d227238bc006800f004217cc78b4037801e1ef2018c00505860002017c02f001e017c000402f85620af4767402b801e051a011c00f1db60af479c4021801e525a00fc00f009a3b6200ec00f2921006e0078005059e0adc7664017801e3b5415e8f32802b5b54007c017002a001c0178017002a001c00d8013001e007a00dc023002f005c00a80071b01005e00d8015000e0084015400f802a011400e8007002e003a00ec681004a14dc00985cb006256d400380470dae109c210801d1c7607bc22a402b80360054003802b0026007a015c01b002a001c015802180420112015c015000e1b8c00d8023802a001c01f800e8043011c195401b80360054003822d04560034010958b0082005e9098017002a0bd49dd80072572267ca8e842708221254062402184a6006e00a8007045a08ac464800d005600dc011801f084e10ac00d8020806f37d417a80070d02172c03e92130d661b5c59d801719764702015c015000e08b411582f5006603642b892e3163a00ea011c015000e08b4006822b11920d5417a830d013a093c851823f04ce3914152859b0d0a037428190dd206234ac2738e3d20d6) (q (ReplayFast.packedGroup 4 0x1c04080051bca4fb417f400583e202c4083802b004e010a001c00300020024010800503e20c9c11580232c9600542034009800200341938009000e1b6c36c801d00361ef405091a50a5220da004c0030042000400683270456008cb2592f10bd6002c008871311d21ef2000c0010012005c00f8779045a089c01c8653109e057a00bc00906ee0dbc11682270072194c6c39686801308b400b800d0032093400a8009005a00a41134019802e093411696070bfe17e411380390ca65a1c3a5882b0061005e01b822d006601c402e8007044e006401c80250ca6092400b8015005e012c0b88177006a0d2a01bc22d044e00e401b96868073001c00d40378ca61d2c0938037119a4d8a01bc74b045a003411381fd237e194c36185ff049e59f403b8301016600f437f811e80134ae4004402d805a0022001c0030b1900cea77800880630954150402f8fea0022015c2550b9d00a66468008804f226c0044025a26a0022011c25527f100860018708803f21fc004401d800651da00dc00328ad00660fc8008802f099c0044015847a0022008c2690011003e0018ee6801708ec0044005a7664fb49cf80332dc250442cb847d07c1000e0018005001e009c005400f8022001400a800d0006003c07d85c7030a0b04b204015ac5e00460028011000e) (ReplayFast.packedGroup 1 0x4009800e800300040048003000e08942fc801b00160014129400b811e5624058810a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35309 : (runProg 6 (evenMask 217) (s35309,get4 s35309 0) p35309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h112 h118 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35309 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7133,(R u1 Z4 1)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨(R Z1892 u38 38),(R Z5539 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u124 Z2691 124),Z6406,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u102 Z286 102),Z3831,(R Z7489 u88 88),(R u102 Z286 102)⟩,⟨Z1192,(R Z4999 u76 76),Z1192,Z1192⟩,⟨Z2102,Z5838,Z2102,Z2102⟩,⟨(R u113 Z2947 113),Z6631,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z484,(R Z4174 u112 112),Z7684,Z484⟩,⟨Z1387,Z5140,Z1387,Z1387⟩,⟨(R Z2237 u108 108),Z6042,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z6767 u4 4) u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z722,(R Z4733 u76 76),Z722,Z722⟩,⟨Z1553,Z5304,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6190 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R (R Z6856 u4 4) u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R (R Z7203 u82 82) u88 88),Z35⟩,⟨(R Z991 u4 4),(R Z4904 u76 76),(R Z991 u4 4),(R Z991 u4 4)⟩,⟨(R u102 Z1957 102),(R Z5580 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6472,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,(R Z7522 u88 88),(R u79 Z334 79)⟩,⟨Z1274,(R Z5042 u76 76),Z1274,Z1274⟩,⟨Z2133,(R Z5870 u112 112),Z2133,Z2133⟩,⟨Z2990,Z6698,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z551 79),(R Z4354 u112 112),Z7812,(R u79 Z551 79)⟩,⟨Z1411,Z5184,Z1411,Z1411⟩,⟨Z2300,Z6086,Z2300,Z2300⟩,⟨Z3216,(R (R (R Z6798 u4 4) u68 68) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z748 79),Z4756,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1645,Z5443,Z1645,Z1645⟩,⟨(R u113 Z2530 113),(R Z6230 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R Z6887 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R Z7230 u82 82),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R Z4930 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2002,Z5660,Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6540,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z383,(R Z3994 u90 90),(R Z7563 u88 88),Z383⟩,⟨Z1298,Z5067,Z1298,Z1298⟩,⟨(R u44 Z2149 44),(R (R Z5982 u4 4) u68 68),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z6729 u4 4) u68 68) u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4458,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,(R Z5222 u90 90),Z1480,Z1480⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R (R Z6817 u4 4) u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4781,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1737 u38 38),Z5489,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2549 49),Z6312,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R Z7040 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z244,Z3764,(R (R Z7276 u82 82) u118 118),Z244⟩,⟨Z1153,(R (R Z4967 u76 76) u90 90),Z1153,Z1153⟩,⟨(R u36 Z2036 36),Z5737,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6575,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4078 u76 76),Z7617,(R u65 Z449 65)⟩,⟨Z1349,(R Z5104 u90 90),Z1349,Z1349⟩,⟨Z2182,(R (R Z6015 u4 4) u68 68),Z2182,Z2182⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R (R Z6746 u4 4) u68 68) u118 118),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z697,(R Z4634 u112 112),Z697,Z697⟩,⟨Z1510,(R Z5254 u112 112),Z1510,Z1510⟩,⟨Z2380,Z6155,Z2380,Z2380⟩,⟨(R u127 Z3261 127),(R (R Z6835 u4 4) u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z878,(R Z4820 u90 90),Z878,Z878⟩,⟨(R Z1815 u100 100),(R Z5515 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R Z6368 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,Z7095,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7155,(R u1 Z12 1)⟩,⟨Z967,Z4882,Z967,Z967⟩,⟨Z1897,(R Z5563 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6412,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3847,(R Z7497 u88 88),(R u86 Z290 86)⟩,⟨Z1202,(R Z5006 u76 76),Z1202,Z1202⟩,⟨Z2108,(R Z5843 u112 112),Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z6652,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4198 u90 90),Z7715,(R Z507 u76 76)⟩,⟨Z1392,(R Z5144 u112 112),Z1392,Z1392⟩,⟨(R u44 Z2243 44),Z6054,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3188,(R (R Z6772 u4 4) u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z731 15),(R Z4738 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5311,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6200 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,(R (R Z6863 u4 4) u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R (R Z7208 u82 82) u88 88),(R u1 Z43 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4910 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1965 102),Z5601,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2808 63),Z6503,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,(R Z7528 u88 88),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R (R Z5047 u76 76) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2137 44),(R (R Z5955 u4 4) u68 68),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2997,(R (R Z6713 u4 4) u68 68),Z2997,Z2997⟩⟩,⟨⟨(R Z562 u76 76),(R Z4369 u90 90),Z7829,(R Z562 u76 76)⟩,⟨(R u124 Z1438 124),Z5191,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2319,(R Z6095 u118 118),Z2319,Z2319⟩,⟨(R Z3225 u118 118),(R (R (R (R Z6804 u4 4) u68 68) u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4764 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),(R Z5450 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2534 113),Z6248,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z6905 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z194,Z3739,(R (R Z7236 u82 82) u118 118),Z194⟩,⟨(R u86 Z1110 86),(R Z4936 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2009,(R Z5694 u112 112),Z2009,Z2009⟩,⟨Z2859,Z6547,Z2859,Z2859⟩⟩,⟨⟨(R Z403 u88 88),Z4018,Z7567,(R Z403 u88 88)⟩,⟨Z1302,Z5072,Z1302,Z1302⟩,⟨Z2153,(R (R Z5991 u4 4) u68 68),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R Z6733 u4 4) u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4486,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1493,(R Z5229 u90 90),Z1493,Z1493⟩,⟨Z2352,Z6131,Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R (R Z6821 u4 4) u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4802,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1762 u100 100),(R Z5495 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2570 113),Z6334,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,(R Z7046 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z3794,(R (R Z7292 u82 82) u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨Z1168,(R (R Z4974 u76 76) u90 90),Z1168,Z1168⟩,⟨Z2040,Z5746,Z2040,Z2040⟩,⟨(R (R Z2911 u88 88) u118 118),Z6591,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z459,(R Z4098 u76 76),Z7639,Z459⟩,⟨Z1356,(R Z5110 u90 90),Z1356,Z1356⟩,⟨(R Z2186 u108 108),(R (R Z6020 u4 4) u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3124,(R (R (R Z6751 u4 4) u68 68) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z707,(R Z4658 u112 112),Z707,Z707⟩,⟨Z1519,(R Z5264 u112 112),Z1519,Z1519⟩,⟨Z2384,(R Z6162 u118 118),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R (R Z6839 u4 4) u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z888,Z4827,Z888,Z888⟩,⟨(R u36 Z1821 36),(R Z5521 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2635 113),(R Z6376 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,Z7106,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7162,(R u65 Z21 65)⟩,⟨Z972,Z4888,Z972,Z972⟩,⟨(R u102 Z1905 102),(R (R Z5568 u90 90) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2743 113),Z6428,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,Z3856,(R Z7508 u88 88),Z300⟩,⟨Z1241,(R Z5011 u76 76),Z1241,Z1241⟩,⟨Z2113,(R Z5849 u112 112),Z2113,Z2113⟩,⟨Z2971,(R Z6667 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4230,Z7729,(R (R Z511 u76 76) u90 90)⟩,⟨Z1396,(R Z5168 u112 112),Z1396,Z1396⟩,⟨(R u44 Z2249 44),Z6064,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3197,(R (R Z6778 u4 4) u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z739 15),(R Z4745 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5425 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6207 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,(R (R Z6868 u4 4) u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R Z7215 u82 82),(R u65 Z68 65)⟩,⟨Z1037,(R (R Z4917 u76 76) u112 112),Z1037,Z1037⟩,⟨(R (R u102 Z1973 102) u118 118),Z5632,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u63 Z2824 63),Z6519,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z353,(R Z3919 u90 90),(R Z7542 u88 88),Z353⟩,⟨Z1290,(R (R Z5053 u76 76) u112 112),Z1290,Z1290⟩,⟨Z2141,(R (R Z5960 u4 4) u68 68),Z2141,Z2141⟩,⟨Z3008,(R (R Z6718 u4 4) u68 68),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z619 15),(R Z4390 u90 90),(R Z7849 u118 118),(R u15 Z619 15)⟩,⟨Z1464,Z5211,Z1464,Z1464⟩,⟨Z2329,(R Z6103 u82 82),Z2329,Z2329⟩,⟨(R Z3229 u118 118),(R (R Z6808 u4 4) u68 68),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4770 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6288 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z6948 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3747,(R Z7247 u82 82),(R u1 Z213 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4958 u76 76),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2022,Z5706,Z2022,Z2022⟩,⟨Z2878,Z6559,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z415 1),(R Z4034 u112 112),Z7574,(R u1 Z415 1)⟩,⟨Z1306,Z5095,Z1306,Z1306⟩,⟨Z2168,(R (R Z5996 u4 4) u68 68),Z2168,Z2168⟩,⟨(R u124 Z3101 124),(R (R Z6737 u4 4) u68 68),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z683,Z4510,Z683,Z683⟩,⟨Z1497,Z5235,Z1497,Z1497⟩,⟨Z2360,Z6138,Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R (R Z6826 u4 4) u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z811,Z4808,Z811,Z811⟩,⟨(R u36 Z1772 36),Z5502,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2597 49),(R Z6352 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3510,(R Z7083 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z275,Z3816,(R Z7313 u88 88),Z275⟩,⟨(R Z1179 u88 88),(R Z4980 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2050,Z5818,Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z6607,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z470,(R Z4118 u76 76),Z7648,Z470⟩,⟨Z1364,Z5116,Z1364,Z1364⟩,⟨(R u44 Z2191 44),(R (R Z6026 u4 4) u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3151 127),(R (R (R Z6755 u4 4) u68 68) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z713,Z4682,Z713,Z713⟩,⟨Z1530,Z5289,Z1530,Z1530⟩,⟨(R u102 Z2394 102),Z6168,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z6846 u4 4) u68 68) u118 118),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z935,Z4842,Z935,Z935⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5527 u90 90),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u36 Z2666 36),(R Z6390 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3572,Z7112,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7175 u82 82),(R u65 Z26 65)⟩,⟨Z981,Z4897,Z981,Z981⟩,⟨(R u102 Z1951 102),(R Z5574 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2755,Z6446,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3873,(R Z7518 u88 88),(R u15 Z309 15)⟩,⟨Z1259,(R Z5037 u76 76),Z1259,Z1259⟩,⟨Z2122,(R Z5859 u112 112),Z2122,Z2122⟩,⟨(R Z2986 u60 60),Z6690,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4313 u90 90),Z7758,(R u15 Z518 15)⟩,⟨Z1402,Z5175,Z1402,Z1402⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6075,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3209,(R (R (R Z6794 u4 4) u68 68) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z744 79),(R Z4750 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1629,(R Z5430 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2526 113),(R Z6219 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,(R (R (R Z6881 u4 4) u68 68) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R Z7223 u82 82),(R u1 Z103 1)⟩,⟨(R Z1048 u22 22),(R (R Z4923 u76 76) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1977,(R Z5647 u112 112),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z376 u4 4),Z3971,(R Z7553 u88 88),(R Z376 u4 4)⟩,⟨Z1294,Z5060,Z1294,Z1294⟩,⟨Z2145,(R (R Z5966 u4 4) u68 68),Z2145,Z2145⟩,⟨(R u63 Z3037 63),(R (R Z6722 u4 4) u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4418 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,Z5217,Z1470,Z1470⟩,⟨Z2342,(R Z6116 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3235 63),(R (R Z6812 u4 4) u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4776,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6300,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,Z6975,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3759,(R Z7258 u82 82),(R u65 Z232 65)⟩,⟨Z1135,(R (R Z4962 u76 76) u112 112),Z1135,Z1135⟩,⟨Z2028,Z5732,Z2028,Z2028⟩,⟨Z2884,Z6566,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z440 65),(R Z4062 u76 76),Z7587,(R u65 Z440 65)⟩,⟨Z1341,Z5099,Z1341,Z1341⟩,⟨Z2172,(R (R Z6003 u4 4) u68 68),Z2172,Z2172⟩,⟨(R u124 Z3112 124),(R (R Z6741 u4 4) u68 68),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z691,(R Z4538 u112 112),Z691,Z691⟩,⟨Z1503,Z5246,Z1503,Z1503⟩,⟨(R Z2369 u38 38),Z6146,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3257 127),(R (R Z6830 u4 4) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4813 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1811,(R Z5509 u90 90),Z1811,Z1811⟩,⟨(R u49 Z2610 49),(R Z6360 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z7091 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u102 Z282 102),Z3827,(R Z7404 u88 88),(R u102 Z282 102)⟩,⟨Z1188,(R Z4988 u76 76),Z1188,Z1188⟩,⟨(R u102 Z2072 102),(R Z5828 u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2932 49),Z6619,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z475,Z4142,Z7672,Z475⟩,⟨Z1375,Z5132,Z1375,Z1375⟩,⟨Z2205,(R Z6034 u82 82),Z2205,Z2205⟩,⟨(R u127 Z3162 127),(R (R (R (R Z6762 u4 4) u68 68) u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z717,Z4706,Z717,Z717⟩,⟨(R u86 Z1540 86),Z5297,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6178 u82 82) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z6852 u4 4) u68 68),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z949,Z4853,Z949,Z949⟩,⟨(R u36 (R Z1841 u4 4) 36),(R Z5535 u90 90),(R u36 (R Z1841 u4 4) 36),(R u36 (R Z1841 u4 4) 36)⟩,⟨(R u124 Z2682 124),(R Z6398 u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3589,Z7121,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7136,(R u1 Z5 1)⟩,⟨Z964,Z4876,Z964,Z964⟩,⟨(R Z1893 u38 38),(R Z5541 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2696 u100 100),Z6408,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u86 Z287 86),Z3832,(R Z7491 u88 88),(R u86 Z287 86)⟩,⟨Z1199,(R Z5001 u76 76),Z1199,Z1199⟩,⟨Z2104,(R Z5839 u112 112),Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6639,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z492,Z4178,Z7690,Z492⟩,⟨Z1388,Z5141,Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R Z6046 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R (R Z6768 u4 4) u68 68),Z3175,Z3175⟩⟩,⟨⟨Z723,(R Z4734 u76 76),Z723,Z723⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5306,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R (R Z6860 u4 4) u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R (R Z7204 u82 82) u88 88),(R u1 Z40 1)⟩,⟨(R Z995 u4 4),(R Z4906 u76 76),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u102 Z1959 102),(R (R Z5581 u90 90) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6494,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R Z7524 u88 88),(R u79 Z335 79)⟩,⟨Z1280,(R (R Z5043 u76 76) u112 112),Z1280,Z1280⟩,⟨Z2134,Z5883,Z2134,Z2134⟩,⟨(R Z2991 u60 60),Z6706,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4355 u112 112),Z7819,(R u79 Z555 79)⟩,⟨Z1425,Z5186,Z1425,Z1425⟩,⟨Z2303,Z6087,Z2303,Z2303⟩,⟨Z3219,(R (R (R Z6799 u4 4) u68 68) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),Z5447,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2531 113),(R Z6232 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z6889,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,(R Z7231 u82 82),(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),(R Z4931 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2004,Z5662,Z2004,Z2004⟩,⟨(R u127 Z2850 127),Z6543,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z394,Z3998,(R (R Z7564 u88 88) u118 118),Z394⟩,⟨Z1299,Z5068,Z1299,Z1299⟩,⟨(R u44 Z2150 44),(R (R Z5983 u4 4) u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6730 u4 4) u68 68),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4466,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,(R Z5223 u90 90),Z1482,Z1482⟩,⟨Z2348,Z6123,Z2348,Z2348⟩,⟨(R u63 Z3244 63),(R (R Z6818 u4 4) u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4783,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1755 102),(R Z5490 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2550 49),Z6314,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,(R Z7041 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z247,Z3765,(R Z7277 u82 82),Z247⟩,⟨Z1154,(R (R Z4968 u76 76) u90 90),Z1154,Z1154⟩,⟨(R u36 Z2037 36),(R Z5739 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6576,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4079 u76 76),Z7629,(R u65 Z450 65)⟩,⟨Z1350,(R Z5107 u90 90),Z1350,Z1350⟩,⟨(R Z2183 u108 108),(R (R Z6016 u4 4) u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z6747 u4 4) u68 68),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z702,(R Z4636 u112 112),Z702,Z702⟩,⟨Z1512,Z5255,Z1512,Z1512⟩,⟨Z2381,Z6156,Z2381,Z2381⟩,⟨(R u127 Z3263 127),(R (R Z6836 u4 4) u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4822 u90 90) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1817,(R (R Z5517 u90 90) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R Z6370 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,Z7096,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7156 u118 118),(R u1 Z18 1)⟩,⟨Z969,Z4883,Z969,Z969⟩,⟨(R u102 Z1899 102),(R Z5565 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),Z6416,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3848,(R Z7500 u88 88),(R u102 Z291 102)⟩,⟨(R Z1204 u22 22),(R Z5007 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2109,Z5844,Z2109,Z2109⟩,⟨(R u113 Z2958 113),Z6658,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4202,(R Z7716 u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨Z1393,Z5145,Z1393,Z1393⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6058,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3194,(R (R Z6775 u4 4) u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),(R Z4739 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5419 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6202 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3373,(R (R Z6865 u4 4) u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R (R Z7211 u82 82) u88 88),(R u1 Z44 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4914 u76 76),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u102 Z1968 102),(R Z5604 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2811 63),Z6507,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3884,(R Z7530 u88 88),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R Z5048 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2138 44),(R (R Z5956 u4 4) u68 68),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3002 124),(R (R (R Z6714 u4 4) u68 68) u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4371 u90 90),Z7831,(R u44 Z581 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5208 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2321,Z6098,Z2321,Z2321⟩,⟨Z3226,(R (R (R Z6805 u4 4) u68 68) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z753 79),Z4765,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1657 u88 88),Z5451,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2535 113),Z6256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z6916 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3742,(R Z7237 u82 82),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z4952 u76 76) u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2010,(R Z5698 u112 112),Z2010,Z2010⟩,⟨Z2871,Z6548,Z2871,Z2871⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4022,Z7568,(R (R Z404 u68 68) u88 88)⟩,⟨Z1303,(R Z5088 u90 90),Z1303,Z1303⟩,⟨Z2154,(R (R Z5992 u4 4) u68 68),Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4494,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1494,(R (R Z5231 u90 90) u112 112),Z1494,Z1494⟩,⟨Z2354,Z6132,Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R (R Z6822 u4 4) u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4805,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z6335,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R Z7052 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z3810,(R Z7307 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1171,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1171,Z1171⟩,⟨(R u36 Z2047 36),(R Z5747 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2912,(R Z6596 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z460,(R Z4100 u76 76),Z7642,Z460⟩,⟨Z1361,(R (R Z5111 u90 90) u112 112),Z1361,Z1361⟩,⟨Z2187,(R (R (R Z6022 u4 4) u68 68) u118 118),Z2187,Z2187⟩,⟨(R u63 Z3127 63),(R (R (R Z6752 u4 4) u68 68) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,Z4662,Z708,Z708⟩,⟨(R Z1522 u22 22),Z5265,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u102 Z2391 102),(R Z6163 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3272 63),(R (R Z6841 u4 4) u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z889 u22 22),Z4831,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5524 u90 90),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2636 113),(R Z6378 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,Z7107,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7169,(R u65 Z22 65)⟩,⟨Z974,(R Z4890 u112 112),Z974,Z974⟩,⟨(R u102 Z1906 102),(R Z5569 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2744 113),Z6435,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3861,(R Z7511 u88 88),(R u15 Z302 15)⟩,⟨Z1242,(R Z5029 u76 76),Z1242,Z1242⟩,⟨Z2115,(R Z5853 u112 112),Z2115,Z2115⟩,⟨Z2972,(R Z6668 u118 118),Z2972,Z2972⟩⟩,⟨⟨Z512,(R Z4238 u112 112),(R Z7730 u118 118),Z512⟩,⟨Z1397,Z5172,Z1397,Z1397⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6068,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3199,(R (R Z6781 u4 4) u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z741 15),(R Z4746 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,(R Z5426 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2518 49),(R Z6210 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R (R Z6873 u4 4) u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R Z7216 u82 82),(R u65 Z70 65)⟩,⟨Z1038,(R Z4918 u76 76),Z1038,Z1038⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5634 u112 112),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z2826 63),(R Z6526 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z356,Z3927,(R Z7543 u88 88),Z356⟩,⟨Z1291,(R Z5055 u76 76),Z1291,Z1291⟩,⟨Z2142,(R (R (R Z5962 u4 4) u68 68) u82 82),Z2142,Z2142⟩,⟨(R Z3016 u90 90),(R (R Z6719 u4 4) u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4402 u90 90),(R Z7852 u118 118),(R u15 Z621 15)⟩,⟨Z1465,Z5214,Z1465,Z1465⟩,⟨Z2338,(R Z6104 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3232 63),(R (R Z6809 u4 4) u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z758,Z4771,Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z6292,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,(R Z6955 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3749,(R Z7248 u82 82),(R u65 Z221 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4959 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2024,Z5725,Z2024,Z2024⟩,⟨Z2880,(R Z6562 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z426 1),Z4038,Z7577,(R u1 Z426 1)⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨Z2169,(R (R Z5999 u4 4) u68 68),Z2169,Z2169⟩,⟨(R u124 Z3106 124),(R (R Z6738 u4 4) u68 68),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z688,Z4522,Z688,Z688⟩,⟨Z1499,Z5236,Z1499,Z1499⟩,⟨Z2361,Z6139,Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R (R (R Z6827 u4 4) u68 68) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4809 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,(R Z5503 u112 112),Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z6354 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3514,(R Z7084 u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u86 Z276 86),Z3817,(R Z7319 u88 88),(R u86 Z276 86)⟩,⟨(R Z1180 u88 88),(R Z4984 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2054 u38 38),(R Z5819 u112 112),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2926 49),Z6608,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z471,Z4122,Z7651,Z471⟩,⟨Z1366,Z5120,Z1366,Z1366⟩,⟨(R u44 Z2197 44),(R (R Z6027 u4 4) u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3152 127),(R (R (R Z6757 u4 4) u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z714,(R Z4694 u112 112),Z714,Z714⟩,⟨(R u86 Z1534 86),Z5292,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2397 u112 112),(R Z6172 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3292 127),(R (R Z6847 u4 4) u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z939,Z4846,Z939,Z939⟩,⟨(R u36 Z1830 36),(R (R Z5528 u90 90) u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2669 u60 60),(R Z6391 u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3575,Z7114,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7181 u82 82),(R u65 Z28 65)⟩,⟨Z983,(R Z4898 u112 112),Z983,Z983⟩,⟨(R u102 Z1952 102),(R Z5576 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2764,Z6448,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z320 15),Z3874,(R Z7519 u88 88),(R u15 Z320 15)⟩,⟨Z1260,(R (R Z5038 u76 76) u112 112),Z1260,Z1260⟩,⟨Z2125,(R Z5863 u112 112),Z2125,Z2125⟩,⟨(R Z2987 u60 60),Z6691,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4315 u90 90),Z7765,(R u15 Z519 15)⟩,⟨Z1405,Z5177,Z1405,Z1405⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6076,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3210,(R (R (R Z6795 u4 4) u68 68) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z745 79),Z4751,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1630,Z5432,Z1630,Z1630⟩,⟨(R u113 Z2527 113),(R Z6222 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3399,(R (R Z6882 u4 4) u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R Z7226 u82 82),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),(R Z4924 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1978,Z5656,Z1978,Z1978⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z377,(R Z3974 u76 76),(R Z7556 u88 88),Z377⟩,⟨Z1295,Z5061,Z1295,Z1295⟩,⟨Z2146,(R (R Z5968 u4 4) u68 68),Z2146,Z2146⟩,⟨(R Z3042 u60 60),(R (R Z6724 u4 4) u68 68),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R Z5218 u112 112),Z1471,Z1471⟩,⟨Z2343,Z6118,Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R (R Z6814 u4 4) u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4777,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5481,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6306,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,Z6978,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3761,(R Z7265 u82 82),(R u65 Z237 65)⟩,⟨Z1136,(R Z4963 u76 76),Z1136,Z1136⟩,⟨Z2029,Z5733,Z2029,Z2029⟩,⟨Z2885,Z6568,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4066 u76 76) u90 90),Z7596,(R u65 Z441 65)⟩,⟨Z1343,Z5101,Z1343,Z1343⟩,⟨Z2179,(R (R Z6004 u4 4) u68 68),Z2179,Z2179⟩,⟨(R u124 Z3115 124),(R (R Z6742 u4 4) u68 68),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z692,Z4542,Z692,Z692⟩,⟨Z1504,Z5247,Z1504,Z1504⟩,⟨(R Z2370 u38 38),Z6147,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3258 127),(R (R Z6831 u4 4) u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4815 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),(R Z5510 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6362 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3525,(R Z7092 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),Z3828,(R Z7408 u88 88),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1189,(R Z4991 u76 76),Z1189,Z1189⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5832 u112 112),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2940 113),(R Z6624 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z476,Z4146,Z7677,Z476⟩,⟨Z1376,(R Z5134 u112 112),Z1376,Z1376⟩,⟨Z2229,(R Z6035 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R (R Z6763 u4 4) u68 68) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z718,(R Z4710 u112 112),Z718,Z718⟩,⟨(R u86 Z1541 86),(R Z5299 u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6180 u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R (R Z6853 u4 4) u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z950,Z4854,Z950,Z950⟩,⟨Z1871,(R Z5536 u90 90),Z1871,Z1871⟩,⟨(R u124 Z2684 124),(R Z6400 u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3591,Z7127,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,Z7145,(R u1 Z8 1)⟩,⟨Z965,(R Z4879 u112 112),Z965,Z965⟩,⟨(R Z1894 u38 38),(R Z5559 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z6410,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z288 102),Z3842,(R Z7493 u88 88),(R u102 Z288 102)⟩,⟨Z1200,(R Z5004 u76 76),Z1200,Z1200⟩,⟨Z2105,Z5840,Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R Z6647 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,Z4186,Z7696,Z503⟩,⟨Z1389,Z5142,Z1389,Z1389⟩,⟨(R Z2240 u108 108),(R Z6048 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R (R Z6769 u4 4) u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),(R Z4736 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5307 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2465 44),(R Z6195 u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3325,(R (R (R Z6861 u4 4) u68 68) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R (R Z7205 u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z4907 u76 76) u90 90),Z1005,Z1005⟩,⟨(R u102 Z1961 102),(R (R Z5583 u90 90) u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6495,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R Z7525 u88 88),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),(R Z5044 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,Z5915,Z2135,Z2135⟩,⟨(R u124 Z2992 124),(R Z6710 u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4357,Z7822,(R u79 Z556 79)⟩,⟨(R u124 Z1427 124),(R Z5187 u112 112),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2304,Z6090,Z2304,Z2304⟩,⟨Z3222,(R (R (R Z6802 u4 4) u68 68) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z750 79),Z4761,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1654 u88 88),Z5448,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2532 113),(R Z6240 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,Z6891,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7232 u82 82),(R u65 Z130 65)⟩,⟨(R u86 Z1059 86),(R (R Z4933 u76 76) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2006,(R Z5689 u112 112),Z2006,Z2006⟩,⟨(R u127 Z2852 127),Z6544,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4002,(R Z7565 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1300,(R Z5069 u112 112),Z1300,Z1300⟩,⟨(R u44 Z2151 44),(R (R Z5984 u4 4) u68 68),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3056 127),(R (R (R Z6731 u4 4) u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4470,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R Z5224 u90 90),Z1491,Z1491⟩,⟨Z2349,Z6126,Z2349,Z2349⟩,⟨(R u63 Z3247 63),(R (R Z6819 u4 4) u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4799 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1756 102),Z5491,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2551 49),Z6316,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R Z7042 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z249,Z3773,(R Z7287 u82 82),Z249⟩,⟨Z1155,(R (R Z4972 u76 76) u90 90),Z1155,Z1155⟩,⟨Z2038,Z5740,Z2038,Z2038⟩,⟨(R (R Z2909 u88 88) u118 118),Z6580,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4094 u76 76),Z7633,(R u65 Z452 65)⟩,⟨Z1351,(R Z5108 u90 90),Z1351,Z1351⟩,⟨(R Z2184 u108 108),(R (R Z6018 u4 4) u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R (R Z6748 u4 4) u68 68) u82 82),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z703,Z4638,Z703,Z703⟩,⟨Z1513,Z5261,Z1513,Z1513⟩,⟨(R u102 Z2382 102),Z6158,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),(R (R (R Z6837 u4 4) u68 68) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z886 u22 22),(R Z4823 u90 90),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u36 Z1819 36),(R Z5518 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2633 113),(R Z6372 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,Z7097,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7157,(R u65 Z19 65)⟩,⟨Z970,(R Z4885 u112 112),Z970,Z970⟩,⟨(R u102 Z1900 102),(R Z5566 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),Z6420,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3849,(R Z7501 u88 88),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1235,(R (R Z5008 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2110,Z5846,Z2110,Z2110⟩,⟨Z2961,Z6659,Z2961,Z2961⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4206,Z7717,(R (R Z509 u76 76) u90 90)⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨(R u44 Z2246 44),Z6062,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3195,(R (R Z6776 u4 4) u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z734 15),(R Z4740 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5420 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6203 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,(R (R Z6866 u4 4) u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R (R Z7212 u82 82) u88 88),(R u1 Z45 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4915 u76 76),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5605,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u63 Z2814 63),Z6510,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R Z7532 u88 88),(R u79 Z346 79)⟩,⟨Z1287,(R Z5050 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2139 44),(R (R Z5958 u4 4) u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3003 124),(R (R Z6715 u4 4) u68 68),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4374 u90 90),(R Z7832 u118 118),(R u44 Z584 44)⟩,⟨Z1447,Z5209,Z1447,Z1447⟩,⟨Z2326,Z6100,Z2326,Z2326⟩,⟨(R Z3227 u118 118),(R (R Z6806 u4 4) u68 68),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z754 79),Z4767,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5453,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3454,(R Z6946 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3745,(R Z7241 u82 82),(R u1 Z201 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4954 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2015,(R Z5702 u112 112),Z2015,Z2015⟩,⟨Z2872,Z6554,Z2872,Z2872⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4026,Z7571,(R (R Z405 u68 68) u88 88)⟩,⟨Z1304,Z5090,Z1304,Z1304⟩,⟨Z2155,(R (R Z5994 u4 4) u68 68),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R (R Z6735 u4 4) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,(R Z4498 u112 112),Z669,Z669⟩,⟨Z1495,(R Z5232 u90 90),Z1495,Z1495⟩,⟨Z2355,Z6135,Z2355,Z2355⟩,⟨(R u127 Z3251 127),(R (R Z6823 u4 4) u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4806,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1770 36),Z5498,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6348,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3500,(R Z7054 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z3813,(R Z7308 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z4976 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2048 36),(R Z5749 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2914 49),Z6600,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z465,(R (R Z4108 u76 76) u112 112),Z7645,Z465⟩,⟨Z1362,(R Z5112 u90 90),Z1362,Z1362⟩,⟨(R Z2188 u108 108),(R (R (R Z6023 u4 4) u68 68) u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z6753 u4 4) u68 68) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z709,(R Z4678 u112 112),Z709,Z709⟩,⟨(R Z1525 u22 22),Z5267,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u102 Z2392 102),(R Z6164 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3273 63),(R (R Z6842 u4 4) u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z917,(R Z4834 u112 112),Z917,Z917⟩,⟨(R u36 Z1824 36),(R Z5525 u90 90),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2647,(R Z6380 u88 88),Z2647,Z2647⟩,⟨Z3559,Z7108,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7170 u118 118),(R u65 Z24 65)⟩,⟨Z975,Z4891,Z975,Z975⟩,⟨Z1911,(R Z5571 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6438,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,(R Z7512 u88 88),(R u15 Z305 15)⟩,⟨Z1248,(R (R Z5032 u76 76) u112 112),Z1248,Z1248⟩,⟨Z2119,Z5856,Z2119,Z2119⟩,⟨Z2983,Z6670,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z513 15),Z4242,Z7753,(R u15 Z513 15)⟩,⟨Z1399,Z5173,Z1399,Z1399⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6070,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3200,(R (R Z6786 u4 4) u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4747 u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1617,(R (R Z5427 u90 90) u112 112),Z1617,Z1617⟩,⟨(R u49 Z2524 49),(R Z6212 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R (R Z6878 u4 4) u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3686,(R Z7217 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1045 u22 22),(R Z4920 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5639 u112 112),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2834 127),(R Z6527 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z369,Z3931,(R Z7545 u88 88),Z369⟩,⟨Z1292,Z5058,Z1292,Z1292⟩,⟨Z2143,(R (R (R Z5963 u4 4) u68 68) u82 82),Z2143,Z2143⟩,⟨Z3018,(R (R Z6720 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4406 u90 90) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,Z5215,Z1468,Z1468⟩,⟨Z2339,Z6110,Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R (R Z6810 u4 4) u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4772,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5460 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6294 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z6958 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3756,(R (R Z7255 u82 82) u118 118),(R u65 Z225 65)⟩,⟨Z1129,(R Z4960 u76 76),Z1129,Z1129⟩,⟨Z2025,(R Z5728 u112 112),Z2025,Z2025⟩,⟨Z2882,(R Z6563 u118 118),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z434 65),Z4046,Z7581,(R u65 Z434 65)⟩,⟨Z1308,Z5097,Z1308,Z1308⟩,⟨Z2170,(R (R Z6000 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u124 Z3108 124),(R (R Z6739 u4 4) u68 68),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z689,Z4530,Z689,Z689⟩,⟨Z1500,Z5240,Z1500,Z1500⟩,⟨Z2364,Z6140,Z2364,Z2364⟩,⟨(R u127 Z3255 127),(R (R Z6828 u4 4) u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4810,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5505 u112 112),Z1808,Z1808⟩,⟨(R u49 Z2608 49),(R Z6356 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3517,(R Z7085 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z3823,Z7346,(R u102 Z277 102)⟩,⟨Z1181,(R Z4985 u76 76),Z1181,Z1181⟩,⟨(R u102 Z2059 102),Z5820,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2927 49),Z6614,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z472,(R Z4134 u90 90),Z7667,Z472⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨(R u44 Z2198 44),(R (R Z6028 u4 4) u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3153 127),(R (R (R Z6760 u4 4) u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z715,(R Z4696 u112 112),Z715,Z715⟩,⟨(R u86 Z1535 86),(R Z5294 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2401,(R Z6174 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R (R Z6848 u4 4) u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z941,Z4851,Z941,Z941⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5529 u90 90),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u124 Z2678 124),(R (R Z6394 u88 88) u118 118),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3578,Z7117,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7195 u82 82),(R u65 Z31 65)⟩,⟨Z985,(R Z4900 u112 112),Z985,Z985⟩,⟨(R u102 Z1954 102),(R (R Z5577 u90 90) u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2775 u22 22),Z6452,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3875,(R (R Z7520 u88 88) u118 118),(R u79 Z328 79)⟩,⟨Z1261,(R Z5039 u76 76),Z1261,Z1261⟩,⟨Z2130,(R Z5865 u112 112),Z2130,Z2130⟩,⟨(R Z2988 u60 60),(R Z6694 u118 118),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u15 Z531 15),Z4327,(R Z7768 u118 118),(R u15 Z531 15)⟩,⟨Z1406,(R Z5179 u112 112),Z1406,Z1406⟩,⟨(R (R u44 Z2265 44) u60 60),Z6078,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3213,(R (R (R Z6796 u4 4) u68 68) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z746 79),Z4753,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1631,Z5436,Z1631,Z1631⟩,⟨(R u113 Z2528 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R (R (R Z6883 u4 4) u68 68) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R Z7227 u82 82),(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),(R Z4925 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1983,Z5657,Z1983,Z1983⟩,⟨(R u127 Z2846 127),Z6538,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z378 u4 4),Z3978,(R Z7561 u88 88),(R Z378 u4 4)⟩,⟨Z1296,Z5062,Z1296,Z1296⟩,⟨(R u44 Z2147 44),(R (R (R Z5974 u4 4) u68 68) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6727 u4 4) u68 68),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4438,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,Z5219,Z1478,Z1478⟩,⟨Z2344,Z6119,Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R (R Z6815 u4 4) u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4778,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1712,(R Z5484 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6310,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,Z7031,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3762,(R Z7274 u82 82),(R u65 Z238 65)⟩,⟨Z1141,(R Z4965 u76 76),Z1141,Z1141⟩,⟨Z2030,(R Z5734 u112 112),Z2030,Z2030⟩,⟨Z2891,Z6570,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z446 65),(R Z4070 u76 76),Z7612,(R u65 Z446 65)⟩,⟨Z1344,(R Z5102 u90 90),Z1344,Z1344⟩,⟨Z2180,(R (R Z6006 u4 4) u68 68),Z2180,Z2180⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z6744 u4 4) u68 68),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨Z694,Z4550,Z694,Z694⟩,⟨Z1506,Z5251,Z1506,Z1506⟩,⟨(R Z2374 u38 38),Z6148,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3259 127),(R (R Z6832 u4 4) u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4818 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5513 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6364 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3536,(R (R Z7093 u88 88) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z284,Z3829,Z7437,Z284⟩,⟨Z1190,(R Z4995 u76 76),Z1190,Z1190⟩,⟨Z2083,(R Z5834 u112 112),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6626,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z478,Z4158,Z7682,Z478⟩,⟨Z1381,Z5135,Z1381,Z1381⟩,⟨Z2230,(R Z6036 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R (R Z6765 u4 4) u68 68) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R Z4718 u112 112),Z719,Z719⟩,⟨(R u86 Z1546 86),Z5302,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6184 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R (R (R Z6854 u4 4) u68 68) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z951,(R Z4855 u112 112),Z951,Z951⟩,⟨Z1885,(R Z5537 u90 90),Z1885,Z1885⟩,⟨Z2686,Z6402,Z2686,Z2686⟩,⟨Z3593,Z7130,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7154,(R u1 Z9 1)⟩,⟨Z966,Z4880,Z966,Z966⟩,⟨(R Z1896 u38 38),(R (R Z5562 u90 90) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),Z6411,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3845,(R Z7494 u88 88),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1201,(R Z5005 u76 76),Z1201,Z1201⟩,⟨Z2107,Z5842,Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R Z6648 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4194,Z7714,(R (R Z506 u76 76) u90 90)⟩,⟨Z1390,Z5143,Z1390,Z1390⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨Z3185,(R (R Z6770 u4 4) u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4737 u76 76) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5309 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,(R Z6196 u82 82),Z2478,Z2478⟩,⟨Z3326,(R (R Z6862 u4 4) u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R (R Z7207 u82 82) u88 88),(R u1 Z42 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4908 u76 76),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u102 Z1963 102),(R Z5585 u90 90),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2806,Z6502,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3881,(R Z7527 u88 88),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),(R Z5046 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,(R (R Z5954 u4 4) u68 68),Z2136,Z2136⟩,⟨(R u124 Z2994 124),(R Z6712 u118 118),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4359,(R Z7828 u118 118),(R u79 Z557 79)⟩,⟨(R u124 Z1429 124),(R Z5189 u112 112),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2318,(R Z6094 u118 118),Z2318,Z2318⟩,⟨(R Z3224 u118 118),(R (R (R Z6803 u4 4) u68 68) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4763,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1655,Z5449,Z1655,Z1655⟩,⟨(R u113 Z2533 113),Z6244,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,(R (R Z6903 u82 82) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3735,(R Z7234 u82 82),(R Z139 u68 68)⟩,⟨Z1075,(R Z4934 u76 76),Z1075,Z1075⟩,⟨Z2007,Z5692,Z2007,Z2007⟩,⟨Z2855,Z6546,Z2855,Z2855⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4006,(R (R Z7566 u88 88) u118 118),(R (R Z402 u68 68) u88 88)⟩,⟨Z1301,Z5070,Z1301,Z1301⟩,⟨(R u44 Z2152 44),(R (R Z5990 u4 4) u68 68),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3057 127),(R (R Z6732 u4 4) u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4482,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,(R Z5228 u90 90),Z1492,Z1492⟩,⟨Z2351,Z6130,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R (R Z6820 u4 4) u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4801,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1757 102),Z5493,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2569 113),Z6323,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,(R Z7043 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z258,Z3774,(R Z7289 u82 82),Z258⟩,⟨Z1167,(R (R Z4973 u76 76) u90 90),Z1167,Z1167⟩,⟨Z2039,(R Z5743 u112 112),Z2039,Z2039⟩,⟨(R Z2910 u88 88),Z6587,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z455,(R Z4096 u76 76),Z7636,Z455⟩,⟨Z1355,(R Z5109 u90 90),Z1355,Z1355⟩,⟨(R Z2185 u108 108),(R (R Z6019 u4 4) u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R (R (R Z6750 u4 4) u68 68) u82 82) u88 88),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z704,Z4646,Z704,Z704⟩,⟨Z1516,Z5262,Z1516,Z1516⟩,⟨(R u102 Z2383 102),Z6159,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3267 63),(R (R Z6838 u4 4) u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4825 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5520 u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2634 113),(R Z6374 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,Z7100,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7159,(R u65 Z20 65)⟩,⟨Z971,Z4886,Z971,Z971⟩,⟨(R u102 Z1901 102),(R Z5567 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),Z6423,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3854,(R Z7502 u88 88),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1236,(R Z5009 u76 76),Z1236,Z1236⟩,⟨Z2112,(R Z5847 u112 112),Z2112,Z2112⟩,⟨Z2965,Z6663,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u90 90),Z4210,(R Z7728 u118 118),(R Z510 u90 90)⟩,⟨Z1395,Z5165,Z1395,Z1395⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6063,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3196,(R (R (R Z6777 u4 4) u68 68) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z735 15),(R Z4744 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5424 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6204 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R (R (R Z6867 u4 4) u68 68) u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R (R Z7214 u82 82) u88 88),(R u65 Z66 65)⟩,⟨Z1023,(R Z4916 u76 76),Z1023,Z1023⟩,⟨(R u102 Z1972 102),(R Z5628 u112 112),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z2815 63),Z6518,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3886,(R Z7536 u88 88),Z349⟩,⟨Z1289,(R (R Z5051 u76 76) u112 112),Z1289,Z1289⟩,⟨(R u44 Z2140 44),(R (R Z5959 u4 4) u68 68),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3005 124),(R (R (R Z6717 u4 4) u68 68) u88 88),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4378 u90 90),Z7839,(R Z586 u4 4)⟩,⟨Z1452,Z5210,Z1452,Z1452⟩,⟨Z2328,(R Z6102 u82 82),Z2328,Z2328⟩,⟨(R Z3228 u118 118),(R (R Z6807 u4 4) u68 68),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z755 79),Z4769,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z6284,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,(R Z6947 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3746,(R Z7244 u82 82),(R u1 Z211 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4955 u76 76),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2016,(R Z5704 u112 112),Z2016,Z2016⟩,⟨Z2875,Z6555,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z414 1),Z4030,Z7572,(R u1 Z414 1)⟩,⟨Z1305,Z5091,Z1305,Z1305⟩,⟨Z2156,(R (R Z5995 u4 4) u68 68),Z2156,Z2156⟩,⟨(R u124 Z3099 124),(R (R Z6736 u4 4) u68 68),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z671,Z4502,Z671,Z671⟩,⟨Z1496,(R Z5234 u90 90),Z1496,Z1496⟩,⟨Z2358,Z6136,Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R (R Z6825 u4 4) u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4807,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1771 36),(R Z5499 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2594,(R Z6350 u88 88),Z2594,Z2594⟩,⟨Z3508,(R Z7082 u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z3814,(R Z7309 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z4978 u76 76) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2049 36),Z5751,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2920 49),Z6603,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z466,(R Z4110 u76 76),Z7646,Z466⟩,⟨Z1363,(R Z5114 u90 90),Z1363,Z1363⟩,⟨Z2189,(R (R (R Z6024 u4 4) u68 68) u118 118),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R (R (R Z6754 u4 4) u68 68) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z710,(R Z4680 u112 112),Z710,Z710⟩,⟨(R u86 Z1528 86),(R Z5288 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2393,Z6166,Z2393,Z2393⟩,⟨(R u63 Z3274 63),(R (R Z6845 u4 4) u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z922,Z4838,Z922,Z922⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5526 u90 90),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2660,(R Z6386 u88 88),Z2660,Z2660⟩,⟨Z3566,Z7111,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R (R Z7174 u82 82) u88 88),(R u65 Z25 65)⟩,⟨Z977,(R Z4894 u112 112),Z977,Z977⟩,⟨Z1923,(R (R Z5573 u90 90) u112 112),Z1923,Z1923⟩,⟨(R Z2750 u118 118),(R Z6444 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R Z7515 u88 88),(R u15 Z308 15)⟩,⟨Z1256,(R Z5036 u76 76),Z1256,Z1256⟩,⟨Z2121,(R Z5857 u112 112),Z2121,Z2121⟩,⟨Z2984,Z6672,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z517 15),Z4250,Z7755,(R u15 Z517 15)⟩,⟨Z1400,(R Z5174 u112 112),Z1400,Z1400⟩,⟨(R u44 Z2255 44),Z6071,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3201,(R (R (R Z6793 u4 4) u68 68) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z743 79),(R Z4748 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1627,(R Z5428 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2525 113),(R Z6218 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,(R (R (R Z6879 u4 4) u68 68) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,(R Z7220 u82 82),(R u1 Z102 1)⟩,⟨(R Z1046 u22 22),(R Z4922 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5643 u112 112),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z2837 127),Z6530,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u4 4),(R Z3959 u112 112),(R Z7549 u88 88),(R Z374 u4 4)⟩,⟨Z1293,(R Z5059 u90 90),Z1293,Z1293⟩,⟨Z2144,(R (R (R Z5964 u4 4) u68 68) u82 82),Z2144,Z2144⟩,⟨(R u63 Z3036 63),(R (R Z6721 u4 4) u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4410 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1469,Z5216,Z1469,Z1469⟩,⟨Z2340,(R Z6114 u88 88),Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R (R Z6811 u4 4) u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4773,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5461,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6298,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,Z6971,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3758,(R Z7256 u82 82),(R u65 Z226 65)⟩,⟨Z1130,(R Z4961 u76 76),Z1130,Z1130⟩,⟨Z2027,Z5729,Z2027,Z2027⟩,⟨Z2883,(R Z6564 u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z437 65),(R Z4054 u76 76),Z7584,(R u65 Z437 65)⟩,⟨Z1311,(R Z5098 u112 112),Z1311,Z1311⟩,⟨Z2171,(R (R Z6002 u4 4) u68 68),Z2171,Z2171⟩,⟨(R u124 Z3110 124),(R (R Z6740 u4 4) u68 68),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z690,Z4534,Z690,Z690⟩,⟨Z1501,(R Z5243 u112 112),Z1501,Z1501⟩,⟨Z2367,Z6143,Z2367,Z2367⟩,⟨(R u127 Z3256 127),(R (R Z6829 u4 4) u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4812,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,Z5507,Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R Z6358 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3522,(R Z7086 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u86 Z281 86),Z3826,Z7380,(R u86 Z281 86)⟩,⟨Z1187,(R (R Z4987 u76 76) u112 112),Z1187,Z1187⟩,⟨(R u102 Z2060 102),(R Z5824 u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2930 49),Z6615,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z473,Z4138,Z7669,Z473⟩,⟨Z1371,Z5131,Z1371,Z1371⟩,⟨Z2203,Z6030,Z2203,Z2203⟩,⟨(R u127 Z3154 127),(R (R (R Z6761 u4 4) u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z716,Z4698,Z716,Z716⟩,⟨Z1536,Z5295,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z6849 u4 4) u68 68),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z948,Z4852,Z948,Z948⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5531 u90 90),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2680,(R (R Z6396 u88 88) u118 118),Z2680,Z2680⟩,⟨Z3579,Z7118,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3641,(R (R Z7202 u82 82) u88 88),(R u65 Z34 65)⟩,⟨Z988,Z4902,Z988,Z988⟩,⟨(R u102 Z1955 102),(R Z5578 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6460,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3877,(R Z7521 u88 88),(R u79 Z331 79)⟩,⟨Z1273,(R Z5041 u76 76),Z1273,Z1273⟩,⟨Z2131,Z5867,Z2131,Z2131⟩,⟨(R Z2989 u60 60),(R Z6695 u118 118),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4353 u112 112),Z7781,(R u79 Z550 79)⟩,⟨Z1408,(R Z5183 u112 112),Z1408,Z1408⟩,⟨Z2295,Z6080,Z2295,Z2295⟩,⟨Z3215,(R (R (R Z6797 u4 4) u68 68) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z747 79),(R Z4754 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1644,(R Z5439 u112 112),Z1644,Z1644⟩,⟨(R u113 Z2529 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,(R Z6884 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R Z7228 u82 82),(R u65 Z127 65)⟩,⟨(R u86 Z1053 86),(R Z4926 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2001,(R Z5659 u112 112),Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6539,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z379 u4 4),Z3982,(R (R Z7562 u88 88) u118 118),(R Z379 u4 4)⟩,⟨Z1297,Z5066,Z1297,Z1297⟩,⟨(R u44 Z2148 44),(R (R (R Z5975 u4 4) u68 68) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6728 u4 4) u68 68),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4454 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,Z5221,Z1479,Z1479⟩,⟨Z2345,Z6120,Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R (R (R Z6816 u4 4) u68 68) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4780 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1726 36),Z5488,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2548 49),Z6311,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R (R Z7039 u82 82) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3763,(R Z7275 u82 82),(R u65 Z239 65)⟩,⟨Z1142,(R (R Z4966 u76 76) u90 90),Z1142,Z1142⟩,⟨(R u36 Z2035 36),Z5735,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2906 u118 118),Z6572,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4077 u76 76),Z7614,(R u65 Z447 65)⟩,⟨Z1345,(R Z5103 u90 90),Z1345,Z1345⟩,⟨Z2181,(R (R Z6008 u4 4) u68 68),Z2181,Z2181⟩,⟨(R u124 Z3119 124),(R (R Z6745 u4 4) u68 68),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z695,Z4630,Z695,Z695⟩,⟨Z1507,Z5253,Z1507,Z1507⟩,⟨(R u102 Z2379 102),Z6154,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3260 127),(R (R Z6833 u4 4) u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4819 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5514 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6366 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3538,(R Z7094 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u86 Z285 86),Z3830,Z7461,(R u86 Z285 86)⟩,⟨Z1191,(R (R Z4998 u76 76) u112 112),Z1191,Z1191⟩,⟨Z2084,Z5836,Z2084,Z2084⟩,⟨(R u113 Z2946 113),Z6628,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z483,Z4170,(R Z7683 u118 118),Z483⟩,⟨Z1382,Z5137,Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z6040,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z6766 u4 4) u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z721,Z4726,Z721,Z721⟩,⟨(R Z1549 u90 90),(R Z5303 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6186 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,(R (R Z6855 u4 4) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z960,Z4856,Z960,Z960⟩,⟨Z1886,(R (R Z5538 u90 90) u112 112),Z1886,Z1886⟩,⟨(R u124 Z2688 124),Z6404,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3594,Z7131,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35309 ok35309)
