import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s23682 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135030264486920288) (lf 90117) (lf 90117)) (node (lf 925743) (lf 117660629778496) (lf 925743) (lf 925743)) (node (lf 48934106587207) (lf 81372988014612) (lf 48934106587207) (lf 48934106587207)) (lf 68727329235005)) (node (node (lf 9731956875) (lf 864785690750451736) (lf 9731956875) (lf 9731956875)) (node (lf 7010609527555859234970) (lf 15571083327) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537184) (lf 1062952873400696844) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326229)) (node (node (lf 1261056276323049494) (lf 9297996768450533867548) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1728707) (lf 127558315311124) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 134155989205108) (lf 16846250187) (lf 16846250187)) (lf 3375457)) (node (node (lf 1368227) (lf 9298113870836938735660) (lf 1368227) (lf 1368227)) (node (lf 15101206735) (lf 1062972120894373958) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056519836713138) (lf 9002984000946279481426) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 819749701120606252))) (node (node (node (lf 1597587) (lf 6715389541134645952528) (lf 1597587) (lf 1597587)) (node (lf 32439150206995) (lf 9298239982621621616704) (lf 32439150206995) (lf 32439150206995)) (node (lf 53332287332377) (lf 1098976174741028914) (lf 53332287332377) (lf 53332287332377)) (lf 1153060609204256956)) (node (node (lf 114358941237384) (lf 123151745187864) (lf 114358941237384) (lf 114358941237384)) (node (lf 35738221977629) (lf 15570821256) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 882806691967041556) (lf 1876131) (lf 1876131)) (lf 3309875)) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 1004411579963850794) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 1044949474705276978) (lf 16980517101) (lf 16980517101)) (lf 3506545)) (node (node (lf 10994736881380184383498) (lf 7896134300734210031662) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 120410953392339) (lf 1004418179583852624) (lf 120410953392339) (lf 120410953392339)) (lf 2023667) (lf 878301994572759086))) (node (node (node (lf 11208302727) (lf 1008885487811067920) (lf 11208302727) (lf 11208302727)) (node (lf 7852236853) (lf 138553095848026) (lf 7852236853) (lf 7852236853)) (node (lf 138003407790235) (lf 1098993766927073362) (lf 138003407790235) (lf 138003407790235)) (lf 2023647)) (node (node (lf 12013756563) (lf 1135020364117164056) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472877) (lf 122609103093772) (lf 139101174472877) (lf 139101174472877)) (node (lf 958565) (lf 1044942875622146068) (lf 958565) (lf 958565)) (lf 3195205)) (node (node (lf 778267) (lf 7822203208151649861676) (lf 778267) (lf 778267)) (node (lf 129207314800843) (lf 122608835559494) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 1098993770148298834) (lf 16040911055) (lf 16040911055)) (lf 734172510832263184)) (node (node (lf 3020251149) (lf 14227767348) (lf 3020251149) (lf 3020251149)) (node (lf 64327672045651) (lf 118753631895640) (lf 64327672045651) (lf 64327672045651)) (lf 17248985305) (lf 864793393975787578))) (node (node (node (lf 5033271307) (lf 8265105194513416765456) (lf 5033271307) (lf 5033271307)) (node (lf 9076653868811560468630) (lf 9298122900026426048596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 846770192460890124) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2105537)) (node (node (lf 954848892909928580) (lf 8043555121041219354652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564847) (lf 101165002645524) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 846774597621088306) (lf 16577781959) (lf 16577781959)) (lf 3244369)) (node (node (lf 8191210140627507527822) (lf 7822284272944942678060) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405666967751) (lf 1004418178778546244) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837136) (lf 1044949475913236548) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 138546787147800)) (node (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 134704738771155) (lf 11141185548) (lf 134704738771155) (lf 134704738771155)) (lf 8389615707) (lf 15033983072)))) (node (node (node (node (lf 1106053) (lf 79168327057424) (lf 1106053) (lf 1106053)) (node (lf 532525) (lf 138551351017536) (lf 532525) (lf 532525)) (node (lf 119311441748119) (lf 12349390984) (lf 119311441748119) (lf 119311441748119)) (lf 114852675792886373586534460)) (node (node (lf 11745222795) (lf 981879282806915096) (lf 11745222795) (lf 11745222795)) (node (lf 9224227823600260169882) (lf 14966636680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909264) (lf 846767999343362068) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490073)) (node (node (lf 6107144219) (lf 8265006121918684200988) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259480481796) (lf 122607493234738) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930605) (lf 8707836073776157229098) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)) (node (node (lf 1315106070263595012) (lf 9298140892434703007788) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 132505178595473) (lf 1004417079669555274) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724904574675183108148) (lf 134155988795484) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 864785697394393132))) (node (node (node (lf 106501) (lf 7600833256674315042832) (lf 106501) (lf 106501)) (node (lf 133602945163411) (lf 123159127523406) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101272279) (lf 12349145180) (lf 15101272279) (lf 15101272279)) (lf 1007711)) (node (node (lf 1204243) (lf 12885426200) (lf 1204243) (lf 1204243)) (node (lf 68723839311901) (lf 129757338468460) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 1098979474081218580) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 51131384569869) (lf 8265105201110486532124) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575395639430) (lf 1062972119015325738) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 1044953872751853618) (lf 15906676909) (lf 15906676909)) (lf 3309941)) (node (node (lf 129205167038635) (lf 8855401021365870575662) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361377491) (lf 122609505894480) (lf 133605361377491) (lf 133605361377491)) (lf 16577880279) (lf 1135014320159031342))) (node (node (node (lf 11208417415) (lf 8855301925681393827856) (lf 11208417415) (lf 11208417415)) (node (lf 1396149973036711958) (lf 8043735292514105196622) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1126021967331803290) (lf 129757942448236) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 9445859000902036996286)) (node (node (lf 29139004497941) (lf 1135023662652096536) (lf 29139004497941) (lf 29139004497941)) (node (lf 1135012671898730668) (lf 122609640030220) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15638241477) (lf 9002947938064399990804) (lf 15638241477) (lf 15638241477)) (lf 3342661)) (node (node (lf 1319055) (lf 9297942734051098345516) (lf 1319055) (lf 1319055)) (node (lf 15906463941) (lf 15571083448) (lf 15906463941) (lf 15906463941)) (node (lf 1974385) (lf 134155989352564) (lf 1974385) (lf 1974385)) (lf 10939924496)) (node (node (lf 368653) (lf 16107044916) (lf 368653) (lf 368653)) (node (lf 64327135158293) (lf 1062972122102333528) (lf 64327135158293) (lf 64327135158293)) (lf 16443449529) (lf 1080966176089964602))) (node (node (node (lf 11476885643) (lf 9298239956233342550032) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 8855446078252865290324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1062942977795899404) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 5838675991) (lf 7084333436405832597532) (lf 5838675991) (lf 5838675991)) (node (lf 141300197728441) (lf 1004410478975811604) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175145191) (lf 936852087726800956) (lf 16175145191) (lf 16175145191)) (lf 3277139)) (node (node (lf 6509830173) (lf 9298023798844391161900) (lf 6509830173) (lf 6509830173)) (node (lf 8191291231262545068174) (lf 127556502937668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679251) (lf 9002956971651933814852) (lf 7852679251) (lf 7852679251)) (lf 837759151358033948)) (node (node (lf 131403384938639) (lf 8265006138411358617658) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 103363220307980) (lf 134704470319253) (lf 134704470319253)) (lf 16980599019) (lf 1008919579315667022)))) (node (node (node (node (lf 1597573) (lf 6346382602065745772560) (lf 1597573) (lf 1597573)) (node (lf 7583834157) (lf 8855392024062220468288) (lf 7583834157) (lf 7583834157)) (node (lf 8191327264458147414166) (lf 11141185628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304224719085)) (node (node (lf 13892968591) (lf 864786790262095896) (lf 13892968591) (lf 13892968591)) (node (lf 35738222026781) (lf 107761267105860) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397715736690848) (lf 6936741465019331723284) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3359007)) (node (node (lf 12550643867) (lf 116558702215196) (lf 12550643867) (lf 12550643867)) (node (lf 14295801989) (lf 122608835412038) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314358828) (lf 1098979476094484530) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3195245)) (node (node (lf 127005875298439) (lf 105564793733166) (lf 127005875298439) (lf 127005875298439)) (node (lf 132506252353681) (lf 1004421477716131914) (lf 132506252353681) (lf 132506252353681)) (lf 16443662549) (lf 963877534184423468))) (node (node (node (lf 565253) (lf 783705503489703952) (lf 565253) (lf 565253)) (node (lf 1089971177395601554) (lf 123159530176596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 972880882732564540) (lf 51133398278219) (lf 51133398278219)) (lf 2105583)) (node (node (lf 5570453523) (lf 1008911876090232856) (lf 5570453523) (lf 5570453523)) (node (lf 68723570745373) (lf 93464864047116) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990851) (lf 7748479269057321205780) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 846764701413228692) (lf 8855446047466539712540) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12175256455500754599946) (lf 1004418177570586674) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 127555966795836) (lf 7584211023) (lf 7584211023)) (lf 3187075)) (node (node (lf 6862972516324592599178) (lf 12482723892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206032956583854226) (lf 1004421478253002834) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577650871) (lf 1597492))) (node (node (node (lf 79174032212100) (lf 119856431841296) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669491) (lf 8265105228598277226574) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 882786895388639244) (lf 53332555816989) (lf 53332555816989)) (lf 8657969217)) (node (node (lf 83418980840616371454885892) (lf 1008926169741606936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1135012671898615964) (lf 14966030348) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1099008067021611204) (lf 972858889547218964) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3195211)) (node (node (lf 1269903) (lf 963864884029063212) (lf 1269903) (lf 1269903)) (node (lf 129756332376260) (lf 936852082962071612) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192107217) (lf 7969903270327254335548) (lf 132507192107217) (lf 132507192107217)) (lf 94568939094040)) (node (node (lf 4094009357) (lf 1080980466318344244) (lf 4094009357) (lf 4094009357)) (node (lf 64327403610181) (lf 129749620613212) (lf 64327403610181) (lf 64327403610181)) (lf 15638143161) (lf 12886237248))) (node (node (node (lf 9887652990688889487364) (lf 10469212184) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138001394393267) (lf 9298140915524447191126) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 15570763788) (lf 1843423) (lf 1843423)) (lf 3285391)) (node (node (lf 14429642899) (lf 864776894657495068) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 936830092729516052) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315742763) (lf 127556906172490) (lf 7315742763) (lf 7315742763)) (lf 3277145)) (node (node (lf 6509830161) (lf 119858310889516) (lf 6509830161) (lf 6509830161)) (node (lf 1712209) (lf 1099000917779185732) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 1098986069003305028) (lf 16846332147) (lf 16846332147)) (lf 963877533110681628)) (node (node (lf 1071961176664227982) (lf 123157785346106) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 129751499767820) (lf 134704470204565) (lf 134704470204565)) (lf 16846315707) (lf 1008923977362178134)))) (node (node (node (node (lf 1597575) (lf 8264843985735028801552) (lf 1597575) (lf 1597575)) (node (lf 925713) (lf 8265123235300205346880) (lf 925713) (lf 925713)) (node (lf 1777753) (lf 846774595607822386) (lf 1777753) (lf 1777753)) (lf 1153060609606975724)) (node (node (lf 5435957261) (lf 105557411659800) (lf 5435957261) (lf 5435957261)) (node (lf 68723570860085) (lf 114358336872528) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 7969795161945964691476) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 12550627467) (lf 131951865233436) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504854511682) (lf 15571083430) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726061) (lf 7969876243231931924530) (lf 15906726061) (lf 15906726061)) (lf 3342701)) (node (node (lf 1035927981061849222) (lf 9298023799943902789678) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 127558315753546) (lf 50033618214931) (lf 50033618214931)) (lf 16443547861) (lf 1080958479508570156))) (node (node (node (lf 107762072748165) (lf 8855220860888101011472) (lf 107762072748165) (lf 107762072748165)) (node (lf 3557187605) (lf 123159664394326) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357895706) (lf 1098986070345678916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056431)) (node (node (lf 12013707411) (lf 14362001432) (lf 12013707411) (lf 12013707411)) (node (lf 103916399599773) (lf 107758515421196) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852630117) (lf 9002857866071852417044) (lf 7852630117) (lf 7852630117)) (lf 3440961)) (node (node (lf 103364831715476) (lf 6715398563727063498796) (lf 103364831715476) (lf 103364831715476)) (node (lf 14698537163) (lf 127558315556914) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 127556503666756) (lf 16175194319) (lf 16175194319)) (lf 3416479)) (node (node (lf 8633913991695749628042) (lf 963875879145439284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369477) (lf 127558315819090) (lf 48933972369477) (lf 48933972369477)) (lf 16577798361) (lf 131954482479156))) (node (node (node (lf 9664798854) (lf 8043708236831480463376) (lf 9664798854) (lf 9664798854)) (node (lf 135801968418983) (lf 9298167932724164952142) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 114360350015500) (lf 68725987057749) (lf 68725987057749)) (lf 17249050849)) (node (node (lf 85771907383428) (lf 6420241642551826022428) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 129757338238988) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 1098959680724238356) (lf 15638257863) (lf 15638257863)) (lf 3440975)) (node (node (lf 1564823) (lf 100067101294636) (lf 1564823) (lf 1564823)) (node (lf 44535523139655) (lf 1004411581708681284) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419347153) (lf 9002983988851651575868) (lf 141303419347153) (lf 141303419347153)) (lf 117658683621400)) (node (node (lf 129754989961386) (lf 1008926169741606964) (lf 129754989961386) (lf 129754989961386)) (node (lf 51132995510293) (lf 129757943160940) (lf 51132995510293) (lf 51132995510293)) (lf 1108019664322756792) (lf 14228676692))) (node (node (node (lf 1171471) (lf 1080949679992307736) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 9298167939321234718810) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 936852081955274764) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 963870385950048390) (lf 100066027552796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 1004421474092253204) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 127557845696600) (lf 15906726091) (lf 15906726091)) (lf 3244381)) (node (node (lf 15100813469) (lf 7896161321232462676012) (lf 15100813469) (lf 15100813469)) (node (lf 62128917192721) (lf 122608834805830) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 1099005865984163914) (lf 16577880243) (lf 16577880243)) (lf 1080953531236483100)) (node (node (lf 3154485265) (lf 9298167921729048674362) (lf 3154485265) (lf 3154485265)) (node (lf 9002984002601856041108) (lf 101165002981396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298289549712696230074) (lf 1080983770423492698))))) (node (node (node (node (node (lf 90119) (lf 1135039058432458864) (lf 90119) (lf 90119)) (node (lf 4362461201) (lf 119859653066816) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215151126) (lf 127553282048020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658419772)) (node (node (lf 9731956871) (lf 11543085080) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029098) (lf 9127583756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 1098981670956531724) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3375385)) (node (node (lf 1261056276323049492) (lf 105563585773596) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1613893) (lf 1062930883168428052) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 6936777505910978658346) (lf 16846250155) (lf 16846250155)) (lf 3408225)) (node (node (lf 1400995) (lf 8043744281021662281772) (lf 1400995) (lf 1400995)) (node (lf 16174948559) (lf 1098987168514957382) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 1098993765584699474) (lf 2007157) (lf 2007157)) (lf 878301994438541356))) (node (node (node (lf 7158066364012550996100) (lf 6862963493724590800912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920813158069854226) (lf 116562057658446) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1549291054346977364) (lf 103366442156092) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1056863)) (node (node (lf 114359947894926) (lf 131948911951896) (lf 114359947894926) (lf 114359947894926)) (node (lf 68723839311925) (lf 15570370655) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 936849887495585812) (lf 1925351) (lf 1925351)) (lf 3424565)) (node (node (lf 33537050976269) (lf 8265096193911231774748) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 93464864456746) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177901) (lf 9002947954557074407474) (lf 16175177901) (lf 16175177901)) (lf 3178869)) (node (node (lf 102816082665643) (lf 7896161322331974303790) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092925651) (lf 972891875097378896) (lf 133605092925651) (lf 133605092925651)) (lf 2023655) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 1080943082922737680) (lf 13355786375) (lf 13355786375)) (node (lf 7852171285) (lf 131956428636256) (lf 7852171285) (lf 7852171285)) (node (lf 1126021967331868874) (lf 127557845450840) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2023615)) (node (node (lf 14161240211) (lf 981901273039798296) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472861) (lf 114355585286156) (lf 139101174472861) (lf 139101174472861)) (node (lf 827461) (lf 9002893894868871446548) (lf 827461) (lf 827461)) (lf 3227973)) (node (node (lf 86441664369572614215221262) (lf 8043564137036567134252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 111063023214666) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 127557845844056) (lf 16040911023) (lf 16040911023)) (lf 878287698908119056)) (node (node (lf 7315234859) (lf 14362001460) (lf 7315234859) (lf 7315234859)) (node (lf 51132995624981) (lf 122610042765400) (lf 51132995624981) (lf 51132995624981)) (lf 17248985273) (lf 12483584058))) (node (node (node (lf 5033517067) (lf 8855401004873196158992) (lf 5033517067) (lf 5033517067)) (node (lf 12953526455) (lf 8265123246295321624660) (lf 12953526455) (lf 12953526455)) (node (lf 12839366271999406669852) (lf 936842186350477324) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17248952545)) (node (node (lf 116558702747780) (lf 8264916049926136627228) (lf 116558702747780) (lf 116558702747780)) (node (lf 1581121) (lf 122607895740436) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 103366442401852) (lf 16577781927) (lf 16577781927)) (lf 3293521)) (node (node (lf 1318945) (lf 8043645201829859950636) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 972885278027612228) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731804368) (lf 7969939303522319876164) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 138551552344088)) (node (node (lf 96218744414351) (lf 138550679928886) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 93467615510540) (lf 119311307530389) (lf 119311307530389)) (lf 8389615675) (lf 16107724912)))) (node (node (node (node (lf 1138821) (lf 9663873040) (lf 1138821) (lf 1138821)) (node (lf 368657) (lf 8043708263219759530048) (lf 368657) (lf 368657)) (node (lf 119311441649815) (lf 103365234196540) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245805)) (node (node (lf 13892706443) (lf 1008900880973791256) (lf 13892706443) (lf 13892706443)) (node (lf 1548349) (lf 122606956118058) (lf 1548349) (lf 1548349)) (node (lf 1013431976446263456) (lf 972868788909965332) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391773)) (node (node (lf 6107389979) (lf 8855301932278463594524) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 12819300518) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 846777896961278002) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3514795)) (node (node (lf 100617059360903) (lf 8855446056262632734764) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079633) (lf 945866978798223434) (lf 16175079633) (lf 16175079633)) (lf 112434676543674628493180980) (lf 11544059948))) (node (node (node (lf 4630618117) (lf 7822194185559232315408) (lf 4630618117) (lf 4630618117)) (node (lf 133603213598867) (lf 131955220676686) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101272277) (lf 15570763912) (lf 15101272277) (lf 15101272277)) (lf 115457138689183988937637950)) (node (node (lf 3422724115) (lf 954868679756480536) (lf 3422724115) (lf 3422724115)) (node (lf 33538661785629) (lf 134149546344543) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990891) (lf 7231970434992514236436) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 85837127663781805736280084) (lf 8265123215508996046876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 122607895986226) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484269) (lf 9002983983354093436978) (lf 16980484269) (lf 16980484269)) (lf 3342709)) (node (node (lf 129204227498123) (lf 8855446057362144362542) (lf 129204227498123) (lf 129204227498123)) (node (lf 8929206034056162730178) (lf 127557308244048) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577880247) (lf 102265520603188))) (node (node (node (lf 13355901063) (lf 113259361976336) (lf 13355901063) (lf 13355901063)) (node (lf 11437512784544503578646) (lf 8265096221399022469198) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 134155988959348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067553)) (node (node (lf 46731190542357) (lf 1008923970718318616) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671898730652) (lf 118753631862796) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 7969939277134040809492) (lf 16443613413) (lf 16443613413)) (lf 3162439)) (node (node (lf 1564833) (lf 864785690750517292) (lf 1564833) (lf 1564833)) (node (lf 15906513093) (lf 134155385372788) (lf 15906513093) (lf 15906513093)) (node (lf 7584194641) (lf 7969876248729490063420) (lf 7584194641) (lf 7584194641)) (lf 13087408144)) (node (node (lf 892973) (lf 16912449588) (lf 892973) (lf 892973)) (node (lf 51133264076869) (lf 1099000919121363032) (lf 51133264076869) (lf 51133264076869)) (lf 17248887001) (lf 1080971125435793466))) (node (node (node (lf 13624500363) (lf 774704900767711256) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 9298167936022699835476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1098971775351734284) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 5838659603) (lf 95667980976156) (lf 5838659603) (lf 5838659603)) (node (lf 869299194305118368) (lf 1004411578487455764) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145189) (lf 127555966648380) (lf 16175145189) (lf 16175145189)) (lf 3359063)) (node (node (lf 2214797329) (lf 113261241024556) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092566125297806) (lf 127558315704388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 972885277826285636) (lf 7852679219) (lf 7852679219)) (lf 864780749122306076)) (node (node (lf 855780147877691534) (lf 8855301948771138011194) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771141) (lf 118756383326220) (lf 134704738771141) (lf 134704738771141)) (lf 16980599003) (lf 963886881576763476)))) (node (node (node (node (lf 1138823) (lf 702640710196887568) (lf 1138823) (lf 1138823)) (node (lf 7583670289) (lf 9298113881832055013440) (lf 7583670289) (lf 7583670289)) (node (lf 9076798002144061571222) (lf 15570616456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304224719037)) (node (node (lf 1187857) (lf 11677319192) (lf 1187857) (lf 1187857)) (node (lf 68723839311931) (lf 122608835166278) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 828760197903564820) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 14698127515) (lf 117658213859356) (lf 14698127515) (lf 14698127515)) (node (lf 15369543813) (lf 122609640718418) (lf 15369543813) (lf 15369543813)) (node (lf 139104396091627) (lf 7969840214434912895026) (lf 139104396091627) (lf 139104396091627)) (lf 3244397)) (node (node (lf 819750800901554310) (lf 7822284274044454305838) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1080987069898670224) (lf 111057050501194) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 139104664576213) (lf 981891932693938220))) (node (node (node (lf 10000343173) (lf 7084333429808762830864) (lf 10000343173) (lf 10000343173)) (node (lf 1089973376418857106) (lf 131955623329876) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398212635) (lf 103363220570172) (lf 51133398212635) (lf 51133398212635)) (lf 2105567)) (node (node (lf 82814444134824463330082835) (lf 1080969471201902616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115557187757) (lf 122606955347980) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990819) (lf 7969840197942238478356) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 87971467575444) (lf 9298167905236374257692) (lf 87971467575444) (lf 87971467575444)) (node (lf 12175328513094792527882) (lf 1004421476105519154) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 1098981675520393276) (lf 7449731119) (lf 7449731119)) (lf 3219847)) (node (node (lf 8633913991695816810658) (lf 1135009369000722484) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206034056095482002) (lf 115455097012306) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577896681) (lf 116561319460916))) (node (node (node (lf 79174032212100) (lf 123154966773776) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107859607) (lf 9298122896727891165262) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 972858889278226444) (lf 68725718605909) (lf 68725718605909)) (lf 8657838145)) (node (node (lf 83418980840616371656237060) (lf 1135026961187029016) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 532543) (lf 15570034700) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 1044953870738587668) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 1564827) (lf 1008900880973856812) (lf 1564827) (lf 1564827)) (node (lf 15839396042) (lf 103360469106748) (lf 15839396042) (lf 15839396042)) (node (lf 132507192074449) (lf 7969939299124273365052) (lf 132507192074449) (lf 132507192074449)) (lf 107213926793240)) (node (node (lf 7315234829) (lf 981902372551442484) (lf 7315234829) (lf 7315234829)) (node (lf 48933972254741) (lf 129757338239068) (lf 48933972254741) (lf 48933972254741)) (lf 1153056760913527000) (lf 13087801408))) (node (node (node (lf 9887652997286160605194) (lf 954848888546885656) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103916399583387) (lf 8855446079352376918102) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 129754720993292) (lf 1827035) (lf 1827035)) (lf 3178765)) (node (node (lf 12282159239) (lf 10469408796) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 1004417076045676564) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 114360350113872) (lf 7181262891) (lf 7181262891)) (lf 3391835)) (node (node (lf 6510092321) (lf 123156845821996) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192783) (lf 1004413780866187334) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662547) (lf 1099005865581510724) (lf 16443662547) (lf 16443662547)) (lf 981891931620196380)) (node (node (lf 8781505959233624260750) (lf 138550948364346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070630109380) (lf 134149546344460) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16846250203) (lf 1135024766928781398)))) (node (node (node (node (lf 1204363) (lf 8855139796094808195088) (lf 1204363) (lf 1204363)) (node (lf 7583834129) (lf 9298140903429819285568) (lf 7583834129) (lf 7583834129)) (node (lf 53332287348821) (lf 936846588155396146) (lf 53332287348821) (lf 53332287348821)) (lf 1153060609606975676)) (node (node (lf 114908697059465) (lf 426008) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064438813) (lf 122609506254928) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 1044932980017348628) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 14698111115) (lf 138548935098396) (lf 14698111115) (lf 14698111115)) (node (lf 12027664488512300269574) (lf 129757338714220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091621) (lf 9002893911361545863218) (lf 139104396091621) (lf 139104396091621)) (lf 3285391)) (node (node (lf 8486322024707295297670) (lf 116559910174766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 1062972121162809418) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139104664461525) (lf 1080971124496269356))) (node (node (node (lf 1105927) (lf 9664102416) (lf 1105927) (lf 1105927)) (node (lf 7852171315) (lf 131955757547606) (lf 7852171315) (lf 7852171315)) (node (lf 138003407855819) (lf 972891877848842320) (lf 138003407855819) (lf 138003407855819)) (lf 2056415)) (node (node (lf 14161191059) (lf 15033171992) (lf 14161191059) (lf 14161191059)) (node (lf 139100906021037) (lf 108858027065356) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693637) (lf 7748515297854340235284) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 270359) (lf 6862972516317008347180) (lf 270359) (lf 270359)) (node (lf 15772278987) (lf 1099000916571226162) (lf 15772278987) (lf 15772278987)) (node (lf 16175194287) (lf 1098986073566904388) (lf 16175194287) (lf 16175194287)) (lf 3539325)) (node (node (lf 1417261) (lf 1008911876090232884) (lf 1417261) (lf 1417261)) (node (lf 64327403610195) (lf 1062964968028889170) (lf 64327403610195) (lf 64327403610195)) (lf 16577798329) (lf 138549404860468))) (node (node (node (lf 9664798852) (lf 8043735258429244735504) (lf 9664798852) (lf 9664798852)) (node (lf 9076653869361651925158) (lf 8043744303011894837332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 15570616332) (lf 53332555767837) (lf 53332555767837)) (lf 17249050817)) (node (node (lf 954848892909928580) (lf 774704901304713244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581247) (lf 134155384815628) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 1099005862360285204) (lf 15638257831) (lf 15638257831)) (lf 3490127)) (node (node (lf 1826967) (lf 8264961094718503436332) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929465358) (lf 909834883244310596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107210014928) (lf 1098981670956793916) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 117660831105048)) (node (node (lf 15839109290) (lf 1080983764853276724) (lf 15839109290) (lf 15839109290)) (node (lf 64327672045589) (lf 134155989672052) (lf 64327672045589) (lf 64327672045589)) (lf 1153056760108089528) (lf 14362894422))) (node (node (node (lf 3154255887) (lf 1134992876326060056) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109995) (lf 9298239996915272777818) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555800657) (lf 945859281344233484) (lf 53332555800657) (lf 53332555800657)) (lf 3326221)) (node (node (lf 1261025489527685140) (lf 7084387479601361141788) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1614019) (lf 81370236551188) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 1098997067475222616) (lf 15906726059) (lf 15906726059)) (lf 3277149)) (node (node (lf 12953329809) (lf 8043735273822407524396) (lf 12953329809) (lf 12953329809)) (node (lf 1513271053890756686) (lf 127556637155398) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846315731) (lf 1044953874765119568) (lf 16846315731) (lf 16846315731)) (lf 1135014318951071772)) (node (node (lf 7583686701) (lf 9298239979323086733370) (lf 7583686701) (lf 7583686701)) (node (lf 1098995421161226388) (lf 846758102933405716) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2072701) (lf 1135026965952036954))))) (node (node (node (node (node (lf 155659) (lf 1135039060579942512) (lf 155659) (lf 155659)) (node (lf 7583834159) (lf 123158187999296) (lf 7583834159) (lf 7583834159)) (node (lf 119311441748167) (lf 1098959682066612244) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658288700)) (node (node (lf 11745239183) (lf 954857684640038936) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150620029082) (lf 14966390796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471083827036192) (lf 118753430536204) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3408153)) (node (node (lf 1269787) (lf 7822284264148849655836) (lf 1269787) (lf 1269787)) (node (lf 1459221260487139394) (lf 1062972117538930708) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15772246187) (lf 8707709972986590625834) (lf 15772246187) (lf 15772246187)) (lf 3440993)) (node (node (lf 1466531) (lf 8265105209906579554348) (lf 1466531) (lf 1466531)) (node (lf 14027448465) (lf 1099000917913403462) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 1099005866521034834) (lf 68727329169461) (lf 68727329169461)) (lf 837764099630121004))) (node (node (node (lf 1089541) (lf 7084324422609508073488) (lf 1089541) (lf 1089541)) (node (lf 102816619585683) (lf 117661569302606) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709622509781) (lf 114361558433872) (lf 123709622509781) (lf 123709622509781)) (lf 1007735)) (node (node (lf 936836693155233928) (lf 138546787024920) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738221912093) (lf 15571083400) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 945857086750343188) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 51129237020685) (lf 8855392004271011168284) (lf 51129237020685) (lf 51129237020685)) (node (lf 963883583311200390) (lf 122606955757610) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484325) (lf 7969939293626715226162) (lf 16980484325) (lf 16980484325)) (lf 3228021)) (node (node (lf 96218878664843) (lf 8265096203806836424750) (lf 96218878664843) (lf 96218878664843)) (node (lf 118211795902611) (lf 1004421478118785104) (lf 118211795902611) (lf 118211795902611)) (lf 2023639) (lf 13087653934))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950764785684) (lf 138553498501216) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 999919527894007962) (lf 1098997065461956696) (lf 999919527894007962) (lf 999919527894007962)) (lf 1958111)) (node (node (lf 14161436819) (lf 1008922871206674456) (lf 14161436819) (lf 14161436819)) (node (lf 139100905906333) (lf 122609505796108) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906709733) (lf 7969903248337021779988) (lf 15906709733) (lf 15906709733)) (lf 3260741)) (node (node (lf 1319067) (lf 8264925065921484406828) (lf 1319067) (lf 1319067)) (node (lf 14027415749) (lf 114361558098000) (lf 14027415749) (lf 14027415749)) (node (lf 16040714415) (lf 15570763868) (lf 16040714415) (lf 16040714415)) (lf 774708755769425936)) (node (node (lf 59926403964941) (lf 14630469684) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158341) (lf 127557845114968) (lf 64327135158341) (lf 64327135158341)) (lf 16443580633) (lf 13087752250))) (node (node (node (lf 11476787339) (lf 9298140877041540218896) (lf 11476787339) (lf 11476787339)) (node (lf 12886417590) (lf 8855419056655101018196) (lf 12886417590) (lf 12886417590)) (node (lf 12839492374438441861148) (lf 972870983906312204) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17248952513)) (node (node (lf 1237015) (lf 8855211860285916020764) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601568) (lf 846758100181942292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 114361558679632) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 2214830105) (lf 8265006130714777223212) (lf 2214830105) (lf 2214830105)) (node (lf 131405532684431) (lf 107758515617860) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011597586640) (lf 945863680062013508) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 774708756574732316)) (node (node (lf 131403384971431) (lf 8265096208204882935862) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 97865662087180) (lf 134704470319301) (lf 134704470319301)) (lf 8255135803) (lf 16913031292)))) (node (node (node (node (lf 1204357) (lf 954842291477086224) (lf 1204357) (lf 1204357)) (node (lf 925741) (lf 7896161332227578953792) (lf 925741) (lf 925741)) (node (lf 118211661586583) (lf 114360350474320) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245757)) (node (node (lf 11745222791) (lf 1080958476085461016) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026805) (lf 122607492988978) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564909216) (lf 127554490105876) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3490077)) (node (node (lf 10537361555) (lf 9298023790048298139676) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910645915652) (lf 14966784166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314407980) (lf 936849889508851762) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539297)) (node (node (lf 127005875364007) (lf 9298167914032467279916) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101206673) (lf 1004418179181199434) (lf 15101206673) (lf 15101206673)) (lf 13724936101521842143284) (lf 13087637548))) (node (node (node (lf 172037) (lf 8264916043329066860560) (lf 172037) (lf 172037)) (node (lf 837769598262853778) (lf 117661971955796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123159866687700) (lf 129754721222764) (lf 123159866687700) (lf 123159866687700)) (lf 2105595)) (node (node (lf 5570207763) (lf 963875879145439256) (lf 5570207763) (lf 5570207763)) (node (lf 68723570810925) (lf 134155384979572) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925315) (lf 7453331363877431509012) (lf 1925315) (lf 1925315)) (lf 3440955)) (node (node (lf 103914386186389) (lf 8855419025868775440412) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 1004411580500721714) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 1098976173398655026) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3252619)) (node (node (lf 102816082649227) (lf 12214255668) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 1062963868517261392) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781975) (lf 105564055535668))) (node (node (node (lf 13356032135) (lf 116557896908816) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 9298113889528636407886) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 765693303332175884) (lf 53332555817045) (lf 53332555817045)) (lf 8658067521)) (node (node (lf 46732801155093) (lf 1080981565829988376) (lf 46732801155093) (lf 46732801155093)) (node (lf 9298023808194401632412) (lf 122610042732556) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906676933) (lf 945837291782946836) (lf 15906676933) (lf 15906676933)) (lf 3211591)) (node (node (lf 1826977) (lf 11543150636) (lf 1826977) (lf 1826977)) (node (lf 129756332376260) (lf 882808887433527356) (lf 129756332376260) (lf 129756332376260)) (node (lf 13577380161132323242064) (lf 882808887232200764) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 1080953530431176720)) (node (node (lf 7315365933) (lf 1008919572671742004) (lf 7315365933) (lf 7315365933)) (node (lf 64327672078421) (lf 15570034780) (lf 64327672078421) (lf 64327672078421)) (lf 17248886969) (lf 1135009371618508858))) (node (node (node (lf 909820593553129611) (lf 85765396856856) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103916399648939) (lf 9298239993616737894484) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 846774590507466764) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 5838921751) (lf 8855220867485170778140) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231151800) (lf 909808494965243924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582820) (lf 936856485773312068) (lf 131957033582820) (lf 131957033582820)) (lf 3408215)) (node (node (lf 4362346521) (lf 116559775957036) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092566125265038) (lf 1062957271447494724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7718199347) (lf 9002983993249698086980) (lf 7718199347) (lf 7718199347)) (lf 13087506460)) (node (node (lf 1071961176664260774) (lf 116560715481146) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 9127559180) (lf 119311307415701) (lf 119311307415701)) (lf 16980598971) (lf 1135023667417153620)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (node (lf 532497) (lf 8265105220901695832128) (lf 532497) (lf 532497)) (node (lf 9076798002144061472918) (lf 1062942979675488298) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224653501)) (node (node (lf 1140973581) (lf 1080959575597105176) (lf 1140973581) (lf 1140973581)) (node (lf 33539064504365) (lf 111059801989194) (lf 33539064504365) (lf 33539064504365)) (node (lf 876647) (lf 7231925398996240449556) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 12550627475) (lf 119857237147676) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 122610043371608) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177963) (lf 846774592655032370) (lf 16175177963) (lf 16175177963)) (lf 3260781)) (node (node (lf 1035927981531652258) (lf 8265006131814288850990) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 122609103241290) (lf 1728595) (lf 1728595)) (lf 16980549861) (lf 1008900885470511148))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 8929061901273685835922) (lf 138552693194836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694811) (lf 127555966402620) (lf 67626072694811) (lf 67626072694811)) (lf 2105535)) (node (node (lf 10134659219) (lf 13825064984) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187741) (lf 12348809228) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 846758099980615700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425)) (node (node (lf 103364831715482) (lf 9298239962830412316700) (lf 103364831715482) (lf 103364831715482)) (node (lf 12175328519691862294538) (lf 97862910967858) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 936856486981271620) (lf 16175194347) (lf 16175194347)) (lf 3375485)) (node (node (lf 8633859947400709554314) (lf 12885426228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 122609640112210) (lf 1744981) (lf 1744981)) (lf 16577896665) (lf 123156241842228))) (node (node (node (lf 79174032212100) (lf 131951059927056) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669479) (lf 8855419053356566134862) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 93469628776460) (lf 51133398294557) (lf 51133398294557)) (lf 2105597)) (node (node (lf 117108525670547) (lf 1080987063388209176) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 15571083276) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 9002983966861419020308) (lf 16040927463) (lf 16040927463)) (lf 3260747)) (node (node (lf 1826971) (lf 1080958476085526572) (lf 1826971) (lf 1826971)) (node (lf 15839346884) (lf 127558315638844) (lf 15839346884) (lf 15839346884)) (node (lf 141303419347177) (lf 972880879779774524) (lf 141303419347177) (lf 141303419347177)) (lf 1597464)) (node (node (lf 130304812884139) (lf 1008923970718318644) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327403610133) (lf 134155384815708) (lf 64327403610133) (lf 64327403610133)) (lf 1153056760913526968) (lf 1080969474624847936))) (node (node (node (lf 9887652997285959254020) (lf 981870486713761816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138001394393259) (lf 9298167937122211463254) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 891816085010481164) (lf 1827031) (lf 1827031)) (lf 3244301)) (node (node (lf 14429642887) (lf 1080949679992504348) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 1004418175557320724) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 127557308825680) (lf 16040960235) (lf 16040960235)) (lf 3440987)) (node (node (lf 10805813393) (lf 131952938975276) (lf 10805813393) (lf 10805813393)) (node (lf 53331750412305) (lf 1004417079401119814) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 972888576361168970) (lf 16443662515) (lf 16443662515)) (lf 1008895937198424092)) (node (node (lf 385069) (lf 8265096210403906191418) (lf 385069) (lf 385069)) (node (lf 972894631594852500) (lf 91269398331412) (lf 972894631594852500) (lf 972894631594852500)) (lf 16846250171) (lf 1008926176385433690)))) (node (node (node (node (lf 1597579) (lf 6420241635954756255760) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 8855446067257749012544) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 972875385174425650) (lf 48934106603545) (lf 48934106603545)) (lf 1153060609606910140)) (node (node (lf 114909770817673) (lf 116553870114840) (lf 114909770817673) (lf 114909770817673)) (node (lf 68723570860077) (lf 9127583836) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 9002812830075578630164) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 14698373275) (lf 8043708243428550230044) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 134155385225332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 7969903264829696196658) (lf 16175177957) (lf 16175177957)) (lf 3457393)) (node (node (lf 1400875) (lf 123156980039726) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 1099000918181838922) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1135041812513980628) (lf 1135001675037114412))) (node (node (node (lf 9597689991) (lf 954842291477315600) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412501) (lf 138552827412566) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 127557308579920) (lf 120410684874907) (lf 120410684874907)) (lf 2056383)) (node (node (lf 12013723795) (lf 16107044888) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021021) (lf 122608834625548) (lf 139100906021021) (lf 139100906021021)) (node (lf 893029) (lf 7969876226739257507860) (lf 893029) (lf 893029)) (lf 3547567)) (node (node (lf 778273) (lf 7084333445201925619756) (lf 778273) (lf 778273)) (node (lf 13893197963) (lf 107764488331332) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 127557308973136) (lf 16040943823) (lf 16040943823)) (lf 3359103)) (node (node (lf 368683) (lf 1135012667535654964) (lf 368683) (lf 368683)) (node (lf 48933972369429) (lf 1062972121699680338) (lf 48933972369429) (lf 48933972369429)) (lf 16577667257) (lf 954870335600754742))) (node (node (node (lf 1138699) (lf 8265096187314162008080) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 8265105231896812109908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 129753513033740) (lf 68725987057693) (lf 68725987057693)) (lf 2105585)) (node (node (lf 116558702747794) (lf 94568469331996) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564859) (lf 122606687780884) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 846770199574577194) (lf 16040911047) (lf 16040911047)) (lf 3178833)) (node (node (lf 1564815) (lf 102266124582956) (lf 1564815) (lf 1564815)) (node (lf 114912858300615) (lf 936856481008582724) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011731837160) (lf 7969903274725300846660) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 123158389325848)) (node (node (lf 129754989961386) (lf 1080987063388209204) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327135043605) (lf 1099008066416705644) (lf 64327135043605) (lf 64327135043605)) (lf 1153055660596461752) (lf 14631329882))) (node (node (node (lf 5301739535) (lf 783720896249823256) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109979) (lf 9298240000213807661152) (lf 138001260109979) (lf 138001260109979)) (node (lf 70925010313305) (lf 972880879511109644) (lf 70925010313305) (lf 70925010313305)) (lf 3424531)) (node (node (lf 10330573015638421454868) (lf 8264979100320919928860) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1630403) (lf 122605479362580) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 15570616412) (lf 16040943819) (lf 16040943819)) (lf 3342685)) (node (node (lf 15100813457) (lf 8265096202707324796972) (lf 15100813457) (lf 15100813457)) (node (lf 1513262256791076880) (lf 127558315720774) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846315699) (lf 1099005866386817104) (lf 16846315699) (lf 16846315699)) (lf 94568939159596)) (node (node (lf 532527) (lf 113262583201856) (lf 532527) (lf 532527)) (node (lf 1098997070629994644) (lf 882786899952435220) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 68727732084829) (lf 1080987068958376032))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 702640708586242064) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7583686673) (lf 131954281152576) (lf 7583686673) (lf 7583686673)) (node (lf 135804250415315) (lf 97867676057650) (lf 135804250415315) (lf 135804250415315)) (lf 114852675792889672121417788)) (node (node (lf 13892722831) (lf 963864884028997656) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150619963546) (lf 81372988039188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622460577) (lf 1062968266563715084) (lf 123709622460577) (lf 123709622460577)) (lf 3424537)) (node (node (lf 3959660571) (lf 8043645193033766928412) (lf 3959660571) (lf 3959660571)) (node (lf 1459212463387459588) (lf 1099000914557960212) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941613) (lf 972870984175124522) (lf 1941613) (lf 1941613)) (lf 3473761)) (node (node (lf 434221) (lf 8265123224305089069100) (lf 434221) (lf 434221)) (node (lf 123709085573265) (lf 936859779543466058) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936101522781798484) (lf 1098997064119582808) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878304193461829676))) (node (node (node (lf 1409392645) (lf 94567664025616) (lf 1409392645) (lf 1409392645)) (node (lf 133603213631667) (lf 119860592590926) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564384981) (lf 118759604944984) (lf 14564384981) (lf 14564384981)) (lf 1007727)) (node (node (lf 114359947894920) (lf 981886979388424216) (lf 114359947894920) (lf 114359947894920)) (node (lf 68723839311917) (lf 129751499767903) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892547) (lf 127555698065428) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 51131384569877) (lf 9298113862040845713436) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035941177349128326) (lf 127558315491370) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104127590573) (lf 972875382221635634) (lf 139104127590573) (lf 139104127590573)) (lf 3277173)) (node (node (lf 129204361732267) (lf 8855392014166615818286) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361361107) (lf 114355585384528) (lf 133605361361107) (lf 133605361361107)) (lf 2023607) (lf 963877534318641198))) (node (node (node (lf 13355835527) (lf 8265006115321614434320) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 15570370652) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1958079)) (node (node (lf 1220629) (lf 1080980466318344216) (lf 1220629) (lf 1220629)) (node (lf 864795044787617948) (lf 115455096930316) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443580645) (lf 7969930269934786052116) (lf 16443580645) (lf 16443580645)) (lf 3293509)) (node (node (lf 1319063) (lf 8855220876281263800364) (lf 1319063) (lf 1319063)) (node (lf 15906513099) (lf 122609640865874) (lf 15906513099) (lf 15906513099)) (node (lf 8855513644349823500462) (lf 129757942841452) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 837759150552727568)) (node (node (lf 499757) (lf 15033172020) (lf 499757) (lf 499757)) (node (lf 46734814781461) (lf 127558315868248) (lf 46734814781461) (lf 46734814781461)) (lf 16443580601) (lf 1008908582051905594))) (node (node (node (lf 13624270987) (lf 8855446040869469945872) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 9298140914424935563348) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 127554757672972) (lf 1826911) (lf 1826911)) (lf 17248821441)) (node (node (lf 3691192343) (lf 9297933718055750565916) (lf 3691192343) (lf 3691192343)) (node (lf 106115557171361) (lf 882786897200971796) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266164902) (lf 15570763942) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227987)) (node (node (lf 4362346525) (lf 8855301941074556616748) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125297862) (lf 122608700588100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 1044950575424880708) (lf 1990771) (lf 1990771)) (lf 878296495806578716)) (node (node (lf 131403384971407) (lf 105565599039546) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 12349145100) (lf 117112149942421) (lf 117112149942421)) (lf 16980599027) (lf 1008919577168183374)))) (node (node (node (node (lf 1335429) (lf 1080943082922508304) (lf 1335429) (lf 1335429)) (node (lf 4362444817) (lf 8265096213702441074752) (lf 4362444817) (lf 4362444817)) (node (lf 9076798002144061571270) (lf 118758396985432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105067180221)) (node (node (lf 13892706439) (lf 1135001672419213336) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026797) (lf 14966784136) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564843680) (lf 1098969578476568596) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3522845)) (node (node (lf 10537361547) (lf 113260167282716) (lf 10537361547) (lf 10537361547)) (node (lf 15369674949) (lf 122608701194308) (lf 15369674949) (lf 15369674949)) (node (lf 13429788191944845590572) (lf 127555698311218) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178861)) (node (node (lf 127005338427527) (lf 11677368366) (lf 127005338427527) (lf 127005338427527)) (node (lf 16174948497) (lf 972888576562495562) (lf 16174948497) (lf 16174948497)) (lf 16980549875) (lf 954870334929666092))) (node (node (node (lf 4630683653) (lf 8855211853688846254096) (lf 4630683653) (lf 4630683653)) (node (lf 1089973376620322978) (lf 119860995244116) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 134152767733876) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 5570256915) (lf 981890277923356696) (lf 5570256915) (lf 5570256915)) (node (lf 68723570810909) (lf 81370235961356) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 7674692292762348781588) (lf 1925283) (lf 1925283)) (lf 3506491)) (node (node (lf 103914654638229) (lf 9298140883638609985564) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175328519692063694914) (lf 936846585403932722) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 1099005864373551154) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 129205167055019) (lf 954863182198259764) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 1099000918584492112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781943) (lf 1335348))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957911) (lf 8043744299713359953998) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 846758097832804364) (lf 68725987057755) (lf 68725987057755)) (lf 8657969249)) (node (node (lf 46732801187861) (lf 1135024762163740696) (lf 46732801187861) (lf 46732801187861)) (node (lf 1135011022429847708) (lf 6376095756) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443547845) (lf 9002956945263654748180) (lf 16443547845) (lf 16443547845)) (lf 3162443)) (node (node (lf 1269911) (lf 954857684640104492) (lf 1269911) (lf 1269911)) (node (lf 13960298692) (lf 909830485197799484) (lf 13960298692) (lf 13960298692)) (node (lf 132507192107241) (lf 9002893916859104002108) (lf 132507192107241) (lf 132507192107241)) (lf 1134996725959720976)) (node (node (lf 7315234829) (lf 1008922871206674484) (lf 7315234829) (lf 7315234829)) (node (lf 51133264076821) (lf 15571083356) (lf 51133264076821) (lf 51133264076821)) (lf 17248755897) (lf 1135014320964337722))) (node (node (node (lf 9887580933094851559428) (lf 864776894657298456) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399648923) (lf 8265123247394833252438) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 114361557975052) (lf 778319) (lf 778319)) (lf 3227907)) (node (node (lf 12282159251) (lf 837755296490618908) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151776) (lf 1004413777510744084) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742795) (lf 127556503519300) (lf 7315742795) (lf 7315742795)) (lf 3424599)) (node (node (lf 6509830169) (lf 117659287601196) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092016033906830) (lf 1098986069003329604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 127556502913092) (lf 16577896691) (lf 16577896691)) (lf 954870333855924252)) (node (node (lf 1071961176664260750) (lf 119859250413626) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 15570370572) (lf 134704738771093) (lf 134704738771093)) (lf 16846315739) (lf 1008923975214694486)))) (node (node (node (node (lf 1335431) (lf 7822122127965194256400) (lf 1335431) (lf 1335431)) (node (lf 925761) (lf 8855401031261475225664) (lf 925761) (lf 925761)) (node (lf 9076798001593970114710) (lf 101167016247346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527037)) (node (node (lf 2214731789) (lf 102258474123288) (lf 2214731789) (lf 2214731789)) (node (lf 33539064504349) (lf 122609103601738) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 7674647256766074994708) (lf 942187) (lf 942187)) (lf 3227941)) (node (node (lf 14698111123) (lf 123155772080156) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 14966636636) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484331) (lf 9002857882564526833714) (lf 16980484331) (lf 16980484331)) (lf 3309933)) (node (node (lf 1035923583015338118) (lf 8855301942174068244526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618231379) (lf 127556905590858) (lf 50033618231379) (lf 50033618231379)) (lf 16980549845) (lf 1008913530458210348))) (node (node (node (lf 13221666949) (lf 8264925050528321617936) (lf 13221666949) (lf 13221666949)) (node (lf 4094074931) (lf 119861129461846) (lf 4094074931) (lf 4094074931)) (node (lf 104576584825608357357961242) (lf 945863683014803524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056439)) (node (node (lf 10403094675) (lf 14227767320) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 14966784012) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 1044938477575569428) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 103364630364308) (lf 783720896652492844) (lf 103364630364308) (lf 103364630364308)) (node (lf 99740291233317385788735498) (lf 122607492628530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 945863686236028996) (lf 16175194343) (lf 16175194343)) (lf 3391869)) (node (node (lf 8633913990596238000266) (lf 954868679756480564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133264076883) (lf 127557442461778) (lf 51133264076883) (lf 51133264076883)) (lf 16577896633) (lf 131952334995508))) (node (node (node (lf 9195012228) (lf 138548129792016) (lf 9195012228) (lf 9195012228)) (node (lf 100617327796375) (lf 9298140911126400680014) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 103365233573900) (lf 68725718605853) (lf 68725718605853)) (lf 17249050865)) (node (node (lf 117108525670533) (lf 1135030259721961496) (lf 117108525670533) (lf 117108525670533)) (node (lf 516151) (lf 129749620613132) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 127553281687572) (lf 16577798375) (lf 16577798375)) (lf 3342667)) (node (node (lf 1237135) (lf 1135001672419278892) (lf 1237135) (lf 1237135)) (node (lf 15839396036) (lf 891820484734795844) (lf 15839396036) (lf 15839396036)) (node (lf 132507057856721) (lf 8707836083671761879100) (lf 132507057856721) (lf 132507057856721)) (lf 116561319460888)) (node (node (lf 12617883818) (lf 1080981565829988404) (lf 12617883818) (lf 12617883818)) (node (lf 64327672045637) (lf 129757942218847) (lf 64327672045637) (lf 64327672045637)) (lf 1153056760913395896) (lf 13826023502))) (node (node (node (lf 9887652997286160605188) (lf 1008892084880637976) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 138001394393243) (lf 8855446081551400173658) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827023) (lf 909830483788398604) (lf 1827023) (lf 1827023)) (lf 3260685)) (node (node (lf 14429905047) (lf 1134992876326256668) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 972858889748545556) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 118758396624984) (lf 16846266603) (lf 16846266603)) (lf 3178845)) (node (node (lf 12953329821) (lf 138550008840236) (lf 12953329821) (lf 12953329821)) (node (lf 62127843434513) (lf 1004418178912763974) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 1044953874362466378) (lf 16577880275) (lf 16577880275)) (lf 1008913529384468508)) (node (node (lf 4362461229) (lf 8855446063959214129210) (lf 4362461229) (lf 4362461229)) (node (lf 1098997070630109332) (lf 801722106659618836) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16846119099) (lf 1080983768276009050)))) (node (node (node (node (lf 1335443) (lf 774698304234946576) (lf 1335443) (lf 1335443)) (node (lf 32439284441139) (lf 9298167925027583557696) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348761) (lf 127555295313970) (lf 53332287348761) (lf 53332287348761)) (lf 1139548161054703804)) (node (node (lf 87970662170760) (lf 119852807651352) (lf 87970662170760) (lf 87970662170760)) (node (lf 68723570860061) (lf 14966390876) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 846777894948012052) (lf 1876163) (lf 1876163)) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 8265069172313467502620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 882798991828877354) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507057823917) (lf 7969930286427460468786) (lf 132507057823917) (lf 132507057823917)) (lf 3482023)) (node (node (lf 32438747504683) (lf 131953073193006) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 945870277333106768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7986667575) (lf 1135014320024813612))) (node (node (node (lf 10134560903) (lf 963849490866274320) (lf 10134560903) (lf 10134560903)) (node (lf 4094074901) (lf 123159932829786) (lf 4094074901) (lf 4094074901)) (node (lf 138003407855771) (lf 1098992667415445584) (lf 138003407855771) (lf 138003407855771)) (lf 2023663)) (node (node (lf 14161207443) (lf 16912449560) (lf 14161207443) (lf 14161207443)) (node (lf 106115557073053) (lf 111057050353676) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564549) (lf 882786896999645204) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 221207) (lf 95669054717996) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 122608701341764) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 1098992670636671056) (lf 16040943791) (lf 16040943791)) (lf 3383707)) (node (node (lf 4094009387) (lf 13825065012) (lf 4094009387) (lf 4094009387)) (node (lf 51132995625029) (lf 1099000918718709842) (lf 51132995625029) (lf 51132995625029)) (lf 17248985321) (lf 1080963977066709046))) (node (node (node (lf 2885787659) (lf 9298113855443775946768) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 8855401042256591503444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 101166478606348) (lf 68725718556701) (lf 68725718556701)) (lf 2105569)) (node (node (lf 116558232961156) (lf 7822194192156302082076) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564855) (lf 1004400583371014164) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 936842192122150954) (lf 16040911015) (lf 16040911015)) (lf 3211601)) (node (node (lf 1826959) (lf 105564659515436) (lf 1826959) (lf 1826959)) (node (lf 131405666967755) (lf 945863680263340100) (lf 131405666967755) (lf 131405666967755)) (node (lf 1085498367919587536) (lf 7969930296323065118788) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 131952334995480)) (node (node (lf 15839232173) (lf 1135039055815114804) (lf 15839232173) (lf 15839232173)) (node (lf 119311307530437) (lf 81372987424780) (lf 119311307530437) (lf 119311307530437)) (lf 2056315) (lf 15033720928))) (node (node (node (lf 5301985295) (lf 94561490010136) (lf 5301985295) (lf 5301985295)) (node (lf 138001260044443) (lf 105013293342740) (lf 138001260044443) (lf 138001260044443)) (node (lf 106389051217826615441096736) (lf 127555965779980) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3293461)) (node (node (lf 1261056275853262868) (lf 8855274910680699322396) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1663171) (lf 127553281712148) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 129757942693996) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 15101075617) (lf 8855392013067104190508) (lf 15101075617) (lf 15101075617)) (node (lf 1513271052884099088) (lf 1062958370959122502) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16309182643) (lf 972892974407680082) (lf 16309182643) (lf 16309182643)) (lf 107213926858796)) (node (node (lf 385041) (lf 116561118134336) (lf 385041) (lf 385041)) (node (lf 1761367) (lf 945837294735736852) (lf 1761367) (lf 1761367)) (lf 68727329366109) (lf 1135030262339436640))))))
set_option maxRecDepth 524288 in
private def p23682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41c09587370bc61814380873f0d5208f41344e8786860d741ab426985aa09a2135c2d504d510de2358436880711b4201433185ee0cc219ac2f706690cbe17b832e873f0be41cf448188d2120223fc46908fd36361e98d8c9ccb05cc7324e5785ba395a18ac2fb06290bc60bf82f09c8306047204e3985ba38e2724c3011c9137e62728df89c3313cc70c4e8582f638326fec57f1bf9371e1798dc69ba712f46e94e8382f212326e1c1851b85379616a8de49bd711cc6f540e385c2038a740c4c91b5907b617081ec83e70b840f9436f88ee0dba0d8c183036106d60c181b48367060c0d9444388e6110a1a1c2ff06850da623b836886cf11dc1b3436d88ee0db212dc2df04b5097e16f825e84c30b7c13043ab86020eaa144c2dd05110a0e16e828285030b741404199830206620cac1810329066e0c0819a836f060c0db422d830a08b2118c18504610ece18083b2875b0c041d641938302064a194c2fd0651105e23a8416882b11d420a441388ea104a12ec2df04b9366616e8d98846b061411a422f830a08ba119c185046506e60c181b886570bf4195432785fa0c9a191c2fd06450c9617e832487630c041d8440f88ea103a208c47508210bb616d82ec9b3714e46cd444b88e6112a223c473088d11162398444889311cc224448b88e2122a244c4710911123e238848e9cd70bf47354e3f860238fa714c1831c51382e0bb8e0a9b7b11d46de4ddf830a377a6e5c2df1b9514360c0850c9cff14ec2b14e7d81fa39ee38286878e5e1a1a0f7c1930332137c0f74e798176038273bc15f0c911a9e39786a69ceb14ec2ae4e738b120c2c36387289ce305dc1774e6f8cfe1ca2736c4e309b617520f4c64903d20582735c04d09ca0caa734c08d0112008a185c2f30615399e2538019032d399623486530901398e105820d1091398673083bb07aa0f4465d4e619cc20f241e28cbc9cc3332c1ee8d62875f0c041d74e5f85c202140714e5d879235926b3c3dd0792359a72dc1690e1a04ac347c6bd0d1d396608585e5072e10da72bc5ed050512162348484862b00d418a4c338a6e14d425a4c0188d205a422d848097bf30cc600812702522f7a600cc0102462fb2619cbfb17d204946194e558082394e01980509ca3330c6b683bd1ad1393e66c8d71078e360a726c62f0c6e18621d7c57f018a0eba142c2dd0509392e02080509c9302ec1d84e47802200640284e459c7a3902721c01500a1390602081989c7f11cc23a83aa9c7b138c26f86489c770c0405d83ae9c7317b41424e3786020eba71ac03300ad38ce12f80f300ad38c617e84d9064d38be0c084db032938b60ba82bd1c550a1e16e82869c57044409a4e298a0a01ac0db4e2782ea028a0f8c2e103e10bae16d817705d538960f68e238a8614fc25a430785e60c1a710c05f03410bc633382f086bf0d0c1af83569c3f18dc31685da9c3b0b742b885750511386e015830c9c33018c0d0430d89760c32363c6ff0d8d19fe37f867e8d031acc3404e17894612942fc4e15893612742fc4d9d89ca3672709c4c509b617a2708c667071a123a707c66702fe0bba706c0850145382e1618e098cb60bba703c64d05c938160bd82ee9c070bcc25d83089c0317a432a86489bff0bf423b8475065512463338490814f16ec2e686488143029c0a480a0892311c40bf84909bfb03141d9424b85ae092a6fdc2fd008e02441954df9849a3672114c0231b4608a412e4df78e721a2a2f4c5e90bce12d26fac17b010a02920cbc181032d36760c08d9c9be70b6c330826305e137c616d82f09bdf17ac30e4ded82f6029a1b5c47701220daa6f5c5ef074e111a6f4c0850141379e35d87098e161c226f2c5e5021609a26f1c2dd0bea14d4324448d88e212326f0c47305ba17dc3244ddf8afe03141184ddd810a04e60bd809e826f04dc0a281389bb708f41ee80ab01a1177629d85608bb3177431785d89bb317ac30c4dd782420362287c5ff0a1d37562ff83db0b15374e01481d30311374613981609b9f0c242878dcd8d861c4e39687128ce319c4393858a9b9716c407b825c8d9f1b3c39886be9b93004c00580529b8f12fc01783dd061937162aa854f0c91370e2be85f7046537061e480ad01a136fe2608243031136f62d880f7082536ee2d985bf0c9136e609280769b6f0e0c6dac5390ac1038e29d81f081bb038c00680dc80b7072c0e48bf080b3016c00480589b6711c424845118b72172c324450d89b6094c024819889271444249850c8acb02d406c455f8abe18c42b240b789de143a05ac0b7016a05821b5c54506d536c617081ee8c4311dc2a2836e8c3f187c31686209b2b06146ca46e988ee0daa365c7310d9d19ae33586ca8d3f1cc434f46cd8ce21ba2336c66d0d991b4e369872d0dcd36be28786cf0e621c3a0f5c2e103d536b61f68dab85f60c526d4c0bb07c603826d3c1750265369607880f50045368e07980ef00450bbe16d82ee9b4317ac08984469b3f158426285629b3b01340cc4d9b88e60e0c19c836a9b330ad40bb82ee9b2f072c0e481bd18d1351e2a58d469b2b02e42ba82309a6704440878d329b2705240a881349b23060425282270335363e636823b1905344631a862d02220a12685cd111a1534ce05c8023096208ca688c241046e3442685cd0b047634ca6c6c3b9079633326c5c17305c9) (q (ReplayFast.packedGroup 6 0x3e4637885869f1f15cc05d83e91c6d3e36004801501bd3e2e117822d094a00540cd4f8980be01c27c3c2dd05c23e16282806b03713e0e27983329f031394026819a9eff010c1944f7d80c613cc19a4f7b80c201d27bcc0c50afe08d2740c0371d013db67b680709eef0b741708ec49eeb0e3c0514f738aea08ba4d9c29113653dc602f80749edf006c06f4f6d8cea1a5a774c0371dd123de2648daa91df23c4477829311ed3dae2028e3a9ed3263c10289c89ecf02ec06f4f659142227c22788a49ec7133c1f583149dd3133c77446998312162437886989ec300dc6d54f5f899e0c527aec4c906293d6e2b98e489eb30b7c16d82649eaf18d416f864305b609942ea4b0b85be0b6c1328b0a9eab0b7c1708f538082064a39fc3890e7d3d4616a85e30c5526c67a889b5052626c27a8c2990546279a515ca2b1097212c514837710a5212e1bc8373109528ae42a8a2b06ea290a7a7c183030207b276cc57d1db134fe65182431a7d3be60118e691df10e460be83910cc636ca299c07f0a653d360ba81349e9704742fb84469e9319542cb85d69e8f020404180229e8b197c7414f438cb2123a7a0c1070bc609a279fc5af04c13cf632f848c9e770afc17746ad8d4e1ab26dccdb90c113ce63308df098e7115c22a8a6a98a70dcc48c48e7839231ca093c1270252314a470c8e11312114447348e1889e11744704c87839607246434f3781ee105a080c16f020121ee227887a818717846df40bf818602fc0b04f35806a015a799c3a1081d30063278c009e63002c00980569e5f05b4796c2a30d793cae16e811102c13ca631685f10bea367c25a4f279d6e04340114f258a8a02441b6424b81da092a791c12f016909ae13586ab8d561ada790c4fb03693c7e162852b03bd38ae0bc8e2a9e3b02340c581f09e370e8420940fb82861a1c07d4f119e22045c1164f058a8a3c1278cc15704c13c466ef8f11045d3c5e28181b69e2b03240b2812a8d5f1abc0954f138466370c2bf84469e2315f4223410d821a03540994de5843e3792787c0b904593c3607b84149e170ecc1fd4dbf8c9636fa784ce6903e10cfe19f83a10c6e111a783c30105fe1112782c09103e1092e2cf824a867f0e842228413067e36921b5c36b1c52381a781c01501b13bfe19c8efe9e0316140678cd89dff18b43188efd88923bee0a886e88d5f1a34357468f8d1e1812345c45d0d153be60d28db09def05442244ef589ca01341944ec985663b22779c2b305dd381e0488e069de301c4777c67b0d913bb60198d3300453bae6ac8cb307ba352a749cdb9090139ee2f58e92980305a421080cb1cf63002774c3f11b553b9e333817f091d3b9634686ba9dc73ac41854ecd8cb23a6a764cecd03460bbc0a281491d913b863328e049d8f041c763410f821a043c0114ec7853e3b1a704c17b1c113b7e08981349dbb121473dce7b02053b6e2d486488a6714cc1ad4ed98af2192276bc66505dd3b5635d870909093b2e0888eca9da7010c0294ed18a0606e2767c45d0c96120a766c1a30c5a18c414381510e753b2e0d18ec98e7618e41434ec78bc609aa762c4fb03653b0e2678daa9d8307246314ebf8cc63a6a75ec6650ac5181e3038ebb8df21ada75cc1131d2504062428e7b02013ade06b81329d6b19647124eb383d607c429f81b69d631a743644eaf85ca1a240804ead9b46097a755c5f708953aa6291855e9d4f198c712422b8be2045411582889d4b021439dc1a31b611a3e347873a9a13042c2f2826a98cb31940e98d089d4706e40ed4ea1810a389a74fc041032d36fe6df84829d3b136c0cb4e9b82f2123a74cc11308913a5e1d084429d2b141c1ab4e9386721122748c08701453a3e19c8e8d823a17dc2244e8b819604aa744c63f0829398e0428db08b3714942cd86189cb302147084e519bce120a722c52b06ad38ce2f584489c4b05f41c6848e8d131a2435d4e13810a068c708c53b1b61381e2a28db09bb7136c7204dd5871a36ca6e7c6cd0d8910de2f084369b7f181c6dcc6f90e050bc616d82f09b1705dc6f84d33807a00fc0b0473f8a720db2386c53b03d91ac6358870c8e7b031439cc57f04651cde004801501c107a617081e886bf0bfc1af422985be08a2399c2f31b9d07be0c081ee8e630b7c719472f85c23892396c1811c891c9e7308e508e3f009c6dc471d89723752287c4b90a1d1c6e0c28d328e170824731470188d6396237fc4711c211b6e0c08e128d7b0b4c703430d85e60c3219bc02d1b7d00be0178dda85ef0bdc19b448388d2120a18cc2f506310cce17b833284930b5c124439b85a6362a172c2d305c90c261798308860b0bcc182431b85ea0c6a18ec2f506390be617c839a873b0be41ce443988d610e21adc46f06b51ac635e86b08d1b1c2c34646b38e161b6a344c70b0d111a76359869c8cf71acc33d46e38dfe1b8a33cc6ff0cf11bee38f871c81671cbc05946a38e5e1a8a377c72f0ddd1be639c87368de71ce437946ab8e721aaa315c73f0c5519be39f866e8dd71cfc37546a98e7e1aa2352c73f0d491bc638d87268dcb1c6c37d46e18e361bc236fc72d0df11a4e39686e08ceb1cb433a46918e661b7a334c7310cd119f639886e48c571cf431541438d26050a337c691028502ce33e80b2800f19bc00346698cd2001a345c16908d2120c38187390d16) (ReplayFast.packedGroup 6 0x4940e08f70914b1b1418348a18472034244fc60100de0f945dc83eb178e0fc45808aa5112e2df42008bcf08ea05340aa8ad50266049448946018c022dac0378f5f154918060378fcf177218041df8bce91130c5c5cc4601800e11c423a842d145a28c420f8bc681a715a44528dc080df01bc5b58bdb0c6619042e98ad508e211d40a6815508e610b41ef83ed179e2ee45808133024a034c5cc84311229034e2388475085a0fb458083df1772034c5e745fd88e611dc1ac84311239034e18b8349164e2f640e284f11f2101be5ed806f076a034a037c03117b617f42b4806f097e0c2c36286f10d9219ec2c38bcf08e611dc21884570bfe2e645ec831709f20d0c5938ad500ba070403a45fd97b612fc18586c50de211d42398bb9060237f459c856b04761622037cbdb097e0c2c36286f108ea11cc0378bb9060237f459c856b111209a4580823d0b1109a61f18fcc80df01bc5e740af81d205bc20f864b00fb39f4240406f97b612fc18586bf0cfa15a41cf80ad015e001400382f901d21b1437886c90cf62a04238846708e611dc03e8a63149205bc20f858708ba03f4037868280fb2f6c1ca830307e612fc18585690d8a1bc42c48419097e0c2c35f867d0ad20e7c05680af000e0be4074856d0d8a227c2fe860104d101be3378ad500fa01ba134cb55000e11c42398a3f02de117407e86830d0e1aa435c82691e5e27bc48a82b51405227e37884bf0b0d034e1ee83c501a62c021d6c3ad1c7e003424e8daa913b133c1f58f60912f11d423b8fc88ce319c4362488f86e62992444c6330c82174a43ac3e71f9921ce1ef83148d8f071458546a388e211cc4938a6708a229aa18bc47308ee09ae0358505068509162ba823281a73f345dc4007800e034c45f4007979e11c423980d310ea05340aa8133111e2f3c238847301a621d42c6831710e60afc444864d000e09ac1458583018e2b54363844f08b20e6c46186b907d20fc43518bb916d609142b684bb00563e82363cbcf08e211cc4478507000e3f5c4688453118a0fbc1f483f1178e2ee41aa84010d8d223e5e7847108e6034c43a858d062e21cc15f888905720a2c003858311761934227839b114e1adc2f186f90c05222623884731162113c4574873979e11c423980d310ea21b60a6815502691ca675d86028b1b072456a400795aa07245e780d304d62f6c394858d1602001c11d8b3908e211cc43a8b49062e0ae47878761849a2c6218bc47108e62224227888a800f16345808bcf08e211cc069887515aa09ac5ed81211fae11dc46987611182235c22688c901aa08ec0148b390e722ee41cc8431173221b411984a509560d0c02e801300d637fc5938b7d03823dc418b800690db2f3c069826b17b608ec59c847108e621d43948ad5057209b444781c1164d1ca65e780d304d62f6c1208b548b1b2f3c0698bdb048609ae23884731ec9034e5e7826b1602034c44e823916721ce45dc83c31cde21b41628fe30b2e034e436812104d62c0401685fb179e2f6c26083db0486034c33f87290b1921b61358b01179e11c4239887317b6090c450889f08a221b2439c26b16022f3c44e823916721ce45dc83c30b2e11c423988728e7311d42398fca8d8f2df423a847308ee0c8c19284a300260d0a135cad50d8e09ac5e784710e72225c22881c91115225e23981c911111ce60e4886a8d8f09ac06e863b0c66165c295861884d71b1c59c8e6f15aa0b1416182bd05162f3c238847304d608ec5ed86170e722f640e9888b089a2222135c47108e6228444f8897113221fc08585e50ca605cc0e0826b05c91ce656a82c50c2e2f640e9859711091b1e7378ad5057a17ec5e786330c8202e411987390ace15d45dc8bdb0782130401485d30b0e1ca4363830b16d63f9601b83ed01bd3f8e0c388849cdf05340aa81351cde18ec319861b0b2e0372737c63b0c66186c44e8b55047e2c02452ce6f0b1521d643a88a511a2117446948a588a2115c46b4873918623142288872913b2f3c23884731142227c227844d114a165c44e4fe18a420e4a7efcdf114293f7623a8473089e116452d4fdb88ea11cc530844d14e13f66238847708ea213c51c8375144919d67778fb4800f19d40034fd788ea22e2796c1730ca6178422782a31e5a3aec3024fd58082015a7e9c0bb07653f4612682649f9b11d42398fcc9f9f15cc71f4fcd81760eb27e5c3011bf93f2602183248c13192c3044fc78cb23a0a75fc9271243113c4904dcd89de12ec6e64c5387163afa43dcc53121d21d643a887b10ed3f161f283149f8719742ed4fc18cbe38927dfc4db1f513ef60e98336982b070460a4bf78476090c5fb4f919f22143a7ddc5ff0b0d3e462ff84b9079215a47c887149f7309040e881889f6f17ac2214fb580c201c27d9c5cf0c913ec67d68faf8cba19227d6c5a508593eae13682328667018427783329c4313c40e28e209f5309340cc4fa7849a08c27d2c5b11e6d3e8e01881889b5f01842778daf066538ae15e8e2a9f43373c1854f9f80620c1a7cec1cb031115b6058856d073d3e6e265859c9dc73b8c0c44f998de21c527cac431073d142e278850a9b9b0c2c6e6850a961713c42874aa196163d547ca8aa0932f07e410789969f2f081c10d89909f2b0b7c58582e11c5d18d631a86430bad3e4e0ef81d709f606e27b4cf691369))) (q (ReplayFast.packedGroup 6 0x98c4ac4d2999a608e46944ee381823b8a81bc16705521af281ac13f20273fbc4ba50098de61ada268c5d109a12fde5fb8c05047230827f5c6311c49317609d813f8396365c0e48feb18b904ee4ba8103841a404a07fc103027603fa095c13f02553fd671483549fdb090c7f6484392aa082c4214fed87ba2f6a03bc20d00ed251e41c9009105e07fc4a34d238e16348c7f6882e8d17192c3454e65a04e01347fa4e0d893612647068e6490932124108821303f620ca6a3cd471a7940ce0248198a063126c24c8e851ccb39940514eaf82da3aba817c03f082d030e0b780c29073083441c501b810a0b9c7ea901a932f08344cb502d841a07d44cf502b9bba40661069018947728ec521841f117940a608e8288a04f01340cb50198412281a808c049203107ae0a8901103d5409608e8113059d20e610581f510713b8e13782329d6727744988a691e0229f24cbca0703ee267a424c997109207dc41c440b9d66102c771501d84162152771c5450c8e19141958dfb00264072759c5451dc5102e2a286470c8a102c26e8013011a3aca660ccc11992336a811cf31036913462e484d0a04314340b0501f808200fc130482b843220aa80ec04b1d673acc6e881ea9dc713741918013011a3b8c759827303d5406e02b86470c8a004c6999015a02a1c1a80cc2530331405e0b98ed4a02b09cc75950138432209a6eac17d1ba9404613980691d65403e13981b69103085c4405009a012209a73ece7d090901ce039900d82ae027a732c0870a8d379e7328de707353b563298ed50735402e0bd8df0a013081c49f5007927e08144af5005a00a081c1028824a00b24f410d881c9023033446f407784322042039c49b0932191c7fc809f136e02142a3400180ee00040395003808638c2691cd23042e2092800c0851f51017602e80708e0f02140f546fb8e0e1bec2a64ffd8c623ff27ffc203128d3ff631f85d49ff725344af82a312ed3fe60a28151013d3fde05e82309feb151426e4ff386c213727f5c49b09323faa7f8c0d1000a01d27d4c175013d2c661268b191f513fbe10b895e9fdb08544b34feb83ca065c00981b49fd318e4318861c9fcf08044ba4f3d88563cf277ccf4f1df13b760b78edc9e5318e4794435f89fa0d7a114c4b104513eee25c8fba8187113c0614f0188be3c02748c38f1d211a2e14c868a8e5b3d543964fab83fe3eaa79bc4d51e6d2f6e2618bda96d70f0c5b54fdd80560c2a7edcfdd1fb512ee25d80b698e711446394ecb85723b2a552c4c315493f163328df087c316c41f04f6b899e3f127a0c29f1e813b7e1f18f6a9d9f05e476f4e1b82d23b3a179c2f31c351bfe0bd86fe8737194c1cd4e3f870238fa7adc3e91eb53f8e2158f448e7f021c39f4da188e636827ebc14502a2028a7e9c1fd03ea1e227d5c1f50e89034e1e480d29f4700cc06f4f0d8b623c327d0c4d509ae192279dc1771e753e561d08f9090a328fc4288375144d3e460898446864b012c1924f71829e051c0994f6589fa0d0a79bc4f5098a12d226ec4dd064d3b8e323863f08ea03d420a8ebf808e0582426c80b0842213251aca45146a108445f4c3b987602645f54d2f82ea020c0b04d238436257a664c3d707ba335a64bcc970472090c6914c97999208ec64b4c9b9d7e34bc1218c9a9d7f08ec11c8cda9d773b6411949b788ee021c0b0490582da03f23adc18105fa13942f443e19e6e03dc1f084148eb31d643ad84b491e31b7c37348ab8842116c668489991e222644db80c91155226606780cb113123c643788f1019a2412739c39708aa3332737c2c11c1139ae29e84b49c7f0ce46ffceff091e05140a484491bfb18e43744dc182fe199c2464bdb80623b8a5ecc6310c7218625e7c6550ba52f1e1c28087177305ec0514b9b8c8a18cc1c785609733057c0a68f7481a700b412180d2844715ac1114b7d88e211cc51f891508ba29025b5c0ad1f292d562b983b2945b28b420f8a3096933afc4914b3986b210c45134b2988ea11cc2188a36964f006c1a14b19802a08c2585c0311ce52a4e23a8477152639ac5444a579492116452b4b0180823cd256ac24d045d2a96018830895032acc18b8ac094f703f4344c68905c9249e5cd84311779235e49a8a7b08a229f2469c1d303822ca2462c0b901b1230627d81b6915f3bbc18443ad88ea11cc1ef83ac914f0fcc06f489f80663f52444c47508e63f4a3b0c4fb0a5918062388a308b1b10c42b641c58aea01be05c8232800f16340e2889f16d62b540158601076a01bc261800716020fa45dc830b0d7e19f42b68b391b2a1d845a440079112227c5b584c315aa00ac30083b5000e03247714889913e2dac2618ad5005618041da830b115e2f3c580889f16d62b5401586c90cf6229c03a8b2700c22222457c1c5113e2dac56a802b0c020ed4037800707d20fbc5dc8bcf178e0c1c35f86c90d8a19f433d86e500ea118c002841f073907160e28bce9143130c7d147338aea3eaa0e2c89f16d62b540158601076a071418386c90d0201bc23a847308622ee41808dfd07d22ce458080ab024a22820e2cb99179e2b5418b8b2700be227c5b5802b0c020ed418386c90cf6229c58088af17b212ec0e284f100ea115c39948af95aa0c5c593805f113e2dac015847308ee13e40e0834300ea002c00d8dd6914f2b5444f8b6b0056) (q (ReplayFast.packedGroup 6 0x41ba4a0c8b102ca242249ec18303b5239e50288e7148524de5078a1f13763c0448448e7840a2672434c6470c8a07940f390448207040c80e44338c8e191421989991ba1210e060826f04591d4602383268e0b0e3405046d989fe06d2352c09f010a401a341c06902c10ac615582b1137919be0a3906a8a5f19bc341447f87163b9a219c4ff0365102e01f80f886b70e9c7a542d786e622d20a1c1cb11cd04ee106884280ef01dc20541058c7e03dc0828fa505fa388c0c0818504c1041629f85430c7e0c043a88e230302098207fc20d10d101fe210888280fb414c706807d00fe25cc076c42b072101fe4418e0d027618c4076813b127a01f4706826300fe414c4b9896d129a25641c880cd01fd01fe82985370a6a01cc753821c80fb383403e8883027618c403f80eda01624f203fc13b127a18fc03990530a6a14e429b80ed04c601fa076c419083e1e2c7f7896e80ff414c770828b02f614dc29a813b00e601fc1b8878b129a24fc12484b10b2241b483888dd09023aba03fc95901ce0b5c0b784690a6e14e429a852f0c7e24fc4b5824900fe16443cb896f01da1b64382814306b611fc08284331bd625c2124c78d0f1612d203ec8831c1a18c403e900b027624f203ec24900fa3832124c42112d901f609d90530a6e25040ca816f12da01f42e885c719f625644a680e7019a03f434186a50476092203ec96d071e157c49b8959129a039c290807d1d5d250609d8263127924de2af8937128224e40738521129201f6325807ca0f7185c2ce4e0d8276383283cc4d509d919be084866ea0ef129425585468257059409582e48d1b032c0b682a908be1af4095c6b90d761a1c346812aa0a7414c4ba507585421d9a839c2ff05f614841a640f384ba096c0798196a0e318e431890628903192c064845d090141be0ab80a4a0db02840518fd7021a04cc0198f46a0d7055c0515069871e02822c9c5210b25419e1d18412a0cb051417750638a42186203ec16f0842033422c807ca0a704ec829506182ea41822c9c6390c62164c30c5061810e417e1c280a2a0bb0e9c19c8442a0b713d42964f418302061412d47038c7218c430d448182ca120438287030d0e37dc095c12b01f91abe7a0829f020e1aba82bc205126d39ae2a08e6a9fdf1e5c3a984b48f2f109c3cb486b8b22175a3cbc3a30f2b104c20780f5064d1d4e18082fd081d1d460c283010afe12d2377c41f12dd1bae4b9837312d51a9e3a88753096908763ca8797096903b62cf80ed0c7218fc37786a7043904ee29d813b12e904fe025826082773fbc09d84030c6214ec2a180730c7e04fc276878d1c461bac4b9842b0b22174a375c0730276100c3c68e230a8618c42a2896b0a7625d444184ed027e402c31f864f06e6098c2c889590ba6039c20c81008807060c0c08706827f100c318813b02f60bbc80580730a7614fc2a1863f09da220c3c6878b12da253409f84b5019a098c4ac80ff20ae174c20e8573081e25ba07fc0e70c7218fc20c85c9085203fc4b786830b3e1baa408c81110fe2214067886a880704ec29d888312ea25cc4b6894d0c9e108420180cd1db941666d28414a0af18c480582630c721914621872d19f11bae35286eb0439100e1b88e84843b100c1258395043a160209dc53b027540c60fe89369fff10547ff840e933301940da496992d207d4104899892d325240fe89689d5f07d44bb4c6581d23aba299c32d0a6520ce10481f5132120960de8c6480e701cc41984eb1049406e0da8065013d396e074864b020124f64af81fd127d20ce72d838f00e5209628e855e903b24f440e820903ea20ca40ec82503fa207249ec20b042a07fc49e4e5b80e614ec72d9015841607d441a4feb81ee09827a1c38b1d2705fc7a14e0d9c1a209a72dc82700e614ec706c1ff127d20c610581f510611826749860893bf207c0ff893680e701cc4ef88bc9b7303b42014c5f88ba386c1578db893bf0834039888290d3082c434494f93be253c47a49df8192032c4e8494f819a2492408c94f1022236a4a7c0c90196253a4edce5b09052396318863f1037098c2ea440b91ca082c40d40e590ce082c4c5407380e6039480e8974827f399420540c3839206f462f40739fd603944ba904f027e276c0bd80e5018601cc1b890308187149409f40738c6205ec177828b0a0e126c24c86390c8a38342a38073010a1cb405181eb068e11240c380c293b7413c31882632015030e4ee89df0186276a072c1031fd604fc26284cb0c7e18c42e98419209e402c131817b05de191c31c864520a60214039901b0e5a002c80a903102c20dc4072820d12e6193c080505580860da2829c20d040224fa828c64f1ca1307e11d8c1e80e705ec039504fa00a413680c8974a0970514223504982ea26da823c45d0552379a802c20d1fdd3ffe07883b09ca3039c08049678892110c08b8e369093194c728839a905f2124802882f1ffe259a803c997200e25d2706c17b070a3832822c1eb02c1297e20f8a5ea08709e40b05041870e028a81fc64d1d5d1a260b680c905421a2407f503d8182058281dc205128940e608e8115076140d62ff897698bb03dc12f413f98ba40d409f897502f640c41c2817b206201cc31882ef2016126c24c8547203600cc01a838d06e2220c4b9864f20721064210896d0b320ff281cc10101ce) (ReplayFast.packedGroup 6 0x13245698029099a2f5c0e9846f08d611b4234830f06260dec0908bcd0bfe119437b86fd0cd619ec03a800100062a8c049831b1da62dea1bdc37115a62f5c237846b179a0d4c4788bb706f6243c19c891486f7049473c8afe8427084c1be8b69098a2db45b285ff08de11a42a581cb09260dea701c46b08da28da6e7c46f08da28925bfc46f08d64422109c37d04262a8c2628b7f154e00c47014b7f8d8a1b945538a9d07ae1a4a109c21306f92dbe1e886c187ae2f02349c46b08d22dba109c2130a964382109c6930d822a9487086bf0d921a743358dcf098a2dfc729821316052dfe237846d0076010c18d8b7e9b9f2a94364869d04262bfc25b80311b9e2edc0198aa50d8a1b942358469179a442c1eb8463178a04846d4510b954a1b14370846d08d20f44211421384260cda6e7c3c51b9d1a4e04984b708de11a401886930611373e1858dcf170711ac236856905f123c6235846d0ad20f045c188f105f12e0e23584690bfe0f0423046dd88d611b41e285690dba0c325b7c5ff08c11b766e782f886fb0df4555469188de11ac277832e86fb0df436e866b17061a4479a8b6e86fb11bc234837d01260162884c0610661441e0928462a20b11ac23680ad0739440e19891018d961bda87fc46f21fb11a451450fb8cc61222360c46f08d21b025c1c46f08da00ec021831b17051b0655286938d260df2348c46f08d22a9487086c10d2208641be50e188de11a487050f98cb60bb2424c4ef066905ce0b98848a1ef163c2ca8e6aa1eb0b7c2d38648a1df0e2404280e3009b013487750f389d613a425a50f18b4a175264ac24304763252877c4e5064d43b62d684149e2f09d478b50e38a76038c87181eca1d73b64117469989821a62810d02101c543a60f68db1011a0662873c0130112066407145778af615dc32450e58b5219242bd8416a1c702240db50e1954a1a4c1bd47519c6213643a8804d01c5437e26d8198a1bb136c13181988d271a4c36150db8716158a2b7c5710ade192282ec5ef20b939a606a80d71cd1436632e85dca1af168c2d084b4a1ab169421385d2a1a7198480550d188563702867c6550c3143361618ee0a1970e3c1a950c9881a012c19450c78b4a10527ffc499093a1e547ff83b1002a0c9a862c4f90685430e3338f3a93e726c44f950c19b4217ac7c786189acf3d3c0118e69008207c24d3c9a71ace330285fc00f002e01526c2c2ff05f60d525aac3fd16aa0fd24f9ca09051a27ca6bccd791b1210c46c250bd8a5a0d524d3c9a71ae542ee3c5878d004542e624c84a30a5942de02a803d00860db285ac81f04322552023c329008e1ba2859c2c50a56187a858c2bf1c0942be27b852ca15b18e4316855ca15718e43168560a15313ac27485e8a14f19742b150a589b213b249ac4f7014d23f60a7815700d90a4e1498934853f23f414f50a383ca30da850ca45140a0aa448b40d38982034a833c5a920cd3a662f58e9898bb16c462e502789ca409a19fcf07067d40be021902e9ccb137c732509f8a9e4232247c17d091d4276006801500ad421e0e69086a137135426484eca13322144be841f12f1221e20d8421110d07360e681d30386318284bc00f002e015a6e8c04309b90e1e1c38dd09353225420f89a8a12b13542a350938e4e39841e983b9199d1bee37d8a689f073e0c4cf81fd140d3e0e1008217132130de0208c369d63053c2234d4188c2336e36f86c2934f36141e38cda8e2307f410b89a689271a44388849294bf021404f4a1789be0652463c41f142d1bee37d88c7119b106c46646fb8842297a241c64f0df6120a375c6eb12e931a60e88c6897c7074c5f142d785ae22f269dc0631f0534de1de83cf1b0532a61ea83cd0776333262ac1d1037e3152650c18303b131066508ca9078a329261cc8a11d622a9261bc4df032d2ffe5ff83dd078e35025ffcd3b079234da5fecc3717fa2ffc1e28c04986f30dc1ee83c7188130de61c83c9186d42462b5858aa11f15a42c5508d89aa422e26284ec912308044485089915210844ff4c159472107445d4be383862f8a5f8cc1517e1219e2bf886693df365c03e4877880a10b2437c87710dd2506084810713dd21be4378940a10f32040e08d04a10b05cc0b688baa10733341e28cbea10310c43ee49fd940a281c1b989fc9157032c455507f86720da24fcc1a503b521de437816d02ce21da47ec9f905260aa447e49f993f20a444994e1b847632a2358ce1b0d623b1a359c2c51bdd14ce3598532a0fb0b040ef5071881203e249ec523127941ae0c181d69d17117c7454f97828e1232486c29705322432357c16501921aba483c44f120d265639e83fa90cf03141d848478ea2105a190cf97108d013e190804e908f21144ca8854906f20dc838821b108d20de41b88669f2f3e5c8355071943a080c4d54995840a20d2423c207132920de41b8205108d41be05d83f2a0d7267c1018a06a0b319bc13046af843e1aba829c38f06a10b5e16b88baa08b0dc408046478c8e191405e903ca08305f40439040a03b1944172429f921227a414f8a1ea01b15d41184fef810e0da2757c3a5082521be0b9816902de21ba4e2c9cb138e113c4e24e0d83b637ae27f81b89ba305f46d94a21828e40324f5ca2112160a7c4f549bd921a114450d49bb8ea64162480c28d05420a8c4804949828e)))) (q (q (ReplayFast.packedGroup 6 0x13047dc46c18a720e0c2b14697858243e2341c04d1e1919a650b8e2f0ac5179624c84a50b3906c60d880650d05142e13185a70bb513c65ff8c408873128c255823301e510361a790c506ad0e6664a8d1b0472330a196ceef00010bd62618d3885e710340b04269805622bc000422185be03bc81e81a18b4e0972075cc330ab902ce00d800b01b102b632e8560813302d47d1407588ea11dc1b2405f8c8a18cc2b0403b95a22a7c01d8b6704d2130c23b80290d82001c8018b7900be024c03a809909da13142638bd317aa0bcc5ed86c9048608ec33d8afd166e000401980b91bad0266369800680eb024c568815f029a152403a8bd30aae028a03ac2f31b9a1b245ca867b062e3e24592405f88e211dc02f80750725017e5b38ad108e611dc5d4805f06160d5c36490c5013219ec02e40758a922d9c568855717a60d5417983170d862c94389850a807711dc54f86c1000e400c5bc80350076017c5d4834b0dda432c02a8041162d017e5688b9502be05341b8835906a60264051847108ee28ac291882880772a7c56880290d82001c01a847720062de417a847108e60cb418b8349068a2c945e98ba900be12f427886971ba61bb42a4850b0e1e1c5c34f8679034201c403a8093020e3f6402a8851007617943348439015a0884075839901661bd2376c007099213b4369c4db162d1a5e02f847108ee1a6c34b86790e2601c42858093109509a61da826917aa3f3c5da83b9000e17145e1426987a20f741e28bc315fa09a45da46c183922b42056c0ad01562cdc39c8bb48c13192c304468f8b2e2f3a1cfc569073d181e8138091009917ce0a38df08a971694207453d8de61bb2297c52f01f913ce2cc85910969119e17085430c910df65f2823b17e504f62148a4e823704f46e7811a86cb1364191411b86e213cc09e41178236045a1b1c2bf1dad084e5a98b4d07b22b9209ed0ff042604f41b88efe8427084c52c434182fa122a109c65f027b084c52c8341042604f42348371067227341d08a308683084c77b431b8bde12d41a0844884270dc41098489084a04f42358e3f145d084e71f8e02828315c42b98f90827b0d941b1846d08d2232c1b1836508d611a42368a6f042604f449489d5019a050453a8da11f1e29fc23341418bf611b41b2846906c6084c4ea80cd027a24a42358a6f076a05042ce85711d710506109846d08d20dc426784cb098e0c6c539854b16da2c0c7c78bbb077e2f4209ec46d08d22754236846906fa285416d80cb02420ed42c18629028204f431180dd08ce29d4157868e88cf11b423487ef0fe211ac53784670bd643dc29e437d8196048423684690fde1fc42358a6f076a18a42338141027a188c171837d14ea17ac87b80dd14fe14f657085b70c910df62c1868f055e0aa44dc43659c7e380c1b1c37106c605241b28a59085236ca1b2c36506e20ce41b3831f05fa0d8c71f815d08ce084c2b783b508d2169432485f30c0e0d3426587df09690d961b1815702a2084c2c18629028204f431184690c7e18e41b28415085222ec75c8e7b122e291434782af138d0d8e29e83711d5614f41be86c1080a0d8c74b46c186e241fa347c45f0d1e3a2a303c4cf1b56003c25a453d9da60df2249c541063e0db2225c6d316fd0df61be8371091229621d4c2ff0996124a1bec3711d560df419c844a86fb084c1b883a90ae618fc3a9853d0a820df425a444b8426133c263844b16d2181c3488b968c0f1b2c35f8aa48897084c26384cb17ad0ea631f860708260d8c225437d88d238fc3ef421386e21f9c1d4848904260dc43f38877075237f43178e53178a0df423786c11445084e1b887e710ee0ea46fe862f1ca62f14109837d08de36ac00480370916051c20a8e3116f6288a729ce531e3537f6237846d144a2f161d48e3f10ed2dee5e283d515fd045e08b80228d831b041e88b7a875311bc2348a2910ee1f9c109846906e237f41808ef707521f7c7358f37063e17bc25a83411df93cde735836706da0d040ab90ed09693bee29c90789def11b42348a389bfb21dc19c8371139a21da225c14f02ae37f42254eab86721ba2303c411081e055c31f836c85cb181c1724e53828e122a6ffc5392152192243bca590fce0dc427947e79b9e11ac2348a3f0fce43841b88e531b9e3aac6ff83b510ed3aae3f390e11d2f0dc44e64e5386ce0da431c8ef6939b110c22286391df51f9e23784691b9e0df46ff87e713991fa608e8eaa8fcf373c6ff90e104260df42f584430892054c1da846d08d211bc52883a9080e17ac3f487e708ce394c2e586191e6e19226ffcdcf08d611a46ff8e97084e298a74bcdcf1bfe11bc2348e97084e292a74bc37121c237fc74b86e906ce054420284449d2f43846ff86391d2e373c2348a309bff11b42348a391b9f10a470190e106e237fc2148dce8bdf17bc2f984b4a1c311b423790e106722894214846f08d2438419c8a289ca711bc2348e5314954406043836ca1c3380c769c46b08d210a451f4e53979a0f5c1ed8b691ec22bfa52cc46b08d228fa4e6ca590b0a27322d4c4d70b5212d25dbc0351da51b063608b6296f70f345b24aa3824a1b542adc6e508c513ce32f8488892713e425a42f780562dfc367830880c711bc235806309e60bda1bdc69122021a4a18dc46f08da11a452885390cba156a109c21306fa) (q (ReplayFast.packedGroup 6 0x151417e82ff01220dba4f3cd7f1ad60f146c343678a720d9a4e6c1131e0d269e4d3876e8f7b0bf418080e701d21ef2310c0910c4126ce6888e708f7b1ef47d287ea934f008400880df026d225e6568cb5086232c239dc26305d916c613185a704ba051c6f940eb8932129427480ea887f169c12d8e6d01e506866ce8f0480e306845e2807105c2225c5ea8d9d0b6210fc7d78bc5134e140c39d48fb904e08544af473b978a269c39d8f4f05c2225c17e88fa934f1c34303c6071b6123ee30384e51b3a03dc79881b71e5209fc47d4829855220a2480c829120226ca21fc071087e068249bc90314121ac44f348f58d5640da457c5231ce91cee77a8f051f9110fe02c90ef0a4643620d0c07105c2225c0d084d9200642941958f7f1e0a02442a2849b093a13142648ddb01ee3cc4457873b213a077c119825d0ba2029c209843f11f61ba421d8e86887f10fc08f82c51c2922be02c81a100e2400c7828ddb0a4e401403881a120063c146ed852720990ea61c9834e8527090445741a183422f5402c804300ae00d44d383568343225c0388bd51b3a16c402c8043213a015c0198035034224dc5088293009a418417e81810c0e139477a80f708260ea41fe90410bb237e475988f5070a325a47ac8a313a222ac47a4293809a381c83082fd0302181c2728ef51b3a03dc20983a907fa399417083711fae1ba47428a6d0c5a17646fc89cd050a0a4c59b8a3294db192421d8b1694230bf40388bd50302181c2728ef51b3a03dc2d881a108260ea45e749cd83aa0b4249bc21705fa01c45ea81810c0e139477a8d9d01ee16c40d084130752013402c9041179e149c83085d91bf2010c02b8033006a0ff44da8937113242245ca43a98ae621e20d0cbd50752068243cc4cb10f1269e1c2804c8753085c77a8405009a01640218057006a00cc6ce8e6509ca181c0c0807105c2225c213852713fe273404e86e9134e17242e0856f0752351a4e6c04d0c0e417a0d0c05917aa36740d0852782f637ca0d0cbd50c0e013402c905f05fa225c0388bd50c0e01342728e651b3a16c477a80f700b2010c02b8033006a101421381a10832410484e818105c205d42938dcb139a091453649cd8caa2734878452780e22f540268e071cca181c02c809d0dd2141417e889709ca36742d88ef501ee010c02b8033006a101421381a106d605d420c904103020b846fc85c91422380429384d08343381c17081a102f62f5a0d0c16104ae09fc7d981a097af1064820817517ae06842e485cf0c9217b4508ceb3134e28425ebc419049a09ec32486550b8229b675984f1142329b4508904712492f5603880431e0a13740f8808500b12f4e16581de80e301c402c4bc3840220d258bc577076129fe81282771c2d16c627085b11efd0e1e1c78ebc80e30e1c03883852005275622e81691b7d16e60308b171fb9103632a85d50bb6165c216432b89c216947bf42f38a0609d40dc4071a04e010c62d81c919ce16e40388cf1081a0e1c04d809d00863fcc44b835d06563f2419384a300ae3cc40198343068e27540ef81db10963e1c13982f31e95275680382db0cc20bbc3248de10bd611046d382ce8b73009402b4071a04e0e1c04c807119dd02660218f3480e3316c030809b013a024c44b80710cf61b242618aa106160ed42dc8d0107ba026464645b98b9233e41e58cfc881b0e3c1c3c89705fa10345e1865d178a158c2b085b90ba2171426c900320163dfc0438a7f070e109c27c909721e6028c0a581751f62275476c8f290a460b2c68589b5041240c25e1cbc3010e2ee47c14bd188760fea5e1c043081a38d48018327094a2f0c3308f82978742747c1817b201637cc2e4823119362724100898e881b225c0218bc31f060b6c330817b00ae3cc417780351fae19bc4db900306563f2419384dd0ba6126425286490c1a167478d840c97870bf432e8bc50ac6158426c90031efe021c53f84f917852f1629c8dd09787197484b866f014643cc4c9814b0af61c3a5ddc4f509ee1922570cae105dd18262c284210c112ed62658ba98ae616725caccd5047632624fdc5290a3212d243cce23096a13ec6d8460988b2182212bc25720851d6e4a78879019e228a293c4e503020bf429384b50eb616024f5c6550bb523fe27a84fb1cc50a4e4f5829311fe0aa44fd429385220a4a50ecf1705d21922463c8b3118e28725bdc929018a36f25bcc42114e52db62d28eae96cf18fc31885da969b163c2ca84b48a171984285417d82fa028a59bceeb166e32ac1e88cb8966f0f4c1ea8d4e964b330c1e68cbe865713842d2832a962f00ac77849938b4a104a388c711132608045084b0383e2038c57ec07320b519d627d867495cb075479046ad89561ab2570c14903e12b46317863f0ac519d646081b300ca07c2183c675060d2a7e04281f094ff021c29c83890dd1293e290856093ab19546ff49cda1ee165470043878cbe10a41c349b980fa1572494c5b11fd51ab60d3872e84970a6410f8de50d5a092a486c659091923ee0b0809d00b123be27590d69197066471780451b6122be4578239047e345a457ccb9046e327243bc49b09561672425c00b1d4520a64778901121a23ea3f7c3d71fb91f9e003856e8e1f11d476d46f5810a1bce0ba8f74846b3b6411a436382ee0d8a05ac0b501bd1bb613782348da7) (ReplayFast.packedGroup 6 0x41e3ae836681c312c406d80e1054610ac5e2810700432734008802101be0bec18087db0eaa1f643ee80cd072e329465d8ccd0b920f5c6674107871a03f6215876d0022008406f8bc501b60c043ed87550fb203a40b280c91ce603f43ee879b0d0a2cdc08382971bee3a2c3f242a38fc2326415183a90fa6399c39f42a386e2007406d9017040a0a8c150828d05561fd43d4877b0f9e021476542ab85561e7c7168786894f1974457449f8cba39d200ec0190022015c00e8c950be600642538199093e1e0a39fc6610e7d17ce3a5865d0032129c0cc8e5f0e7e17cc3e9473f81b60064008900b00ae1a2c2e88c128be707f43d2401d8022006402b801d04c61f4c17e83011f4a036c34585c90ba2173c609824d1cce17cc21587e10fc61d543ed86530a7603a482285628be7008417d80110602037c5fe8bf70f6500763f185f3003a08543a5401d8be61e3c17e873f0032004402b877f0ee6399c29d8ea7010a036c0108019003a004485d87d70fc242147d48ea50eda1f1482382910fca379c76a84510ecd1dfe008801900ae1dfa3c7c2090be71f4c33083a91cce17cc3b947718b3e1dc23c6c36f07251e0e2768c128d872f8c5f841078216041c361477f871e25223b9c5a704bd14be23580cb0a5d1dc61cb8db88edf05bc73e43678e960dd41bc87d706ce1f8a3b3cb3706e20dcc83987f88e8719f4391908e82cb05940b587428eb30ad4140475381d22412361c7dd139a1db225dc2d305b23102258c2fb05fe0d3a256c2fd06021e847d287a681b710643a980da877b0ef46b240db883212ec36187f11e8a106401082fb00220c045e784bb0d861dc425684a7093e12c43ac802105f6004418087eb01b6032c6c68cbf0ec70edc65d46c388321d8c3dc86c28ec710647a287e08ebb0bf417f837106e61d5e7f787d68e37077c0ed82b303711b0e3aa841d0fb1120e1b98531090516361548f151dca3cba25dc7db083e1d521e3c5a70bad0d360aa8648866f169c12d428182220a02155d0750efd08fe3308e04843b20a448040e1847e0a2c258849f095a0bec25382ff060203841558fc7058a0b0c74c821d0f261f4c80b8de706e211341a6878f0c2e0fca155c4b1093e0bec17f8301055616747f183f5018e04bc1a7875305160cdc3cf87f310021d8c15f80e902de1f4c3298a7a866f0dc44e6875305160f1c79c83370fa50f1e14583370fa60afc15a82630f050cde32690170fe231943ae42ab85f60c041f9828b0042004406f8bd70f1e1fb43ab82bf0f7a40fc3e940e18962008424f80110f720384155859d17c90aae17d823f0f720bfc3d882ab0c2e0d52155c011004203842588bd70f1e1dbc3ab82bb019208cc5ca423f85f608fc6a58aa50d7e1b24361867d0d3a1c4c1558337078e0ed425d88050602354c17f8d51004235542c687731a26370c22144bb8602354c17f8d5105f6352c2fd8b37097635546ab84310a561e4a1e3c3011aa60bfc6a882fb1a9612c4010849f002203842ce8cb30bf60f1c25d878f0a56355a19bc3011aa60bec6a58121066e35541df89a6866f0c046a982ff1aa21a2c00c82fb00220ed46aa83f50b1a1c6c68942ab85f6008400883011ab20cdc4538cb2847f1ec43c684b1093e007425684a705fe08dc11f88a1154a1afc34f8bff0ece0aac14b82a1166e0ea43e98793036a370410e84511aea38646834bff85f60bfc1aa852b17fe1db2450c2fb002234644628cbc8f1b1a2c00c82fb00220bfc618878d1aba2a94364869d114208dc11f8d1d0e363312618c68b00320bec00883011ac62a94364869d114208dc11f8d250e36332a3c6c9cd21021a2c00c82fb002235ac55286c90d3a228411b823f1a4e334438dc71b1e9a391a345c78d07521e940108019003a004434581f521751a2e3c687d318620acc15f82c10f621f143b687e50d16326664a874a8d1702841b8838d0d161f82618c78d07521e943e98c950e963b8410087e28f1b0bec17f8c0f042a085c1048e670e961f8c3c68e59010a384c7d487c50eda0a4461881d520a5325610a81ff18830ea43d24bff855e1f925f2cbd70fb12f6e31b862d0bad2f5e17d83011cc235b4508ccd5078e36024d9c41921250d9e1c182fd05fe0d9a402c42b0f710ea61d488050fa51f2e33082ee8ee71dcc3e5877a85570abc155879e900b006400880571bb91ff62168fad082d1fee15a89b28fd309540cc479b85fe0c043e287e90fb91e461608e0e87531d2c3e9879b1c160ea23c1c7930efe1e1c3c1824b0f210ea63fd89cd05c212c400c801d095a129c1d4853b0cca0d8c6cc81b70bf2438c6d8819904aa39da1d4ca110ffa0afc70782fb05fe0ea23fec49f095a0bec17f90bc8ff705dc79c479b8f361f4a3e5c7fb10011ee601082fb00220c045e7479b8eda36143cd852304161e323cdc79b05fe0bec1a783711b0a12c4010849f003a12b42968ec90f9607543fe85f9023e1ee400c849f094e004423882f102fe199c02a84ed182606648088bd68ffb0bfc1808f070886054431c8db08f97383c3dcc219100a1ee43e5868b0ff91fee22887fa8f3736142958521041608643cd4bd784aa07a25eac1491c211fd62958d848eef196c15b90651c711dce3b9845708ba1fd23b9c777089e1dca3a9c5a50ea52f3e06c83f4978b16942148752966f0bfc1808fb69423))) (q (ReplayFast.packedGroup 6 0x2e442188bb08edf08ec59940e981d21dba3c3c243177d1e163c28b0704762b7a3c2c24304722cea3c1c3fd11120fca3c0c5971c99070662a8cdd0382315a3bfc6a10e811df628a851d09691dee28b85250e3d19c616d86650aed0c3625f83d70bfe19c418647798486324a3bac5a50bad1dc60748a7a8edb33446c68cbe8213115c084476b8776123a3a4c45f03fe1d223b4c4cb20f51d9e0898da68ecb131c2ce475f898a14b23aed099110e222c20e89848097012c75f47598d0a04ca3abc175021e04ca3aac06b0a0a06d221bc08f004504260848437201240da3a9cdd9023d1d3e212848d028e3c6a3a6c50309691d2e26d84ec87530ea43b84011802221e23a3c01116991d1600889fa81d70044075474180223c2239fc01111dd1ab600886ac89e70044279431b80220c6a2f7c0110bdd16a600885a8822f004408b473b8022359a397c0111cd1043e008810e8e4f0044854471f8022435a38cc0111d591c0600890f28ddb004473546e3802241b236dc0111df11b4e0088f468d4f004479346a18022388a345c0111e511a160088eec8beb004461945f380221cba2f4c0110db517760088e008ab300442f445518022368a29ec0111b49008e0088022896b004425a452f837a3b02287cc4d048631aa273c0111b76140c27944bb83ca12c60ed89ee892f1c7c2ff86770cf61bc438c858b092e143a257c181212e304a244c6c71f323eea1bfc6a10dc60dfa1a6c153069901e61e68078843b0b8c10e429385160a4a240caa10fcd07e643481f883ef16840fb41bf896606fa215c65f085510ce2138b6c86ef198439d436981821bb2180c0290da50b6625f87ee855f19942ee411b82362bc2156c11b16b90a7608d8a988537046c5d5429982362e9a14ac11b165d0a3e08d8b44851b046c561422982362eb2103c11b170d081608d8b9e8407046c5d141fb82d2276a0fcc4ff0865040e0dd810283ef12943cb41d1855e120209dc1bb027507363258c5e837f16ac114419f87aa34da00cc183037e117c0fc81d1033e073400c81cb096107460e6830103ed073683581cd03a21e620e6c369037f06fc1b88203039a3f5c7a641bfa0d606fc1bb41d1839a006422f82051c161e220dfc45f03f641ac10181850306006472b81bf051a382424441bfa0d6073410181850306006472b8207219a06fc3c282ad0f1106fe0c181d1037e318a146c38f0405081e22f81830f321f240cf81d118c5080e0e680191c16081c101828d0f5d080e10381850306006472b845f04061d1a103c1850306006472b87c10f5a0a5414c41f9830a060c00c8e570f8507360e680190a5632840e6c1cd037a07de22f801903ee1d147048fd283ef07fc22f41cd8032117c0e68e0920d63eaa0e6d06b039a06140c180191cae1e241478d03003e003c3be823901b20a720e6c1850306006472b81cd03ee0b643e041f7830a060c00c8e5708be12bc0fc8746839b00640e68e090306081c14d801908be07dc0fd81cb0faa12c62908d04895f382400c4207839a117c10381fb0ef1081e22f8ee103ee1daa0e6c1830032117c0e684af0e82081c3bc84b10a42060c63444b18032060c2909086895f0a6c1b442d983ee117a14ec18119110a66835878882e3046c5a8411d8fa207f422f4019803241ac03dcfd308bd00660c2801f0302060c007906b023a1e7400c87590eca12bc3be82af019203646444019a0d6047400c818503021e1414e877d043e338200cc0191dc241ac03d81850302139a08ec11d00323b84835845f03ea1e6208ec1fb08bd01ee22f87bf03f61e0200cc52f060200643a782191005006685f852f0602383c25d853d0e9a01ec3fb80190f9206143db8299183212c410f87be80f705c422f807b08d206042478c090f6e1d7c22f82d9030a007c00785c704c62fdc3df80c701b2039c07d811d02161f2229ec20108bd14be7d5845e89cf098c19b44af8966128425784a90d4d12ee3ff84bb0f6a06140c18299055e1f1c3ac87748977005c0c0800f00a2302a258c26318450ab6146877c853b0ab43be87ab053a1eea156c4b105320ab43c244b18f3a0a543e644ad830a060419b448f8302304a147c28f0eca0a443c2428f851e0a943b444898f321f5414787c8885710ac244445f8f46014e0c0818308061c3400b8181001e014c60983bb894212a427643a98a7a1c021bbc4b3094212bc254824886d3060c1b3c1bd03923182180c52319410a066ad823b1a2904760c2818305720a0200cc11d00310bfe162813685fb169c13242fb884e431a155c41f0ea50a8e2da85c10c910a5e2a885590add05ae522891708ae28fa083c63f0c62174a080c5a309cd03f6730872713662842070c14902a204ca06dc0110be217d4879407987a20eec6b24021879a0f2c1db8d68803b115422f845b14f100660c281830bee0a22008c7b10eaa038400e801907520044327802101ce03a40fd84ac8043036c03c8100802300443f0401984120382008c01108563f045e2802101f9004632f80db003200443458dd500a501e606d801900220dc403c868b020e0d04029407986e2007406d82fd05fe0a5c083865f178a10ac3ed84bb0eaa1d2c3ec80e906ee05ac3eb8e3f06d23a6c3ee80790a5e1db2083c7e1020e007214bc37102ca0a5c1b882fd05fe1d5a14bc01d06e61f820b2c65f091d) (q (ReplayFast.packedGroup 6 0x5a4003856b000a136c186816908e211cc18784ed0b8e0fdc1ca839f138a161e31d863320c515362a6856b8b8e0ff22a6c3111fa914be55685ff1551121652281c3838622fa186c5d1000d00be0b483b5060a1b1437886c90d0208f42b5802f0b1604842fd83ac800b001c2e38004815704cc1d640a589f6185c0ea852c800b001c00280ab014a13140b485d10f06129418643ad88e211cc0b58b7d08a2113c48d430d973213b2125c0290d310296125847108ee0e4c02c80a48497001c1258169015617441f9873900b22ab411d8b0884970014290821188e211cc4e240ab81560014003816908ea11cc1a4834b04220c343c28fcb04950e7e23984750f0a3f2c3c38af4861b05a443a83ed061a2e945d08b8908022ca2108c00506960d240b480ab08ea11cc108887507da0c345d28ba11712100421889d2861b11c423a830d06b22e445c6847b080228e2186c47108e611dc5148a2708f61e22108c155000a0534099834b000e17441088af9061a2b32108c155029a04cc2388211158a2bcc186c12511e5084623d89c681572c4403a8006800b001c23a8477042200141b28b84800b0844055800702d20ed4260830d075a01d45758b8110ea17fc5bb85690b0e1c8c39286cb0cfa1c4c2428b7308622124002839e890b0c5c59086c715790eb623a847706ca2d62186c211000e11d423b830d0bfe0d945c0430d898205a41da83050d8a1bc41818211000e0c341d685d107e50eb623a84770e720d94596430d898208ec84842118156001c0c48b1d0ba205a41f987830e72159c58d8b0f161200c411d830c831318cc31d861902d211c423a8189160a21d41f68bbd1792100410880d0831305a40c483ed15b90626319863b0c3211c423a8189160e2f2c43a80d1177e1004108c211072f113c51c421188ea11cc51b41898bfe2c54068c47108ea034453a81c3119d03462388a45083e22fa055c0ab097a13045ee40ab818e001c1088bdd072e1ce43c281cb0e722cec055802d02d20ed40c4869b0cfe03440928ada872f031c12581688423031c003816904220e54125c5d107ed0846121802d16262c6c39c8b090ad61c74395869d1f3902960af8471029a11dc0528a2b1535070e20f8a3c82d3001c0b484c70496070c3a58b0c838708440e1838f00b1070e0e186330a4219142b04211842205a2125c5c702d108462e38a8e82d318cc31d81c302d218620e1c1c30422092c351421188e211cc00e8211089a114c499421188e611c400e892f08b224aa0b4c1c308e211cc0b48211072e0eb400e845b0a4229da1d6c47312290e5e226845308aa24cc2908930842305a423884730422115422d8a3e842305a410881c308e20e5c1b98916872f11c42398477123e113448e4211890a0e5c7e683ad07b608421d6cb07175e0f641d6448587820efc5d783ad86962dc21cbcbbf17420f5c1a58b6082d3070c12586a30a5614840b48925041a237a0b4c1c304961a8c290850708e6180422881690f262994327847308ea296c1cb87210e12121420f88c2872f11cc23b8a490a62193c2a6424b838611c4239824b1242248a125c47108e6117422b8a62838705340aa81c3026508461258210855712fc585424b960e0f041eb8af5075a2ba2108c3cd15f1070e00382ab0376070c108839704961ae429686870aae0c5c29746b984220e5c251851509d914be0af814d01461e5c2974687855606ec0e18fdb072e3f340af86870a5a155c379834f0f2e3a0403a8ba508022dd21cbcd97062e3d841aa424b90da0af41558521037619143a58675039206f45594211898a13241aa83171b2d070e1cb8471139e11c41cb886d0422283c15a89f5038629ac23a847114ba11cc531814d049637cc4f2421188e20e5c155815f042229a410786f310b91a1e0e48ac8838711c41cb847314c63f3443682ab0c7618cc1618a0f03861864290821114d1070e30b81c2872f0e5c003886d05561a1c1db83c1077e1ae474085c516e11ae65668bcb0c2e074c5e446879f9a21b41558ac90d0e2ec41e68bbf0c2e074c5de46879f9a1a1a1cbcfcd072e1e6a343c5c51d022efc1eb8b60872f0aac238847308a6061c4ec42ab855605340aa813285571a1c155886d1f9a1ae416283970f391ae67e682ab0d72114c343879b8f361e760038b470f3a17445d8479d879a171c5df46b98d0e0aac436828b08e205340aa8473130e0afc1628133143211cc23889d914f216143268fcd0d720edc5a38bbf0ee3171c00346b9818e11cc238847514de23440b687708d0f0aac436847308b2113435c86870f3a262415f8a1a8f3b0b1416189628d7311d42398a71058a260a343c2ab089a21b434382c508e625c2343c2ab083621b4145901702be0dc4713879685570aac2398a2e855721b41458471029a05543ce879f0f42260415f8133142611d453080c707361ae434382ab11911e860a68155026621b4162828b05862584238879d0f3e031c23a897907361ae434382ab11091e7e4be82c514d51e762278600872f11c423a8473130a261c1cb897c8f3711c423a847314ea29e41cb8a6a8f2f11dc3cb844d089e29341ba885e8f2f11cc23b879706ea295a3cbc85b08b221923c9c47308ee223c52441c383861e4c18b88d28f27074c49341c395b22b240e1843115011e3e5df823b16611dbe3b78bca8f13) (ReplayFast.packedGroup 6 0x163c381478f8e3e0e5a142c1c90396071c1428c8086cf0e0c19142858f1207240e381bb06ce0a1462b4789838e072463f428589b6006479084fb098a004c03481b3096a36442f8828486b331dc63a835918f11e1e0e383668f0b3f0c2ec84cb0e3d1e0e05c80228ee300f482a476f899e0f945d440cb8ede032c40480cf100d032e06580cd10251dbe406883d0192205a3acc175022204ca396d05712a91a6e3968826804f009c34d474d8a7a105a3a1c14b02ba028a1adc35b00b119fe2f78442804f009c33f86791fe1047e08f81608e83076c13981de8e5b25ac1ba897284ef1b84211416989e605a20e0c0ab0969005e00b8058815714d405540ad9e4206d436c84a3015a13b200bcf3504ee00f4051817b06b6010439690071e6a005c7ae8277035e001c01e80a302f6052c1ad80410e5a004c274865d0e82158429085150efa3c8416884f30a2211c41fb85d11a1607044a64741a13e1ce636c89ee86b73cd400b8f5d04ee00f4020872d002613245dc8f830a46076c32e85610bea37ac1ad8f6521951cb6071909b03e11cae41a81fd10891c9623882308e4714041a1472184fe06e213bc27700b11c7641889de8e270b7406d81c484ef3cd400b8035008200541c7909b0e82132427684a3013a0d2c38982770b8e434c8034277802e010400a8741002609dc8034713813a004c0ef81db03720b7413983ea84ef0b6c869866107d6029c177827714fe0b0c3a9415580c20552384c73d1d1a3f2a0fac94d03ea263a371cb95048608e469546b9994608e468646a3998e08e468f4373939226fc1b989c68d331174227891480ab132477d80350d320d141c2836f011e01521c4c3891b691a6688090b68d171314852468784da1cf2342c049008a0582062c0c50afe3e9a340cf3f01de0eca303ce650c0e409a338c6710d02333c1eb8cba8d030efc1e08cc28ce3420c66c461b8bda0adc30d464f89b6376c2aa868b096a16ac0e246499be61984798839f1e2e0bba12ac2db04aa094c2b4864580d20582320c5a7103518ee0b0810f055517a626285e9215d18ce1f48bb48c030e3c29183568bfb0b6c2d8847708e21d32002c0050ce117760028758852f001414b44e7800a139a151c0050545162e00290ea8b0f00145dd4577800a29b22b7c005162d15a60028a1c84af001412b40b5800a02d20d8c005036108d6002823488cf00142334221800a08822b2c00521c915360028eba8a5f00148104511800a15da260c0050add1226002893488ef001487a4475800a34ba239c0051f4111c60028ed888630014791441b800a3caa05fc005017d1006002868487d7001469941e9800a07a21d6c0051c790e7e002872c814f00140534397800a17721cac0051b750c5e0028dc4861b00146f14305800a1442155c0050ac90716002864882c300140b041af82ea1b8a0c4c8b1083622b20b4c71f0bad012e002804b064d00ee00281810c16184428b8e3d09690016002803a82bf010474e415b855205ca0aacdd300523db20a6c4a5093a13b2069cc150836108445c40d19402107c45440ab8a2a1582052c4cb014901d60208fbe80bf06dc2558232805f006c0db400780123c0a002c0070156017c0b4802f07da00141a5834902be2bbc0a68af2800b01d4554815f000a017c0b4802f07d62d2c068815502be15a40b48075076a2a5c18b8a8b09122a12068c07500be05a401783eb0a5d01d603a80051682056c055c15f0156034c068415f800a017c0b4802f07be2d1a0adc16900be00bc1888fd507be0fb41f58af502b60622069c05f02d200bc1f586330c76141c30c80051696034c09083ac82ab017c0b4802f07d618cc31d85070c3211cc2188a4081a302ac0aa80d0829b10c4017814d0696057c238847308ee028c428415b805e0d2c1a4805f02d20fb403a847308ee2bac5798b3915dd0556017805f02d20fb40028ae302aa017c0b4802f07da0534099834b06920fac03a815b024a034c5c28b9d0bfa2eba0adc169076a2b6c56085690982090c3a18b6a81a302ac02f8169005e0fb41f58bdd160a034c0928ad8815717ec0b4802f02aa017c1f6814d015500be0028b3f02d2017c01783ef000a0ed45a584bf01a22a3c019823b060a2cac36488c50cf6048455b818700b2024c00040d1805e017c0b483ef000a2d2c1f18b470ad20ed4155402f82b600140b480d107f62b8c39c800516962cac25f802e82b7001459f40d18b8a017e02f815b09d2034402c90970efa2e6a02fc05f1511056e02f815f0c8a07c4319814d000a37c47c1405f89b60604186800502d218cc32084ed0bae13cc02f838f02b6392c0028a8e82b700140b4864502be056c23a864108e6002400683110332065c5aa825d1b6206bc0e2405f89b60c34276818101a21df402f430d898e0e7a068c00502d218cc320886a800b05a4002830d01a2001c549889f0a99036601980d88423098c06c80090331034618686330c821dc42e980050ee20c34238847309b60e7c2768587138a0344002824d072a136c7878771061a0e7c27685870c660eb46cc826481a30e541088875000a1dc426d830d073e13b42c3847108ea11cc3b7878f01a210041cb8a36842300143b8830d072a227c0b483f30e720844556823b15190846002877109b60c341cf84ed0b0e08421cfc169093a13243c14395861a))))) (q (q (q (ReplayFast.packedGroup 6 0x144039805b011a20e438580b10186098c84f82b08187030c058c073011a06ec058805100b61c2c330883905c213143a484fb0ec21c7c3e3408d8db2082c028852f00e64054708870d011a437236cc52f0185193e23887008c2b1e540ab86e88a5f016c028820b098a13ec05881bb05b61854327878905ce14bc0328f170de91856105864f1f8a01440dd80b100e61d2402d814901c6136c27d854f0aaa131430a8f170bfa439a327c05b09f606ec058820b05b6014403987490c92088a30ac4c50de9183e0ab850d03e1100e275865d09d216ec1cb871305910b36034900e80b701cc02c805a848f06dc87184db21cd083678c80e2841701cc12342098b560982051c4c10f5501ce02880b10376028c03984c5015a265c1708208815b131416d90d30cc216ec2c380ad0a59082647f852d0c2a02b6307847309d901ce0568051041602140dd80a300e607c426d8e410a4e0b846cb807101623cc478b8477060a197c1048c86841701440dd8d97014602c44cb864905b61f2486940ad815a37740519018815b05740518051016206ec4cb817b21a6027c2dd80811b2e1b642b440a380a202c40dd80ad05c202142018e5f0a760834262855711fe3a1405080a30c9e082c0ba82cc841b02b41c790d883eb01a40db40ad80a208342628557014206ec7eb874300a2425c84e8f31015a20cc869817b0b8e10040fa420d8cba014405881bb041a154c41982db21a6029c3248d96841b02842b08f310e7108267868209041a231a3e4c073014d1f1e307909f038901ce039907887f30fe407e88b68f8b16bc66c47c381021a9a3e0c8d708ba113c4964787953e17c631f86310bad157e26c90ec8a1f0b740e2830d0be1073e3218159082906f63c381b080a306f42af805103763cc46cb81b509463a7c0e741f58a1e07d20dec0510abe02c47988ae503791efe38f85d28f7b117448346498a0619223ddc8d5019224c23dcc0bd0e4917de2fb90288f6b161c2fc429789960a5c2ce455f8abe014480a479780261e5a324c275036507262888e36837b06f40e48c66867b0cf4374455fa0d2157a0aec14b02ba027a320c6610c81175622b8a768b031a140c9455f80a240b20c3c63704e20982081c967075501460288103030e396402c41878206014480c818700b1082e32b855f0c1e0e7a0c3ce630e0e05ec2a18df31c81040e02881031cb2082c0c3883a820740ac081455f8a76078422f82e10a26195c28d860f086316ac0e243878c6e09c412e42b1816206ec12a865b0c1e0b840f68db1008a1eda12ad0b915fa43a20f2c045033104ee2518e4081ff004c1584051837603fc09d805100b205ec32481cf98b6073c67f41cb8f021a3a09dc0ff1bba01443308e75020503fe80c80510f6a157a077c26516cd039632a8476815f00dc6d640518162014430b860f0c2a06ec3c484fb03c2117c17085210a4a02bc15b88c10026006c04480e50c7e072c350810711ca0b9c116816120e21602072c1e108be0b840e281f10b56138c0cc40af80a2148405881bb1a46021405782bd11823cc47d440af837602c4163826d00a2148469185250c2e183c30a84fb03c2117c170871f038a17540f2826504c21ed4337405180a203bc29d8ebd070602c433281bb0f12078422f82e1015e05dc15a81331f8a230433a800b0026006c044804d01be18ec1bf8255086240440e284271e66385a057c0b100a2147427d81bb059e09d437a405183761d8403990b9070e03bc17080b1015e05dc15a88c10cea002c009808900a2066412a8c2a815f04ec105820d101e06ec3b0807301fe02c4167807704ea032433081c50b4a218c05787b901c902be22e80ae8f730bc43818dc0870f03bc0dd8085160607941c381bb010a2c0c0778ddd2172149c72040ef816206ec1648789035a03ba37ac53b03c2117c170865d0e3e0712077c0b103760b4407786f5048d03be0f0845f05c242e4691808502ea2c0c04f868502c2066407785dc8f6f0eb40cc47b5848e0e3c80c47b387b219c2387c67107ba393a2f8c5f109690ac600482b08b5b1c3c2d684b48f6343c421647af916e283420f8a0e83130624210841d142918260b7860881f3160405f83a301f11eb633190da8f5714441fd47a98caa37623d3c0bf1c6d1e96792826a8f470f741ed8d6a8b5f0f4c1ea83cf1ae116ae2d785ab09691e860f0845f0a8614fc27981068a0314040e2479f8b6e170c0e2479d8cea07b23cdc4fb09691e5e00d80f88a1f06f40e4850e886310c4097812d05091e26139806911811e1e139816081a30344502475b929e1d6c45b473b8c1e18540e247038b7a173c0e241cb8a86072a1bfc4e30fd10966550847104b2161c25a42b1802a1cea153c4c50e950a9615282b112050a9615382a51235072e31f863100e613d482d87470ba9071e1a3836e8163071c0e581c9016232021acc01700e20152142c0f902c1091e104820b1089088e39f8316816307240e38c57050a1c0c29d878709f607240e382e100321e24262855509b612d426084711b1e14ec17081c9038e155426284fb0032136c25a851118f611c463680b10982320c2ab8c790a9206ec1058be91bb6193c03882471c520d641bf82228f2718dc31685d48e070a1408180850f0e13ec00c81bb0f12131429687930e0607c23c9c2e103ca136c3c747038d42) (q (ReplayFast.packedGroup 6 0xd41a740ef8f7201c40778059002e0d440bec4c50257427c27684db102503be1a987b9023a03bc20c834f006a133418a887300ae3f5402c81af007a1dc43a18fd702fa11140958cf4854307dc07f900682570dcc4fe8ce705fa1f6c150821719d604ac29581f70e7504ae3ed82a10256235c23c85d48f774274402805882571f6c1508de70f7629f446a864d0255201671a847501b11f7644f87dd04c107a6233901103d103be1a98059069e00d47eb8743101a1ee402c834f0132005c266811d0cde20147c1808511fe2a7c3e7871f01dd205e02090a30f0f11dc3db46ef83460b2a077c1070dde03ba241cddb04ca1e1a0b7c6fb0402269420f816f09062682409ca9f1f05203e068821714751f7601987dd118920360bd83eb00ad201e39d8e08900b2c041a748039d9241da400c75904c11ffe39482328ff3140c27f879e8fef1ca412247a38b861e8a158ce89056100b6018802c8feb330466483d91b111fce86386e88e171c2c4af47f182920dba0e7c1cf0a1d10c616f84308343068479247cd990a048c66847c98f9a085c3e447c39c6e03f2220c1c50ac6385c2208354837b069c3e1413b813602742b181bd059a04ec0f547af9c0e38a4310449b8946126c276418983121eba3f7d0d300b106260c48217083b107446688d4883b10745bc42f3838a2a7c17947af8df6085c3d747ed9e6a03fc7c1402d805200b462847eb9466085c4ff411182220e3a3f4c38d0dd11f9e31b862d0ba51f363e6890a8fcb1b4c5dc47e3868a110a3f0c3bf1b0109a66778c5b098609a23eec17508011f6e43d8916848f195412347d9893a14b23ebc0511fce24fa3eacc391abd1f4e376836c8f9f1a840f847cd83fa23b23e4c20111d11f1e6b983db1add11e623c8de68f8b3d540208f53010a07ba398cfd50e611f0e0c684b48f83003472147b986b60162141c3b505051e8e2db858709e51e261208c388e27014464d8c3888f311e43e045258cba1c4a01dc525007503a620f80e88023014c00843d587aa1e8a356c1590f71196e02889b88be7126c356415380a617ca02ac57d02a5005e02a80168c37196c30d477d80f61df2219c1d50f1103c6078843280f701ec3a4456989c6071227ac2db0ad1095e16f8256891313d424447b587961ed22d7c7c30b5e2c923e1cd6b1ada0f6c65e47b587a21f123d9cc8b1fda33ea395c72b03fe08544c845aba03e16aa10ec21d136228223a0c1df0e820b2a3acc1db0e5206e239cc3c30f6635a2394c1db04da077a327c65d030a153c3274719831a038a387d09d03ae09ec2a646f38afe40e439e46d99e821c6235ec5110825105e0608160817f109c29e80bf082d0b9650290a10d79059e0b382e48d7b29140b582e48bc729145188a0513e242144e385e30b0a1af2300c601122d0b9632682e48d5f291448b8a0511ea1aba35ec64d0e521af2357c9171d8e27c2341ca45122e271c7808a308c8f3cc47064601948a22ec4f089c70d5e27c22b7c53d082503ae32b80eb0aba14d43a38106871f01a40dc43899c9e1c3c72e867080f724f403d435b871e0d6a05fc0bf0add0d6e050838900f6191c1ad86008cd3106445a8a231156243a323cea900f50e2632e807b0a460e222d6c5f50389158e04e809b02c114de4af87390d31143e2d681c4895f1c9c05343918cba03aa186c64704590b8e36c89528593220c4ac8e5112e5092629d8a16848f1c7c3df860b0389054e138822e82631a140cb407b871e197403d813102a601f6028807d0ac10706120894c82a7155c050865d0b4e0b7c2c3854f0aae13a42758f31212e1c040d984711182407c72c819720b104c61c7824881db044c0a9407b871e03b432e8051048e092427584e900f60b6c770900b0b7617442e3878b129a04c4055807d181e1e3c2878471213a0b3c37187b51f4501ee03d81c0849319742b181f780a201f20e0c05112bd03b61c784190722197403d805101da13ac274807f0dd2257c0bd8e9103ee04c63c581c081db10641c8865d00a22b442b185d30a6a14dc25784f300fd01ee1c7805100f6195c03e8a4e80f70e3c03d805105c604c41c880ed08321a0a098c2471cbe01ec02882e30262091c186807b00a20b8c03f82490e160b2467142478cba06043348e590a76436447f8e7f1b3e06cc123430d85c60992098c1fd12d22364823894480f70e3c03d828b02ea1bcc0a880830262028203dcc5305c601ec3ac424980a2106432e86e90b4a175c7e1830d098e164427482488eb30b8c02887ab0f86405c1b887590de60b246c947c39116256c4c6897d12a605b4073864d019a29ea3acc6f301061d6471a80a080f701ec3dac38f035d1eae028807f92da01fc4b9473991ba0a844a6415382a60d3408887b48e1725dc15488dc8ddf15d413046e991061bbc4b946d99296255c82388da875b0654194caa1075904fe81384d9027e0ca234cc95f202e25ca346c929204e3e92341c9771106257c46e868d12d91146224816b82d61a6448d845114810ebe86a842707ca264a141c3af01f9045614381150e4a0a0a2d5c2df0aa2008c0b080c104c114be3cb8160826338d4098444d88ea1f0a142c3eb05090ac62b290ed0969082e29d8c3683671c7c38940f385ba0582061c44d125d02c616f84b50b5611c4079408d8d0624a2039d0e70365016e3698fa880a3) (ReplayFast.packedGroup 6 0x1d402f849b0136027479883fd0b960e1416f90d300a21d2c262816f097636c412b8ea503be0fd42204257883206dc78b85ed04fe095c685813505c5017e3dc805900ea434c7fe881300b21ee403a90d31f0601d47fe85a70f7200b402c809b013a088479883fd084e103420c873121a601446d8805f1d4a2654398809d04ba053c75b82cb03d7342c139405f83d6095c02f41eb84ba053c75b82d1014b342c1714075876a00b402c809d0136024c3dc80750b9216f42e784270ba2425c798909d060e0b6c29382ef050a102c4218497014a07ac3eb90b100820fec21e84c283d7149c2e785c902ca2a7c0f581a70866150c858804109a212d41d383fa892f1ecc70587770ea50c1e3dc8f83060e00b402c80750b92173c2e882650e0e2a7c0fb81a3092e14ac5ec4497870a3cc41da80930882077c1a384c2888307541658767092e0d521fac3551bb2125a183c07504ca09343dc85c90ba209cc389839884e726d410b89c880eb15ac02c86530a4e00b4330909d013a0bbc16d809b00ea0a1420583fd0b6e165c05283f516aa10f41da8093098502963e28e4109be10cc139844080eb00b47989097070a027433082ef0a4e0b6c1da809300e21ee42d290d51e6626ec03a90c5004a02943e2805119e2316c1838cee8ca71ee413280710ad6016408e8f8305be1e84731810107fa1fe427945b9953e1f5a261c05119de316c67884c30b71191e65382391a1d181e02890b48bbb132c2c3860b0a59140624c859c883b107437d44dd9082202420f883e88f72774451841f13ad04060c681008687076c37781de85d707dc0e240ff805a0e143dc849b213a036404d809d0066015c01f841b1e1e425c17583eb022604b41a18d0b06aa427c07f8f93136a01443964353825a1f2a0afc15f116d0cb64e089c71392226c60088f285eb00b404e82650cc20bbc19682f50566191a196c5b704ca198416d82f303b6365c17ac6e919f10b5e4e3889b083e270a13cc60d0b3906fe16f80f718ba372c2b182450de609e43038fa482cb1f14383415f939e26bc82889d0823f1bcc2b140f3813a026c16f85a70b56158c771823304f20772077ce8d0e79030680685750133030405e80f3045d01d6799835509fa0d0a020c2db05ce0acc08f402d808200b401a8099002e3f5467a405d819608643ad404180b201740208e8502be024c01680ef19da01440188aa50d9219ec62c8cf300023e240948cdf0eaa33a202ec041005a3a1467a85271ea5010e27887ea80830d5c02184c501de13e408e8051005a01d46378d3500522a9461c86c919ca19ec0208ddb09b612d40b280331caa06fc049805c82cb34fc2ba86b880eb03bc27c8043098a1ee408e871f04ca016433782df098a3cc484e909f02ca13b405390c509b61372021c02d1a7a099402185c9005a35840288c3919ea35f4126823b1a41010e01680711a7a09943dc8f0d00b20d044078d7a805b00b401a8099002e010c7ea8ce6805b03bc3dc8075083200b40d780591e62126c3a18fd70cde1eec038880d06861d9c7e0837305ae194c4fe42eb85b603640bb835305d505f666087f50f8d00b602c866f1fae1d0c02187bb00a2024c01682f51a7231c46a28ca706120494196416f8082057c25d878680eb01d402187ee82cb131484f90a5220101d602c835700e219bc02187b90682431c0be880f1a85010e3dc807505b6016484b8f31213a3f5c337817b080226dc02181af0cc2098c0b285c90fba0dca021c6ff00b201d484b909d0fca00d416d866f1fae05ec4db8f3108023a1407787b909220dcc16b866104c60bbc3aa8043218e177428085c70b76126c37183430d121d9c283909f0f6615dc34180fd08f605ba280ce8502f61984177875505b619bc7eb89b70fae39bc0ed84f90a521efc195c5010b39010e19580428dff016403a9097213a3f5c16d817b0cde26dc79884010f721f6c0d786ff06e6198413185c90fbb177464d47db80b201d484b909d0fca00d416d866f1fae05ec4db8f3108023a143dc849106e60b5c75b87db0192098c7a983fd0b8e32323d9c2db1cde07dc40347558eaa0acc7c246899b2e076c3ae4501a0ee130227ec4fd0a01177616d8725045a08c440181f686a704b42ee407584ca169c07787b90d12016484b8f31213a126c7eb866f06a601c403a91011e4a07dc84f815f100101d62e8826500e23c3400b805100b20d0479885c70b9a27f41b982d7092e0ff410b87670312253c3718cbd00ea1eca3d2ca2d116d1a2613285a701de1ee40388059213a3f5c3448349006a015c150901f03b61ca478987a51f091a26132805902ca01c43dc87dd0b923c347c1881b101e27f41b982d71d42194e10b87db1486194c34447dd84ca169c02c87b9023a3cc43378fd7213a0d4c07781650fba206c2e7841900a227f41b982d7092e085c3b388050fb61a243298eb31c8a262a40dc071101b3c947c148058b9e106416f89fd06e60b5c24b87db042e2f4434487030ca619340fb8e4514f91f7613285a700b21ee408e8f310cde3f5c84e835302ca01c40838f0d1f0644044078a9f06e60934371477183ee398c80345d58bda167226ecdc304c1125e3918f6508ed010e02184dd1f9215dc4c94479936a282445481d112050d4e16f87dc85fb0f6c24b41af80b2174486940ef81de016484b909d0fca))) (q (ReplayFast.packedGroup 6 0xfc84e8f31006a3f541a58071002e0dc433082fb0a4e0bbc42180a51ec60f7c2de849700ea0afc0b780410c721f8a03ac4191086014464d8074814b0004016804300b2027433082ef1e6a0b6c1f58527108600fc03882fb007a3cc484b80351faa0d2c00b8051014a133c2c887cf05e9029667c8c9b05ad00060168059071a1ee401680431e6a0a8484e8059069601c400b80a51ec6000418a842d1f5a0d1424e902f019a0ec43d887930ece112432a87408003010c01a8fd500e2005c6738043014a0f7c1da8f63005a0d2c02c87b91e6a0a840ef809d012600f47989097006a3f54038801704ca16f406685ab0ace15f411390cf05960d14090805119e233fc62d806109de000433986770d961bc419a8d7909723eec2c4824319ad02960218071002e029418a849d099e1764066c7b9005a3cd4150803f213a3cc484b8059006a3f541a580f304c9029602187b900e2005c0528b670fd902960168043069601643dc8f350542027401e803f213a3cc484b80351faa09942d380f30b5616442bf83f6808700b402c838d0085017e1c4867107b61ce2021c05f00b201c401683710f72029420c842d213a03340d785d10b8a0534067823100861c4447380f71ed103f610b889081ef0a4c278901707621d9c44c8e1b1925010e3dc802d014a03340a6909d00e2016402f842d035e17440678ddb0b9617141708a9f03ee427c02184090762158c3b38dd90e81033e07b8dca819b029402c87b9019a17248698f8300be02940168059019a1724216909d037e170479880fd19ce0e7c067811f0c16077a08fce4109be033c2408f9b03bd03f60b282e10b8207dc2608a9f0546390428184990baa06da066c0cd005a016404e805f0cc20bbc293909d0f7203f43eb90b10566047a07ec0cd005a016404e805f014a198417790d30a4e42747988fad0f72059407e90b11d92047e1168c9b065903f60fb84f481ef0b7c07b811f1f49033602f87b902fa1faa052c02d00b2026c3dc80fd014a03346ed85bf029a171c263909720160632066c0a501fa017c0168059013a033433082ef019e33e402c805f01fa02940668661005a027417780cf0f7204ec0c4815f03d5062602f80fd00b2033401680710cc204ec3d58e6f10ee027417782b30a96431c5da803f1096015a09dc05f01fa02940668661005a016404e82ef019e01441b88165031206743ae8e6f0275033e72084df0902033a0c4c0cd005a016404e866105de03f40528165033a014c02f809b00e20dc42a58573019e2a7c3e781f70b2a04ee8588ec90276057e67783d3191904ee51a82731461033e720839f093209e2066c0a501fa017c1328d4304ca01c43dc81890b4a152c4f585730b3a12647208ce6814b03f402f80590f72149c2d3811d014a126c2df814d0b8e131c84e87650e9641e4218825b0bda0912052c7b900b2149c02f80711e1a062407e8cd3014a1c448038f69019e1f246a18cf90b8630dc74f848105fe1402052c05900be03f403887b90a4e3c340c48cd3014a0474016809b02be0334110909d04ae04ec2ca87cf0d4206f46d842578aea34a209dcf9b0275088629380510f722204446415f80b2017c3dc85270fd504ee3fb8d28814b1ee405240fd80be00b41b887b9027608846ed814d213a08c407e86e302be322c2d783d919ed03f612b802d00b202743dc822105b6053402f809b04fe1e9c07e8a2d07f109fe016822100be016412b805100fe39bc51a809d0cc20bbc15990b105161ee43f785bb0276053479890971bb6126c038837107fe26ec012827f0e36141c262909f039e177c34189d510e21084488427f80be28d484e8231212e00b402c809b06e21ee40b287cf033a12dc196839906121b14370827f0b0a0f4c647427f884609ce48886b113d9095e09d87b9044201642418f82844304ec02f802d00b2027404d83710f7217643f3810704ca0b6c33085d305de0e7c2d085a5153e1e9c07e81eb02be1b8c35683690ac507ae20e8201116e269420f89a28277017c02c80710f72149c786813b029a427471b80fd0fd504ee3dc805900be149c0388f0d0bb2041c0f581890dc604ea0f5c24d05062a7c388413b8f720164052c52704e501d64a9895112ae396c43f405f805a01641c6802d00b2026c3dc807521a6047402f80a50b32164409d8ddb031b1f3c7c1416f83b60bcc0ef413b8f72016403a90d3014a017c84e900d0c8e09ca052c05900ea434c3dc8f8300be02946ed802d00ea427402c90d3013a026c3dc82e102ca120c54f84270b9618e40fb909f20f20a140d181df093a166c09d40a580ea1ee402c90d31f06017c0168075213a1764213840b08323ff43c98f3100b2434c04e809b0f720b840b28a9f050a205c72086550946129411880a51d4a07ac09dc2cb02263c2a052c051005a04ec0db8d110149017e3dc805900ea434c08e802d013a026c16f822100be16642c8816f0b7e1d2c2769079066e1f3c2398245031a401a0b7c05f00b21ee4016807521a6026c0b78f82831b09c4387416f80e20f842c8859905be047402887cf0d4206346d884f3037a140c37482a31a85017e02c87b9005a01d479890d307fa109c02f85cb093605bc803843f0eb20d1c38483fa82df017c02c87b9005a01d404e809b044205bc19b8a9f03ee427c83c849d0ffd05be3dc802d00b2) (q (ReplayFast.packedGroup 6 0x93c129827b039a086448c42538432291a127c81510ae073441d41af835e08ae4298219148506be0c581af0456192c7288edd135a032447c422b948e41444f141af843222f20c5c81510ae202c0e8883a825f1854209410d843207fc4d541019bf607c202dc05b0e0a03860978855042e211203ac4a51f961a0202dcf8300b607540d1852b00ea30d2062c393068e188204dc0d7035d016e07085c903ae04040508ff901c214ac02d8da705160dc420c85070596026c1a38e8c80b714ac02d81d705160404050837101c2106428380dd0572178c80b818b13fd016e0eb8101014228847fc815d01c2016c01c852b091e043414583710832141c165809b0bee03147c1405b83ae0a2c08080a106e2038420c850707c614ac247805b05963d2c04dc09b08f2281204dc16b1bce026c4e340c58e0e03141fd418b941226d430488a8825f086410a8a06825b0654022832902330ce470b410184d20c82070c119025a03840e3832081c304b429581d7020204640dd8e07200203842f28bb50b6e1da42ba83930f2a034c51586a30fa9038608380e11b6104b67c181d7023204bc52f8268823314ac24785290a321c7c0eb810101ba00e4165812d0ed238741158ff90232008c132825303160c82096c1070fce14ac132812d049a304a096c1d705960a240a88ff91b620c8204dc86f02e6291404d8917147e22ec17284350b19043623a87568203304c0968039091e040408681c79ff2369a086c269204e093c0e38149021a022a0e3c3fd0996164437681c70fa50406132824d03ae14ac2478100825b075c295848f025a304a129c14f04de0982096cfd1025a040402dc0d501ae016a080c2cb02023e0a096c26504a63d64140812f01aa035c09686850c76022c12742819fa20b2c19081019eb21e846d8810102a21f9c144410983262a8408442699c0e093e1c98a2b187904260848736817309a406f85510172098211ac24f04a208d41a6816082031e8c13284e5020101168138193142e01141b740e988ba21c40748912822b04540e2408b811610da13ec04506d909ee4e48219107509a60058f6e822b0ca42a3406d80da14f2021c26900860452134c28104f508d60b0827d01b101e62a88260804301e4010826907ae08d2134c0210fc235b2021c26907960f34021428185020f2c1e68d4e850335641eb8d4a846f18bc11b427f9b3a2a8420a862f056101e64f380791ae20ee46c1427b9aaa356c1e88d4c84f3044c22242739266114c4954241868e1e3211bc6370c7e143a08ac237050100b6016822f20ee162a016c287022a054483b802c846f090411b8d2c84bf097c134c241046e34aa12fcd590476344a12dc6370c7e190c2874099813208c20b7c16f1b3a188211ac3c11ac500be281827b005e08d212bc0131181089e032864483d70a9438540f5880e15da051c27b03d5013e07a804e811f109c0518f0a809f023c027422182921cbc09941fd8abe12d42d486bc83e730bc1218bf8838314441d541af81aa1b6a0a5c0130eb1034e06987a4819f13247b04047808e0d9203ec1f300fa0d6c3a481c106b61d24067807d213e155c178848b0292052c0d78db1103901f603e81f3819e0bc40f9838d1a4507ce06782f10682348a03ec0cf0716033c331807c83d7140c2fc417d809a05f2016c02d0461070628a8784837f0fc41aa411d830604720d7c4fb0cba13ac274873f0bae0476273811c831b2f6c8674189838a11cc2a3417d98ba0c8c19284e104bd05be2a2809103e5059626d88ca82bf13243a541558d0a3a7209dce9d002a10e208fcd9d2066431a08ec5bf0b660e5c2608764821304b434240ff86b620ea07ecdbd1b3a103c20884e32065033e067858300a225cc4a680ff1c3e350c374807f0b4a165c2ed89770cc2257c7fd8f2d1a6203f44b840ff819e014455089730f16131c07f84e9184e30a403f85910b2e17d44bb8395089e17bc4b840ff819e16cc263805112e613b426c8c270dd201fc799859712e225dc2278c2881e70e1488040cf8bb218d42f88bdb019e03cc5ed90cf00a230bc6149035185903f67ca82d081ef132485240f381e613a418b85a10ef903ce24d84c50a5a13b426b873a819f014406740d9805a08ca067cc23038230ba061c01d08b2030a066cd8d019a0f3c3b140cd9b1a0ef43b640bd8f6a16ba052c4ab0fb102765048a05089e280a04dc917147e04245224075936227cc4e540578d563422021c2371a3500fe65e8cd50f1232ca01ec05108be08043cc403581fa22540fe88b2805b02f420b4001806a0b6c000802d00b2425c798909d013a10041a980d8806b00040198071005a1ee408e8035002e0d2c79a80591e62427400382a1013a037c0ef83f1025a3d5c20040358f7204740008033005a016404d809d006a0534798909d1faa015c06c80df007e106c037803d0ee6010c1f78aa101fd010e0008033005a00d47ea8057007e1ee408e805901360274798814d213a036420d806f007a1dcc06f8f83090616643e7403d84ca16ec2d54035800200cc02c909d01b204847ea809300a209a2000c071005a010c00b803506963cd47ea80590126027400082db07d601d401e8315068a133c330852705de210c0288cf1193633fc0aa8c5a80eb01648698000807b00b402c838d005a010c02c809d1e6a000416d83eb007a) (ReplayFast.packedGroup 6 0x31429580d4821f1e4c30c40d59d9a0e3406a80151f8e121c6298749001a043c0aac2c31a4504d678b8155038903566298ecd071a196409a864301a904d60b781f7026905be7f28fc6826b382c766838d0e92314c7158fc7090e0d5428b816f04fa04d20fac001185505be0a881f51b6220ba062c61f113a0d52040c7010fcd010e24c84cb099a14740408271047e0c941448dc10726010c048854507fa031410881f080870c941a382710a3a133411f82891b820e4c310809105c2132c262849d09320bec864816f20723a3c0b0886705ea39241738043017a01440fc416f8a8a19040b780450ce90a261388288864b09c428e894680e3251c038862085570ed471b802080130b6c00482aa84e309c426280010a1605ec15c8c1284e31474827408184e202040008175056102061388175064a04cc000808100f90c960008ff885f7008417a4271800209c4144c51d1a4509c613884c5182509c628e84cb098a0d1c6e083930c82011211fc4cb098a176211ac235013108ae24e84991631049e09b812711b907e609b812711b506c66ef8f4b1e2106ae1ad87490805042610e86af02e624da06ac2db0c7a0a22056c271059d020e00080a0810308fc0bd82db057e0ad400081b10102020c06a800102f60d6c13182b9182602b42e88d971b821d746074083800205ec04f800906b606aa040c00102f6027c043808301023774004835b021206ae3b586d2821308ac000801f017603543468109182638c41b240d787c63d9a004c0331bba00240bd82db14423fe44db80d7064a198413182ef01ba0ae40d58c130ba216ec60781f91b2e38c417d87e9014106ae0bd866105de00cc13182b9064a0b6c6ee800b03b61c6c0d585bb18250c961ad8037007e00cc0bd866104c60bbc15c80ad0066304a06bc2db00663fe40bd8ddd006e0d6c705832501ae42e41b481311825035e1ad8037064a035c01980a102f60b6c1c6866104c6366415c81b11b2e01fc60985d1181d0c9601f832481bf003c00f80de831313f40c4436989121d7a0d5c4ff03560bca1b2c5a50e990d4e0ed807e869b016403e434187421d3c246863720950cf60e282510b1509f63bd873a82cf07ac46e897702ce257a0cdcf8104fa066a164c975104e0de44b941e992ee25cc32582c8830f07a427181868363288404f808503610cde02886e8866b28847fc8175089a3ea2196c3ed06a90c9615f81de824f0c9409387cc864b32cc63e81251aa90c8602889652076262a02bc05720390c5e266803e83f319240fc81c48613093404c40a388e2028c0e2423d847a0a92183c35505fb3764391861885eb01444b6406980d20d34281872085d30d6c3b842e58dd614da171c95d12da25644b783a912e10b7e61f823b18350b763c08f4885af18dc31685dc85a3307c62542b985b63fe46ee858085630d6c35242a589720bf20c8c8e103210a863de89bc8527006c1d2856e851307dc41782e10389022e045872483db38440f281ec850b20ac4bf41cf988a08ec60e40e982a603a40e7428188d211b42378a5084e701b4863426f869609a6291803e84b71d1c38f846684b3065450b8e170ad1094e0dc838f00ca14ba0d9c4eb036502f620c80bc819b1064066424f80a61f3a117c4a9072108b602985f282ab13fc0aa422b830a1e0a0f4c1830f35079e3a4835b0f3102fe05f89ba81f3055c07c41cd8cc217f20d9c65d0365070e0c2825881872d240618272832326344c3845711c501b60a7815700d9043e0878134830f00bc0e2415583ce26620a9c62f04b504b63178f968257245c489841f10e101166ce86210089045e6688d87079235fa086c67f088a064408b403f800200fa074c57b081d022e16e822c8047008c045833c80b70fcc06283b2807f016c2e8803f1e8a00fc382852b007e016c26280e90cbe370484f874b0596099423b8f97030d03a601f8e0f01c100fe295805b025600fc09c8ded1ff20dc407482bf1e9903a67fc82db144205ec4db80831c62377407485d1218d03a62e882db02aa171c6078c1101a60ff406380e9148608044ce403f82560b6c02d85cd0b76161c2e8803f0a561a2c0a6909f014e043417d8f33028e3bcc2fc410d8256016c2e885cd098a1d2c607909f029a04b40e681d502a60432074c47d01d2070a0e6cae1021906be10c847a825b016c2e6812b0a563cec262874b102a215c429845d182100fe02d812b0e920b6c29584c5007e075415982bf0ba216ec06e868b213e13b43a58039181e029c0698e170abe152c4dd843b11f900fe26281bb0ba2171c2e68f3b05de1a2c2768147007e43b4069403f81ba017401f412b80b6131409580e0821b07fc10c89a90219031683783fc80b7016c062812d071a37b2096c05b04c604b20c5cc13049a2fda096c05b018a09ec8688e0f056605fc333812d182608bc2bc81ae825b430c06e8bf70b923702062c05b03160b9c16d80c51bba3fe460982630b01031602d818b05d20acc16081d5018a28ac7038c1304c604b2062c263182630f46ce8393018a0d1c02241af908601540f48f8a8317016c11f85190a5214ac00c805b0a0e0ddc3308f3b05de052411581af06e228ac0d0818b08321efc0e6837903a307fc4cf41cd9016213420f84f30926213a0c5c18b06f2291c45e891903a227220d7c22b003206bc20c87bf0b06)))) (q (q (ReplayFast.packedGroup 6 0x2a8427e42f395420bca17acaa1095d0bae550873a85c72a843d1429795420a5a170caa10a1d091e550824685b72a843db42c995421602163caa10f1d0b0e550868480972a8402542a395420a8a15fcaa10b150ad65508586816b2a8405a429395421592144caa10a2109fe55084c084fb2a842394271954211c2053caa1014d09ae550839684bf2a8418241c59542071201fc2cb007d030e78d83a11d6100760618c73003a299c22e8a6280e30f64038417f82ae211a03bc0771c1d03c64b6896f1ce625c203bc2f1056e05fc7a18eb5121a019c3c885bd00ee07dc07840778b92098c15b817f1e7a019c21481e90832014403b896d05c611544b8420b95421f04119854d041605320c4caa10b96062212ec6a11cc503f655080fc84af12341c941359542199429d80e315c2022409a415b88ba056a12ac53b1be607345ea424f9542014c29d8727095e0c1434b834c843b2a84195416182c208645e141378002304a038c3d7026100fe0008bfa807700ec65b835917f500ee01d8523007600fc65a805112e614844bb845d026e237201fc03b06b6383c108403b8076383c01f807103d707dc6918e63036901c601f803b1c1e0444691403b996a014401d8071195e28ac0f58339026e0b24295816a83d70d3c038c03b068e0e4c01f807117f500fe01f8c9e80772a846558cb500a2024c0888c9101060d1c6278137195a00ac7c486730cf61b2c3648f7d05b210bc44b8131191215cc01d816a83af00dc462419b9542066a0d4c21d03d60a2c0eb81a30352425211fc17704c908de0a9856e821305ac084419f86ae0d541c1826a82bb05740cf83db0786360211ac5af07aa02f41ec8d86825f04bc85342238b4a1ba2108c05111f507e600b878483bb060c0ee41ef801a0a4a017c62d005d07a632c8dd883cf10941a041598a3e0c5a088c35b022104ee1ad87491542195c2d6408f811e0ff207cc15901f1043609d8e2e80830afc02040df8302043205cc0df017103d607a81c8839b060c0e6402f8c7200ba08ec4c7023906f60c181bc83c7165c86741cf86b6073c0ef417d82fa3c320e7c11103ad06d6395835b1f0503fe4e389bf06e60dd407f419b844e06d209cc03707ce39e2088c1110a5600040cd8ddd209d0446000819b1bd200441a5803f0002066c042813903460754088821d1845066e27d819b039e408c27d81b5002642e43af81971825073e0e881f50002073a0e8c03f0696020a0cdc52b03363b1430d90068223044404281ab80023ea2088c4fb02223d340ea8ec5056a401a0cdc0010356066c0e7c049211506ae2e3819b899606ac0cd8760835706ac0fa41ad810a093a0d5c26f0141066e0c184cb0caa13ec305871f1eee0baa0c3c3b50f8505860e8885482bb067c08b413180023012097c5d1002d03f618280a700f903c616382cf05b61cea05fc15704ba0792045c65d0bad02062388234809f1e5c11340218cc2098c1e340178a46005c1ad87490a2a1c0200bcaa10a9e155426085110042155c87d8016808f0d6c3a48222802f148c1ad801700fa155c0238c3b154215542a7874909d2171c05380db0efa11c4607804f04c606ac028825f103d013e86f825702c9011e1ad8017154215542a784c50e921454023804f046e103c2888700809f148c19b404789b2148c03e85bb0aae15542a78081009e2a841a48511025e011a040c4d90ef9013e2a785550a4601f42e38aa10a22008601083f305e901260fa84db181100ce0198da8807300046104017976e005a011c00104c6004416d80510a92079c1ad81f70072155c2e380a70ba213a427b80db09220204327894d05be073c34d807f0dd20dac0cd80f1009e419c011814f028e3adc1678ed68073098c0088c130072199416d81f708e208ac0458187002a07bc3db814900aa3b5a01cc263002207dc75e8665009211fc01c80bf094613ec0f640bf86e201442a481e7017e10640f440bf8a3a1efa01cc01108fe098c6098d9d03ee3af433282db00a215240f384c10b923e6c2db879f18861e8c1a586e901fa43b47998f5b028e055c70b80391b6206b405f404984c6304c00881f700a215240f3835b032a1c740c98499094601243d682d10b92310c13f86e8802307dc09889471a4600446d88255029237ca008c00109f61d7c60990b909f61d7c0988011128e078c1708d23185630f4808815d1c1e05fc219816082bb014416441318106004685c8011000205747fc8051042204c40fc8ddd202507e6803817b03f104c60fb82e91cc605ec098421183ee16e2008c94705c207dc008800103ea01f460485e906090046108894705c2348c1a390b9014a0da41c986211e0a02446ce80110c8108464a382e11a46029470782f11b820da42e48211059e251c1708d2303ee098c381827504a9084669182f10c0e199c4a381f71b321e740008ad505a107e627d901a82ab055417f41dd8d4237aa0aacee92165031639390ac80cf314c03381371d9a0e34162815480cf3b3406283471d9a0e3406280670cb23b340b78def0d660af4714416f870209aa033ce0b00ce3fa46c981dd1b6207e2033c16f1b42382c06286591f8e0b140fb81f905c2019c0e285b50c3107e6629882e80cf381c6d880670e4505be7f1865902de3d6c72485e70c3105be32c8fc70852430206accdb0615031606a82c51f8e) (q (ReplayFast.packedGroup 6 0xc4014846f08d604e40bc81330226018a09cc02902433dc4237846b08d228fc5148113064a04cc4298177042a2812019c0310052000c237846b08da11a42678033068a048451f8a2914721f7c0a0811306361bb4099831f0fe1048601981790266044c06ac46f08d6018e1c08a268067009c1a2800308da11a40198a8715da3d7c7b18b7f076a2bdc13b86d480670d1400180331ebe011c54e403380060ed41f28033024a2ecc5c9844b220900c60148027055a046c0188299008f0494019c46f08d611a448789171c7e2452018c0310406000c7b1829c80630a64090811b079e0a7401986f7006100ce001867d220a3dac1024031800611ac234846308ca0edc2fd876f040900a60148001152100a67748002804f00045414003804e2b3c0138033155e000c56b803100520b6c1ed837b068a2afa019c02700662b1c0018ad705b623c45674033806600c4013800315ae00a416d8345159e0dec55f40338062009c0018ad700520b6c235846915060d145678abf079a17fc3488acb0daa00cc372812108c900c60138ab905b6009c56783d700620b6c25f802700062b5c56780d50d25010e37286c51f3d00a6146802780060b6c01482290532074c021811b07b604947de8243004d010e02182050bfe0a3c15683e7019e0a6a021c8f1053100a616d80470972010c014802b0dba0c2c36286e50d262ecc021802905b6018c02340a588de11a451883811445018e01584b906161b1437286930d921a7435f869f1ba60c0411d8b53166a1cf434382671c422c8a014c043008e0b6c0148063068a02940638138814b00a40318345014a2bb41f380cf172d04e65c98aed0d260cf47de40a58052010c02382db014a2e2c5c186e70dbe1a4c5c940a5868a018e16d804700c600a45ad8043008e000c16d846f08da2d942ff86930dca1c543638b1f014a05bc0f4833914a60e8452640a594b20ce4237846905020e84525406396be23c45b2402980860b6c023846f06661b54372869316ca11bc19986d50dca1a4c3668b83176611bc19986d70d3a19ec01481d31f7a3dec57d81210271010e02180a5076a0b6c0238b65066a00ac36e8bb30176018a0eac46b08d243fc19c8a3e8087029402382db03aa16142378dd30d2a1b2c199804283ab011c16d84b9014a11bc1a281d5172502961da82db008e12e423785ff07ae0f041ed80a516be0d140ea8b8a814b011c16d85ff097202941a08ae6814b0d1423780a515da07560e98dae814b033c23781d31b5e2e5a030c06108de11ac8818336808f000c0008aa680870d145c94003862a000c16d81d5008e010c55c820715ce2d945bf86d50da21b3433680a516be0f045c140a5814a13145b440a5855a02945ab846f08da0c645b484d30aae13b2052cedf080a029425284ab093a12cc1918361058d000e02382db097e0bdc00140639f462a72001c043008e081c0ea82db155e000c1eb8ace80072b3c146846f08d611b42348f9f0d7e1b1433586cb0cfa1b94198832f170611840018495158e17ec18e80a51575010e023831503aa0b6c16c8043069212fc5b7834f159e2b4c2ab80631f3d0d2616c804308d611a455c8b6316ca0f345bf86d50dca11842fd8b690aae126c29642d9851a0ab410184bf07a20d3a023c207062a011c16d8abf16b62bb45c9846b08d20b641eb86bf0d8a19f43728b8308c62e2c0908a9500660da2052cedf080a12941b380a4840f0b6c0ea8047062a081a19bc46b08d2441a103c20706de0d2455c8abf15a613142ab8dc7159e018e35f86c50d961b940318337156217ec3b0434986de11ac234836516b6371c5c983490d890dbe1ee83db16c90d961b284bf069d0d96235846916fe2a8c5b24349824a156a103c28d040e0ab425f83dd069d0c5602382db069613341468207053211ac2348b7f0daa1b34372831502360f6c88343159ec20f9c1da8b830409011e0ea82db068e0a3402383490559011e14d84f908d611a418a875f002e0a64023805105b20f5c35f86c50cfa1b945c18463040a049421d811b07c625ea18ac5fb05320a3e235846905b20f5c6a041d585b607541a5828d0692081c14e84cd08d611a418a83b516fe0a6436a86cd0dca2e0c2318205024a0f9c08d41d584d20754147434f96fe1b3c7ee41d584d22cf41a7826903aa0d9416d436988da11a425f802b06161afc36286cb0dc22dfc2118b8e86cb12fc015834706161afc3658b7f16850d3e1348ab483ab0b6c0ea83b516ca0f6c1e08ae716be0d0605d8fa3152107560dd83d107ae0f1419a8bc105322b3c5d9802b068e2e4c1a08b7f16461b5c0ea869d06022d4a1a0c46f1a761b5c33d8f7b024200cc54e433d8d3a1bf219bc46b08d2118219ac3d707ba2bea16dc0011555091e28d8513048d0b0e161835b042e28ca161c99b13fe08e60bd80850002027a0aec2c305b504c62cb8daa822f045c0ae8ca9026100e619a8131047200e219ac23b0ef10cae5fb89c0822f057408b81310782332a192caa12091013e550804e844f2a8411340479542011a18bcaa1067902065508080860b2a8419a40a39542028a12ccaa104b1094e5508252822b2a8408a402d954200b207acaa101e907f655081fc83832a840e0408f9542023a017caa1005d072655081c881b32a8406c411d9542047216bcaa105ad0bfe55087f885f7) (ReplayFast.packedGroup 6 0x3b9c5158c3d0e96303201ec52306b6008c000805103ee04bc178869b1849008e03b826f004601ec01e40778002198406185571855008e1378077004637043bd80c08187402c178839280ef16f4137802300ee03063d98fe0817b136c26281c281533c5c07e406f8e4e097a030c1111cc500ae03780a906aa07dc0378385005618e431f835b031227e40fb806f070a18c401585d12016000403086390c7e0d6c17e8189200206a40ed81f72002068c1658c2281770004616406f86b64232015c35b000201842f8849b029a13548458a21015218fc1c285471bba0994015806f09760982037c5f1049a01bc5bd87ff03ed01be0f083fd05060b0a015c00109aa0d6c24d83850a8e3774132838d010a3ea40a6908b144218fc0038ff30976098403780510e5200ac172406186b618e4318806081530d6c84d40a59da2028c1064087832a0434058407380e606da040c35b0e9213a4275865d08ee17bc2d3826b0a06028c38082891b7a04fc77a810080e3377c1fb4067895603a2031c44302d500b613887fe80531654014802d00c615d42f68ad5035a08cc00d8ed100e1018e32a802d00521872016c02d028a00a4308860b02220a1c18b81cf03ed00b6014835b0aea020403386110c160444031802d04a2071429581f680cf00a47f48067018215d406c85ed01c9019e0338029039d019e014806702ae15d404082ff033502060d68085061101c60ec80679c120ba2031c1850dda021c0404049803608940dc40298c2e1654309860d005211dc258857504da1ccc00d81dc805300a4306861703c601242ba8d951fee3dcc6ef81b113260aec1368063104a237440880f080c7183430b81e30aea184c0248ddf1fee264c0318dd501a5018e306861703c6377c2ba8f7305761654118800d1b563654066896d04da1f04361404980923d8c2e485c518550126024835b00ce184c30b860d0aea0d5c712838506aa16542d384770b8a1724206810505f6045462e40498c2e15d403182bb04660034024406383ee018c033c61700e101262ca806706aa184c3068575030a01c402485a708ee17142e482fb0d4217d408a86d91b9230aa038c06706aa15d430682310362006c1af82a280cf15d403380710465019e0338071801a133c0984067857607dc2ba823100c7184c306847680c3131c13e84ec80931bb419d8430808f078422f86a08007000c07d404380063d4201dc0030c5500ce309860d038900a678f80291c160842018c0c508ed00a6014815502ea382c00082b0805300a46c981aa80530b1415e808306e20d6c705806700520d5471481ea805307dc145805106b604441758e63044600a4190402b88321fca014d01712bd009e05e85af046a01c4668401986b600644298a05041e25ca00cc35b003211744bb8857041e282200cc05111b9000e01d800300c2010c00c802700660292013c0310075006602180d50075000e03080490032000c01385c515fd009e0138029005611ac2348046809301245e640618052018c1ec8bcd0052018c1ec806100922f02031c01915fe000c00c80610b8a2bda030c01900520f4c1e58afa80931714001403b88d611a451f803b08de010c1c190fc8077014401d804308de11a41c28a28807702a402180290606000c236846900c60e4c19c83550996012446e8985017600ec30b852d0b4a198415a404980860e4c3a4802906060ce41aa852b04d2000c030905d0e8a000402440619f362ed42b88442807700640148303004e2d3c01d821300c22d4a05dc019004e048c0948afa80c711a4031898b12ca086c41640638086018c19c839280c702a402180290606000c2c186290c4611a41aa8e8d0a0e14ac1c9829f0176030c53e806313ed030e74682170006160c314862308d227a450f80638c061cd43548ec7033a018a05dc469103224c410d89088153006409040639c0e20da00cc0190006046c0318029060618cc1aa40198006046c2b980c31c7602ec054806300520c0c23784690bd60d5426581130c22145c00c82e10dda28a208dc0630176030c014830300063edc22183550ae23e6a061c0bb0152018c02180290606000c236846907d20fbc22184450c6e18b40a2814f1e360a041c28383037e218453982d7043609a47ef40bb94b202a60218381000602a41f780bb006600c205dc0a908de11ac00183ef1b82282c021838d0716216410d8a548153010c1c0806300520c0c001846f08d611b41aa80a90226197c06e8279027a3a0a054c043070211bc2358a271d9e0372031c04303aa0e0403180dd03aa197c237846d1d0610a451240638086000c235846907d20fbc03180a901760d7420784110c6e053c2238a3e8177010c00183e907de018c87f80a988de11ac054835d144e00ce0f3862f006502a6207812d0821018e0318031808611bc236803080c711ac236846905020ce4537404380c6046c014800308d611b423480c3045202ec02181710c2e044c1028f9f0d7e19f417c839d0ada159c05482951f363654122842b07de36f47a58a6e808702ec14c8029004e11ac23481290086118a089c3e90ae61da205dc29900520efc102806302360ed405d8fa30539030e01483031d29018e0138029005611ac234829907b2011e09284630dca2292019c62d018500c61c08a24805300a40198ae7004e00c40238b648063))) (q (q (ReplayFast.packedGroup 6 0x241ad87490a7616ec29282f5002e2f4c004853b014e008c1ad874904ca3c7404d802d0a0638440a8814901121a9a016c00906b61d2429d85c700461974380828907ed008e002802304ca0044011800909d213ac1ad87490a76029c2f785bb0a4a171c17a80170cba00bc0d280810146029401681c10062033c0cf40318002045c195402f8012005c0ed4023801213ac00b865d0a760d6c3a480190b4e00c423b808b0ae2167200cc00909d613a429d835b03da04745ed86f5034e0d32004c65d0a7639d4019835b0e92197473a80090a2a07e2004c0090cba39d41ad87490a3a0b8c28a87be8013197473a85230cba39d41ad87490b46119c2ef80230a76141c00487ad000a00640288166804714ec01e835b0e92197473a81f90a3a1c7c00487bf04fe03b401c84f30dea129c01180e31c221c640c7802f047e09943fd86a71d6e385c19f804e807b197428a8e748073197473a853b006714541ad87490012429c32e851d052e1efa016cf0d023d008e0a8822080430d8c0084015985e0d646a4401380022fe2008c005001708441ad904e8013091c07540058cc201440008003001204dc00580050022367461580131c1e0bbc738817b11ba251c3d780150332001c5ef4015826e07dc00080510b460ca46f085ed0322311a009cd9d03ee0b9c00987af01e6251a009c045056e004c7038195059229fc1d640138a0a0b3413a815c802300140fb80090cc2169c32082630b620ddc23b80331b1602b2002c009000200141318c2a800b000c0048137008a001400882c10cc20ca415981188023000c00481371b3a00142a0866105de05241b68045068e077a002c009026e000c0228001033206540f29033002600540d0834718560ce4002400b8012000c33086c08013000c000866100461d2401e80111be20524004800b09d613a41c18db70a4202ac6cd80b103660964604400b8022008c00489470002302424d84db1c5e065c845800a8013004401e800300420e0c00440219e0a136c70386611be205240a382ed03423aac2d881cd08ee0e1c70a80bd20fa0daa004c0031e0a136c01e8e070cc20044176800102be422c00480fd04ea3fd2004c0031e0a136c845874b02be00f40088ec90d2e002412f8e1506720d52004cec900063c1426d803d1c0e047400882f10cc2362c01180010042309c3ba90df057e00240038038802300f401180030cc2098c2e885c7008200b478281a11c0e024430784db02be437c08f80451b3a0e040358241002a0ce40a682ab00b600140084041870604bc6db403d8006151429c802d82c2008e5e38002802301441424009835e1372001c0110cc200241178003026e196c2ae8e75032a065c29a800b829616c2001c66100060bb400880091b160bc40058023056613ac1ad8749045e00046048e2f1d3a169c2d88015000e021c1228553184a07cc07f402386b61d2400081f701fa031406d82ce801719840018df102920bb400484eb002208bc00082550a761d4470890e7015208bc27582550cc237c40a480e321be005429d8e11023a0d6c0a382f11b161d240008051034e00b4003873f0e02175c2b38293085a0ed401c8c2f04962f9a001c00909d60d6c3a48011045e098c2dd8003049238bc86f850d03ca029c0b2852521ce00542f7850300e6001602081de8007171c2dd8263001213ac1ad8749002208bc00080510cc200140fb80fd0a4a17bc15f800b0e3a2fdc1be80c700062084411821f180d000e02881ff012e025449d887d1272250c16a80e70216000a005c1350e1900162e385d104c60024275835b0e92004411780010cc23cec00582af1d9214ec127875108fe08b41b880a70c1e2b8438085ef181e431c1458005025605ac30080d3090a25041fb864b018e07ea005c011001219842e385bb04c613ac1ad87490046158485585350bea076c0ef871b0eaa0b9c159800b0026089c0328351061a03e46d540238b76174413184eb06b61d2411786610aa6076c0ef80a70a4a01a4173850304a6012c03387008013004433080231e76015413180090936017400380dd0166437c38d80010472434401e8a2b1819017602a80090b8e05342e88263000201745fa874b09b6437c0af811f045600540c383fd0655017602a80090b8e174413180230cc23cec000805d0eb601c45fb89c880bb008c3308f3b00020864100805d1bba224c47580c9131d017602a80090b8e174401186611e760004065803d092228ac606874b0456325c13d40098046198479d8001001201ec03b805d180501ee09b805504c600040bd82b8801304dc02a82630046198479d800701ba064c03b817b010a002203bc055000200f461e90d1145500f6330803d07260b9c79e40558002198402a4023800219840118055a0160bc4061807a80471984011803d05ce07dc0008055182617442dc825680ab1984011803d05ce098c00080770726181c79e80550b4616841bf85b703ca02647c68bf680ab008c03b8661007a0b9c303826303ee00040e2805504ae17242e882d080ef198401e82e70002098c15c403d9c1e0bbc0bd83928047098c0008023187a171c6068e2f0e9637d411582df0c0d008e0288ee70dd500460008051004600f403b801101063a4c3754083987a0a9c6064077807a008c000866100ee402c178807b9456309203bc1590106) (ReplayFast.packedGroup 6 0x2840048011000a002c0008077000a06d2004c005036a00242c78595001a00440028055008e01ac132400d80223c7c0048597000a0d6c02e8217004500261c2801121660034009828b002242cc0078005002e27fc002800f002242cc005837100260a2c00a82650b4e0374004865517b20d54867805f004e0bec032401781ba002c0048371202e0e6c20c86690d760d54299805a802b008c80b84190319004e005861e801f00141c6835b1486085c502400d8016013c32a8009070a0c1c5ec801b0166023a005c00b0056018401890d30369002e01881f480130024005803701ae0004510838d00120d2c1a2800b065a10b47d680af09320e143fe817f064e3ea439b400b80a200241a580010016004400680531bba40040ed81df0686069c01c800f010a0d6c5ec81f102be0112006c009001a17242e281f4801b00040e3800500160024006800f8ba2012c132400d806a004a005c00900020d6c005815f0ba23022005c00900f6000404981f5188e17246258c03054a2fba004c00106b60054004800b001e00ac264849b0b9a003451081fc801b0054002800f0b8e173400488f7001a033c015835b0392045c3f5400f802a00141328017001e0c4c0048015000a0d2c1c2800106b6006400e85c300ee087200ec1bb002e003c0128009002a01ec1a28385071a000404985fb0052023406984bd1aee02dc38b86791f6a2faa00cc00f006e0024002838d06e2014403f8021024d005e000800f006e0d2c3f390cf0012071c1a2838d00023fe4224801d188d003e00780091b5600547618345070a1f9c24e8499000a09942d380170206045c7c680b9005e02140cb40179b7a02340778ffe801f0024002835b0fd5002e00784a11b55002600080090302304c1ad83ba8013000400c8bed005a00641878311002a00141a2838d000200241f2859704ca2f8406f816a801300cc016800b00f60d2c1c6800107ee005c0e58009003d005e0198001002a0fdc00c800b0b76005c039830f00020d6c276815f000a01ec1a5838d17e617fc242804f00ea0992019c02d06220054002834506960e341ad8ee907ce00cc0af85bb03ae02cc03c82648067072c3f38062805b0004182401f890a17fc625401980020c140058015000a0d141c6800100323ba42e385c30b2e00b400f812b02d604a40928e8d007d00b600c80150b86001400585c70b060d141c6800106e200b400f80d102560b4c32682a9206e056c35a86b70df218143128627006500b600c8597002a170c00585c7071a0004242801f94420eba00cc00106b6007c00c802d02be3042016c01f003201c200fc02b020d00661878311002a0d141a5838d00020d6c7fc80190e9601a43f3845080330c3c09b8001002a00141a5835b0b7617340a6849b002228840ed81df05e6006c3ff820904c9002e1878015000a0d2c000835b0032057c0a6849b04ca012400540198002310a00ad0d300320d2c1c2838d00020dc400a817d095a034400f82dd090a00ec1c68019070a00540be834b003e0b7424284ad00f60d6c5218509005a01040da403b82b60c14095401f871a00641c2801502fa034a00ac01906960e3403e801506a6007c00c838d007a034200fc01f071a00ec45d40418082398a01dc16d05a6007c1a2834b070a0e34000835b0fbe290c51489e10ca214c416e803d148a28e42cf80330d6a407418290a08067010c01d89f10bc23a3451f401f871a0d2c00c807d002a007c1a9800106e200f40198056807b005403e834506960d6c188803d03b61e2a01ec06d04e6264c1f280f70bb1007e00a8019068a0d2c1c6800101a222a42d2801908421f444ff831105ba01b478d809d1851005603e801906960e340008183005a005406888a9084227fc18882dd1ff20c1419f82a11851005603e802d002a06d400c834b071a00041b881e1010a3ea400f807f0586077c145803d10e1007e1c6808500023ea4510818306960e141b88311061e00440d381a500ae054c00f804d0829015e00c812b05ba056c242401580fa00b40ce8183003201ec1a2834b071a00041b88093084206d40f082c31ff20c1400881a3002a111416e8108802b0f9c1f28f79002a004c5f38c17047a30a2016c1b5071a00b45028001010a027c0b18ff9071a3ea40ce834512e6245c0d186af13e238cc1488057147d01f61a5814280f70d2c0008c49002201ec00284c906b60eec24d814d02be0d2c0008265009328840ed81ad041201243ff407b869602ea03bd001068501ce510841480e30004623406b837a2a7a034ce4d0d1e13240c084db0ab21d2c6d582f50b2604ea02ec0dd0eb6004a018c03100ba019e00280e080cb03d421d8b2680bb0d6c0e8801080b70ff401382c2808314fc2f8854309e500d61ad80350f9203247b4401f82a608dc00f83a300810156029825c809f165c3d4401f803e07ba025c18b1855011632a810e8083014c3bf4007800e127a01ec45b02e500e632a860d0b2a096a019d001036900c62918010805f03740ba80b4805b0d6c521402381ba2264009402185161a6200cc001184d005e1ad80f680130e840b540078ba2000e29d835b0e921974004801709d213ac011800302d200642d384770a4a140c708870d017e082c0ed807c80070024274853b014e00bc131802103da140c016800721be3c14001402f8022)) (q (ReplayFast.packedGroup 1 0x6d40018031000d000e03381b5002219744578749036a019c001853b00de00242e280670022148c02c8c2f185a17fc61440099412085442b40018002) (ReplayFast.packedGroup 0 0x800500ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23682 : (runProg 6 (evenMask 217) (s23682,get4 s23682 0) p23682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h24 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u24 (R u20 (R u18 Z971 18) 20) 24)
  have u28 := (R u24 (R u20 (R u18 Z981 18) 20) 24)
  have u4 := (R u24 (R u20 (R u18 Z982 18) 20) 24)
  have u52 := (R u24 (R u20 (R u18 Z983 18) 20) 24)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23682 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4720,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R (R Z5711 u36 36) u100 100),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2191,(R (R Z6744 u4 4) u110 110),Z2191,Z2191⟩,Z3196⟩,⟨⟨(R u79 Z328 79),(R Z4941 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1494,(R Z5942 u52 52),Z1494,Z1494⟩,⟨Z2477,(R Z6990 u70 70),Z2477,Z2477⟩,Z3420⟩,⟨⟨(R (R Z590 u4 4) u28 28),Z5137,(R (R Z590 u4 4) u28 28),(R (R Z590 u4 4) u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6160 u52 52),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z7396 u19 19) u52 52),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5402,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z2058 102),Z6596,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2961,Z7836,Z2961,Z2961⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1241,Z5751,Z1241,Z1241⟩,⟨Z2255,(R Z6817 u4 4),Z2255,Z2255⟩,(R Z3229 u110 110)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4975 u76 76) u90 90),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1512,(R (R Z6018 u4 4) u52 52),Z1512,Z1512⟩,⟨(R u113 Z2529 113),(R Z7108 u28 28),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3560⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨Z1809,Z6316,Z1809,Z1809⟩,⟨(R u102 Z2793 102),(R Z7615 u52 52),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3831⟩,⟨⟨(R Z1048 u17 17),Z5482,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2110,Z6632,Z2110,Z2110⟩,(R u127 (R u124 Z3045 124) 127),Z4320⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4822 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1306 18),(R (R Z5782 u36 36) u100 100),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2341,(R Z6873 u4 4),Z2341,Z2341⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z449 65),(R Z5035 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1541,(R Z6072 u70 70),Z1541,Z1541⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7134 u52 52),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3633⟩,⟨⟨(R u15 Z734 15),Z5320,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1911,(R Z6460 u28 28),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z7677 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3978⟩,⟨⟨(R u18 Z1082 18),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2142,(R Z6675 u110 110),Z2142,Z2142⟩,(R u124 Z3109 124),Z4470⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4890,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1393,Z5842,Z1393,Z1393⟩,⟨(R Z2369 u38 38),(R Z6935 u70 70),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R Z510 u90 90),Z5083,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6123 u28 28),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z7321 u19 19),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3691⟩,⟨⟨(R u79 Z757 79),Z5366,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2009,Z6548,Z2009,Z2009⟩,⟨(R Z2909 u88 88),(R Z7751 u52 52),(R Z2909 u88 88),(R Z2909 u88 88)⟩,(R Z4119 u76 76)⟩,⟨⟨Z1129,(R (R Z5613 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2165,(R (R (R Z6715 u4 4) u19 19) u70 70),Z2165,Z2165⟩,(R u63 Z3127 63),(R (R Z4576 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4737 u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1193 20) 24),(R (R Z5716 u36 36) u100 100),(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2219,(R (R (R Z6767 u4 4) u19 19) u28 28),Z2219,Z2219⟩,Z3203⟩,⟨⟨(R u79 Z340 79),(R Z4947 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1499,(R (R Z5968 u4 4) u19 19),Z1499,Z1499⟩,⟨(R Z2501 u110 110),(R Z7057 u19 19),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3437⟩,⟨⟨(R u15 Z622 15),Z5144,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6244 u19 19),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2768,Z7481,Z2768,Z2768⟩,Z3762⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z5411,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2066,Z6604,Z2066,Z2066⟩,⟨(R Z2989 u60 60),(R (R Z7850 u52 52) u110 110),(R Z2989 u60 60),(R Z2989 u60 60)⟩,Z4270⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4791,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1277,(R (R Z5764 u36 36) u100 100),Z1277,Z1277⟩,⟨(R u124 Z2274 124),(R (R (R Z6825 u4 4) u28 28) u110 110),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u63 Z3239 63)⟩,⟨⟨Z406,(R (R (R Z5002 u36 36) u76 76) u100 100),Z406,Z406⟩,⟨Z1516,(R Z6024 u4 4),Z1516,Z1516⟩,⟨(R u113 Z2533 113),(R Z7117 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨Z691,Z5179,Z691,Z691⟩,⟨(R Z1815 u100 100),Z6344,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2798 102),(R Z7624 u52 52),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3848⟩,⟨⟨Z1058,Z5496,Z1058,Z1058⟩,⟨Z2121,(R Z6640 u110 110),Z2121,Z2121⟩,(R u127 Z3056 127),Z4368⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4856,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1362 u19 19) u28 28),Z5818,(R (R Z1362 u19 19) u28 28),(R (R Z1362 u19 19) u28 28)⟩,⟨(R Z2345 u110 110),(R (R Z6881 u4 4) u52 52),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3263 127)⟩,⟨⟨Z471,(R Z5041 u76 76),Z471,Z471⟩,⟨(R Z1548 u90 90),(R Z6080 u70 70),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2570 113),Z7157,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3641⟩,⟨⟨(R u79 Z744 79),Z5326,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1956 102),(R (R Z6484 u28 28) u52 52),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2859,(R (R Z7686 u28 28) u52 52),Z2859,Z2859⟩,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R u24 (R u18 Z1088 18) 24),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,⟨Z2146,Z6684,Z2146,Z2146⟩,(R u124 Z3113 124),Z4502⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4902,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1470,Z5847,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6944 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨(R u15 Z519 15),Z5091,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1645,Z6132,Z1645,Z1645⟩,⟨(R u124 Z2678 124),(R Z7346 u19 19),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3703⟩,⟨⟨(R u15 Z762 15),Z5372,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2025,(R Z6559 u52 52),Z2025,Z2025⟩,⟨(R u49 Z2920 49),Z7758,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4142⟩,⟨⟨Z1174,Z5659,Z1174,Z1174⟩,⟨Z2172,(R (R Z6720 u4 4) u70 70),Z2172,Z2172⟩,(R u127 Z3152 127),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1197 24),Z5735,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2237,(R (R (R Z6775 u4 4) u19 19) u110 110),Z2237,Z2237⟩,Z3214⟩,⟨⟨(R u79 Z346 79),(R Z4955 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1503,(R Z5991 u4 4),Z1503,Z1503⟩,⟨Z2505,Z7071,Z2505,Z2505⟩,Z3460⟩,⟨⟨(R u79 Z647 79),(R (R Z5150 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1756 102),(R Z6260 u19 19),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2779 u38 38),(R Z7577 u28 28),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3811⟩,⟨⟨Z963,(R (R Z5454 u36 36) u100 100),Z963,Z963⟩,⟨Z2076,Z6612,Z2076,Z2076⟩,(R u124 Z2994 124),Z4292⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4799 u90 90),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1285 u90 90),(R (R Z5770 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,(R Z6834 u4 4),Z2300,Z2300⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z426 1),(R Z5008 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1520,(R Z6043 u70 70),Z1520,Z1520⟩,⟨(R u113 Z2537 113),Z7122,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3596⟩,⟨⟨(R Z718 u70 70),Z5187,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1893 u38 38),Z6428,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z7640 u28 28) u52 52),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3866⟩,⟨⟨Z1070,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1070,Z1070⟩,⟨Z2134,Z6656,Z2134,Z2134⟩,(R u127 Z3063 127),(R (R (R Z4384 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4863 u36 36) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1371,Z5824,Z1371,Z1371⟩,⟨Z2352,(R Z6891 u70 70),Z2352,Z2352⟩,(R u63 Z3273 63)⟩,⟨⟨Z484,(R Z5047 u76 76),Z484,Z484⟩,⟨(R Z1552 u90 90),(R (R Z6088 u70 70) u110 110),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R Z2593 u82 82),(R Z7163 u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3663⟩,⟨⟨(R u79 Z748 79),(R Z5334 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6507,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨Z2888,Z7707,Z2888,Z2888⟩,(R Z4058 u76 76)⟩,⟨⟨(R u18 Z1093 18),(R Z5569 u90 90),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2150,(R Z6695 u110 110),Z2150,Z2150⟩,(R u124 Z3117 124),(R (R Z4514 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1480,Z5856,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6979 u28 28) u52 52) u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z551 79),(R Z5104 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1657 u88 88),Z6143,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2707 49),(R (R Z7374 u19 19) u52 52),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3729⟩,⟨⟨(R u15 Z767 15),(R (R Z5377 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2030,Z6568,Z2030,Z2030⟩,⟨(R u113 Z2943 113),(R Z7765 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4168⟩,⟨⟨(R Z1180 u88 88),(R (R Z5668 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,(R (R Z6729 u4 4) u70 70),Z2182,Z2182⟩,(R u127 Z3163 127),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5743,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2242,(R Z6807 u4 4),Z2242,Z2242⟩,(R Z3224 u110 110)⟩,⟨⟨(R u24 Z369 24),(R (R Z4968 u76 76) u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1507,(R Z6003 u4 4),Z1507,Z1507⟩,⟨(R u113 Z2525 113),Z7102,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3493⟩,⟨⟨(R u79 Z658 79),(R (R Z5154 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1786 u36 36),(R (R Z6284 u19 19) u52 52),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u102 Z2789 102),Z7592,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3817⟩,⟨⟨(R Z967 u84 84),Z5463,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2096,(R Z6620 u52 52),Z2096,Z2096⟩,(R u124 Z3005 124),Z4302⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4810,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u18 Z1296 18),(R (R Z5775 u36 36) u100 100),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2319,(R Z6847 u4 4),Z2319,Z2319⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1534,(R Z6063 u70 70),Z1534,Z1534⟩,⟨(R u49 Z2546 49),Z7127,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3616⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5314,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u102 Z1899 102),(R Z6440 u52 52),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2840 127),(R (R Z7649 u28 28) u52 52),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3875⟩,⟨⟨Z1075,(R Z5536 u90 90),Z1075,Z1075⟩,⟨Z2138,(R Z6664 u52 52),Z2138,Z2138⟩,(R u124 Z3105 124),(R Z4412 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4878,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1382,Z5834,Z1382,Z1382⟩,⟨Z2360,(R (R Z6925 u19 19) u70 70),Z2360,Z2360⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5073,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6096 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z7169 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3683⟩,⟨⟨(R u79 Z752 79),(R (R Z5342 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1978,Z6536,Z1978,Z1978⟩,⟨Z2899,Z7726,Z2899,Z2899⟩,(R Z4098 u76 76)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5577 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2154,(R Z6704 u52 52),Z2154,Z2154⟩,(R u124 Z3121 124),(R (R Z4564 u36 36) u100 100)⟩⟩,⟨⟨⟨Z300,(R Z4918 u76 76),Z300,Z300⟩,⟨Z1490,Z5865,Z1490,Z1490⟩,⟨Z2454,(R Z6985 u70 70),Z2454,Z2454⟩,Z3378⟩,⟨⟨(R Z562 u76 76),(R (R Z5117 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R (R Z7389 u19 19) u52 52),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3745⟩,⟨⟨(R u79 Z788 79),Z5397,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2050,(R Z6588 u110 110),Z2050,Z2050⟩,⟨(R u113 Z2953 113),(R Z7816 u52 52),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4178⟩,⟨⟨(R u24 Z1185 24),Z5704,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2186,(R (R Z6736 u4 4) u28 28),Z2186,Z2186⟩,Z3175,Z4700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4726,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1190 24),(R (R Z5712 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2212,(R (R Z6745 u4 4) u52 52),Z2212,Z2212⟩,Z3199⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1495,(R (R Z5955 u4 4) u70 70),Z1495,Z1495⟩,⟨Z2478,(R Z6991 u70 70),Z2478,Z2478⟩,Z3432⟩,⟨⟨(R (R Z591 u4 4) u28 28),(R (R Z5138 u36 36) u100 100),(R (R Z591 u4 4) u28 28),(R (R Z591 u4 4) u28 28)⟩,⟨Z1712,Z6163,Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z7412,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5403,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z2059 102),Z6599,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2965,(R Z7839 u110 110),Z2965,Z2965⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1259 u17 17),(R (R Z5761 u36 36) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6818 u4 4) u28 28),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4976 u76 76) u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1513,(R (R Z6019 u4 4) u52 52),Z1513,Z1513⟩,⟨(R u113 Z2530 113),(R Z7111 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3566⟩,⟨⟨Z688,Z5174,Z688,Z688⟩,⟨(R Z1812 u100 100),(R Z6335 u110 110),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2795 102),Z7617,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3842⟩,⟨⟨Z1051,Z5488,Z1051,Z1051⟩,⟨Z2112,Z6635,Z2112,Z2112⟩,(R u127 (R u124 Z3049 124) 127),(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4823 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z1308 18),(R (R Z5783 u36 36) u100 100),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2342 u110 110),(R (R Z6875 u4 4) u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z450 65),(R Z5037 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1542,(R Z6075 u70 70),Z1542,Z1542⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7136,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3635⟩,⟨⟨(R u15 Z741 15),Z5322,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R Z6463 u28 28),Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R (R Z7679 u28 28) u52 52),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3980⟩,⟨⟨(R u18 Z1083 18),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2143,(R Z6676 u110 110),Z2143,Z2143⟩,(R u124 Z3110 124),(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4891,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u124 Z1427 124),Z5843,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2370 u38 38),(R Z6939 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5084,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1606,(R Z6124 u28 28),Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R (R Z7332 u19 19) u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3694⟩,⟨⟨Z758,Z5368,Z758,Z758⟩,⟨Z2015,Z6551,Z2015,Z2015⟩,⟨(R Z2910 u88 88),Z7754,(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4120 u76 76)⟩,⟨⟨Z1167,(R (R Z5616 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2166,(R (R Z6716 u4 4) u70 70),Z2166,Z2166⟩,(R u63 Z3128 63),(R (R Z4580 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z1194 20) 24),Z5727,(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2224,(R (R Z6768 u4 4) u19 19),Z2224,Z2224⟩,Z3208⟩,⟨⟨(R u79 Z341 79),(R Z4948 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1500,(R Z5972 u4 4),Z1500,Z1500⟩,⟨(R Z2502 u110 110),(R Z7063 u19 19),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3452⟩,⟨⟨(R u15 Z634 15),Z5145,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1736 u36 36),(R (R Z6246 u19 19) u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2776 u38 38),(R Z7567 u28 28),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3763⟩,⟨⟨Z960,Z5412,Z960,Z960⟩,⟨(R u102 Z2070 102),Z6607,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2990,(R (R Z4274 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1280,(R (R Z5765 u36 36) u100 100),Z1280,Z1280⟩,⟨(R u124 Z2280 124),(R (R (R Z6826 u4 4) u28 28) u52 52),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z414 1),(R Z5005 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1517,(R Z6027 u4 4),Z1517,Z1517⟩,⟨(R u113 Z2534 113),Z7118,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨Z694,Z5183,Z694,Z694⟩,⟨Z1817,(R Z6404 u28 28),Z1817,Z1817⟩,⟨(R u102 Z2799 102),Z7626,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3849⟩,⟨⟨Z1059,Z5503,Z1059,Z1059⟩,⟨Z2130,(R Z6643 u52 52),Z2130,Z2130⟩,(R u127 Z3057 127),(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4860 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1364 u28 28),Z5819,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,(R (R Z6882 u4 4) u52 52),Z2347,Z2347⟩,(R u63 Z3267 63)⟩,⟨⟨Z472,(R Z5043 u76 76),Z472,Z472⟩,⟨(R Z1549 u90 90),(R Z6083 u70 70),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2572 113),Z7158,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3642⟩,⟨⟨(R u79 Z745 79),(R Z5329 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1962 102),(R Z6492 u28 28),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u24 Z2875 24),Z7692,(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u24 (R u18 Z1089 18) 24),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u24 (R u18 Z1089 18) 24),(R u24 (R u18 Z1089 18) 24)⟩,⟨Z2147,Z6688,Z2147,Z2147⟩,(R u124 Z3114 124),Z4504⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4905 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,Z5849,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6945 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨(R u15 Z525 15),(R (R Z5092 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1653 u88 88),Z6136,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u124 Z2684 124),(R (R Z7350 u19 19) u52 52),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3716⟩,⟨⟨(R u15 Z763 15),(R (R Z5374 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2027,(R Z6560 u52 52),Z2027,Z2027⟩,⟨(R u49 Z2921 49),(R Z7759 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4146⟩,⟨⟨(R Z1176 u88 88),Z5660,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2176,(R (R Z6726 u4 4) u70 70),Z2176,Z2176⟩,(R u127 Z3153 127),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4754 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1198 24),Z5737,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2238,(R (R (R Z6776 u4 4) u19 19) u52 52),Z2238,Z2238⟩,Z3216⟩,⟨⟨Z353,(R (R (R Z4956 u36 36) u76 76) u100 100),Z353,Z353⟩,⟨Z1504,(R Z5996 u4 4),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z7095 u28 28),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3463⟩,⟨⟨(R u79 Z648 79),(R (R Z5151 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1757 102),(R Z6272 u19 19),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2781,Z7583,Z2781,Z2781⟩,Z3813⟩,⟨⟨(R Z964 u84 84),Z5457,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2081 u100 100),(R Z6615 u110 110),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2997,Z4296⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4802,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1286 u90 90),(R (R Z5771 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2304,(R (R Z6835 u4 4) u110 110),Z2304,Z2304⟩,(R u127 Z3251 127)⟩,⟨⟨Z429,(R Z5009 u76 76),Z429,Z429⟩,⟨Z1528,(R Z6044 u70 70),Z1528,Z1528⟩,⟨(R u113 Z2538 113),Z7123,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3613⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5189,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1894 u38 38),Z6432,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R Z7642 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868⟩,⟨⟨Z1071,(R Z5531 u90 90),Z1071,Z1071⟩,⟨Z2135,(R Z6659 u110 110),Z2135,Z2135⟩,(R u124 Z3099 124),(R Z4396 u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4864 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1375,Z5827,Z1375,Z1375⟩,⟨Z2354,(R Z6896 u70 70),Z2354,Z2354⟩,(R u63 Z3274 63)⟩,⟨⟨Z485,(R Z5050 u76 76),Z485,Z485⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6091 u52 52) u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z7164 u52 52),Z2594,Z2594⟩,Z3665⟩,⟨⟨(R u79 Z749 79),(R Z5336 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R Z6519 u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨Z2891,Z7718,Z2891,Z2891⟩,(R Z4060 u76 76)⟩,⟨⟨(R u18 Z1095 18),(R Z5572 u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2151,(R Z6696 u110 110),Z2151,Z2151⟩,(R u124 Z3118 124),(R (R Z4516 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4914 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1481,Z5857,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6980 u28 28) u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3372⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6144,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7379 u19 19) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3735⟩,⟨⟨(R u15 Z768 15),(R (R Z5378 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2038,Z6572,Z2038,Z2038⟩,⟨(R u113 Z2946 113),(R Z7767 u52 52),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4172⟩,⟨⟨Z1181,(R (R Z5671 u36 36) u100 100),Z1181,Z1181⟩,⟨(R Z2183 u110 110),(R (R Z6730 u4 4) u70 70),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u127 Z3164 127),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1202 24),Z5746,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2243,(R Z6811 u4 4),Z2243,Z2243⟩,(R Z3226 u110 110)⟩,⟨⟨Z386,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z386,Z386⟩,⟨Z1508,(R Z6004 u4 4),Z1508,Z1508⟩,⟨(R u113 Z2526 113),(R Z7104 u52 52),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩,⟨⟨(R u79 Z659 79),(R (R Z5156 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1787 u36 36),(R Z6288 u19 19),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2790,Z7596,Z2790,Z2790⟩,Z3823⟩,⟨⟨Z969,(R (R Z5466 u36 36) u100 100),Z969,Z969⟩,⟨Z2104,Z6624,Z2104,Z2104⟩,Z3008,Z4304⟩⟩,⟨⟨⟨Z88,(R (R (R Z4816 u36 36) u90 90) u100 100),Z88,Z88⟩,⟨(R u18 Z1297 18),(R (R Z5776 u36 36) u100 100),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2338,(R Z6864 u4 4),Z2338,Z2338⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1535,(R Z6067 u70 70),Z1535,Z1535⟩,⟨(R u49 Z2547 49),Z7131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3618⟩,⟨⟨(R u15 Z727 15),Z5315,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1900 102),Z6448,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2841 127),(R Z7651 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3879⟩,⟨⟨Z1076,(R Z5538 u90 90),Z1076,Z1076⟩,⟨Z2139,Z6667,Z2139,Z2139⟩,(R u124 Z3106 124),(R Z4418 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4884,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1389,Z5838,Z1389,Z1389⟩,⟨Z2361,(R (R (R Z6929 u19 19) u52 52) u70 70),Z2361,Z2361⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z507 u76 76),(R Z5074 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6100 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R Z7171 u52 52),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3686⟩,⟨⟨(R u79 Z753 79),Z5348,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2001,Z6539,Z2001,Z2001⟩,⟨Z2906,(R Z7729 u110 110),Z2906,Z2906⟩,(R Z4100 u76 76)⟩,⟨⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5578 u90 90),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2155,(R Z6708 u52 52),Z2155,Z2155⟩,(R u124 Z3122 124),(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4920 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1491,Z5867,Z1491,Z1491⟩,⟨Z2465,(R Z6986 u70 70),Z2465,Z2465⟩,Z3380⟩,⟨⟨(R (R Z586 u4 4) u28 28),Z5127,(R (R Z586 u4 4) u28 28),(R (R Z586 u4 4) u28 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6155 u110 110),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7391 u19 19),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3746⟩,⟨⟨(R u79 Z792 79),Z5398,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6591 u52 52),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),(R Z7824 u52 52),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4188⟩,⟨⟨(R u24 Z1186 24),Z5706,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R Z2187 u110 110),(R Z6737 u4 4),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3177,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4728,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1191 24),(R (R Z5713 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2217,(R Z6747 u4 4),Z2217,Z2217⟩,Z3200⟩,⟨⟨(R u79 Z334 79),(R Z4945 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1496,(R (R Z5956 u4 4) u70 70),Z1496,Z1496⟩,⟨Z2479,(R (R Z7027 u70 70) u110 110),Z2479,Z2479⟩,Z3433⟩,⟨⟨Z618,Z5141,Z618,Z618⟩,⟨(R (R Z1733 u36 36) u38 38),Z6164,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),Z7442,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5404,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z2060 102),Z6600,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2984,(R Z7841 u52 52),Z2984,Z2984⟩,Z4266⟩⟩,⟨⟨⟨Z35,Z4788,Z35,Z35⟩,⟨Z1273,(R (R Z5762 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2269,(R (R Z6822 u4 4) u28 28),Z2269,Z2269⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z404 u88 88),(R (R Z4978 u76 76) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1514,(R (R Z6020 u4 4) u52 52),Z1514,Z1514⟩,⟨(R u113 Z2531 113),(R Z7112 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572⟩,⟨⟨Z689,Z5175,Z689,Z689⟩,⟨(R Z1813 u100 100),(R Z6336 u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2796 102),Z7618,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3845⟩,⟨⟨Z1052,Z5490,Z1052,Z1052⟩,⟨Z2113,Z6636,Z2113,Z2113⟩,(R u127 (R u124 Z3050 124) 127),(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4849 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1311 u28 28),(R (R Z5785 u36 36) u100 100),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2343 u110 110),(R Z6877 u4 4),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z452 65),(R Z5038 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1546,(R Z6076 u70 70),Z1546,Z1546⟩,⟨(R u113 Z2568 113),Z7147,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3637⟩,⟨⟨(R u79 Z742 79),Z5323,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1951 102),(R Z6467 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2852 127),(R (R (R Z7682 u28 28) u52 52) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3986⟩,⟨⟨Z1086,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1086,Z1086⟩,⟨Z2144,(R Z6679 u52 52),Z2144,Z2144⟩,(R u124 Z3111 124),(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4897,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5844,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2372 u38 38),(R Z6941 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3299 127)⟩,⟨⟨Z512,Z5085,Z512,Z512⟩,⟨(R Z1629 u28 28),Z6127,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2636 113),(R (R Z7336 u19 19) u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩,⟨⟨(R u15 Z759 15),Z5369,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2022,(R Z6555 u110 110),Z2022,Z2022⟩,⟨(R Z2911 u88 88),(R Z7755 u110 110),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z4126⟩,⟨⟨Z1168,Z5634,Z1168,Z1168⟩,⟨Z2170,(R (R Z6718 u4 4) u70 70),Z2170,Z2170⟩,(R u63 Z3140 63),(R (R Z4588 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4744 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1195 20) 24),Z5732,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2230,(R (R Z6772 u4 4) u19 19),Z2230,Z2230⟩,Z3210⟩,⟨⟨(R u79 Z343 79),(R Z4949 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1501,(R Z5980 u4 4),Z1501,Z1501⟩,⟨(R Z2503 u110 110),(R (R Z7065 u19 19) u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3456⟩,⟨⟨(R u79 Z645 79),Z5147,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1737 u38 38),(R (R Z6248 u19 19) u28 28),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2777 u38 38),(R Z7571 u28 28),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3764⟩,⟨⟨Z961,Z5414,Z961,Z961⟩,⟨(R u102 Z2071 102),Z6608,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R Z2991 u60 60),(R (R Z4276 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4795,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1282 u90 90),(R (R Z5768 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z6827 u4 4) u28 28),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z415 1),(R Z5006 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1518,(R Z6028 u4 4),Z1518,Z1518⟩,⟨(R u113 Z2535 113),Z7120,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3593⟩,⟨⟨Z703,Z5184,Z703,Z703⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨Z2801,(R Z7629 u110 110),Z2801,Z2801⟩,Z3854⟩,⟨⟨Z1063,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1063,Z1063⟩,⟨Z2131,Z6647,Z2131,Z2131⟩,(R u127 Z3061 127),(R Z4378 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4861 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,Z5822,Z1369,Z1369⟩,⟨Z2349,(R Z6886 u70 70),Z2349,Z2349⟩,(R u63 Z3268 63)⟩,⟨⟨Z475,(R Z5044 u76 76),Z475,Z475⟩,⟨Z1550,(R Z6084 u70 70),Z1550,Z1550⟩,⟨(R u113 Z2573 113),(R Z7159 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3644⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6495,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2880 u52 52),(R Z7693 u110 110),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z4038⟩,⟨⟨(R u24 Z1091 24),(R Z5562 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2148,(R (R Z6691 u52 52) u110 110),Z2148,Z2148⟩,(R u124 Z3115 124),Z4510⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z4907 u76 76) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1478,Z5851,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6960 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320⟩,⟨⟨(R u15 Z531 15),Z5099,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1654 u88 88),Z6139,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7355 u19 19),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3718⟩,⟨⟨(R u15 Z764 15),(R (R Z5375 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2028,Z6563,Z2028,Z2028⟩,⟨(R u49 Z2932 49),Z7762,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R Z1177 u88 88),(R (R Z5665 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2177,(R (R (R Z6727 u4 4) u70 70) u110 110),Z2177,Z2177⟩,(R u127 Z3154 127),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4758 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5739,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2240,(R Z6791 u4 4),Z2240,Z2240⟩,Z3218⟩,⟨⟨(R u24 Z356 24),(R Z4963 u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1505,(R Z5999 u4 4),Z1505,Z1505⟩,⟨(R u49 Z2514 49),Z7097,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3488⟩,⟨⟨(R u79 Z656 79),(R (R Z5152 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u100 100),(R Z6276 u19 19),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u102 Z2782 102),(R Z7584 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3814⟩,⟨⟨(R Z965 u84 84),Z5460,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,(R Z6616 u110 110),Z2083,Z2083⟩,(R u124 Z3002 124),Z4298⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4803 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1287,(R (R Z5773 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2314,(R (R Z6836 u4 4) u52 52),Z2314,Z2314⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1529,(R (R Z6055 u28 28) u70 70),Z1529,Z1529⟩,⟨(R u113 Z2540 113),(R Z7124 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3614⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5191,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R Z1896 u38 38),(R Z6435 u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7645 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3873⟩,⟨⟨Z1072,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1072,Z1072⟩,⟨Z2136,(R Z6660 u110 110),Z2136,Z2136⟩,(R u124 Z3100 124),(R Z4406 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4865 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1376,Z5829,Z1376,Z1376⟩,⟨Z2355,(R (R Z6917 u19 19) u70 70),Z2355,Z2355⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z492,(R Z5051 u76 76),Z492,Z492⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6092 u52 52) u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z7166,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3666⟩,⟨⟨(R u79 Z750 79),(R Z5337 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z6524 u52 52),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨Z2896,(R Z7723 u110 110),Z2896,Z2896⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨Z1111,(R Z5573 u90 90),Z1111,Z1111⟩,⟨Z2152,(R Z6700 u110 110),Z2152,Z2152⟩,(R u124 Z3119 124),Z4542⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4916 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1482,Z5859,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6983 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3375⟩,⟨⟨(R u79 Z556 79),(R Z5112 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6148,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z7380 u19 19) u52 52),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3737⟩,⟨⟨(R u79 Z786 79),(R (R Z5379 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2039,Z6576,Z2039,Z2039⟩,⟨(R u113 Z2947 113),(R Z7808 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4174⟩,⟨⟨(R u24 (R u20 Z1183 20) 24),Z5689,(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨(R Z2184 u110 110),(R (R Z6732 u4 4) u19 19),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u127 Z3165 127),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,Z5747,Z1235,Z1235⟩,⟨Z2246,(R Z6813 u4 4),Z2246,Z2246⟩,(R Z3227 u110 110)⟩,⟨⟨Z397,(R (R Z4972 u76 76) u90 90),Z397,Z397⟩,⟨Z1509,(R (R Z6015 u4 4) u110 110),Z1509,Z1509⟩,⟨(R u113 Z2527 113),Z7106,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩,⟨⟨(R u79 Z660 79),Z5167,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,(R Z6292 u19 19),Z1791,Z1791⟩,⟨(R u102 Z2791 102),Z7607,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3829⟩,⟨⟨Z1023,(R (R Z5469 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2105,Z6628,Z2105,Z2105⟩,(R Z3016 u90 90),Z4310⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4819 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1298,(R (R Z5778 u36 36) u100 100),Z1298,Z1298⟩,⟨Z2339,(R (R Z6866 u4 4) u52 52),Z2339,Z2339⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1536,(R Z6068 u70 70),Z1536,Z1536⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7132,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3620⟩,⟨⟨(R u15 Z730 15),Z5316,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1901 102),(R Z6455 u28 28),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2846 127),(R (R Z7670 u28 28) u52 52),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3880⟩,⟨⟨(R u24 (R u18 Z1077 18) 24),(R Z5541 u90 90),(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨Z2140,Z6668,Z2140,Z2140⟩,(R u124 Z3107 124),Z4444⟩⟩,⟨⟨⟨Z194,Z4885,Z194,Z194⟩,⟨Z1390,Z5839,Z1390,Z1390⟩,⟨Z2364,(R (R Z6930 u19 19) u70 70),Z2364,Z2364⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5078 u36 36) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6108 u19 19),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7296 u19 19),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3689⟩,⟨⟨(R u79 Z754 79),(R (R Z5353 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2004,Z6543,Z2004,Z2004⟩,⟨(R Z2907 u88 88),Z7743,(R Z2907 u88 88),(R Z2907 u88 88)⟩,(R Z4108 u76 76)⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R Z5581 u90 90),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2156,Z6712,Z2156,Z2156⟩,(R u124 Z3123 124),(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4937 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1492,Z5870,Z1492,Z1492⟩,⟨Z2466,(R Z6987 u70 70),Z2466,Z2466⟩,Z3405⟩,⟨⟨(R Z588 u28 28),Z5134,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6156 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R (R (R Z7392 u19 19) u52 52) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3749⟩,⟨⟨(R u79 Z793 79),Z5399,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6592 u52 52),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R Z7831 u52 52),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4258 u90 90)⟩,⟨⟨(R u24 (R u20 Z1187 20) 24),(R (R Z5709 u36 36) u100 100),(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R Z2188 u110 110),(R Z6738 u4 4),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3183,Z4712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4733 u76 76),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u24 Z1192 24),(R (R Z5714 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2218,(R (R Z6766 u4 4) u19 19),Z2218,Z2218⟩,Z3201⟩,⟨⟨(R u79 Z335 79),(R Z4946 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1497,(R Z5959 u4 4),Z1497,Z1497⟩,⟨Z2498,(R Z7029 u70 70),Z2498,Z2498⟩,Z3434⟩,⟨⟨(R u15 Z621 15),Z5143,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6168,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2753,(R Z7479 u110 110),Z2753,Z2753⟩,Z3761⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z5408,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z2065,Z6603,Z2065,Z2065⟩,⟨(R Z2986 u60 60),(R Z7845 u110 110),(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z4268⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4789 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1274,(R (R Z5763 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u124 Z2271 124),(R (R Z6824 u4 4) u28 28),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4997 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1515,(R Z6023 u4 4),Z1515,Z1515⟩,⟨(R u113 Z2532 113),(R (R Z7115 u28 28) u52 52),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3575⟩,⟨⟨Z690,Z5177,Z690,Z690⟩,⟨(R Z1814 u100 100),(R Z6340 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2797,(R Z7623 u110 110),Z2797,Z2797⟩,Z3847⟩,⟨⟨Z1053,Z5491,Z1053,Z1053⟩,⟨Z2115,(R Z6639 u110 110),Z2115,Z2115⟩,(R u127 (R u124 Z3051 124) 127),Z4348⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4855,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R (R Z5787 u36 36) u100 100),Z1341,Z1341⟩,⟨(R Z2344 u110 110),(R (R (R Z6878 u4 4) u52 52) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3261 127)⟩,⟨⟨Z459,(R Z5039 u76 76),Z459,Z459⟩,⟨(R Z1547 u90 90),(R Z6079 u70 70),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2569 113),Z7153,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3639⟩,⟨⟨(R u79 Z743 79),Z5324,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1953 102),(R Z6472 u28 28),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2855,(R (R Z7685 u28 28) u52 52),Z2855,Z2855⟩,Z4002⟩,⟨⟨(R u24 (R u18 Z1087 18) 24),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,⟨Z2145,(R Z6680 u52 52),Z2145,Z2145⟩,(R u124 Z3112 124),Z4498⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4898,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1447,Z5846,Z1447,Z1447⟩,⟨Z2401,(R (R Z6943 u52 52) u70 70),Z2401,Z2401⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z518 15),Z5087,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1644,Z6131,Z1644,Z1644⟩,⟨Z2645,(R (R (R Z7340 u19 19) u28 28) u52 52),Z2645,Z2645⟩,Z3701⟩,⟨⟨(R u15 Z761 15),Z5370,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2024,(R Z6556 u110 110),Z2024,Z2024⟩,⟨Z2912,(R Z7756 u52 52),Z2912,Z2912⟩,Z4128⟩,⟨⟨Z1171,(R (R Z5653 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2171,(R (R (R Z6719 u4 4) u28 28) u70 70),Z2171,Z2171⟩,(R u127 Z3151 127),Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4748 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1196 24),Z5734,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2236,(R (R Z6774 u4 4) u19 19),Z2236,Z2236⟩,Z3212⟩,⟨⟨(R u79 Z344 79),(R Z4951 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1502,(R (R Z5984 u4 4) u28 28),Z1502,Z1502⟩,⟨(R Z2504 u110 110),(R Z7067 u19 19),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3458⟩,⟨⟨(R u79 Z646 79),(R (R Z5149 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1755 102),(R Z6256 u19 19),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2778 u38 38),(R (R Z7575 u28 28) u52 52),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3810⟩,⟨⟨Z962,(R (R (R Z5421 u36 36) u90 90) u100 100),Z962,Z962⟩,⟨(R u102 Z2072 102),Z6611,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u124 Z2992 124),Z4288⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4796,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1283 u90 90),(R (R Z5769 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,(R (R Z6828 u4 4) u28 28),Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z424 1),(R Z5007 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1519,(R Z6031 u70 70),Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z7121,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3595⟩,⟨⟨Z709,Z5186,Z709,Z709⟩,⟨(R Z1892 u38 38),Z6423,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,(R Z7631 u52 52),Z2806,Z2806⟩,Z3861⟩,⟨⟨Z1064,(R Z5514 u90 90),Z1064,Z1064⟩,⟨Z2133,Z6652,Z2133,Z2133⟩,(R u127 Z3062 127),(R (R (R Z4382 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z4862 u36 36) u100 100),Z139,Z139⟩,⟨Z1370,Z5823,Z1370,Z1370⟩,⟨Z2351,(R Z6890 u70 70),Z2351,Z2351⟩,(R u63 Z3272 63)⟩,⟨⟨Z478,(R Z5046 u76 76),Z478,Z478⟩,⟨(R Z1551 u90 90),(R (R Z6087 u70 70) u110 110),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2575 113),Z7162,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3661⟩,⟨⟨(R u79 Z747 79),(R Z5333 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z6503,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2886,Z7696,Z2886,Z2886⟩,Z4046⟩,⟨⟨(R u24 Z1092 24),(R Z5568 u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2149,(R (R Z6692 u52 52) u110 110),Z2149,Z2149⟩,(R u124 Z3116 124),Z4512⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4910 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1479,Z5853,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6975 u28 28) u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3321⟩,⟨⟨(R u79 Z550 79),(R Z5103 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1656 u88 88),Z6140,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2706 49),(R (R Z7359 u19 19) u52 52),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3719⟩,⟨⟨(R u15 Z765 15),(R (R Z5376 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2029,Z6567,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R Z7763 u52 52) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4164⟩,⟨⟨(R Z1179 u88 88),(R (R Z5667 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2178,(R (R (R Z6728 u4 4) u52 52) u70 70),Z2178,Z2178⟩,(R u127 Z3162 127),Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z5740,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2241,(R (R Z6806 u4 4) u28 28),Z2241,Z2241⟩,Z3221⟩,⟨⟨(R u24 Z367 24),(R (R Z4967 u76 76) u90 90),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1506,(R Z6000 u4 4),Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z7100,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491⟩,⟨⟨(R u79 Z657 79),(R (R Z5153 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R (R Z6280 u19 19) u110 110),Z1783,Z1783⟩,⟨(R u102 Z2787 102),Z7587,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3816⟩,⟨⟨(R Z966 u84 84),Z5461,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2084,(R Z6619 u52 52),Z2084,Z2084⟩,(R u124 Z3003 124),Z4300⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4809,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1293 18),(R (R Z5774 u36 36) u100 100),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2318,(R Z6842 u4 4),Z2318,Z2318⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,(R (R Z6056 u28 28) u70 70),Z1530,Z1530⟩,⟨Z2541,(R Z7125 u52 52),Z2541,Z2541⟩,Z3615⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z5313 u90 90),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1897,(R Z6436 u110 110),Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R Z7646 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3874⟩,⟨⟨Z1074,(R Z5535 u90 90),Z1074,Z1074⟩,⟨Z2137,(R Z6663 u52 52),Z2137,Z2137⟩,(R u124 Z3101 124),(R Z4410 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4867 u36 36) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1381,Z5831,Z1381,Z1381⟩,⟨Z2358,(R (R Z6921 u19 19) u70 70),Z2358,Z2358⟩,(R u127 Z3292 127)⟩,⟨⟨Z503,(R Z5053 u76 76),Z503,Z503⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6095 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z7167 u52 52) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3670⟩,⟨⟨(R u79 Z751 79),(R Z5339 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),Z6535,(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨Z2897,Z7725,Z2897,Z2897⟩,(R Z4096 u76 76)⟩,⟨⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5574 u90 90),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2153,(R Z6703 u52 52),Z2153,Z2153⟩,(R u124 Z3120 124),(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z4917 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1483,Z5863,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6984 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3376⟩,⟨⟨(R u79 Z557 79),(R Z5114 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6151,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z7388 u19 19) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3742⟩,⟨⟨(R u79 Z787 79),(R (R Z5381 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2040,Z6580,Z2040,Z2040⟩,⟨(R u113 Z2952 113),(R Z7809 u52 52),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4176⟩,⟨⟨(R u24 Z1184 24),Z5702,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2185 u110 110),(R Z6735 u4 4),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u127 Z3166 127),Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4785 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1236,Z5749,Z1236,Z1236⟩,⟨Z2249,(R (R Z6815 u4 4) u52 52),Z2249,Z2249⟩,(R Z3228 u110 110)⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4974 u76 76) u90 90),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1510,(R (R Z6016 u4 4) u110 110),Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z7107 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3517⟩,⟨⟨Z669,Z5168,Z669,Z669⟩,⟨Z1808,Z6311,Z1808,Z1808⟩,⟨Z2792,Z7613,Z2792,Z2792⟩,Z3830⟩,⟨⟨Z1025,(R (R Z5470 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2108,Z6631,Z2108,Z2108⟩,(R u63 Z3037 63),Z4312⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4820 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1305 18),(R (R Z5779 u36 36) u100 100),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2340,(R Z6868 u4 4),Z2340,Z2340⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1540,(R Z6071 u70 70),Z1540,Z1540⟩,⟨(R u49 Z2549 49),(R Z7133 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3632⟩,⟨⟨(R u15 Z731 15),(R (R Z5317 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),(R Z6456 u28 28),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R Z7672 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3881⟩,⟨⟨(R u18 Z1081 18),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2141,Z6672,Z2141,Z2141⟩,(R u124 Z3108 124),Z4458⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4888,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1392,Z5840,Z1392,Z1392⟩,⟨Z2367,(R (R Z6934 u28 28) u70 70),Z2367,Z2367⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5081,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6120,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7300 u19 19),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3690⟩,⟨⟨(R u79 Z755 79),(R (R Z5363 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2006,Z6547,Z2006,Z2006⟩,⟨(R Z2908 u88 88),Z7749,(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R Z4110 u76 76)⟩,⟨⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z5585 u90 90),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2164,(R (R Z6713 u4 4) u70 70),Z2164,Z2164⟩,Z3124,(R (R Z4574 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z4938 u76 76) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1493,Z5883,Z1493,Z1493⟩,⟨Z2476,(R (R Z6989 u52 52) u70 70),Z2476,Z2476⟩,Z3418⟩,⟨⟨(R (R Z589 u4 4) u28 28),Z5135,(R (R Z589 u4 4) u28 28),(R (R Z589 u4 4) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6159 u52 52),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z7395 u19 19) u52 52),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩,⟨⟨(R u79 Z794 79),Z5400,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6595,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R Z7833 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4260 u90 90)⟩,⟨⟨(R u24 (R u20 Z1188 20) 24),(R (R Z5710 u36 36) u100 100),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2189,(R Z6742 u4 4),Z2189,Z2189⟩,Z3194,Z4718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23682 ok23682)
