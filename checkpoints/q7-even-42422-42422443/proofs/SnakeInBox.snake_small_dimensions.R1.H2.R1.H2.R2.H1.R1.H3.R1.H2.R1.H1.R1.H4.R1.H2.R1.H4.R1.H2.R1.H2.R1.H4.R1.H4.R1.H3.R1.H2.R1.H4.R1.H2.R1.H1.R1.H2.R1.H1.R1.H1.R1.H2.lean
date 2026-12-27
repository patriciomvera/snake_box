import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 7231952413996934955016) (lf 57349)) (node (lf 85837127537679366701088780) (lf 13826023502) (lf 101162318233656) (lf 85837127537679366701088780)) (node (lf 532543) (lf 837769590141796396) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1004393986301149204) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740061028098481635332) (lf 3490135) (lf 7748461250260765179916) (lf 9740061028098481635332)) (node (lf 3557138473) (lf 119856431841296) (lf 3557138473) (lf 3557138473)) (node (lf 51132458688525) (lf 1008905279020564532) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706664) (lf 882798991828877354) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892706439) (lf 3416479) (lf 7453367392674450538516) (lf 13892706439)) (node (lf 11142328850567594852366) (lf 1116976278525280280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999917328870719638) (lf 136354072559706) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 945863680263340100) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 119857706909736) (lf 7305739413381651562546) (lf 1237015)) (node (lf 100617327796375) (lf 136347495268392) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 891787499385962504) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 127558314950744) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597575) (lf 3359031) (lf 909801899304763400) (lf 1597575)) (node (lf 121506572181645) (lf 1080977171206242382) (lf 909834884653596740) (lf 121506572181645)) (node (lf 1614019) (lf 13825065004) (lf 1614019) (lf 1614019)) (node (lf 136355080093924) (lf 1004411578487455764) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5033287691) (lf 3342685) (lf 8560181039900245147660) (lf 5033287691)) (node (lf 56628003266567) (lf 83565836828696) (lf 56628003266567) (lf 56628003266567)) (node (lf 16040714439) (lf 9150566945342316298294) (lf 16040714439) (lf 16040714439)) (node (lf 8255332403) (lf 1004403883919212594) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 89619861700624) (lf 8560054953404329705510) (lf 10805715085)) (node (lf 1466419) (lf 85767007567900) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 1135026961187029068) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 909835989198389318) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 113260637044780) (lf 891810588660383794) (lf 1253401)) (node (lf 66524279136281) (lf 1116992771199516712) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 1044957718224109576) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 127556167565416) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 3547567) (lf 7231790286609372577804) (lf 565253)) (node (lf 1564833) (lf 1080987068958376032) (lf 8560235117180634153034) (lf 1564833)) (node (lf 12027736550504854511682) (lf 1008923970718318636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722712141) (lf 105013293514772) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42333143932939) (lf 3211625) (lf 8560280119092047478796) (lf 42333143932939)) (node (lf 57727112241161) (lf 1008889885857513496) (lf 57727112241161) (lf 57727112241161)) (node (lf 63227757748243) (lf 123151745384512) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936103172250566708) (lf 122607492759602) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12013707411) (lf 89620398735384) (lf 8560181054193896308774) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 1080949679992602652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029609626) (lf 8855446081551400173658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 122608835002438) (lf 1056891) (lf 1056891))) (node (node (lf 88520954912905) (lf 963877534721294388) (lf 97864320221234) (lf 88520954912905)) (node (lf 101717040857240) (lf 16643981352) (lf 101717040857240) (lf 101717040857240)) (node (lf 1925283) (lf 1004400582834143244) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 6124985639985762959368) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79187223900077411688054791) (lf 3342667) (lf 7231889365801174908940) (lf 79187223900077411688054791)) (node (lf 2214797329) (lf 79169132494864) (lf 1044956067077619804) (lf 2214797329)) (node (lf 99740291233317385855918146) (lf 100067638165556) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 1004418176765280294) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 3424627) (lf 7453286327881157722132) (lf 85771370446980)) (node (lf 129204361715851) (lf 10201071640) (lf 129204361715851) (lf 129204361715851)) (node (lf 14765670596) (lf 15033172044) (lf 14765670596) (lf 14765670596)) (node (lf 16577650871) (lf 990893079265796152) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516071190675) (lf 878301993364799516) (lf 828755795830571050) (lf 99516071190675)) (node (lf 101716973740181) (lf 8265105201110486532124) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101305051) (lf 1004379691844468744) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 115461539430482) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 963877535123947578) (lf 8117459206319666413624) (lf 10537361555)) (node (lf 102816351084699) (lf 1135030259721961512) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 76972190007308) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 747672312719130632) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 828737105475076104) (lf 90119)) (node (lf 10478164982626875768844) (lf 15033983072) (lf 990893080876646456) (lf 10478164982626875768844)) (node (lf 1564859) (lf 1008906378532012076) (lf 1564859) (lf 1564859)) (node (lf 62129454243881) (lf 801722101760671764) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 84122371432581) (lf 3277145) (lf 828739304498331660) (lf 84122371432581)) (node (lf 1315106070263595048) (lf 963849490866470928) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 59928551661581) (lf 8265123228703135580212) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952553) (lf 945849386612178986) (lf 17248952553) (lf 17248952553))) (node (node (lf 9346855575561) (lf 3359103) (lf 891794097865015316) (lf 9346855575561)) (node (lf 16040452267) (lf 8265069170114444247064) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769431) (lf 138553498501216) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477880) (lf 122608700555332) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5838659591) (lf 95662008287276) (lf 828760195219259442) (lf 5838659591)) (node (lf 9076653869361651826838) (lf 819754091852234792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1004413776705437704) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 12818743384) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1044909887320686600) (lf 1597587)) (node (lf 270363) (lf 981902379597906006) (lf 107759388000324) (lf 270363)) (node (lf 1613893) (lf 16107044908) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 945837291984273428) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3440993) (lf 909804096448970764) (lf 10403029131)) (node (lf 100617059360903) (lf 10200875032) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101190289) (lf 1008908577555447866) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 1004410480989077554) (lf 16577880243) (lf 16577880243))) (node (node (lf 1319057) (lf 927831143100301328) (lf 801732000385220646) (lf 1319057)) (node (lf 32439150206995) (lf 819740897712635932) (lf 32439150206995) (lf 32439150206995)) (node (lf 104576584825608357357895706) (lf 1135039055815114828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1004418178912763974) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 123158389325868) (lf 7748542335944778924082) (lf 31337759285257)) (node (lf 31339638497305) (lf 524328) (lf 31339638497305) (lf 31339638497305)) (node (lf 13060808272824844976194) (lf 74774575833096) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3383707) (lf 7785513055) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 666609716570521612) (lf 10000375941)) (node (lf 1564827) (lf 1135039058432458864) (lf 1044946171204403274) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 1117015860944044076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930637) (lf 1004396186532397094) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217707533) (lf 3178861) (lf 76973599457292) (lf 42334217707533)) (node (lf 57728185999369) (lf 6715425574329711493144) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512451469747699730) (lf 1080981565829988416) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 122607492825138) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 927848735823216664) (lf 1044926379995103270) (lf 12013756563)) (node (lf 1482805) (lf 113260167282716) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 9298240000213807661152) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 111057050468426) (lf 1007727) (lf 1007727))) (node (node (lf 6789122479188201341064) (lf 878304194132918326) (lf 97864320385074) (lf 6789122479188201341064)) (node (lf 136351858458776) (lf 123151745384488) (lf 136351858458776) (lf 136351858458776)) (node (lf 8929278100447367282850) (lf 882810539720867852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 7305577260705321746440) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 8560054939110678544396) (lf 13355786375)) (node (lf 6509830161) (lf 79169132527632) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 98961147297844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 1004423674323501094) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3342709) (lf 8560090972305744085012) (lf 5301739535)) (node (lf 1053937981793255562) (lf 1116976278525181976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14765555860) (lf 117661569302606) (lf 14765555860) (lf 14765555860)) (node (lf 70926621122665) (lf 1044957721445335096) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147925139) (lf 981891931620196380) (lf 828755797709619242) (lf 12147925139)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 1004384089891045384) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 1004423677276291154) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 1116994973108994106) (lf 909828285704781880) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 810743593928343596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 1044912086343737356) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 7453250292487068925960) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 7453376393276635529224) (lf 1106053)) (node (lf 121506572230797) (lf 117660831105100) (lf 7453376426261984362564) (lf 121506572230797)) (node (lf 1441222253865320504) (lf 524332) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 108807751488355205487820840) (lf 860288693830090772) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 83572078723204) (lf 3391835) (lf 7748515293456293724172) (lf 83572078723204)) (node (lf 1368103) (lf 6641530511643681980440) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 12214337590) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 990885382885965866) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971768328) (lf 3473791) (lf 909808496374530068) (lf 1224996691971768328)) (node (lf 8781505959233624260750) (lf 9150548914451132366872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956297302) (lf 981897974504865868) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056315) (lf 1044942872669577284) (lf 2056315) (lf 2056315))) (node (node (lf 12282175639) (lf 100060054863916) (lf 7748515314347014651954) (lf 12282175639)) (node (lf 31339772813353) (lf 1008905279020367912) (lf 31339772813353) (lf 31339772813353)) (node (lf 12986944728738600517664) (lf 74772696784904) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162371) (lf 1044957723861254236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 990866692597579784) (lf 1409359877)) (node (lf 221199) (lf 1117010366271782998) (lf 107759925035076) (lf 221199)) (node (lf 1459221259480481796) (lf 119852807847980) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 122605479329812) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3539297) (lf 909804098328018956) (lf 13624270987)) (node (lf 1035923583015338118) (lf 1080947480969150488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15034073232) (lf 14362001472) (lf 15034073232) (lf 15034073232)) (node (lf 68727597867123) (lf 1004418177570586674) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 828753596807315494) (lf 3422724115)) (node (lf 11289920813158069854226) (lf 1116978477548273692) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 138003542139083) (lf 8855419053356566134862) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 1004423676470984774) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48932092846089) (lf 138549404860460) (lf 909824989048946738) (lf 48932092846089)) (node (lf 66524816023593) (lf 136347495432232) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876163) (lf 860268902083624972) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 6272523563778688778248) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3211591) (lf 6272640659568023879692) (lf 1105927)) (node (lf 1826967) (lf 684626312492679184) (lf 990902975944425546) (lf 1826967)) (node (lf 1035941177349128326) (lf 6715425586424339398702) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824881924623630630988) (lf 1004403883113906214) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 8560036929110215540756) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 7896017195049270280216) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 1080987063388209216) (lf 14430134419) (lf 14430134419)) (node (lf 16712130803) (lf 1004410481391730744) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 1008895936929988632) (lf 1044926380800540710) (lf 1220629)) (node (lf 7852171315) (lf 131951865233436) (lf 7852171315) (lf 7852171315)) (node (lf 68725718605853) (lf 122606687084582) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 1044946177043005514) (lf 2105591) (lf 2105591))) (node (node (lf 828750302635278472) (lf 963877534855512118) (lf 882806687940509752) (lf 828750302635278472)) (node (lf 11585104751532957909018) (lf 1008919572671741992) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047258181) (lf 1004411577950584844) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 666607518889443336) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 7305712370893166362636) (lf 13355901063)) (node (lf 15100813469) (lf 98965710602256) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 12080218164) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 91266713640998) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3424633) (lf 7305739396888977145876) (lf 5301985295)) (node (lf 7315234859) (lf 119856968712216) (lf 7315234859) (lf 7315234859)) (node (lf 48934106488855) (lf 138552290541646) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077753) (lf 101162855161912) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516071190661) (lf 1135014318951071772) (lf 8560199070791429079082) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 100059182366760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218653) (lf 1004396184519131144) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 122609640243282) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 113260637044800) (lf 909828287583830072) (lf 14698373275)) (node (lf 16980025501) (lf 11677319212) (lf 16980025501) (lf 16980025501)) (node (lf 6912794663) (lf 105012756578316) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 765686711228645384) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 7748542312855034740744) (lf 1597573)) (node (lf 10805813389) (lf 963883583041880142) (lf 909834882774548548) (lf 10805813389)) (node (lf 565315) (lf 131948912050220) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 882786897200971796) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812045835) (lf 3178845) (lf 882782500026875916) (lf 1812045835)) (node (lf 30239321546759) (lf 8043483061248158040088) (lf 30239321546759) (lf 30239321546759)) (node (lf 12322920488879339913230) (lf 123157516910646) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 122606955888682) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187983) (lf 734170311808974864) (lf 8560280123490093989908) (lf 1187983)) (node (lf 16107552912) (lf 9150666008041444212760) (lf 16107552912) (lf 16107552912)) (node (lf 1549304248956297240) (lf 1135024762163740748) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16980599027) (lf 122608700719172) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 4496818220) (lf 882803390747803698) (lf 12282159239)) (node (lf 35737953558553) (lf 12214255656) (lf 35737953558553) (lf 35737953558553)) (node (lf 17248821469) (lf 990866691188293640) (lf 17248821469) (lf 17248821469)) (node (lf 3252619) (lf 122610311397468) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106501) (lf 3440961) (lf 6124985642184786214924) (lf 106501)) (node (lf 86441664369572614215221262) (lf 1080983768276009050) (lf 945864779305205830) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 963883575726948396) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1044957719029415956) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3260771) (lf 990868890010189836) (lf 7453250302387237781643)) (node (lf 2751782921) (lf 83567179038744) (lf 2751782921) (lf 2751782921)) (node (lf 16107962512) (lf 16643981376) (lf 16107962512) (lf 16107962512)) (node (lf 13724936103172250681444) (lf 1004423675128807474) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570256915) (lf 89620398571544) (lf 828753598686363686) (lf 5570256915)) (node (lf 133602945179827) (lf 8264952078723155656732) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407790235) (lf 9150566962934502342742) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227553884) (lf 108858899685446) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84628054252200188107194376) (lf 98966985769012) (lf 945853785531105330) (lf 84628054252200188107194376)) (node (lf 101717107974297) (lf 14362001448) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892547) (lf 1004393985764278284) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 630578720528236552) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 747674509863337996) (lf 2617368583)) (node (lf 2214830105) (lf 702640709391581200) (lf 1044956066809086040) (lf 2214830105)) (node (lf 50033081294923) (lf 963865983540887598) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 909832139229970470) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3457393) (lf 765693308298412052) (lf 702640716170477700)) (node (lf 10994736881380184383498) (lf 819738699360550936) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14832787653) (lf 1135039055815114816) (lf 14832787653) (lf 14832787653)) (node (lf 16577880279) (lf 101160975851576) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836929063844724740) (lf 1116999920173121560) (lf 801734199945347114) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 1008892084881031196) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718491165) (lf 107764958093380) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 122609103372362) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 1116999922186387510) (lf 882806689819557944) (lf 3959660571)) (node (lf 16845856947) (lf 1008926169741606952) (lf 16845856947) (lf 16845856947)) (node (lf 893029) (lf 945860934504169484) (lf 893029) (lf 893029)) (node (lf 3424537) (lf 747672310840082440) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3293523) (lf 801717707270930444) (lf 22541666230281)) (node (lf 1008894837687255184) (lf 1008885487811166224) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 51132458688581) (lf 123157382692916) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 122606687518758) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3187075) (lf 8117396136133673811988) (lf 13892722831)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 136353804124246) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 909834889686761540) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537312389) (lf 1335336) (lf 1044928579286925354) (lf 10537312389)) (node (lf 135802102669491) (lf 5100634152) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 882810539452432392) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 120952655151192) (lf 8658034785) (lf 8658034785))) (node (node (lf 18143888187405) (lf 136352529055808) (lf 945857084065988664) (lf 18143888187405)) (node (lf 16912957596) (lf 837768490630152236) (lf 16912957596) (lf 16912957596)) (node (lf 15638257831) (lf 76973599350796) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 801715506368626696) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 828737104132898824) (lf 90117)) (node (lf 10478164982626875818004) (lf 14362894422) (lf 101162855104568) (lf 10478164982626875818004)) (node (lf 516155) (lf 100059853537324) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 860280997248581652) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740061028098951421958) (lf 3178841) (lf 828739303156154380) (lf 9740061028098951421958)) (node (lf 3557105669) (lf 123154966773776) (lf 3557105669) (lf 3557105669)) (node (lf 59928551710733) (lf 9150512901047276126260) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 1004410480452206634) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892968591) (lf 3441021) (lf 882786898073387028) (lf 13892968591)) (node (lf 11142328850567594819598) (lf 1134990677303197720) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 138553095848026) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 1004418178778546244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677910023) (lf 123156241842216) (lf 7748461271151486107698) (lf 1677910023)) (node (lf 7010591510958326464662) (lf 138546786959400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1004411577682149384) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 12818677848) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204363) (lf 3424567) (lf 945830694444744712) (lf 1204363)) (node (lf 14832345237) (lf 1117005968225271886) (lf 945863681135755332) (lf 14832345237)) (node (lf 1630403) (lf 14362001452) (lf 1630403) (lf 1630403)) (node (lf 136355549880550) (lf 909832138022010900) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 2885902347) (lf 3318163) (lf 891789699281633292) (lf 2885902347)) (node (lf 56628540137479) (lf 810731499300388888) (lf 56628540137479) (lf 56628540137479)) (node (lf 13893165199) (lf 12482773050) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 882803388063408178) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 878301992559493136) (lf 765703203366191142) (lf 10805715085)) (node (lf 32439284441139) (lf 981870486713860124) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072694859) (lf 1080987063388209228) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 909835982755938374) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 117658683621420) (lf 8117459203021131530290) (lf 13745439023113)) (node (lf 35737953542185) (lf 12482723880) (lf 35737953542185) (lf 35737953542185)) (node (lf 876647) (lf 105012488142856) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 127551134302303) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 7305577262904345001996) (lf 9463472261)) (node (lf 1826977) (lf 1117015863829921888) (lf 945866979670638666) (lf 1826977)) (node (lf 12027664488512300269574) (lf 1117010363385823276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129722712109) (lf 81371645861908) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 42332338626565) (lf 3260777) (lf 990868891083964428) (lf 42332338626565)) (node (lf 3825541129) (lf 1080947480969183256) (lf 3825541129) (lf 3825541129)) (node (lf 63228026183699) (lf 131948912148544) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023543) (lf 97864320016434) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 107212584779800) (lf 891803992932794406) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 1116978477548437532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956382669815962) (lf 9150593986731289870426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 945866978798223434) (lf 1056879) (lf 1056879))) (node (node (lf 101715631349909) (lf 1008905283517022260) (lf 8560280139982768406578) (lf 101715631349909)) (node (lf 136351858475188) (lf 16912449576) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990851) (lf 860288693293219852) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 6272559592575707807752) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 7305676342096147333132) (lf 9597689991)) (node (lf 4362346521) (lf 9664004112) (lf 1044956067614490716) (lf 4362346521)) (node (lf 99739700883462732043010058) (lf 9150404814656219037748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 105014501244966) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771571798148) (lf 3178869) (lf 7748434233061047418900) (lf 85771571798148)) (node (lf 129205167022219) (lf 83567984508952) (lf 129205167022219) (lf 129205167022219)) (node (lf 14765670548) (lf 16107044940) (lf 14765670548) (lf 14765670548)) (node (lf 9150697582724241866934) (lf 1004423675531460664) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268876947) (lf 89620667170844) (lf 8117396148228301717546) (lf 10268876947)) (node (lf 12148170901) (lf 9298122869240100470812) (lf 12148170901) (lf 12148170901)) (node (lf 139103322218715) (lf 666607515869544456) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 115455096979538) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 1008908582051905594) (lf 891813888537444408) (lf 10537361547)) (node (lf 138001260109995) (lf 1117024657037197352) (lf 138001260109995) (lf 138001260109995)) (node (lf 15571132612) (lf 122604942458892) (lf 15571132612) (lf 15571132612)) (node (lf 3490077) (lf 6567806576947399835656) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 828737106011947016) (lf 155655)) (node (lf 86322065875085) (lf 16107462768) (lf 1044936275868319800) (lf 86322065875085)) (node (lf 1564855) (lf 1116992771199516716) (lf 1564855) (lf 1564855)) (node (lf 66527500738601) (lf 860285395295158292) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 684626317392527492) (lf 3293529) (lf 828739305035202572) (lf 684626317392527492)) (node (lf 1315106069726691332) (lf 1008885487811264528) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 59929625468941) (lf 8855446060660679245876) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952553) (lf 1004418177033715754) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224988445433233416) (lf 3383707) (lf 909808494495481876) (lf 1224988445433233416)) (node (lf 11745419407) (lf 9150512885654113337368) (lf 11745419407) (lf 11745419407)) (node (lf 53332287348761) (lf 138554572243056) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905708339384) (lf 990899676537126980) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5838921751) (lf 98966985670700) (lf 828760195756130354) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 98960341893160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 70925010313305) (lf 945860934235734024) (lf 70925010313305) (lf 70925010313305)) (node (lf 17249018081) (lf 14966227032) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 74774039166984) (lf 7158066364012550996100)) (node (lf 270359) (lf 1008923975214694486) (lf 8560280149878373056580) (lf 270359)) (node (lf 1459221259950268482) (lf 16643981356) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7315742763) (lf 1004418175557320724) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3473761) (lf 8117477196528920117260) (lf 11476770955)) (node (lf 127005875364007) (lf 83567984312344) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174932113) (lf 8855419042361449857082) (lf 16174932113) (lf 16174932113)) (node (lf 16846315731) (lf 891817741525762098) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 963877532305375248) (lf 801732000922091558) (lf 1204243)) (node (lf 63225878454323) (lf 85766202294300) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510733439179) (lf 8043744299713359953998) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 108858027212870) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48929945329673) (lf 131952334995500) (lf 909824987169898546) (lf 48929945329673)) (node (lf 66524279119913) (lf 5100797992) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 105012488208392) (lf 1892581) (lf 1892581)) (node (lf 3408135) (lf 14966227052) (lf 3408135) (lf 3408135)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 8559955859918876213260) (lf 13221601413)) (node (lf 1826971) (lf 1135043458626453624) (lf 111057922883658) (lf 1826971)) (node (lf 118211393151111) (lf 1135030259721961516) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 860285396503117862) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217805837) (lf 3244397) (lf 6567788569145960087572) (lf 42334217805837)) (node (lf 1400875) (lf 810731500105793560) (lf 1400875) (lf 1400875)) (node (lf 12470512453668770955282) (lf 1008926169741606976) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896951) (lf 882806686598291512) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161240211) (lf 963859940656201752) (lf 91266713583654) (lf 14161240211)) (node (lf 3825639475) (lf 117658213859356) (lf 3825639475) (lf 3825639475)) (node (lf 53332555816989) (lf 105012488036360) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 122609103208522) (lf 974959) (lf 974959))) (node (node (lf 720660063086346376) (lf 107214598045750) (lf 7305793459875714990136) (lf 720660063086346376)) (node (lf 1531963) (lf 131948912148520) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 882782499154460684) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 7453151213295266594824) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 765688910251900940) (lf 11208351879)) (node (lf 6510092321) (lf 9664036880) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 1008905279020466228) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1044940128051331110) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3252619) (lf 801722104780570644) (lf 5301723147)) (node (lf 1053944578863022218) (lf 10201169944) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 119860592590926) (lf 1761367) (lf 1761367)) (node (lf 70926621122649) (lf 101162318291000) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 86321931657349) (lf 1008913529384468508) (lf 882798992701292586) (lf 86321931657349)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 747672311309844488) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 1044950569250971730) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 1116999922454822970) (lf 8117477220718175928376) (lf 14698111123)) (node (lf 12550840477) (lf 819750793317302316) (lf 12550840477) (lf 12550840477)) (node (lf 7449927751) (lf 1044940126306500620) (lf 7449927751) (lf 7449927751)) (node (lf 3473695) (lf 765686709349597192) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 891787498916200456) (lf 1138821)) (node (lf 14832345243) (lf 123156241842252) (lf 891820485607211076) (lf 14832345243)) (node (lf 11806492703664705568800) (lf 5100797996) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040680) (lf 828743701672427540) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 83572548509830) (lf 3473755) (lf 882782498684698636) (lf 83572548509830)) (node (lf 30239724216359) (lf 702645109048705048) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 100060658925622) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 1004423674591936554) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 3506559) (lf 945837293393559572) (lf 79724190736521)) (node (lf 16174669969) (lf 8265123213309972791320) (lf 16174669969) (lf 16174669969)) (node (lf 1549291054346977304) (lf 981902372551442508) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8389615707) (lf 1044957722250641476) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 102265520603180) (lf 882803389405626418) (lf 14429659287)) (node (lf 31339772813337) (lf 1135006070465789992) (lf 31339772813337) (lf 31339772813337)) (node (lf 106390194929471084095537184) (lf 74773166751752) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 120953527591004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73733) (lf 3350935) (lf 1044909887589253128) (lf 73733)) (node (lf 778267) (lf 1117010368419266646) (lf 8560199086184591867974) (lf 778267)) (node (lf 11953940561512599404548) (lf 123151745384492) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943819) (lf 990873288258060308) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3162467) (lf 8560235083095773691916) (lf 11476885643)) (node (lf 1035927981061849222) (lf 1116976278524985368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16107815056) (lf 14630469696) (lf 16107815056) (lf 16107815056)) (node (lf 66528306159669) (lf 105015306551346) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5570207763) (lf 1116999919636250640) (lf 8117396146029278461990) (lf 5570207763)) (node (lf 11289920815357093109778) (lf 810733699129049116) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 121510733373595) (lf 9150593980134220103758) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366109) (lf 1044943972181205062) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107210772) (lf 11678277678) (lf 945853784188928050) (lf 84628054252200188107210772)) (node (lf 66524816023577) (lf 138546787123240) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 666609717040283660) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 6789032397843495747592) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 6567788564747913576460) (lf 1006706695)) (node (lf 1564815) (lf 83572547584016) (lf 1044946171472969802) (lf 1564815)) (node (lf 1035945575395639430) (lf 98967723868206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623630630956) (lf 882810541465698342) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 747678909788897300) (lf 81000834017453136196747268)) (node (lf 10994520702001000833034) (lf 8264952076524132401176) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16309248211) (lf 1117015860944044096) (lf 16309248211) (lf 16309248211)) (node (lf 16712130791) (lf 1004411580903374904) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 1008913529116033048) (lf 91267250618406) (lf 29139004497941)) (node (lf 64324987412501) (lf 136349911810076) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057741) (lf 105014501302310) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 1044946171204460618) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635262088) (lf 981891933365026870) (lf 8117450199120411656248) (lf 828750302635262088)) (node (lf 11585104751532957843482) (lf 1008923970718318632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 860261) (lf 909832137485139980) (lf 860261) (lf 860261)) (node (lf 3326229) (lf 666607519426314248) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3195219) (lf 7748434228663000907788) (lf 13356032135)) (node (lf 10805780625) (lf 102264245534736) (lf 10805780625) (lf 10805780625)) (node (lf 1053955576127045770) (lf 113261777895476) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 122606687453222) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3449251) (lf 7453313349478921994260) (lf 9731956875)) (node (lf 59926403964941) (lf 123155503644696) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 119861129461846) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 122607895478328) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10268876933) (lf 10939105320) (lf 945849388021465130) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 102258474057768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 860285394489851912) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 115456506323026) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 119857706909760) (lf 945857082723811384) (lf 8043618171440365453450)) (node (lf 12483723420) (lf 963865983540641836) (lf 12483723420) (lf 12483723420)) (node (lf 16040927463) (lf 76973062479884) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 7231925392399170682888) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 909801897425715208) (lf 1138823)) (node (lf 121506840682637) (lf 981897979403911246) (lf 8117477227315245695044) (lf 121506840682637)) (node (lf 581699) (lf 136347495432236) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 1004410478975811604) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885787659) (lf 3244381) (lf 882782500563746828) (lf 2885787659)) (node (lf 56628540153895) (lf 8264843990133075312664) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 136351656640566) (lf 13893198023) (lf 13893198023)) (node (lf 7986896979) (lf 105014769909802) (lf 7986896979) (lf 7986896979))) (node (node (lf 88520417976457) (lf 878285499884830736) (lf 990873289667346452) (lf 88520417976457)) (node (lf 16107552912) (lf 85764860084252) (lf 16107552912) (lf 16107552912)) (node (lf 1794139) (lf 1008926169741606988) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 107764958265412) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 1335340) (lf 882803391284674610) (lf 14429642887)) (node (lf 66524816023607) (lf 100060658843688) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304993) (lf 1004423672310235144) (lf 15101304993) (lf 15101304993)) (node (lf 3260675) (lf 127556167499880) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 6272559594774731063308) (lf 4630618117)) (node (lf 1319067) (lf 1117012567442522202) (lf 990900775847395398) (lf 1319067)) (node (lf 56630687948871) (lf 981897974504865836) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772246187) (lf 105013293449236) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3309923) (lf 1044912086343942156) (lf 1155085)) (node (lf 7046766631) (lf 10200907800) (lf 7046766631) (lf 7046766631)) (node (lf 1728595) (lf 16912449600) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681396) (lf 1044940128856637490) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5570453523) (lf 107212584615960) (lf 7453367402570055188518) (lf 5570453523)) (node (lf 102816485367955) (lf 100066027552796) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029675210) (lf 8855446079352376918102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599005) (lf 122608834936902) (lf 16980599005) (lf 16980599005))) (node (node (lf 84122774184073) (lf 13087703092) (lf 945853786067976242) (lf 84122774184073)) (node (lf 136901614297269) (lf 14630469672) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 860280996711710732) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 8559919828922833928200) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 8560036924712169029644) (lf 4764852231)) (node (lf 2214830097) (lf 702640711002193936) (lf 120953527566424) (lf 2214830097)) (node (lf 50032947060747) (lf 1008901980485681198) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211023) (lf 1004413778718703654) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3482023) (lf 6789203541226405904404) (lf 702640716170477700)) (node (lf 10994736881380318601226) (lf 100065759117336) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14832787605) (lf 13825065036) (lf 14832787605) (lf 14832787605)) (node (lf 16577880247) (lf 105015709204536) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931262867980292) (lf 1135014318682636312) (lf 7231952432688632627242) (lf 10182836931262867980292)) (node (lf 7852171285) (lf 1116978477548535836) (lf 7852171285) (lf 7852171285)) (node (lf 12839492374438441861196) (lf 12818571352) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056431) (lf 111063493148746) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 102265520652346) (lf 7453376419664914595896) (lf 6107144219)) (node (lf 12550758555) (lf 1080983764853276712) (lf 12550758555) (lf 12550758555)) (node (lf 7852564549) (lf 945832893937762316) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 8117315064743311228936) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79790579942186610048679940) (lf 3342675) (lf 7231952416195958210572) (lf 79790579942186610048679940)) (node (lf 1368227) (lf 9664299024) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 131953475846196) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 860285396771553322) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222795) (lf 3219847) (lf 8560117993903508357140) (lf 11745222795)) (node (lf 25841409253391) (lf 963853888912982040) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 138552827412566) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 909834883244310596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147990677) (lf 1597480) (lf 1044928579823796266) (lf 12147990677)) (node (lf 101717107859607) (lf 117653515894824) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 882780300131205128) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 122610311200856) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129505521677) (lf 138549404860480) (lf 945857084602859576) (lf 51129505521677)) (node (lf 138550948823196) (lf 98960341893164) (lf 138550948823196) (lf 138550948823196)) (node (lf 16040911047) (lf 122604942688268) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 8117369107938839773192) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 8117396129536604045320) (lf 155653)) (node (lf 10478164982626875817996) (lf 14631329882) (lf 8560280143281303289912) (lf 10478164982626875817996)) (node (lf 516151) (lf 12214255660) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 765693306889125908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740061028098951421956) (lf 3211609) (lf 8117396131735627300876) (lf 9740061028098951421956)) (node (lf 6778429481) (lf 136349106503696) (lf 6778429481) (lf 6778429481)) (node (lf 59929625468997) (lf 8043744285419708792884) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194345) (lf 891817740988891178) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 882786898610257940) (lf 7600842263877932630150)) (node (lf 11745452199) (lf 7896134288639582126104) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553853078) (lf 131956428636256) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477928) (lf 107764958036036) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3691192343) (lf 131952334995496) (lf 828760193877082162) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 11677319208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 909832137216704520) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 7248535640) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335435) (lf 3473719) (lf 945830695786921992) (lf 1335435)) (node (lf 14832345229) (lf 1117005970372755534) (lf 945863681672626244) (lf 14832345229)) (node (lf 1663171) (lf 14630469676) (lf 1663171) (lf 1663171)) (node (lf 136355549880548) (lf 909808494965243924) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5033517067) (lf 3375457) (lf 891789699818504204) (lf 5033517067)) (node (lf 10847144907794660253702) (lf 819738698689347608) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8781650092016033906830) (lf 12482871354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111830139851395719213236274) (lf 882810542271004722) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187981) (lf 89619861864464) (lf 7231925408891845099558) (lf 1187981)) (node (lf 30240126951443) (lf 1008892084880736284) (lf 30240126951443) (lf 30240126951443)) (node (lf 104575551798932480008470554) (lf 1117015860944044108) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 1004413780866187334) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945346069) (lf 119857706909740) (lf 8560181060790966075442) (lf 48929945346069)) (node (lf 35737953542169) (lf 1008908577555300392) (lf 35737953542169) (lf 35737953542169)) (node (lf 942183) (lf 74774039224328) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 127558315049064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 7453151215494289850380) (lf 10000343173)) (node (lf 1269911) (lf 1117015865977405536) (lf 945866980207509578) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1008926169741606956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792478797) (lf 122605479559188) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 24740957921293) (lf 3309929) (lf 1044912086612508684) (lf 24740957921293)) (node (lf 7046897705) (lf 1116976278525018136) (lf 7046897705) (lf 7046897705)) (node (lf 12470512453668972421186) (lf 136347495530560) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147495) (lf 105015306780722) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 10939990040) (lf 7748542329347709157414) (lf 12013723795)) (node (lf 8929061900174174208146) (lf 1134992876326354972) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810525) (lf 9298167939321234718810) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 1004418179181199434) (lf 1056863) (lf 1056863))) (node (node (lf 101715094446217) (lf 1008913530995081268) (lf 990889782341763122) (lf 101715094446217)) (node (lf 1116994424628740248) (lf 117653516156968) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990819) (lf 828739303625916428) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 6567707497755597504520) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 765688908372852748) (lf 10134560903)) (node (lf 6509830169) (lf 79169937801232) (lf 120954064568412) (lf 6509830169)) (node (lf 99740291179273090748661770) (lf 102266661453876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 122606687289382) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3277173) (lf 801722103438393364) (lf 1171471)) (node (lf 837765199679471754) (lf 1008889885857677336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14094467220) (lf 16643981388) (lf 14094467220) (lf 14094467220)) (node (lf 2039929) (lf 1044940129259290680) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 13087506460) (lf 8560118005998136262698) (lf 99516339626131)) (node (lf 12416622741) (lf 8265123215508996046876) (lf 12416622741) (lf 12416622741)) (node (lf 123709890977949) (lf 860268901815189512) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 122609640079442) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 1008913531397734458) (lf 891813889074315320) (lf 12550643867)) (node (lf 138001260109979) (lf 1135039055815114792) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 990868890211549196) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 6789167505832317108232) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 7453367386077380771848) (lf 155659)) (node (lf 10537361557) (lf 16644333688) (lf 1044936276405190712) (lf 10537361557)) (node (lf 1564847) (lf 102258876825644) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 801722103908155412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 684626317392527492) (lf 3342681) (lf 7305793435686459179020) (lf 684626317392527492)) (node (lf 1315106070263562244) (lf 8265105194513416765456) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 12249052438445024641036) (lf 837769590544482358) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974505) (lf 105014769680426) (lf 1974505) (lf 1974505))) (node (node (lf 1224996691971784716) (lf 3408255) (lf 8560199058696801173524) (lf 1224996691971784716)) (node (lf 16040452263) (lf 8043744270026546003992) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882073) (lf 138555109113976) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315186360) (lf 1004423676336767044) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268893331) (lf 98960543219756) (lf 7305793456577180106802) (lf 10268893331)) (node (lf 1515577) (lf 12080021544) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 945830694914506760) (lf 53332555800609) (lf 53332555800609)) (node (lf 17248952545) (lf 1044956072647655516) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3359035) (lf 74774576037896) (lf 1089541)) (node (lf 270351) (lf 1008923977362178134) (lf 990899677409542212) (lf 270351)) (node (lf 1459208065340948484) (lf 16912449580) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7449960491) (lf 105013293285396) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 3490145) (lf 8560199054298754662412) (lf 13624254603)) (node (lf 819750800901554310) (lf 963853888912687128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079569) (lf 622656) (lf 16175079569) (lf 16175079569)) (node (lf 16846315699) (lf 1004411580500721714) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 981874338628845584) (lf 7231952430489609371686) (lf 1543675923)) (node (lf 32439284424723) (lf 10469343260) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 8265105228598277226574) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 122608834773062) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846101) (lf 136350381572140) (lf 8117477217419641045042) (lf 48932092846101)) (node (lf 66524279119897) (lf 123151745286184) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 74774576095240) (lf 1925349) (lf 1925349)) (node (lf 3457287) (lf 5460866824533992112136) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 666609717912698892) (lf 13221666949)) (node (lf 1237135) (lf 5756068777307456864272) (lf 111058459754570) (lf 1237135)) (node (lf 1035945575865442498) (lf 1117024657037197356) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129722466349) (lf 1004400584578973734) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 80999653353768227677749252) (lf 3260781) (lf 6789149498030877360148) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 98966247473176) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698602707) (lf 1080983764853276736) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 882810542673657912) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161436819) (lf 963877532842246168) (lf 8560280133385698639910) (lf 14161436819)) (node (lf 64325255864371) (lf 119857237147676) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605901) (lf 105012756471820) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457138689183988937637950) (lf 990902975072010314) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828750302635278484) (lf 13087719478) (lf 7453367412465659838520) (lf 828750302635278484)) (node (lf 32439015923739) (lf 136347495530536) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 1004410478438940684) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 666607517547266056) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 6789203536828359393292) (lf 13355835527)) (node (lf 10805813401) (lf 963849490866208784) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 1080962874132135988) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 1044957720237375526) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239495) (lf 3375481) (lf 801722105317441556) (lf 3154239495)) (node (lf 8633913991695749628042) (lf 113259898847256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106587207) (lf 123159127523406) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926621122617) (lf 122607895412792) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 99516339658901) (lf 1080953531236483100) (lf 891806191956049962) (lf 99516339658901)) (node (lf 31339772796951) (lf 95660598984744) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980386013) (lf 1004393985495842824) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 1044957723190165586) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 1335360) (lf 8560199078488010473528) (lf 12550627467)) (node (lf 16980074677) (lf 837765192095219756) (lf 16980074677) (lf 16980074677)) (node (lf 7449927719) (lf 1044912086343999500) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 8560054936911655288840) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 891787500258377736) (lf 1204357)) (node (lf 88521223348365) (lf 123158389325900) (lf 891820486144081988) (lf 88521223348365)) (node (lf 1441222253865320480) (lf 113254932676652) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196222757368004648) (lf 1004403881905946644) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 83572548509828) (lf 3490139) (lf 8117450174931155845132) (lf 83572548509828)) (node (lf 25841275035655) (lf 85772107743256) (lf 25841275035655) (lf 25841275035655)) (node (lf 43435743043599) (lf 1008906378532094006) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 1044940128319766570) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956877) (lf 3539327) (lf 81371108933652) (lf 9731956877)) (node (lf 1425552) (lf 9150566928849641881624) (lf 1425552) (lf 1425552)) (node (lf 1549304248486510616) (lf 1008923970718318668) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8389615675) (lf 107764958199876) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 102259078152236) (lf 8117450195821876772914) (lf 12282159251)) (node (lf 66524279136309) (lf 837769590141796392) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 122604674023432) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 122610311331932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 1044909888126124040) (lf 4630585349)) (node (lf 188431) (lf 1135024766928781398) (lf 909835983628353606) (lf 188431)) (node (lf 15369543813) (lf 136347495530540) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 1004423673115541524) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3195235) (lf 945832894810177548) (lf 13624369291)) (node (lf 8486322024707295297670) (lf 1134990677302902808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429406352) (lf 15033172032) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727329415221) (lf 122607492595762) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3422740499) (lf 1134996725959720976) (lf 8560118003799113007142) (lf 3422740499)) (node (lf 102816619602099) (lf 98966515908636) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139035) (lf 8265123247394833252438) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227619436) (lf 1044957722384859206) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 84628054252196339615170568) (lf 963877534318641198) (lf 8117513246216660074546) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 622632) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925351) (lf 1004384090159480844) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 7231754255613330292744) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 6789149493632830849036) (lf 2617319431)) (node (lf 1826959) (lf 8043465042451602014224) (lf 1044946172009840714) (lf 1826959)) (node (lf 8486466157489704943750) (lf 11677466670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016382146554406048989228) (lf 1004410480183771174) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321394720907) (lf 3375473) (lf 6789167512429386874900) (lf 86321394720907)) (node (lf 10994736881380318609451) (lf 8855247886883911794712) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14698569875) (lf 1135030259721961536) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 1004413779926663224) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 1080971123154092056) (lf 7231925411090868355114) (lf 10182728842672787832836)) (node (lf 3825639445) (lf 138548935098396) (lf 3825639445) (lf 3825639445)) (node (lf 53332555702301) (lf 122607492390962) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105567) (lf 1044957722653294666) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 1008906383028650038) (lf 8560172056890246201400) (lf 1269787)) (node (lf 12550824107) (lf 1080981565829988392) (lf 12550824107) (lf 12550824107)) (node (lf 7852630117) (lf 909804096918732812) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 6272640657369000624136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3227987) (lf 801717705391882252) (lf 7305658333200028598407)) (node (lf 15100813465) (lf 9664200720) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173196812426) (lf 117659824472116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 105014501474342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956871) (lf 3506553) (lf 7748461254658811691028) (lf 9731956871)) (node (lf 7315234829) (lf 131951596797976) (lf 7315234829) (lf 7315234829)) (node (lf 103367511432038939215151126) (lf 123159664394326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621024345) (lf 891820491177246788) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12147957909) (lf 4496654376) (lf 93465736839210) (lf 12147957909)) (node (lf 101717107957927) (lf 4295327784) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 1004400582565707784) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 122609640308818) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 123156241842240) (lf 8117513249515194957880) (lf 1286173)) (node (lf 16912957620) (lf 1008901980485435436) (lf 16912957620) (lf 16912957620)) (node (lf 16577798375) (lf 122604942622732) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 7453286321284087955464) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 8560199052099731406856) (lf 1204359)) (node (lf 14832378013) (lf 1008919577168183374) (lf 8560199085085080240196) (lf 14832378013)) (node (lf 614467) (lf 138546787123244) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 891817739512496148) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033271307) (lf 3277149) (lf 7453376395475658784780) (lf 5033271307)) (node (lf 56627600613383) (lf 9150287705672744402968) (lf 56627600613383) (lf 56627600613383)) (node (lf 16040714443) (lf 1008906378532192310) (lf 16040714443) (lf 16040714443)) (node (lf 7986896947) (lf 93466273767466) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940489) (lf 734172510832263184) (lf 1044916485195890708) (lf 9731940489)) (node (lf 16107552912) (lf 85766202261532) (lf 16107552912) (lf 16107552912)) (node (lf 51133398278219) (lf 1080983764853276748) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 107759924928580) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 1597484) (lf 7453376416366379712562) (lf 14429905047)) (node (lf 31339772715033) (lf 1008906378532012072) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564941984) (lf 1044940126038065160) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 127550597431391) (lf 3285391) (lf 3285391)))) (node (node (node (lf 172037) (lf 3506497) (lf 6567707499954620760076) (lf 172037)) (node (lf 1319063) (lf 1135026965952036954) (lf 108858899628102) (lf 1319063)) (node (lf 47834057990151) (lf 1008919572671741996) (lf 47834057990151) (lf 47834057990151)) (node (lf 1126030764498567338) (lf 81371108990996) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 15944059559947) (lf 3342691) (lf 76973062422540) (lf 15944059559947)) (node (lf 31338833174537) (lf 83567984345112) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 117653516156992) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316468) (lf 1044957721042681906) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10134659219) (lf 878301993096364056) (lf 8560172046994641551398) (lf 10134659219)) (node (lf 102816619585683) (lf 10469507100) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 9150593984532266614870) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 108864469893190) (lf 17249050845) (lf 17249050845))) (node (node (lf 101715094462613) (lf 107214463926324) (lf 990889780731117618) (lf 101715094462613)) (node (lf 136901614297241) (lf 15033172008) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 765688908842614796) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 630578721870413832) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 747674511205515276) (lf 4764917767)) (node (lf 4362346525) (lf 85771570872336) (lf 127550597431384) (lf 4362346525)) (node (lf 58829979639883) (lf 6863008549512073887796) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 945860936248999974) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174300680324) (lf 3506545) (lf 7231925398996240449556) (lf 79174300680324)) (node (lf 102816082649227) (lf 8264961083723387158552) (lf 102816082649227) (lf 102816082649227)) (node (lf 14161584277) (lf 14362001484) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 101161445818424) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931263069331460) (lf 89620667007004) (lf 7305739408983605051434) (lf 10182836931263069331460)) (node (lf 11363716797751741530132) (lf 1134992876326453276) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839366271999406604316) (lf 12818743391) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056415) (lf 111058459811914) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 927843788759089210) (lf 7748524324844804292664) (lf 3959644179)) (node (lf 16845856939) (lf 1080987063388209192) (lf 16845856939) (lf 16845856939)) (node (lf 958565) (lf 1004418175020449804) (lf 958565) (lf 958565)) (node (lf 3375389) (lf 8560036922513145774088) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 7305739392490930634764) (lf 9739988966106397196292)) (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 136351522422836) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 1004403883382341674) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706443) (lf 3375485) (lf 828743702544842772) (lf 13892706443)) (node (lf 61026049810471) (lf 981868287690899480) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 123159932829786) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 1004413780731969604) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147925125) (lf 10939367464) (lf 93466273873962) (lf 12147925125)) (node (lf 135802102669479) (lf 123151745122344) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 1004410478170505224) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 127556167467096) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 1335372) (lf 990893079266000952) (lf 51129237020685)) (node (lf 16912908444) (lf 12080021548) (lf 16912908444) (lf 16912908444)) (node (lf 16040911015) (lf 860278798225293332) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 801715507710803976) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 8560117987306438590472) (lf 548869)) (node (lf 10478164980977407000588) (lf 15033720928) (lf 990893080339775544) (lf 10478164980977407000588)) (node (lf 516143) (lf 963870381587218476) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1004396185324437524) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432583) (lf 3227993) (lf 8560117989505461846028) (lf 84122371432583)) (node (lf 1315079681447624708) (lf 138548129792016) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 51132458639373) (lf 8265105214304626065460) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974511) (lf 1004411579963850794) (lf 1974511) (lf 1974511))) (node (node (lf 1187857) (lf 3539325) (lf 8560181044298291658772) (lf 1187857)) (node (lf 11745452175) (lf 8043708241229526974488) (lf 11745452175) (lf 11745452175)) (node (lf 9076798001593970114710) (lf 136354475212896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 107758515585092) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838675991) (lf 138549404860456) (lf 8560118010396182773810) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 1008901980485435432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 909801897895477256) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 14966161496) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597579) (lf 3506487) (lf 990866690986934280) (lf 1597579)) (node (lf 8117288054694580748428) (lf 1135020366734786638) (lf 990899676335767620) (lf 8117288054694580748428)) (node (lf 1728707) (lf 15033172012) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1004413777510744084) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3408225) (lf 7748542315054057996300) (lf 9597722763)) (node (lf 10847144912192706764806) (lf 83567179005976) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16175079631) (lf 123157785346106) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 882803389875388466) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187977) (lf 10939924496) (lf 801731999043043366) (lf 1187977)) (node (lf 63225610018867) (lf 1134992876326158364) (lf 63225610018867) (lf 63225610018867)) (node (lf 104576584825608357357961242) (lf 1135030259721961548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 945864779774967878) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338296188949) (lf 123156241842220) (lf 891810590539431986) (lf 31338296188949)) (node (lf 66524816023605) (lf 1080966172666970152) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 122604674187272) (lf 942187) (lf 942187)) (node (lf 3416479) (lf 12818743404) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 7748299120674179547148) (lf 13221568645)) (node (lf 1269903) (lf 1117024662070427760) (lf 990902974870650954) (lf 1269903)) (node (lf 12027736550504384708614) (lf 1080987063388209196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 59930564993069) (lf 860280998456541222) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 42333143965709) (lf 3342697) (lf 1044912087149379596) (lf 42333143965709)) (node (lf 7046766601) (lf 1134990677302935576) (lf 7046766601) (lf 7046766601)) (node (lf 12470404365078690807826) (lf 138546787221568) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 97864320278578) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 13087473688) (lf 8560235097389424853030) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 10469605404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817037) (lf 9298276025712291807322) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007735) (lf 111063492919370) (lf 1007735) (lf 1007735))) (node (node (lf 101715631349897) (lf 837769597188259894) (lf 1044932977870307378) (lf 101715631349897)) (node (lf 136351858475160) (lf 119852807847976) (lf 136351858475160) (lf 136351858475160)) (node (lf 1597603) (lf 1004403881369075724) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 6789068426640514777096) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 8117333081340843999244) (lf 11208302727)) (node (lf 4362346513) (lf 1008885487810969616) (lf 127551134335080) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 12080119860) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 990896932522786854) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3309941) (lf 8117369114535909539860) (lf 3154255887)) (node (lf 1053944579064422562) (lf 1080947480969347096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960373522580) (lf 16912449612) (lf 120960373522580) (lf 120960373522580)) (node (lf 66528440295481) (lf 1044936275599810616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537312403) (lf 963877533110681628) (lf 828755797172748330) (lf 10537312403)) (node (lf 101167217918100) (lf 8855419025868775440412) (lf 101167217918100) (lf 101167217918100)) (node (lf 16980353243) (lf 666607518017028104) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 990907373118521426) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 1080966176089964602) (lf 7748542339243313807416) (lf 14698127515)) (node (lf 138001260044443) (lf 1135043453861691432) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 1004423672578670604) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 7305676339897124077576) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 9518817189505810874372) (lf 3359023) (lf 882780301003620360) (lf 9518817189505810874372)) (node (lf 10537361549) (lf 16644595832) (lf 101162855268408) (lf 10537361549)) (node (lf 1441187619047669792) (lf 1008908577555300396) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 13282196226605860044900) (lf 1004400583371014164) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 79174032212100) (lf 3359067) (lf 7453367388276404027404) (lf 79174032212100)) (node (lf 1315106070263595012) (lf 8855419019271705673744) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 12249124496039062568972) (lf 837769591349788726) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2105585) (lf 122606955724842) (lf 2105585) (lf 2105585))) (node (node (lf 1224996691971784712) (lf 3441023) (lf 909808495837659156) (lf 1224996691971784712)) (node (lf 131403384971407) (lf 8265105198911463276568) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526963769369) (lf 963883575726948428) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200363192) (lf 1044942878508122180) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10268893319) (lf 100066497314860) (lf 7453367409167124955186) (lf 10268893319)) (node (lf 35737953558581) (lf 98961147199528) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695256) (lf 1004418174752014344) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1157563659344281824) (lf 1044956066809110620) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8560280116893024223240) (lf 872488965)) (node (lf 221207) (lf 1080981571400237142) (lf 1044942872938086468) (lf 221207)) (node (lf 11953940561512599404548) (lf 117653516156972) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255266859) (lf 81370236518420) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476787339) (lf 3514795) (lf 909804097791148044) (lf 11476787339)) (node (lf 1035927981531652258) (lf 1008889885857480728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16107962574) (lf 13825065024) (lf 16107962574) (lf 16107962574)) (node (lf 16309182643) (lf 945860937054306354) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 1008913528579162128) (lf 7748461264554416341030) (lf 1812111379)) (node (lf 63225878470707) (lf 963856087935975452) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 9150548944137946316878) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019293) (lf 990900776048754758) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 48930482233353) (lf 136352529055788) (lf 8560199075189475590194) (lf 48930482233353)) (node (lf 35737953443865) (lf 131948912050216) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 122604674252808) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 6124949611188743929864) (lf 3178761) (lf 3178761)))) (node (node (node (lf 882786900221427845) (lf 3162439) (lf 666609718449569804) (lf 882786900221427845)) (node (lf 1564823) (lf 684626311150501904) (lf 8560280153176907939914) (lf 1564823)) (node (lf 963883583311200390) (lf 1135043453861691436) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68726792233005) (lf 860288695038050342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000833945388945089052676) (lf 3309933) (lf 7453232284685629177876) (lf 81000833945388945089052676)) (node (lf 58827026571307) (lf 810731500911099928) (lf 58827026571307) (lf 58827026571307)) (node (lf 16309215443) (lf 1135026961187029056) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 882806688410271800) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 981891931351760920) (lf 1044926380263669798) (lf 7748434236364146507923)) (node (lf 3557187605) (lf 123155772080156) (lf 3557187605) (lf 3557187605)) (node (lf 51133398229021) (lf 122605479125012) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 1004423676739420234) (lf 2105595) (lf 2105595))) (node (node (lf 828746454143238280) (lf 927841589735833654) (lf 7748515317645549535288) (lf 828746454143238280)) (node (lf 67623924949035) (lf 138546787221544) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 891789698409218060) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 8559955857719852957704) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 7231925394598193938444) (lf 11208417415)) (node (lf 10805813393) (lf 1116971880478507024) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212802) (lf 1116991671687970868) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 105014501408806) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3408249) (lf 7231952420594004721684) (lf 5301723143)) (node (lf 3020251149) (lf 117657945423896) (lf 3020251149) (lf 3020251149)) (node (lf 65426915254343) (lf 136353267253326) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 105015709433912) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537345173) (lf 1116999920441557020) (lf 891806192492920874) (lf 10537345173)) (node (lf 65424767508531) (lf 98959536521256) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101304989) (lf 860280996443275272) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 115455969452114) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 1597504) (lf 909828287046959160) (lf 14698111115)) (node (lf 16980074653) (lf 95661806960684) (lf 16980074653) (lf 16980074653)) (node (lf 7986798663) (lf 1044957718492545036) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 765686710691774472) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 891787500795248648) (lf 1335429)) (node (lf 10805813397) (lf 131952334995532) (lf 7748542345840383574084) (lf 10805813397)) (node (lf 1597507) (lf 123151745286188) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 882810540257738772) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1138699) (lf 3539291) (lf 8560172032700990390284) (lf 1138699)) (node (lf 56628003282983) (lf 7895909108658213191704) (lf 56628003282983) (lf 56628003282983)) (node (lf 12322920488879339945998) (lf 1116992771199598646) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 1044957720505810986) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956873) (lf 10939293740) (lf 81371645804564) (lf 9731956873)) (node (lf 1966254) (lf 9150593950447406153752) (lf 1966254) (lf 1966254)) (node (lf 12691900407449987498008) (lf 1117010363385823308) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8255135803) (lf 107759388057668) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 10939269164) (lf 8560172053591711318066) (lf 14429642899)) (node (lf 35737953558569) (lf 100059853537320) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450662432) (lf 990896930509520904) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3219847) (lf 120954064461916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 74774576201736) (lf 1409392645)) (node (lf 778255) (lf 1008926176385433690) (lf 909835984165224518) (lf 778255)) (node (lf 125357547602052) (lf 138546787221548) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 1044916484390510612) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3228003) (lf 945832895347048460) (lf 13624500363)) (node (lf 3825541159) (lf 819738698689380376) (lf 3825541159) (lf 3825541159)) (node (lf 131956429406352) (lf 16107044928) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727597867061) (lf 990889780932476978) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570224147) (lf 878287699444989976) (lf 828753598149492774) (lf 5570224147)) (node (lf 100617462112403) (lf 7896017197248293535772) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 8855419057754612645974) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 108864469827654) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84628054252200188107210760) (lf 1008913530592428078) (lf 8560235103986494619698) (lf 84628054252200188107210760)) (node (lf 94300641436780481642561560) (lf 13825065000) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1990887) (lf 860278797688422412) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 7453115184498247565320) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 7231871351402665394188) (lf 4764803079)) (node (lf 8191210140627507527822) (lf 8264825971336519286800) (lf 111058459918410) (lf 8191210140627507527822)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 1004411579695415334) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86321394720901) (lf 3408241) (lf 765693307761541140) (lf 86321394720901)) (node (lf 10994736874783114616842) (lf 9150395792063801491480) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8929206034056095482002) (lf 1117024657037197376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 1004418177973239864) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931263069331474) (lf 1116982327987077144) (lf 8117369126630537445418) (lf 10182836931263069331474)) (node (lf 7852204085) (lf 981870486714155036) (lf 7852204085) (lf 7852204085)) (node (lf 68725987057693) (lf 122608700391487) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 111057922941002) (lf 2105535) (lf 2105535))) (node (node (lf 1946378251) (lf 1008913531129298998) (lf 882806689282687032) (lf 1946378251)) (node (lf 12550824091) (lf 1117010363385823272) (lf 12550824091) (lf 12550824091)) (node (lf 7315693637) (lf 1004413776973873164) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 6789149491433807593480) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3277139) (lf 8560090967907697573900) (lf 1122313)) (node (lf 15100813457) (lf 79169937997840) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 119858847760436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 91267250511910) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745239183) (lf 3539321) (lf 828743701202665492) (lf 11745239183)) (node (lf 1351139264859291660) (lf 136349643374616) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 103367511432038939215052822) (lf 131955757547606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 1004411581708681284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339626117) (lf 10939269160) (lf 990885383758381098) (lf 99516339626117)) (node (lf 101717107957911) (lf 360488) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1004403881100640264) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 120959097602136) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 131952334995520) (lf 8560235107285029503032) (lf 15944730714125)) (node (lf 138550948823196) (lf 819754091852234796) (lf 138550948823196) (lf 138550948823196)) (node (lf 15638257863) (lf 105012756643852) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 7748434226463977652232) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 909801898767892488) (lf 1335431)) (node (lf 10537312397) (lf 1008919579315667022) (lf 909834884116725828) (lf 10537312397)) (node (lf 680003) (lf 622636) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 891794096455729172) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2885804043) (lf 3293533) (lf 891789697939456012) (lf 2885804043)) (node (lf 30239724199943) (lf 9297861658262689251352) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893197967) (lf 1116992771199696950) (lf 13893197967) (lf 13893197967)) (node (lf 8255332435) (lf 122606955954218) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940489) (lf 89619861667856) (lf 81371645968404) (lf 9731940489)) (node (lf 1966224) (lf 10469310492) (lf 1966224) (lf 1966224)) (node (lf 67626206978123) (lf 1117012562409111628) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 122608700784708) (lf 16980598971) (lf 16980598971))) (node (node (lf 7896026202252887867526) (lf 10939367468) (lf 7748524321546269409330) (lf 7896026202252887867526)) (node (lf 66524279136297) (lf 1080963973643681832) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 1044909887320743944) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 127558314983528) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 6789068428839538032652) (lf 4630683653)) (node (lf 1319055) (lf 1080987066810892384) (lf 1044943972449714246) (lf 1319055)) (node (lf 56630687883271) (lf 981902372551442476) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930667) (lf 122605479493652) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740957888523) (lf 3178857) (lf 76973599293452) (lf 24740957888523)) (node (lf 57728185999399) (lf 963853888912719896) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618214931) (lf 119852807848000) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936101522781798452) (lf 105015306715186) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10403094675) (lf 837759151089598488) (lf 882796793678037030) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 1008892084880932892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029675162) (lf 9298167937122211463254) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754468946140) (lf 108859436556358) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 101715094462601) (lf 927840490224205876) (lf 97863783350322) (lf 101715094462601)) (node (lf 136901614280857) (lf 16107044904) (lf 136901614280857) (lf 136901614280857)) (node (lf 1925315) (lf 860285394758287372) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 630578722407284744) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 6789167508031340363788) (lf 4765048839)) (node (lf 6509830173) (lf 79167790317584) (lf 7785513048) (lf 6509830173)) (node (lf 50033081278475) (lf 819754092523339828) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 945847187588923430) (lf 7449927727) (lf 7449927727))) (node (node (lf 85771571798154) (lf 3539313) (lf 7305712375291212873748) (lf 85771571798154)) (node (lf 129205167055019) (lf 9150404799263056248856) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832672917) (lf 14630469708) (lf 14832672917) (lf 14832672917)) (node (lf 16577781943) (lf 122607895248952) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 878300893853155356) (lf 7748461266753439596586) (lf 86321931657363)) (node (lf 12416622771) (lf 9150512887853136592924) (lf 12416622771) (lf 12416622771)) (node (lf 12839492374438441861148) (lf 630578720997998600) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056383) (lf 122609103437898) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 963872585778118714) (lf 891813887195267128) (lf 6107389979)) (node (lf 16845856923) (lf 1117015860944044072) (lf 16845856923) (lf 16845856923)) (node (lf 827461) (lf 105012756414476) (lf 827461) (lf 827461)) (node (lf 3391773) (lf 747672312182259720) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 7453313345080875483148) (lf 9740061023700435124228)) (node (lf 1466531) (lf 117657408552976) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 138550545711156) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 882810541734133802) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 3391869) (lf 828743703081713684) (lf 11745222791)) (node (lf 11142328850567594852390) (lf 1008889885857775640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951430) (lf 131956025983066) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445145505848) (lf 945863686705791044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6641530511650192507012) (lf 117660831105064) (lf 7231952437086679138354) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 131948911886376) (lf 135802102669463) (lf 135802102669463)) (node (lf 778319) (lf 891817738707189768) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 127550328922200) (lf 8657969217) (lf 8657969217))) (node (node (lf 10477894764999764770828) (lf 1597516) (lf 1044936275599753272) (lf 10477894764999764770828)) (node (lf 1564735) (lf 1008905279020367916) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 747678908379611156) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 801715508247674888) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p35463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a4056908300724b4489892e3100a1e4c3f892ef26560d448c252e3822647a405b91610c564a4c04b801b0b6616ac16b82f905614b4608980ad210600e405b91610c564a4c00d85cb0b6216ac2f482bb05161fc43c988b30b52106c9704113a406172c2d985b10b5a4be4992932123a2011c900802b022643dc01e932d25c644c42f492ff0fe21fdc3c9879d11664b44972c41d0c5216a2971d20325f216cc2d8932526424744023802b265a044c87b803d2402172c2d685ab25c64b94158916105f218ac178828f0fe21fdc3c9879d100a0b5c05292d1a5a247a2996c6970d3247cc0a69184a6531ccc35f52e3822643dc01e920325f24c942e5828d0fe21e4c45988050fee1e742d985b126424744023802b240216ac76f92e322c218ac178932923d2107405285a905ae179c17c91df056a114c26892d2a653172c2d885ad25a34b4423a52e3a5f216cc2d592e28227480c97c93250b6616c499091d1008e00ac0a091850d32172c900932902254c062d985ad05e24c02089cedb1dbe4cac0899082a65700e417a828ea6531fdc3ce88e50d7e1ccc26f91fca64f18a432a53258b6616c41ad835121ee4614022814100554c8699087f90f42212c991c04108324bea990c04125f2172c146828f25ca4584177908325fb010c97e531f83ea056a98ec28f25aa0d4487b814123094c6e20c8432a63318ac1798654a62f19cc98ac127063d4c4e13681cca6030bac8b041138236087c09e811301b14be697c80392602420a988c0d90416085412b530f80ca018c008811b07b6095a986c42f2617195c984c847260f23ac46552f9a5f2019c97f9130a60b041c981c67306314c06032806300223b6c76f93008237086408d80d8a603047406c8219041e095a97fd2030b9616cc2d6920105760a2c14682f125ef0d4497b9160a5f30074028806923be48043f88793116620143fe80672262179c20d80112406172c2d985af05760a9c1b492f922c218ac17885a90d3246141a383cb05b2026c84192fd823a037297dc5cb08614be62d685b300d2477c2f3806722621fc43c987fd00a20aec15282f905d14b9e9738804a5ef0bac1ea9184a5cb16cc2d582bb25c94bd623d848923d202b484152f38922126c8ef85e700ae1112968c87711ca4b4435f873323f94bbe2f091ff0b9616cc2d885af0b563b6c76f92d505160a3c87b82c705760d240268141200644c41a2834300ce0e0415883d7005603ec12b8217038205fa976c2f50072480c2e585b30b5e106424492ef25da4b54147918521ee0d240a0834507960f548b0809b0c564bc616c88050f26210c21952ef891210642e587f90f42212c21952ed8b96480c17a8351051d4bae370819d070d4ba6093808e90b7216c973c8f910854b9689892e3860a0ac2970d1df09361142949c2f105ea458405590828f53480404b92e121ee1ea4841848305ea4804314841d2406172c26f84dd23fa47cc399851d25624a4c23347a9a5c243dc9008629083a17848ff85cb012e3b6c76f80a901561ea48b0900305e200cc16384df09ba0a2c8fe91f30fe211fc28e879310b6119a970d2010c52107490185cb012e3b6476e803d06b64b8484180ab22c20bc496a87f10fea1fdc3c987990f3a1e44402885b11961f3c16c92e308fe47f426c92cb23e607640998052a5c718a420e84650caa1244339812509654b869008629012e0bd496152df83fa034a96ec85b11f21fc296dc03b05de1f5e2ef828a8f53006c00980a7023e02343d3c1c10376095a029c15b02b2003c12c8183040a1f743ef87a90f4e1f9c3eb823900a606da96cc6ad0e520d1296bc13302b54b562ee835b051d4b4e370819d0a054b4628d852b23e64b3e20f86970266132a966c0e90cae19543b88737021e23fc48087c2a597136490191f306b604cc14792c982b64b1e3fb92c591a61f3a961c5d900721074241920306b60a3c3f887f50f261e6442d87bb1196119406892c18caa1244083867309654afe0258436a57b061c36381b70dfe4aee3ed88af11e94ae638e853e812b02ac06c4093812a004404952af884a4aba95bc5f906f601bc15952b5a566070c0bf52b3827a095c0de817ea56318a423f8656a55f18ec05b8472a55b02ac09fc30505d104f609f813d04ad4a8695087fca557108424d84370b5a11ca954c5870cde129294bc64d1575001e0038003252d200e34c83308f4b1e9440148579146215a953c74d0cfe242448588d4a54b23e442d52a38f26213a950c8f9117d4a7e47c8804a53b064c12b529b8f3a21da460c5e708891e5e3cb88c0a533178494748518f2e214294bc62908c94a5632b929390b623e446447ff91f61ffa948c68d0c3d4a3e2108436a51b1ddc37e528b91f21ff2403c8eb100d4a26088928791561f1e46d87c6a50b065c0cd802aa50706640ca802aa503063c0c6802aa4ff1c740f3853ea4fb01cc159527b8802105293cc36102820d0a1c8c391074e0e3c1d18ba0872349e464b8391176149e61ca83ab172d0e4e93c8393075a0e5456c4393a4f2325c1c98ae8a4f30e9c1c783a515bd49de5808d250a16345a93ac26d03220742939c1e303ce11d2938d27123de12248e65271890611f48eb526f8eae1d54035806f04ad10b620c842ca4db00cc01e80391f5949ae93590bd090e496a935c489090a42e2934c26b0825) (ReplayFast.packedGroup 6 0x32441ce8ba8a71b09740ec8202a717097c45882030fcb21043f2537784d64dda2cbc5790b2d4e262fc86208cc7199433185c8972f102c0c8838295b322a4478c8f311e12a9656c8b97154e0e6c5524b9787660e845cb4ad9876a0e7c1d88ad8a70f019c9c2c04501154e0e18282e6a16311ec24490b0a7030cc440b8842a6ff1d443ac873e9743106401f8159268a10c256fcba115bd4df6213842109c94dee57b807915094de63c2884f26da17229bbc5790f02164c76e927aa6eb16e401082b2839308ec12281c8a6e709d42ce4c978c56026c2d482d7117a202e419880a9743325c1d783991741325e5d8839d192d2b7e56f8ab3072e2ba29b8d36d26df019c159536d8c0217f43b5536b84da0722427c785109d2b6e56d839715c14da62f380570c2a02049b3c8c50f6b228c3da536584e607429b1c27b0bf20aba9b0c63b016e0baa9afc5d10c294d7604d82d2a6b713b428a52f181360b62855ca7b168e031460f509585e64bc2637c50d0a16341a56bcad7036206ac81f4ad7a10606a48244ac995922b5c84a847b21852b5e5648ad708f24262631c5d108612b5e23f8ac9a15e42ac242908e87270e4c5648ad718be0ecc6314ad787320e846374ac987262b5c564839b15954d663ac874f0e1934a668e8d290a92348a9abc7710e6d4d560c98502a45b120423e922ca6a700ec2195351847609140e5534f814a0b62219c5d708654bc624485d70c56106404d803b25e1212e451884aa69b08ec12281d0a69704cc01e835b25aa4d2696381588fa3228c3e853478d161a143b548778bba21dc43888d311f21fdc471828d076a1af29a2c84d0fa720cc3e953438b6a16dc39553418b5a16bc395527d8c0649f246bc7710e2619242a687390cfa23fc48088d6882b1dcc200826b08294cfe3ba8412a67b15e43be8594a6771764315809b26560b5c99cd29f0fe14cde40b87cca66b038c3c1876aa667108c2c3858508a94cc638087030ed54cb60d58158a64b0c44058810308e54c8e05282d6902f23e440b5321a642192c3268d26a64330cc3248c4a83a717742ec9230839f073c11e81d2a63b053426b4371880a0dc2217c035085e01f4987c11b108949a62009268a60300d421742b184f601cc18682b0a5ff0dd493e52fb815a11c297bc1e703c611c297ac835101f242c40752f3914e1f7e48087dea5db064c0e840e38e361c642e440df81be004c07152e584f60ac2965c0ad08e549f613d927ca58708c4086529383b614a2390c0ad08e9134e39084d30a7d47ce2bc826b24d2165476ec83d115b22bc45648cb8e2e077c1e8484f8cc61daa402c5810ade16723fec58308121ca43b54437809a10da3e7c6af029a0d0a3d8c5d305191e862f8805f088d1e6615c8793851604fe03f81238fe6046e47d87b08227047c04740538b5e16cc2e5805323fe178490091d12406010497690830f32044c96a828f263a43dc1a483510246012410f918510860d143c983cb07aa20148b0862b05b2025c070411380a647fc90085e123a21e6408992ed210616cc2d885ad1db63b7c1789293027e4c048b0913105d20f6c15c83072006010c08d930f023a095c940808a8f331fe43d0884b0f311ea6021811f01b51e6602991ff0bc24c8c8e8412380a647fc2f091d124024bb484184190082480c2e585b30b6216bc1a4835b06a243dc8c281410092087c1a1817f032210cc97a802b01b6021c09181d08227014c8ff85e123a2010490192010b9616cc2d6828b051a0bc494992f680a748043cc92010226400c029913100aa17a416380330b6616b4178929322c24bfc17487f105f21e763c987fd05491e66089900300a644c402a85e90c0e0b1c3858033109e47a490185cb0b6616bc14587f10f261ff445982a725ca0da434c932d230a0d0c1a383ed17021ac45c140538226400c019884f23d24bcc8b080a5058e172c9909201027e0a2c3fb879d0f9e1fd43cc88cb0fe21e4c43887910c52480c21a87a900a6195c24190831db3049406e40538c52107476c8edd0e6647f426c84df23e643dc34b813325964b0c1ad805303b6132a979c113200600cc990884f23d216cc2d683050f520ba209fc5b30b5a0bc4949813f22c14b4642184308e1f1c7c3b5470b8e1e1d4438551df844a0382427d2d10b6216b4427841b23be126c23952e38f0a1cfa427d2d10226400c90185cb0b6216b497191d124020b1c23992f32106012c427828d06b6038410f90f6a5e70b1c17a828b109f1fc43c9884f25e54bbe98387f4a5c74b44089900325f6210c3c9884f0b6216b49798472a5a3044c80185cb015a420c01792d123a210642188113200602b4841802f016e458417785cb10961e843fc92e1858e0a2a968c113200602b4841802f016e4584177801b2406172c2d885ab24020b1c315828b0fe21fd43c987991166232c27d91fd09b247cc20f86970b52179c97044fb8e66122c32b4113a40616cc2d885af0b563b6c089801b0046025c96885a50b4e1a5c34c91f3230a4c948e8920125264cc48f480b7015a4584841803925de1fc43c987fd100a0b6497183cb22620d1c15d8369054e017c8ef845309f613e41c4533182264c943d491d0a65f4a8c421532588524c8630385e2a5a34b44900442b883210aa97cc5b10b561142968c1130c0e178c3d486070bc6044c94992030b96)) (q (ReplayFast.packedGroup 6 0x14a2a07c4130fb606daa06c25d0aae4e0aa05c7290a8550262668542a80f06441c354058092036aa01d27b27b20432a00d3dd27ff4f1c33e53e38c921dc42ac81db0e26116439c93e30a514ff63ef87e8a7f71f9448353f983be1c5c1e95065a0ca0bd48ba53ada75a04329fbc23f049a072a9fac19107114fce03392e4a7e34e842ca53ef84520f4a9f6d3d924f54fae3ba927aa7d3079c2a053e78c06114a9f2c1db0aa21c4c29453e3906624129f0d2ef0cad4f7e136816f044d1a060f887290a8119ee34087430cf54f7612e93db8efe49ea9ecc7c910794f5e2c284cd24fd15c62b893bea7ab1e0493d52f3a5e608129c1c78127054f4e0e7819107854f463e3810ea79f236433f53cd83b208129ddc78127754f2e05680e0a79308149798594a78f20fc46f53c584ee16729e1c27712154f0646e8596a77f09c42ce47db8fb620f29ded33f011d4eee1d79268a77315bc11353b78b2a237645688dca76b21a43e053b3824e024a9d8c66106054ebe2fc936ea75b1f1c3f053aba53621229d4c24d03a14e8639c88e5114d4e0e9c1927aa71f104c9c1c83d115a16529bcc80b0fd94dc60c381b2a6a701e40628110a51309a406492890b294cfe031806504ad4cee3cf87eaa5874b0c102532d847222ea3e5c10d0cfa1f2c46f53298036022a992c5db27394c8e2a284e8a62309b49d0530d8e2622ba980c0e9021d4b5646c867ca5a320b41e852bd85960f4a956c14d0d5e0d12949c9030fb206da916c27b26f147ce2ed92d098c701249884adf88324c32552c27b26e121de1ab8876885f10642174915884a4c923ccc0330f31244e28692bc922300c4996490f8baa4ca227dc5d509f5243620091f2921716049c74909890648b2480c48926a523fe01a8c62909f1c6c42748fb84f64e0a47ccaa515bd23ce200933e8867106421948eb85ea4cea46dc419260123063189322915f15ec94948a38836230244ac03d25a9044e0218112908309f49564301880e0c02234c41d08d116562bc85948883106c22044478836111a1b9c40506e50c0e203830288cb107423242ff880e0bfa209c401082510462008410881f100420744c9883e1322221c41b0885111620d84448893106c22444c5883e1312263c41f098d14962bd85248a5315ec29444978afe125a3d6c8410f5920fe420883e9053210441447cb90821f2a11cc8af04711f8e45787e290cf22bc433486d915e21b2419c8af11291f2645787c88fb722bc3ed400f9066003a3fdc8330ff51efe41987be8f6f20cc3db481b9066206a3cfc8a30f3d227e451889e9117228c44547bd91461ef243cc8a310f11e8e46d87a291b3236c46c486b91b621aa409c8db10251a9647986a4903f23cc40f487f91e621fa472c90111fd2246480889090cb2404432482f920220ba40ec90110392036480880c916f242c45b47ab92161eaa447c90b111d21f6485887c90d3242c434482d921620b2410c90b1041234e46988e4913b234c44e488991a6222244dc8eb11352176475885c8f7723ac3dd488591f62212415c8fb10551fbe47c87ee8f2323e43c8487191f221c23a6c9110e99238648a874c917b24343a648bb92261d3245cc90f0e9922de484874c8d4b238435245a9917216a245ac8b70b5122ce45a85a88fdf22cc2d447ed917a16a23f5c8bb0b5108e63f682388fcf1fac11c47ad8fde08e23d5c7e7047101863d580608f471eb4030400f8f46003a3cfc79f001d1e6e3cd800e8f2b1e5400747918f22003a1e8c40307a10f4e20183d28a4f15ec29344f58afa13d227bc57d09ed12662bf849888c710742314467883a119a230c41d08c1132e20f84ca8b2715e42c9458f8af2163a2c8c5790b214e6e13e939aa72309ac9c852b98b064ae29b9c58126e54dbe13d936ea6ab16149aa52ff8c064bfa9d3c26926794e5e3c09268a69f18c49a752f7884a4bda97dc42525f54c76357931c8e431094390532b8bb24caa402c27110094be603492f8a5b309fc96c48cb8806232a965c42525951e8620d87a0886f108421b52bf88424afa269c58309a549fe2b5927e8623103418844a58b0e1292172c27d05c90ba613e82e885cf09f4173453b8b0614ea23bc42508ed11c6212847088df1094237527984fe49e21c2c40b07090e2620583888717102c1c543e988120fa2159c27b05650abe13d82ae856b09ec15a42eb84fa0baa19fc27f067d0d0e13f834289af109c26b42ad84f60ab2229c42308a5141e2c285068a0b161428245038b0a140a1c1c40b07050e1e2058386868f09fc1a3434184fe0d021a2c27f06890bb613e82ec88ab108c22a445188461142226c4230899113e211844e88e710942394475884a11d227fc58509fd14062c285008b3b16042ce45438b06150a29fc5830a7d14f62c1853c8a83160c2a05273884a49ca9c9c423272d4dd61de9392a6c309f49b045c78b8e4dd2969c58525a51f3e13f87cea5d7102c97553a580964a6295bc27b256d4e8e45487d991e61f629d0c16f03950ac630182b08fd31fa411c539f807e10c29a2d345086122064578880904723cc411539d8d7a10c442588e6a7370c1c05782e8a7331f44473539780e6180c22a539581fe03ec0154431883210c29c9c40b0dae06441c353918af21e042c9538f8ada167256dd38f15b62aa41cc8b9895b70ebc56d538f95c2) (q (ReplayFast.packedGroup 6 0x36a723c40d06290dbe7238e6706de1214737436f8082177c72c8dfd06de31441a4931b109a21243fd88d3051a0d947278e750762392aaa4d4590405391e7238e591bfa31441a484df1ca6551e2ef8041051e55163fc954390965452aa0c68d095d54fe04e87f90f7a034aa9ec49b255d54ee2f38440aa7314ac390552980d2114a72cce751cb2391c44a4e599cea0f3c2ee8e59007a31441a48d538ff21fdc3e888d302b61afc3968d52aa171bbc35e46ed83ea1bb272ec1270119392e1e786bc86df0dbc723ce4b1c8e0bc47374e4baa3e542a1b7c36f0bba39d26a9c1f508120fe21b7ce7518a20d241b7803d051e1fdc46987f90fa2396420583cf1aa6300a1e7c699079e392a72cc133026239746068e4a9aa731441a486bd007a05646a983a11c9d354e01e8c510692102c35e81590dca06841e34c0d8812102c595c14d0d5e0d1a4ccc047251d1bb639683f8879f102420586910d2e0d1c0a68e5c86df37f47378e750bba0f3c1b78db705ea54a21e7ce7508121cb439983f90446399a1b7cdfd1cde396462883631c9639d434c83651c9e0d246a9875f08121d5c1ff840b0eca103405d821f2a3e0fe4723873f05e215145f78999181a300c59583cf079a0dbc10387dd0dda1c2460d46ed8bba1bb41cf88b70512197ca6455299cb231441a4932b2a524f8272cc62b1cb2391aa9bd52501a154a624595291ccd54d6206831caa3f1024206951eaa67306c1cc8c0aaa631034a97c125062954b69cc8158aa57087c1f955298912137c72955278136034a72cc409081a189c31482ed016e3962a92c7bb0fe9548e31d82ecaa431bbc63e551f81560b92a8ec159258e1ec2a8dc6e5078954662f38057088d545e01e8159258e0a32a8ac0412505544e2fb8452aa231a8c09d84c8a9ff06b40ac54fdaa1a0a32628d4ff1c9653f4628550f851e543635e950191a61fdaa7fd4ff18a3102c206950118a2102462e8bf7059a391c17280ab2a1739bc17a8db6aa13011c94c5501aa021034a83c1270629540620595010782093c2048241039605bc1f95501aa0254163ab87650e110c76346831caa0354042058c7d0786393c1cd839f1715540e3b28704aa0353f4a7f8e4aa9fb102420594fca9ff0d4473a54fda91a37f41ad8e74a9f7102c20694f980ce0ab2a65c50d299553de3bf940384ce500aa7ac04108565054145543d8d5a50f2a79c0c704b60812a78c275032616743a88504a9df03c4a1f54ed8326072aa75c8ad106616541148528a9d300cc16185dd06ae539e04081230519539602a803501024c3c21654e384ca06cc3ec88a90b2d53860f887290a7d537e3c18708a9bb1e2c38440f381e603d401554db8ade1e2c9df54d983c60784a6bc089010e00aaa6ad3d90825075e06081d70409534e0ec871507a1534636f838aa99f1dcc2a48594a99b1b3c0c58372a997061c36384f4a9931fec3f652838bbe10c219bd28300560cdc1c354c78cb619f2990c8d90fc135266a49321188d4bce9798592a98b20b4a134d49a64235243278d22a987530c90586f324cd530e37786f7241d53065798c6f98de33d2283c19d0a0d52fe38993f0a97b52ec67c850f15dd52ee284850b15ed52e636386fca4a306140c38c06a4372b24484921b09124942a5bc50f24ed051e0a5814704ad52d692590bd08fa48a2627c64d0c92313a5b4c5530aaa151c5b454b3899a13fa935c4a5095d489e9359226a7471de4132850f274532ae38a8713195552c61318775074a104aa57c40903ca095aa41c18b290552b610b813ca9570f4ca54927aa7ab09ac166871703be4f541e994a9905e20daa37d46f2635529e97a8300a85309ac9ea52d58ab219243b8825f28524b549f8542f84b61dc4063942e91ab22dc46a46238c4616ac31252c384b61f243f192c2a94b50a4943810ca947058c0b9802a8fcf1f9c08654a180860362a4fc4cd0a05524ea4981eb067d527602a82a6a9271f3ca498340a93718e4175549982a60964101549784be50a2a4ac7130e7151e6a3c8202a9271ab429f549183c2059c113548f8646232aa46c141067d522e0ce8504a913064c2825487905223829f8c77327e1521611a810ea9071b3c1b85481914a1652a3fc01d02fd51f63b8825b0c9603143e5486f8f5a21ba9dad3b5021d51ee9fd8204a8f31f8c41852d591561d2496a5477899a4b4aa3ac0d128e71efc42654718e921ce2a37c61528db1e5c422546b808a4cfc0155469a67e022aa33c5ff08a551963ef8204a8c706440e653c38f0e4f0aa30c65b01d250b6a168496a8bf2244453545da4f6516e10294598fc620f2a2bc0e902195156a0a8430a85f1924a1754538e2e22baa28c87d114a165aa27c1e103c600aaa26c25707020c423f3c7c70fcd235646a867ca89705bc0e6544981a6511e32b87bf11a151163ba941ca88721a424b54418db21daaa1fc661092d50f6354876aa877198418054398c2a50de3cb87f2a86b20f44568596a867133429f87590a0550c63c3890aa85f039c32e87caa85b4ed4086542b8ec20c42a14c5570ee61652a13c1d90e2a0f4a94ec585253950963ba9423a4f6508639c941f91ca20daa0ec2670192500aa0dc16b02be00aaa0cc16f039d4e0e1359382a7834f0433e53a38b2e4e8c0db54178cba50063bf9400a82b1fec4265413a50e165aa08c71708b2) (ReplayFast.packedGroup 6 0x37dc1ad80a11129368e204840b081a37c41788dbb06be35e61728023067d352e15a82b929ce0d6c15a82b9008230346b7828f023a352c0508d8a9adf547c15a82b9023a35bc1788da291eb36741768c0d056a3c3c6ac8dc91dfe385c01e8dfd2a6a3c6c9af80a1051a0ae46bc40a18d2e04cc20f82b507fe1fc43fc87f710e21f4446984c909964b5c0ac86bd0d7e143436381870e2615440ed82590ede1bfc48988f500aa20cc11c8791014214a29afc107007a372415a82b7051a1fe43da8fa11af304746bc4fa180aa06a403d4dfd86b63c6a6cec40908160d8ca4646418d1a186a176c2b50812102c15d85e91f42106402082ed1b3a5234348834906c21ec43f887f90fee1fcc3f7884b11a61e5c3038dfd056a17a4308931b0d7a19047d34e118de21af2176cfa105da36c40208419056a17a415d840b26f2359402a88ff10862134422928b0f6e1fec3cb82a701021ec49af839503420d2437283c51c214de602082b50bd20aec21888450f2e4de430942ed9f42010415a82bb05da51543d85531802a007472e551b802a008c09280daa9cf047c6d542ed9f42010415a85e905761024205840d06920d6c19f834100461a442de82ed1d36539c14582f11f4d539e20c87f10fde18ac7d34fa18812102c7d08349291a3c6c1ad8e169f43303477f841f056a17a415d8409081610347d0833f291a0d040118e170d2216f401e82ed0f6239fc3f887ef0c563c527d0c2b505763e843d8803d29730d8c70b53798ce6103408e831a9f430ad415d85e90fe61e5c6e493790c2219cc0928fa0a6f33c6c378835f1d994d9e17a828aa60b18ac27d52ef8a3a119a95dd2ef0ca93e86206831a9f3701fc9b386129ddf4a8c2224dd39b763bbc6e94db78bce184a1b7d56705190ad61b78db705693d6e10f80e09e7b4c3c2184ef98136027473f8eef1df13cde01a8431261e01fa790c63126f24d3a77ac0c10f213aee1648035109a21143db879701020e849af4eaba5ce4c6a742d29f05b1399e1d083b318050f3e17383cf05c9394e3da8d72856b399c15a85d30bbe3c3a15ace67056a0dba6cec409081605041a34d97830e52e495d81b29ae7015c0404c8f807a06a416194e68d430684a8d42b58d4235cc1a482b51b2e323c1a88eba991f0d2415a8e53081610341a88c8e9b2f0d447524d739ca610346b98ef51e1e179ca7d8d7900ae0b1c019828d0ff21fcc3da8f5a9b0b50dc3084d738d42394c6b986991b3a365c79b8d85058e557caae8f210ff211ec42588da9b0b394c79b95632ad636143158eef1d09365e6ce8eab1b2e0104163930508613aae6ce86990812102c2068e95058e0ab415794fb2ad6006c2da862b05da35ba6cecf9b29f63674a988deb09124caca0a88da9ae735cc7558eba8c8b19143f74d739ae63aae204840b081a3aac1564e958082515414646a18812102c20686a11f4235cc74a8eab803a0d1c2db82ae9d2b102c20682ac9ae7394c205840d1d4a323e7558ebf055a323c2da80410812103400d806705da35cc73d82c71e7a0bc41454c8f8816103415742b58812102c2068341067e16dc00e82b48d431024205840d0d423c3c7cd841929f63674a988deb0912236c421884d0ff64cac64782ad055e006c2da85e505da1fbc3158e949aff026c06846a18d4235fca7d8d789aff35fc6cbd4fb1b4535feab18d851dde35fc31595609aff558c6c2956b0d4635fa6c2d4fb1b0935fe020840b081a0ab415794fb1afe006c2da8d8b254611d4421852b263612146cb556baac61064ab688b310a235fe729840b081a0ab415794fb00a2006c2da8d7f1b0a559623984911145558e02084192ada115c23d86292ac655ac64795650fd555b6729840b081a17942f382b500ce35faab1c75f08121da4205840d2ac616d431e82b500360b92ab5c47b2ad3010414795678ff25596425931a991f1024205832b064e323aab1c409081a0bc41739561a9f635ba350c2c71ca61a82aafc0411ca63bbc74282f12a4751541454f3d806a1fe442588db091211ec79e53058066179c02b840d109a21143db8f5b8f2e01fc98286129e7b179c02b87f10ff21fcc95187b50f2e228c040807f0c260984074867528593bbe204840d117718ec05b82ec8d4310241ff840d1e363cf46ae8fa70832010402b85e70d423a6c45d88db091211ec6fb8f5b015a548a45dc40b109a21143db87fb0f2e02043d8861503420d241d686e5078a3bba350c5e700ae18ac178828b0fe21fe43f992a30fde1ed43cb88a3088e1a8c350869d0102184c30a865b29961ddc440c8811175557601983510f61399e1b78e67081a102c2d582aeaab750dc30955598dde3392a5bd5551a2a52dc57d55578c621192aaac4eb24ee14242868afeaaa716d42394e6786de399c9474e638b9e0d4c7315551888e1324aa7d29b10a950e62e994390f6155362858d42aa971c141e1551d8f02151c4864e7582460a2a737c3d1269d39ae098834f2a39399e205840d00220ab2731c6992a1539663cf87f89ca7102c206860300e60ad26fecdfd1ca63e243788f7c9ca71bdc3798fa09bfb3b6c77286ef1ddd36de205840d26c50f3e2da801b05690dbe1b78e531cb237f41e78e6b18a3178421b43cf8ba636dc3fb88d318a20d2473a8e63079e542a6dbd5311b6e31441a4932b1cdd393e0468e4b8036)))) (q (q (ReplayFast.packedGroup 6 0x3f8c70e8fd48f473f7c362c30525c90a8634b8047005a00440d68877099213ac21f8453202503b604e848125dd01862ea86270d2e107c07680610fdd03b63f880c185ea2252030c061005a197c2da8697008e004420f92a510e2132c26484eb08a603b40608791087e40440c4c2f50baa22543fc87f50f7a3f82060c09d1fea3fa41ad955f07aa030465240ed8af64a9420188cb0e2e077c418883301da1e4404e852906b607f4aaf40ed831210fc808835b2abe11940fc80ef0471018601685d50c4e1a5c20f82f301da01843f740ed85e61fc444a406181364a7c97882d7083e21c43c884cb0992062407682a1087e232c41780608cbf3fbc1908015005a013402384351b5218ec3138697083e17743d18ff1026604e43f887f71ace358c7e88fc3253e1fbc46982f511d64bc435f86bd0cbe1c543b786c5117a20bc1e84fef808e01343d1813b02663f123d1c5dd00220054016804d008e10d46d486970c763fc43fb88d30d7a1afc3b78627083e1fc43f788710b6a132c264857b09d61c4c2298fef0d9a3f9c2768fea8d9b1b3404d88eb0f22101c32f818901da0a8421f87a30e993fbe7f79015013610fc3c84ff1a6560a3c6fbc2ef1fdd36a66d48dab86a20d6c7e24da9869216f434b841f068a0d0c1e584090c7618dc31985b50c4e0d6c2ee83571ad23f447e18fc71c460dd44038fc1116a17a4ab68fce911710d4023804d005a005400980111fa636bc6d5888b204240dc17a8da90fe24cac6fb8349069e0d5481a8fff20164d5c7f885b50c6618dcab64ff19b5636bc23984750cce4b6499886210b6e17d41a2868b0ff936a6023804d1fa604cc81b888b20420054009929f10e236a41a4834f1ffe3fc423a851b09961a44ab34ff18b7a18ec1a28ff10796388a6d4c871253e011c016804d1fa604cc81b888b204236a46d68013083e557c6ce81f903ee07f4818902d034a06b4805956f08ea18ec7f8809b1c4623ac3c880ed04721eb44188897202e514c265556f8a36158478784c71ffe142c1af8c789117011c4459036aadb4cc431050178d3e1a8c1e848d187960fda445c047009a3f4c21a802d002a004417a85d911a240b480b888b2655405e3f887f5254a3f869838fa691170bd404e84830bb204cc46880d302a60d54805834f1ffe0d243148dab1b5e107c6fb903526ae19cc32a88c9119e4a943c8888b08ca12447f0862108a21b949ad90169fc317e42fb8fe100be405a9abc61f0c4a16dc2f9834507b24cc2468c4830c52176417a809d1b5236b420f87b90f7e1ef495288d10ff2119423386550cae37dc28e85230ce61dc432d9357206a187c47e85e5116e1a6c3f55567868a0f2c1ea9566aad717dc22855679c463fc2ab1c5bd05d555861ea9360aabf4b24995553590e21f32a73c4531f91517643c8818a7fb13240058446a703553c262534987aa0baa984c71d0a7537de2e9828f05160d3c1aa82bb1ffe402c7f083751bee16dc15952c18d724a56324860ea2f718ec23a4fa78c52120c23292c11f43027424180d09d7f23ac8bd4099883e04e404c879088cb027431484649d370d7c1a283cb07aa388c7e14e7b8bce38ee02b84449c4718ac17992f09c3b0dd41594e0b8bd25272701c5e70c2937de1a4835506860dd48054df19b7e11026e9c8a31b7f553c2634465890611926ddc375068536c643d87d302b136769a4932a8a0f1b842834d6f8b5a16ac24d8451003611ca6aec041051d354e04e862909064a5423247ff807200cc7da429b8ffe1fca0ebcd9d0142075c6df8db11bee0d3c09885df0082106415a8409081a1a646f89455051e0a341788dbb1ba60b9423d8629012e4c6c14d938083af3674050951f0bbe010420c82b5049e1d947d081d71c16380c71d8e4105e218ac34c828f0fe21fe43f7884b0bca17c498d8e1d08f6388c056849b08e2527c22641d79f42547c2ef804108320ad41ff8e7b0262354c74d8d5d1f4e0bc414787f10ff21f44425815b02b24c6c0fa81a104b21214984805503461e4404f80a327fa075a6a9c1310bbe010434c8d6f1aa60a3a6b7c40d1ade517273dc5df008239ec75f8ec505e2515444a4fa19f42382c1ad8ec49b3b385c6ce8f151e3600f40508ea502620d3c6e4951f1cfe0bc414786991aa5517601e85dd1aa60a3214dc29905364cea9bcc25d28b94d7e09280de8ddb1fe43fb87d111a6056c37686bea61336aca7388f49f430d441a78e409e1f04ec35184ca9c9f11ec31486569c8f06ac0404d6f9ade0c5247bc83f11ed206e199881b0fd937663bd84129b8707d41f94da3893602b4295847081c3088407040a18142177c6cec5dd1e3502860508e469b17005401180dc9a9b010c0468d4b80360372646c1f501bd23d60218e4e85db0054102c02301b5069e98d93090ca902866ce80a1024a36c2050c2b501420adc08388f5008236741aa828d0ff21fdc3e887b511a63e8417681a7056a010408382b706aa0a343fc87b51f42539a0d3cc0d023a362c099869725ae056435e81a7181a0c84204840b07420ecc64681d909ce151410287dd105a0f44a6986950d7d0bb615a8041056e0d5414687f90fa230346ec813302b206b46ef40a191ea01046ce82ed181a352c0928d4d1bb236c46fb835b01420a326a5c2b50572352c6d8811d1ac9352e0208c0d1a9635346ec8dc31b46) (ReplayFast.packedGroup 6 0x90c62c8b0d03992cde2c285831a26152468c4b0d9f223ba40b78175161a2cdc1ab8fa4966f16142c18c850a962cda586c1751dd216042c28c870eaa16042c287630e1a34f41d58bd2819f36a43be80cf04be2c342ca4e9b8a2632f6442884498b33a6c7e48fcd071a16142c38d0f0b0234547cf8125062630bc6f78cbd18b20bcc3c092691f9f03c433094a69f9b3f347aa8f9f090604946f74fcd8b06161c23784711f8216b4009928f1e253f262c0858709613f0e11080de9f83160c2c392fb1bde12247cf4e9b8b02161c2574e6f9cde104a6d4c77d274e2c3646e867e95f7161455f85870b0a2c142c18b0d15f636a422c8def1f3e3d5417992af1d2d39be9e7883a9b53161c2c28b050b062c3497d8afb1b2311647aa4d6584d61e04389854911e6358ea0f8736994b39d40424c6f802216ac94749138dca16042c2850f18dd240e03388fd808a071472e48b58286135a445c375078121e62868c869033109c98e480786d20cc23f6c35b05191f566e893931b711e8e034844e8ae31e1c2b8470f8eea1c4ca1146cd8c521ab62eb81a68cbf01cc9f345a98f121c32150c7850e1d08e6098869906a6056499b8332831351b430940bf8b9e542a030c06111161a5c01685dd0b5202fc1ad82a10642062411c82ef112a1fc43fc87f7253e21c43e888d309964b5c35f86bd03ee07f43b787130e72241447e8833105a39bc294418986b6177434b8047005a004c99587f10ff21fdc43888d309961af428d840308ea0d6c99587f1254a062480d4239805a16a444585dd017e0d6c34b8047083e197c44a934b0fe21fe43fb88710fa2234c26584c925ae1afc35e857b030e07e40fb81fd0ede1c4c20186c70e72240c482887f106613dc294809d0f3e016c6c882388cbf0a8401685a9111602fc1ad8061008e004c00886ad0cbe4d247f546ad8bba1fe49a48ff08cbf1a5c3e8887925ae056426481f50196142c27584ed21563384254844f20290a8601685a91116177405f835b00c21a5c023801300220a8417a82ef2056197c35e8ffd11c6239c40b88710fa20ccc26492d702b20f2c27584ed03ea032c28582eb1fce42ac67084a9089d197e2ee835b0d2e100c3fc88191ffa0ccc7f8862587960baa201c7d110f2056428684c8854300b42ee835b0d2e011c44a934b0fe21fe43fb928b102e21c43e888d30996132496b86bf0d7a15ec0c381f903ee1c4c3b786c70a1a3fe4199833108060e8448981b70faa2084416887d0f5622dca66942709ee0bec2f682bb0307017c15240bf8b52222c2ee8697008e01340168011017e36ac0c1828f0fe21fdc43888d309921af42758fcd09da1bbc7e495131f9d060e17a8fd0817f222c2ee80610d2e011c026802d00260a840c18fc706ae0a3c3fb88d3017e1af20c1c013009a011c03082a10b52222c2ee8697086a00b400b8015002210840c1828b0fe24a7c43884c909d63f342768fc908a616dc32f41839ad2359431285c90d5a38740c18fc08c4b0a842ee8697083e16dc36684751f960d7c2f285b71ad235941a2834307960de41ba8f211f823f0c15d83e31f9e17cc998876b0d161892366c6970a36132c43d880b0cbf3a6c7e845a9911617740308697086a011c026802d002a004c008841f001a04ec09981391f8a0a842d487b90fe22324147828b06920d5c7e3865f08e611d496c8fd10d9a16dc2f28e9b068a201c1ea88b50c563f0a366cd691aca1b347e782bb1c3a3f02366c61f0c42199c998465f854217747e5865f1fa11aa62fc8e1c8cbf18a42418fa109f61954069825b04061f7c41b93dd195916a6009804d008e0184099813b1f8a00344458015002212ec94f92a510e216a41ab8fc71fa23a6c2db86a90cbe11d47e58629090611942338491097e114427f8cdc8cbf1a5c023804d0022146c26284eb08a63f242768fcc8b531a5c2ee802d00260134023813302763f14150828f0fee234c2ee86bd05423f343798fc706be2ff2150c2ef26923f0a05fc6f31f9901864458697086a011c026802d002a189c2da85bd00c204ec0998fc50bba02fc3f887f7253e234c7e682a10d7a1b9437786211f9d0a861a4834507960f547e182ef25e102fe2ee8d691aca16f42da80bf06920d5c1a283431f8e0f541ec83751f863f04177828b03070aec7e786210c3e1a1499840619116197c2de86270d2e011c026802d002a004420f80611f96177404e81830fe202fc1a48dab06ae0d141a18fc707960f541ba8fc31f820bbc978828b1e42202414e879e830716d4313841f10e21fbc3c884c909d610fca7340bfa6563f42030c88b00c20d4c3138697005a107c2ee80bf2656557c6ce87f10fee07e440b88710fde234c19983310996132435f86bd0e2e062c1d0857b0e6214340db86cd298a1f5205fc02d1116177403083530cbe16d43138697086a011c008841f203e0274815818311c602fc3f7418386a61af473186e5054102fe47188170f220cc41b482a305663f7a030c0bf0bba0d6c02380610b6a189c34b8435083e21ec47487ed09921af437281830bce0a863109032830700442da84eb08a6011c80a40bf805a17741ad80610c4e1a5c20f87d30ff64b5c0ac8895051a07e40fe82ef017e003c0c182a10b52234c94d86bf0d7a132c26487130ede0ed428692930e710a862da804700220a7415090090f46)) (q (ReplayFast.packedGroup 6 0x160c2c38492864b000c78f8f090dde027420e8d570ec61d5438285810b0a15dc2c185871afa00bc1928e5527263bdc249ccef1a0e340467c8495092616342c585210a3e13c4277932c864b3c2478f86ef0b9e16142c185e90582015430a88bf11864a2c3c888d31c161384213931d116a3aa434883250d7903b63b187550e0a3e4400185d10076364442687fb01da2d7c37886ef1dbe34cc15d87b106a23ff475a4d338006117473289031b2a0b1c02b85d10b02161c25881071e6d2d7e6998b5e88bb16142c38e6527263cb2076c00301da17a42f38d2e81db000c7c5803b0ba2364442192a51ebe03b442687b7254610643b187550e0a2d7c37b8ef309c222d42db8fe10fde117473c8913120636bc1638d729feb019c048445d8b02160c3d080070a12117467e4fe18b0a161c2268f409a6717442d285e90bce34bc270803b0b0a160c2c38427263a364442488d30d7a34cc9c983511d5934ce1a88e4c9a5f16142c38e7927263d025afc4870076174420c85831fc23d7c7c58d9110864a9407687ef1a3e2c262c085850b0e11746998d2f0a96142c5af816f161122d62c28583116903b62c285830b4e1a4407688b51ee93f8601d85d11b2221244698fe109c13fa60a083449fc317442c28583084e4c740a184d70d221ae435e87331f3f0d447604f91800616142c18f4f1f3202742e78f911f3e3c347f08f69084e4c7475c8f7b0d321bbc1a8939c9fc33d3c04e80031f323e447cf8ff49f83041c7d2c67309693e7e0018f990b9e1d543b184dd1ed21c147bd86ef1f0210742c085850b06161c68b84ed1e624e4c8088e691b3601541608615117e23143c887b5097e55340404d178b0a160c2c38d391a5e116468b4f919f020004002803b005e3c346cd84dd20223da47bd8f310d2e13b4aa84f818b0a161c2f485e71edb39a49c98f309eab237433e4f358ba600e41474f138f2e183a75ec25b259935762ef8d5c9c73549ca3984329bdf160c2c392fa9b43087c0bf4c85823e022a003c05f0be21112001c0031e6a368471c8ebd1e263cd46d08035000e3f047aa847d1bde11e47c88fa50bb6000c2c0858309b608847c08f6d0aea1a5c39684311092234c35c850d0a1e321279acebd1e26001c7e08f550b0e160423e8fcd1bdd3af600385810b06161c79a8def25f63d547cf847f1f223af46d08fcd823e12c279acf351eaa120c7cf4f358b06161c2378f9f0b5a122c4cc8f911d7a36823cdd29b0f353af600184df1c733e040d58e389d2f05442724c8395b21bfa067c2f32a4d001e00380030b0216147c0850d0a1e3452003c00303421d542c085850ec63e04382927680073f847aa8f9f0c52001c789847b019e3e446418f6d0a3a000c7d2869709960034002846710b610ca001c47b0c5221d494d885d1092119c001843299073e7c7f08f55000e3c4c23d85850b06109c98e8ebd190638e401f8131086621343e9815906a63e92641c5850b06109c98e8ebd019e3e447cf80071e26175c7f08f5508f63f340b184d71f4a1a44399842b1092234c1a886be819f033c7b684db1ff238e2067cfe11eaa320c0528e9704fa02746f7809700123e7c0038f130bae11ec7e680cf202a38e40b781731f0213b479a8423294601a46d08fe901b540560a8901699073f341288243190638e47fc8f6d1f0240540e54ff9800e3c4c01f902d109a1f4c2c28583084e4c7475e8ff91f49405680a80ce99073f847aa8f9f0c52001c789847b205a210c95284670bae10747e680cf0eaa1d8c0ba84db1eda3e043828fa5097e12f42768c831e6a00d43f78da10bca40c60349332a05b3e7c0038f130bae3f847aa8d4788f610aa003c0071eda3e947cf8fe11eaa033c3ae87550b021d8c2c18f810e0a40b426f8f910e7e14743998d470a123512816c0071eda405e7e680cf04a2090c7c081cb202b13b48088f34887718a423f851d08c1001e7cf8fa50baa10847f08f550c5210747e680cf04a216141218583263a137475e8e390d3204c41a984d91f22072c23f890f2022238c4738f35254a1fbc3e8843b000e0562808c5850b0e1e8a7fecfe309c13fe6098835302b13ba623e931a9907161c2c280cf09da3cd49c98e6d10e21a5c7f08f55083a3f34265879100a201549998da10bca07143f78ee908ba1bcc1ab8c829feb12ec2704fe19fc23fbc7b64ff185e64c127f7c5850b06161c238846f00463fae2de84d69fd3041c2174fe78b06161c05b863b08ed3f860678f8109da3f8479a4d2d8b02160c58484591a592c262c0858716113f362c085871fce3f342584b0b81d603bc3c84b09961214245854fe7819e1d542c087631f021c14aaa4fe38b0a160c40c4fe18b0a160c2c3844d089e16d400d84769b530f541f94d91890e4c6a696cb130a122c5268cc2b929c931660ac93990d7d2c362c18b150a960fc454e4afb8a92151c58140cf95f631641288243289631645868d191e2615142c085830aea1cb46968f550b0216142c38f9f08f6345468780cf1bde34f609284b08ca319cc25740cf88f6175c31484190076240442688470f7e4c1c06786509a5b160c2c392fb08de4abc2388def0c4e16d474b801b1f3e4ccc1798f350836175c7e0930b12013466128824309be0732067c09d0cb6033a643c0f1287532162c285830b0234d42c38d2d1a2a4bec6c84b0d84a2) (q (ReplayFast.packedGroup 6 0x383a56fc6490d7123f631487ee812b049404a463f8c7e183a3a6c2230ae91a6e2f485e708b912f639986b881db1a5c35e405b81da000c56f805b1c7e1a6c25e8fef1ee11a6e2c285870bd2179c6c844bd8d36174c2c18587097a189c237469b81363f9c47e80390ba6160c2c387b90fe20a2c79a8d77058a0aec1a48da71dda39cc02281c5270e041c06681f508e2008c0bf44bd883e1fbc34b8faa80b72b7c0768fe711fa000c5af8d1f0b0e161422b8d4f0dd238ac25e8e012726388404d80390b0215dc02d82c71a2e35a202dc41f0c56174c14587f10fe64a7c95187ef0f2e0b5c34f869b0c2619d433b874d102621ac18194ef00b6111225ec41f0c56026c01c85d30b0a15dc2c1858705760a2c3f887f3253e1fbc3cb82d70d3e1a6c30982fb05fa19dc3a6886b287e30ec25e8c388f3301543cc4d1f9fde03b25afcadf0c5603b47f388fd0072000c2e985810b06161c7f7847108de004c00d80230b6a16b49998d1f1a664d9c9958d77058a0aec1a48b5f1ae2362432a8673096a4c6c083884d0f7e35fa6b8c4df1332366c7f88dae9a6718ac2c085870ff21fd43de93071d8235fa68fc62b0072174c24584891a3e137c4cc8f991f023da46cd8697083e53246bb4d1f8072174c77b84951e06106c68f87f126ce35dc16282bb1b11347e31587ef0d2e3c7a5afc09b1192233c94f87bd05ae549c17c81f525ca05fc6b681c51ca12b7e0768fe71c0e3f9c74c800311fa174c2c185871fde11c42378e8b0036189c2da841f26663a1c2f38adf0fe21fbc34b8e9e95bf00e42e99367058a39f401c85d326ce35dc15d8d711206392247ec2f505de3a62366c14102fd1ad6a3684308c134c6ca3980d28b1b3c4c42240ed81da16346998b5f09be1d8c3aa870511fa18a401c80030b9a136c2c285870d6a4d9c6bb86090576363c6d78d6d1b2a4e4c3778d8309da33e235ac41d0fe21fe44258ee91e063c7c24a86970fdd182603b88fd090618a404e841d0072000c2e684db0a8a4d9c99582c50576362468f86cd108621344238609254a1fbc3df930715be11942338fa101a61c4c35a8ebc9b1335f476889031ca92d7e01c88fd0006136c7968d891aee1fe442584df16bd3cb626d8f450006173479687550ec60d940e2870507913cb67af869700063b5416286f106ae54341454ec19f821952584c5e900aa0b0415248fd8072000c47e8da7161221343fd8d778ba64b8247ec8fd1eb134e62e9828a9613136c00184df1e32174468f48fd91fa000c3aa85810b0a1d8c6bb81c509be3c647d587051f0e11f458448fd813a107426d8f7100060d2469c83611d8200e479a813b0fe21e440288f2d11fa369a796c5850b0e015c02a8d919e764e4c7394d399dda0d2426d8f7100063eac2e786970de2543479a4d3381da163417a84db0072088c26f8f711f561a5c0018f191a660bbc74c8d1f109a21243fd88d31b220d9469c4d919f5635dc6a183f30e5a0f547cf86be9aef3bb400187550ec63eac38386f106ae31f26abc1c50115350e1b283fc9a7309443b183490f620b1415d82c71cfa39446bb836300ce0c141c382ac9a6717442e78f1e9a3f000c2c085871dd22d7c68bc127096132863778c3496bf3d1477e8d89083e23fa5adc26b0f02104c76e93908b1b03b4713858d1c622d6c70d800308fa2d7c3778e4496bf386c01d80030ba24c6c42287970dd216042c386518ca2183a5adc0030eaa1d8c7228e310e0a1bbc26c8d1709da38aa584c6ef24ed163671380ed000638842c68b091c3638fc2c38585272638048088d6900aa0b0401784d91c56027420e86e90b9a18a45ad87f126cd2d6e3c884c30fdd2c260018e211c4e11f401d85d10b0e16149c98e010dd24c6c42287970576391430a86ef1c611636710800304a21d542c0858504861d8c2c18e312022072c72287050dde350c69c850b162903b605d8243049603b471a8e27044e1632374c5850b0e17a42f38e01272638822c6c4811c8a000c3aa85810ec638c438286ef16122d6c2a58d2483f72d4c2a58d0681db3e44076858d03f6120426e87550ec61c1437485810b0a2c2493b8d2502de152c5ad4b098b06347a374c4810b063d9428e8d1e83f73e44076858d0902137400185850b0621bc58486ef0dd23d9428e8b5f03f6344c2cb858303f60e3445487d919424dc457e4ca18b0607146ca82c7178d07ee0fd826516ae05bc57e4b5f8b02160c68d4b098b02160c7c58f750a3a346c2c285830a12344a437c86f0de21bbc76f486f9f161bdc779458d80063d7c437858d0dde3d2a437c7550ec61c122c6cf4b0b1716042c285831a02341c67c94bb0a9605bc5a945218b0a161c2f485e71cb64e4c792451f90de125a25fc5a70b464ff221ec4bf087a1e42278c0e904d2504c08744958b0a161c2f485e7064b39549c98ef681db3e4400187550ec61c140768efd1e3e3c243778325092a39542788e551e1209442c085850ec6160c69c8d4314761384285931d162a3aa41c581c519420dac76844f18bd21bbc2e7841d0a3a3c0c45a8b090d2222cc3cb84ef8576185224acf1f1e121bbc2e7841d0b0a160c2c393931dee179c24a851d1e06109c98e88b51d522c2434887ef11c60d4435e449584a216042c287630b0634e46a18a3b09c2142c98e88b5162a16dc0e2838726dd124e2c085850aee) (ReplayFast.packedGroup 6 0x31407493ad279935c67af8fe71d3d353e3bc826528a2532a581c549160534ce43884c89a5b13b4a884d1f82620d3c5d04cf98aaa152c6894c85916e5202585c03d25920a3257dc3d505c9244e18283d527e616d4173487d90fa23b237ac3550519194602180671909162e18282e480bb0174732449387aa0fea02ec59f0c0e017472a84930b0a160c2c3805b096a36e426e8def1cc2396c2768ce9097f33cc22c8cdc80bb167c24a87550ec6181c2e8804100ba12d425f8e6109b639a43828afb0b1512fe20d84ed0862210c9518871097e1fbc34b8e7880bb01042e8859f1aa2106c24a85810b0a15dc2c38431108621344248845254621c43e988d311121e5c68f891319f2398427684c719d233d42238b0b00ba19440aa935b0dea076c12f87ab290133e62c28583084e4c7467c49138b0a160c09981311cc220647264651892a16042c389130ca1347e2a28151085213a267cce4d1cc639e2249c1510eaa16042c2824304961d8c2c1860719f239a42498e5b1bde36e411381fd16962d3c5a685090e0a07ea67cc59f0eaa16143b186070e0a2bec67c84d909da3982249c59f1aa239a473c87550ec6181c377870509252c5e44a933911812bee73c86ef1cc9240e42b87f88b3f167c6c882c70ba616142c18607120612d457d8da7084e4c7426e8b0d1a5e0c941a88e9495f7181c481805b0faa12d42cf8d910066174c24a841f1a5e1a5c6968e5715f61fbc3f888071a3e2c5c58685b71afd2bee3138d3315f63c92696c5850b0e4e4c6978697083e181c481805b0faa167c6c880330ba612547398d4f0fde1fc46968d769a9f189c3148d331cb534b63038903096a016c3ea80491ce60bc46a78e48864b16142c383249207240c22e4b1586ea0f0a481c59f1b2206ac163860702a2090c12881cb0eaa16042c28763155e2ab42848705156522d60938fc88d37087ca02459f8d3616e469788b52022167a45ac5850b061a5c34c8da7263a2c322cfce571a5e173c34d85b70b6a125430389030b3e016c25a87d5116a34cc6d38f25083e1fbc57dc63110823a1a2cfcd2f0b9e00f41ad859f1ae21bc416294fc8b3f395c0338d2f1206205c1ad859f055a173c1828e8708ba542c47487fb162a0bc479d49038b9e238c481835b15f5240e4718e570b9e1a6c2db8607096a2c5c4818e111ae12c5672b85cf0d3616dc3038895096a2c541448b1786a20d5c5868d7106ea49e258ac60700b61f5425a8e57058a2c5234dc69b161a38fc6b88b1706ae34ba58bc69b161a38fc6b887550ec6181c58b84b51a5e1c1c378836318f92c5e34d8b0d1fc6369c71f8d71007a0b142e9828d0ff21f4422e8b11826653fa34dd0311cae019c128876306421a6c1c382b28c4b205c3f783330c4e189234dd0311cae4dbc34d8d2f06a634bc2e78e570d32167c40b88e315f7542c22e469b9cae181c02d84b50dd21f5224ac6070bca17a42f3869b1b2240c472b849500b612d43ea8afb161a2c4458ac6e91ae12bee2f285e90bce1a6c6c88e3f15f512562f485e70d36364424a85e51cae0d3c1aa8b0d1b6a35c234dc2c70bd2179c34d8b0d092a0d446974b118696125257dcd7115f634ba34dc69b00ee179c2f482510eaa090c3b18607162205440d581cb1a5e1c143778ab29623179c2f48d2f0c0e17a42f384950bca35fa586c5850b0e34b257dc357092b179c2f4849508b9201e163828c8b3f0da41ba8ead02620cc228ed501051912562f385e91a5e147458884948a3b201c2f385e91a5e1bbc6c487630c0e1d54382851d096a05d426f8afa8a3b201c2f385e91a5e1bbc6c487630c0e1d54382851d0bca05442cf8da109b22bee2c18b150b022c5c7c08b0d15f53686128824303960ee4808936f1cad167e40385e70bd234bc377859f0b4a1af447387d11b4e04cc29048078a3a179c2f485e51b4206ac4038d911c7f404472b8db580ce38726d0c5e90bce181c6978d890a3a0d9425a4b118dde167c2d28db4900f179c2f48d2f0dde167c2d286bd11c6205c2f281ab1b22404472b8ead26de04c44034521807a056228ec5e90bce38fc6d38d710c0e2c4416284b500b61f542cf85a51d2a12546f785211a5e368447188e910e21fec14680050996147426f8f809c7f181c58884b50bd2179c6b8845d0dee167c2d284dd1a5e12546dac04127392c462f485e71ae2117437b87630c0e1d5438682510b0a090c2c1858702a206b40e68959162204cc0988da7263a34b675693931c992c46128824302a207342f385e908ba35c40d687630c0e1d5438686f70b02161458885830b3e16942c395551a5a148497d87d51a5e00dca96950a9b4f16142c38e6127263ca26d0c59f0b4a38426c8c5850b0e360c9c98d6c9b13179c2f487550ec6181c382952108b935fe25a805b0faa1d543b1834906ae35c46bf8e5706ea552a6bfc0492666006c7ad4d718b0a161c76993931ca1353e0558f5a9a3f0b1caae47d58b0a161c3ea4d17a5161eba5afc3d505cd2b4e0a08ad18092368243ccad110f22b4a568c5090a1e2b42374c1c5023a4e1a25ace3f00b636d468b8d1f1c8a2d7c00186e90ba61074459879700b636d409280030ba61ba42c085871c6212d437786730c1d34ce2c18587015a11da68fc6290c56389c7f38e069a2f37bc7134c3981563b625afc5850b061a5c34c8e2b1032))))) (q (q (q (ReplayFast.packedGroup 6 0x309c2878aba9537563c131825d1535569ea4f857493b327644ac40b9848a093405c9280a79318cc24e846ea49b159c39f521f83ce4f7a90dc26927912b2685f848324992426564921b1212122c243921ea793031c2aa93c8a7d3017c15349f98aca4fa2412c77b13f1204e409882494b7098c12c8a5aab4b09ac2cb538f8f024e3a641c7790d8e142464155a3843209e2ad0c16d26d5529e02f94a6ab3f010c046559d889601d20d9c25902a606ca73ace750101566e0a184e0ab3350dc144493d92860e6c49e4cd5807241224fcc76f19a927664fc839913b1565e905908709124752acac77f0825281e2878a06a20711f488146cf8afa1b3aac9c7790ef63342875c35121d523de3bd88f681eb03d403a5591805e00c4824479380661e4a9f3c77b27cd563e135825f04ca2a4aac6cc7f18f2152463b558b9e8a52f2a1dd43b18d953062fd844ca97b52f4a605551aa66554259fcae504b22cfaac4ca0f1412142450155878a1232c2ac2c5590aa2346aac1c25d112251640ff55818c6611caabfc0a9014e095aabec04b01b155ee0a483d7067d55e631a82e8aaef02cc12b5575884e1084270555daaba1392ab9c01305d1272e1d9850f0aaa2d6a4cec01b08a1250e4a183a11395248e49183a11235266e4ce899b0b9148b62f9861e9123097420947698afe3ff438b88908ecf0e9463e43878ed21d6c3b387610cc648b413e827f2add06661c3838503324b92ab7d56f071555c612292b8aadf09141f448bd809205fa448c891117951e6a6981d928f155a6019813f1aed559e90091d10912420aaafc50309fe066c2285533884e108c27f4e679cce54caaaec27f084e1abc2e4493b927224ec2e449af935a26bc2e449a9934e26a42e4555583220ef49b25551a50a1412267c4cf26a9163e3b9858e9b13032c6c4554d83ce089a9c7c26b271d163e2a9858eaa97122c849540f815e0ba29fdc71303b61cdc9fd8202a6af061ca0746fd91e2239437e471587664d5a37ec6b70df91b3e38a86ceaa5b032c0a98555040d54862b593e8aa271de42cb550b818e2cb2a43c33525d54e2e0ce838a97af1d4c3b087048e8f4e2c2ca47358a162f5a37ec7350e8e1bf2367c4050d9e521ca665501847614faa7fc56d09d153f60c28f34a71f15549c744f78d8e13daa7dc77d0b2d539e3be858ea9cb158c2a0549590460dcaa0fc8f3283e5252a64c50f197132960198ca4a98b49c4844907b08f641faa5dd033203a120c7dd54a78be21122a45c47b086552060198d7700ae04faa39c8bf2516060aa36c19d0711514e020828c8f3b1e743f841838be2060a9d3d3a71885514692990c508fa48ba9e6c1492799512e12e88f2a79f224441b4dab9b563f4c1a78ffea5bb4f3c2a0422ba5ba119a104c3d506cd081e1038229041106e601e828a836b06e411581b4a87f1deca07543b95ce0eb466b5435876a2b9aa13c06f05652e7e5588baf07322e7aa07c263281d4e76054939ca847192c66354138c961934673541183e20fa29fec07325c94e660379398a7d7192c3268bcea77f4d249df80dea5b3015496c52a18bd22c249508612a7cf098c47bc41311ee1bfa982c75b0ea64c129e7c1f103ce0fea9e6c3d706894eb6009801b0121392e3bc82650a1e165a560c0111c9508be1178c0b071e306a55fcac10a122afa9d3c50f0a1a3102621cac51892142c621539d841e0362102c04904094e661bd82b2a66709ac999539190724e1e41194cca653004c994537187362ada9b3c3db05d54d5e1319356845f0e541d38c02836706cc11781fea6af143c999535382820d0a9a4c22501bd4cde09e817ea6671e0498ed435272d4c162b6873ea5e31bc492f4205843e08140bf52ef828e135a641cc830b2d4b6601a92d8a5c301a4ab552d980fe4c3c46d4ad995b2165a966c0ab01b923b641088eca59348c492b847d21914a4e01a80551612345e68b807e97972dfc5e5864f17c949fe03484508313062498d527782b6003406952698262200a476c8ed0df947ce00d82e8a06310648f9407b806601ea816c0392abd367601c8d9c9e4310747904d978a1a365a80bc25b26a5325e1798c96897b175425e50158ba23a52735c03d1cd5323e1aa8c8e954b53ec5524915881a24526a3c5d71a8d39360a48e4c900f174c4034d4f8a12353a808c03926cd1bd601e86f49dd300ec77442a188120a82727c5d71c9d3ff60ef94109ff3177c2154f7185e63dc26bbc0331aed382e1608e0a8fff01043ff4fef84ba4faa7f0c27525d9240620c890091ff106447f4fc98b0649fa736c05d1cd93f061fa8f9f87fa07941f44f918ba2236a7c0c5df2ad13dc604d862b05ad3d962ed84309eb714ac23a4f458dc2522a2fac5f30bea1daa362c5f90d893cb62b48f2c9e6b1b241b84f2d899a3ca60f3853e9e4b01c42274f13848a08f41134ee58bf61142760c06d04ad3af62f482a49d333a641a8834f22113a6686f835b234d398e73191c706b643a2731c351069e447272dc2b505760adc772407b857239d403d4e4d84960924724d43d068938fe2c380f904ad253613181b29297252c4a685c8949b097413382631499290e44d8874946328c42858a42921b1e04486449981d2196c24c4e11816a14cc23a4def81560baa6dac7530eb61cfa6d3c7830e09368612f82029b1309749e64d7f84ba) (ReplayFast.packedGroup 6 0x58ee024963aacbf02b434d565d815a0372b2dc35b100d118e2bf857b08c5596626d8ddaacaf136c7b1565585f20c629d5d3ab0861594e21893ab2c9d5946a9a92d6ac9f1a5c2bd857d0989290e2bd857d0d2e156c52184c48ab715ec2bc855aac9b02b401544338af615f434b964d0865156e399855aac9b4eac26256418afa15e40d585132c82592e4388882ac93222442a44618afe15ec3148460ac8f06ac289553b8afe15f4a9d56459112144a37ac2c50de9118e04e8462ac8700fc21693ab2c8115760fe855cac8315ec2be8133098d226695288988287050c015563fa5465462b1ec057088558ee10f93ca83bb4a7c05182d903ba1e42b1cc6a3066158de0439364ac6b18a42335633805e01fab18c49b2c4552763f8949cac5f216495187fb293b22fc6bb864d1b6d3aee2f4805510863aec945949cac5b1e2c9b9481581e22052b15c40b0dae1daa8bdc0b722f5588e0399622ac53186430b85c8ac4f005c01280dcac4b0d6c1a890dcaa170324a8556238c0611427f6d01d1f763fb42ee803911824ce414756218dba1412a4dc3dd2935587ea1e8340aa1f1774a87561d963e01e454a46a78d561a9c3b5561b8bf20acab0ccaeb14f601e45da53b18e3e0fa20bcc16702f24e5276fc0f127613b6e76f8edb04ad585e3ef8837081d4c763bf826b2639585636986d10b91535613394d4ac271b1c28686feac230efc311560f877a4fd2b06c6d50e09582e133807929ab535408744f7830e143427b56098eb2369ab03c7830e7d1d2e3a5867e9efb102c1e38e5a810b0ad415d8f7c81071b542824001810a00040414e39891238e2b02cc11076230aab01c44d298258062ff876aabff4d4411355fd8f1616720afc16b02be10349ca825703c6506aafdc27b062157e69b08310abef20fc208542ba8560e2aa58c26724f5205633094ef102a0c0aa55d4d502194fb69f68110a7ff196c0ae53db80d2023a6b1c7751ac652c21e9c63708dd0c0630c861701c508a6166877f0cba08a4180822d046252aa114c811101e20bc41a83d304524f6a436cc8729de205643688149f9f3f3ca14415d8efe4ffc208415782ba00140ab55e58bee187a72cce59050d5716099813123212b761d7839715b9564e2e88ee8904b1de44124a5b84c2296aa90c7772b25539638e94e4a9fb0e84a7e490b84ea242aa36c0351ec9201e0198806a0231764808544d8e3a5482267c6d9099d4ff6370946c993f180c9fe451f8afe147a21ec41b0879100e099840299371034a264c938cde199c18b4b9b9736326c6498cc499370e5c1d88c9e99270e7c6494c91abca326c1cf83b119214e9e0ba84e89937326c1cb8cb89dcb12847724c43858a0adc8a44abf98864e9c55f4a2bab8a57dc5158cc4abef0ec41da8ae2abeb1de42c955f3857644e2518d13305764812515c3af1601255e5158a3112ad28aeaf989510a1a28aaaf9c50f0a12252aaf8c043279517ce2f985e10c3d26a62e4893b1352142c4d1506185ea0bc483055ef8c6611ba8bcd1792189024600b801f012157b60348ee4abd72f7c5e9850d155d19c62f986708fb706dc3ed840eab97019cae555e9848a14fa982c89b108d0dbe2ef804106dd45d63439304a0cb41948ba55e7ab1e56c2a73c7771b2d3d563be8f5529cd3f6e7ed82c7057245322fec5fd055d4f1e9e39594a76f142c6644c95992a0e74572467d8efa4edc33e55e597522f041cd8b98ab932ea45e083b315511cd639a8ab30a122ab239ac50f0e6956b6ad69594a9eb11f4a7a5305a60a5722ac7d58f1f61578e608890d184d57865d4890d1779577e2e98057027d57760ba81ce97372f345d5839b1735576e5ba8aa107662e02aecd5d905860adc7ef55d9a0120ae489b5167a1120bbc8b3558f85ea563aaebd02905763f6268bc02f1a2d3ec617a8fb0ab1f0ae4ac755d5975624345e45175a2ea0bbc85e55b1ab62453c15c9032ab630b1c15d8fdea78f4f1cad855d3ab5a4f6aae8cbad173a0e6c5ef55c9ab9212baad6d3c72b59555e05295569fb73f6c15d902eab9f0ae482d533b80be4ceaae6cfaf05763eea5d0c5db174157165558bcd07662eaaa0ac3b1073e300a89ad4151ff1048e019807d02460a3a803c5d324cd3f7689a9007058a0adc7ee5007ab8a401a89ac2c3058e0ae489a522f8ba617642ef922eab9717f497255c98cde0c5aae3c36509d1571615d8fd6ab871a5c992529385824a4aa23c2b9288d570634c86be9fab3fb415d8fd4ab7f1a5c35f407b80aa01eaaded003057244c2addc3b1195956e65e08bbd0a122ee29bbcb7d26ee2dd2ad5d5ab19c956de5e08bbd0a1e2aa2890c2c7057244827d8c2f11f61563e1789050a2f30bbc8bc4df79bee3ef2a23c055027d419617890648ea71d4c3b08708827f00cc09f828ca7c3015c02a9142a7830bd49f0502580c240929b8c5d905193f9631582f30136511c0684e6785e23f9254dc2f122b5279654d89e49b43399c55c4b3f9cce4dc45624a1585ea482a4ecc77d13b12796ac78b3e93b319349e049d784d6098c57948dd91ba27624a1c1db0a9636823b4c9d7143e25ac50a89e5146e1b242a78768927b177ca7a48dd927a0ecc4a1437391ba19ea17fc37310260bfaadac50f196956ce1358edd8f02165c76e9428ab631dfc33c55afa78e4f6aad6c77f0cf956ae2878aeaab53)) (q (ReplayFast.packedGroup 6 0x119e76d81cd0e1223e21ffcf8307fe3e2221ec72d07e90ffe2eb84190812102c2068bf91d1a22ec7a3862908f6547c6ef803b12020274421884d10924a943e988d308ce11945f68e2d07fe0d241a98d791d650ffe4388629056a356c1ff82a31d6630347b0869702661324adf8523087a1fbc35e81590d8e13dc39885ed11010a8e40b869902621fbc3c882a310052fb63fd840908164cac1a4835117d92fe66008bf9091211ec2428ddf1e8e3ddc603c049015a0382600cc0109122fe2600c42903ad2fe6204840b05e23e041a48bf386b60d447168beda91a3aca5f5c58528812fa6a1e83468e97032c9bc4393872623ca116c4e91eb613920a1c30b25c9044602281428217042c11681108dff1ddc41c883b11e223643a586fe972b090412781ca96e71dd40ed855126f11b6e07494f6893303a49da849886731b6c1c4838b06720f225b6c59528be14a259fc2af055a16d48f94b2985ca02bcabb4b018dae1c324cac9950ece2c024cac3a707662b3a4c8c13b2c7126363258d1c93132cfc6d0461dac4a466c1a791048c37177c2e991d4879b00e4147952501990dae1d8943486632c641d78cd6865b16ec2d9861c864716ac229429f8b6a16b430d429984fa57ea14acf45193e4ff2143c3a70d6e0d7209ad06122d60bbc84c40a18816265409a80a1052a3be401c83231c2e0a647528f1b06b60a1c5fb4299856a102c1a78299053e2fda191c29500723be409a80a1132a0ad4204840b291a3a9414c829f1e9e2fda14fc32d06460a4c14f898d1cb10a66205840d17d20c8c5f54295826a02842048dc92a56075a09acc5d1b92547c73f82f11e2902861a489951ab20ad41ff840b081a0284752829917d6300c14a8dc903ae547c0a88e7f079a0bec1b2821f1d9a3c6c59482b70bba1a6412e828903fe1fc43ee88170f5604d4198429586920a549958f14852b028475282950262385c2058299056a0d9476682b716e10a563f880391df2102c14c8991081a2fac15a8791052a2dc214cc0a11d4a265415a840d065a0dac76683651c2e075c78d803d1df222543f88299131225d6149897485330ad42068791053e0a645b640a1a9720d24143840b08122cac77f81330142093c3b2840d062a0c5c78284ad0a0630245b98c06850f102c2048b2b1dfe04cc05082b5049e1d94206828705260c5418b8f05095a140c5fa8bf316e73c542858d9c850f102c2048b2b1dfe107c15a80a100723be4099840d050e1fc43c8829f16d9265615a8409081610345ca8b731c2e075c01e8ef918ba2fb44ca8293053e2fe41a482870fe21e4409881331d4a2cac77f4bf996e6075c62e8e17081237f45fc4b73972a0ad4204840d18022fb41498b7298030ad42048c5d1b92028410f8ea507e60dac1b28ecc972b10242058c0118ba02840eb8b951d49317617a8f14972b102c20482b518ba0d9476682b717293176205840918ba3d3e1a88f1a9e1b1a3418b4ee389364b82749c5d925764042726c5e90c2538d624d847294af098c1338a569bcf064420586e127fa1dac1c583b907ca39326cdc62b0cad0afe2f4836b057e185445f928b102e0a9c0058330885f0314217458b8b0a161cb3b405d80ba16042c38d3c80bb017445a8d9a80bb379c01c858b1f32177471a8f4f00ba0a2c3fc884b1d2610c47864e938b06161c23784710f5316b4734405d8072162c02e87a91e1a17842c1858708e239a6009928e8f533f9c749809b0bba00e42c587a91cd212247ca4e69a8ea236a3d4c5870072162c02e85810f5138d67cc85dd1bce00e42c585810b0e027471a805d057239a42fc8ee31e1a11f446d884d0f7e1ea40684ee38bc24a4271ac09d083a3da401c858b05163db43f88f0d0f223b8c71a8c5100b51ea608387a89edb162c2ef94f49ed316142c3805500ae3db2798c4ed2a313ae60938318908302ac97e47a98d1a12da2c5c58b1d260bc47ca458b8b16379c17a8f948c4b0aec001458b9f325a341ad8ee31fce3d3c20e968b0bba02ac7b48eb90f52205c31283330bca3cc41e5858b1cd11ea6055835b007a17743e687f1051a3dec3d488411cd13dee2ee835b007a1fc414687cd01563b8c2da87a91cd20c149f98d9b12223dea3d4c03d1dc60ae46cd931f0f513da6055835b007a3f9c7a7841d2d1617747f183d51ed20bac17286270b6a0c147348f310fde1f343f892d7051a07d415c96889e6316142c385f1089a3cc228ec5dd0a3a56fab46ce351f2a0bd46f380ab043e0494a0256898f52366a771c13302625a2202ec003058a0b1c15d8ee31b3601747cc968b2d1a0d6ca8786ef1ef55a3671a805b0dd2379ab45c6990d2e5a2675c8fe31ed11bf63ba83a711e620e437e8836ad0f1a5c26541eb83d6053aa1bc5d3058e35dca1b8e028f3b1e74145568584ea0732b41c0e70fcd5a0636a84fea5e7097c97956778bee11320f7c1ef2ced5936021964cacff064cb3ec26d039551eea3d8736acf7241c41f927aacf317dca94567783d600aab3ac66724595086a108412ace7091c2a1540b83e2502ab38c4db1e8559be2668d1aacdb553c22156538bb6594ab35c305193d592eb25964e9a231334688565b8ff6596a231c03b08c6216c98d56698afe15ec052863108d1226623088990ab558363c4960caccf1e2cb065665815a4bf2b31c889118559867b784db1c79) (q (ReplayFast.packedGroup 6 0xbec17e81f90a3d1bb603084890d1a465a322c0610912465c0508ea909164654241918f093655ac00d807108e214cc12b859b2a811906058849f08e1026624480610132465a31fc53107a5042634686228133122403080a11d52122c8ca8483231e02647f980450c7e4a442d681088c7f01842448483231e0284754848b232a16d4084ce11024e1a3425c859b2779026624480610916465426d919b0906463c0848099231a126c2fb844d2abe1b54320409989161224030919509b6466c08491910d2e464c24480611d46026415c897522490426244806123221a5c2ea91931d46120c8c785ad1ade463427680570212026447182b9058644948bf92b70d1a14043118cf70dca2b7a030c48b0c7e1bb424580610c7e22ec3228e0921d2439c2f084d921ca43b4871869701320ae486589758bf24a4245dc6ed21d254247e246ed886e137c2f091c28c7f1914030848b0c7e173487384d921da439421f90e28c7f173426f84dd238a46f421f91b482134a8c4388443098a124428d846e813313b402b8039090640443f887f9254621c404c87b5088e110c2648d7300fe17ac09b81af0212147a21fc4ed0bce106c3778697087e002c22388552546214446988bf116618fc35c464580c2120c245864503d6437c26f91a28c8b46b426f90e083d735bc24d928f0022004caa9845080c3120c030801303d6191494785e1234a35bc8d746458916120c030801303d6191401b8151251e1bb46b791a723423a64377869705ea543a376c03717e646aa322d28f180213648cf8d6f235110fe34b85e70baa13b437784c910e621c43cb88e3258107ae45d81eb09b2106c030801306b603043f887f70fe621c446987970dda25d4099869717da191421f84c892eb4a648db46ed8baa106c2f386450dda46ca322c5d50d2e1914adf48bb83d6136403091c1237622ec7ff87578036004c97441eb8916471424585d503d625d42f091c306b603042f387f70fe6234c3cb91bd0ddb1bbc37641eb8916018424191ad016e455c1798057237a06ac60640618906122c0f585b500c21d5c26c91ad238a46f431d81ab22ae0bcc68e91a300ae30362ea8c5c8eaf07ac2da8483181a46a43ab919f1a3b3474955475780c230348d981ab237607ac24191a90c6e18cc7578eb10b5a16d402b875729d246dcab69182981b01846ac8c0d00ae2fb48e04c0d83d6120c6ac8d5b181a01826adc5ad0b6a469c947801108a2126c8d54d5980c207ac2d685b50906356494780111176469c228849b236122ee0d58133083e00dc02b84ed1176169422388590fa61edc0078155017a01f26acc061035604cc4c448bb835604cc01b805709da132445d887a9a3b00445fcc49b08a1018624581eb0b5a25d426c89991fee0184947497593323fea0f5c48b03d62fe44cc89751ff613647fb497597f225d426c91b3090646a4239849b233e015c23a8561237617540d58757236e0bd41ad8123020e329634684b892eb122c2418bf9235a46d42398975093617548de91a30356015c17a8c5d86b6030409187f9018e1f440ab4bf983d64a3c0308bf9090630348d88e35234d303617a848317da4d2c02a81ab224e46acb1891a097f304cc241805717da015c8d891c108ea11cc276851b092259b426341eb8842120c24585b30bc210d40f5802b00a22fe48d891c712ea11d42398d6f2376146c24891a7238204cc2768dd297f3108421a85b303d600ac02885e10906122c5fc80c10fe24a8c60684d9235a470cab28c00981b17848d491b708e635bc24888a3233d30068d68d6f23452fe621084350b6607ac015805117db04cc20f803706b603048168ef50fe107ae2f085cb0b5600dc241848b17da07ac8d591a9235e2fce8d8869705ea1bbc1ad950e83d70074095815108ea11cc28d81eb0922065c2298bf3237647048e391a70bce13b46f84bf386b603043f887f70fe621c446987972d0e46dc8d9919f0dde179c3764bed89b2135423a91ac93130d6c6ce4975a3623d6c8e2475783561d5a45dc7d30f6e0554063807c9103394c3fc4803a54639ea3abc5cd006e0bd46bb82c70ff232943e887b5018e020400581548ddb4a5436045ed8bc2466a233c6d72c1d10f613380c527d90ffe9ec810a85470b1ca4040858bda02142338f771f0610f46ef951f1d1a0bc41ff80a100961764151840907e60fd410f872d1c5a00f414587f5260e4ac47a380ad1db117b621e8ddf07fe4e940504467887a377c1128466887b10344018e8d013600e47c182f50eae17b43fc87bd019a041c20482a30dda17643fa9307063619cc21e86528bdb3e0c2f68f8890073e0c17a80390bb21bb43ab82a30812103445d8f4707ea0274241872d28911d5e15184091b8517b62f6932a8ddb1024206862b0c523a3445d8f468bdb0a8c204840b17e5119e151840907e50a8e1518eb3049e094c3ab82410492102c3b2836306be119a151c24f04a6090412482a306ca3b6c7c185ed05ea0bc46ef951f1d1917b63b287570e12102c0ba898885473e0c2f68ddf1c5a00f41a482b50812103499585d90fe21bb474688bb05ce0b947a38627012e10741518f888ddb0d242f68ddf26561fc440b85d905ea38b4098803d056a026c475862b1f120a8c4ba88028bdb38b4098803d069210242f68f890d3222542ee86ec8bdb547c74682f11f05) (ReplayFast.packedGroup 6 0xd4490145c788f6171a4a3c0330bb24aec14545c7891242a2279c5b10b7213cc2e389472522280c4bd8a0985724522501c2c712f5251e4bd89472bad13ce4bd8e9509e6251c1629028928f16c42dc929089e7108c80984270a0e280c81184f31412400c1dc83bb13de251ca1f8a0e9d2b108c2138507140628242108e951d460ee41dd89ef128e283c13181870ef6104c41c87d91d2e2532751ce9512f616c42dc82c7252247fa74ac2c312f528264dd8a0913de0e8c4bd4a09884e108427284e113de15145ad8a09044615b41fe4e8d843e036273fc5db1e6d39663ac874f0e1127662f893e8804f009c00c8ed88cbb19744ec4e5384d2043271ac37d056538b621184270afa15fc4a48df11431385e16395ce9c133824522877d148d38263bb8779148137f621184271be3064c2804ddf8daa54ca6e9c787121537263378423084a040c2524dc382064aa26dfc3bd28c5368613694ae9af309b4aa64d5b8776521a6acc0150026084c0f94d1d98f2143c5664cf38bfe1b84a944cd183b2155406592f2992f097c2a5874698bf155c12f93f098bb00e4020908e981b17fc36a95289803199caf64bf3875a2e2a45dc5df11752fb688b835121c92b7e36b94de91972b9c9db8cd090a70d5442948bb8082548a459d2f124b91cd6136815f0399148620680fb016a095a0d2c7352bd504b60d2812d0a41214e2ef8e9490a34ab497547b383261e7e36a85028f2b097c2a585948d6317e42614645a65e3fe22f6c39f18bd1456134951289870644a1342bf8d320d3415f44c1a68a055a17ecb7714d601e455d42fb8dc24e2a061c1b11ae502669c0951880c31224030848b232a120c8c780990b9a030c05b915505e618ac26082fb0b360bf48c6841b025212c425c84910ce6130c7f98e7b10a64a8c4289307117e22cc329860f0d62466a261c48900c20bec0948483231e030c05b915505e6130c13684ebaa1629aa17ec59b093604a425842fb80c21224241918f018602c405a801b01423aa4245919504ae0bec8c6849b1dca13ac22884fd0b6a11bc298876b0b321a3c25742fb80c212242f691250a2a3fcc241918f018602d405880a11d52095c0c09193016e455404c8ea305f61bbc8cd42fb88360b0402a802f0c560bcc2e693691c0606bc45f929f254607747b88e7b05f60bf428f45ed80c2122404c85151fe6120c8c782912c6246342e682c72c5e527473d929f0bd9145603084890906463c06180b501423aa40098127277913ae24d8f2489874eb406144c18bd2179c89296312319030e030848901863fcc04c84c1224a0b04241918f09164654322915505e62dda061c0610912122c8ca8483231e049c06184710ac212c2061c48900c2049c241918f0916465404c84c1224a19148aa809b0bd2124424d918d00be13ac3cf88a309061224030918f09164654299824523221304892918d00be106c04c864522aa18ac04d85e90b9a214445991930a0213b46798a7f0986030c3ca44eb883614ac7ad85bd09b6437401b87b31106228c42c800f0256135c275919323361bbc28a81a101251ece20d92a30f22112409584eb09ad1e7e030848909824494241918f0936463402f849f0922049c2459195013219148aa809b0126106c0508ea90f4e437401b95c50f2a214445146458b9a18eca9e8f5b231a46448c9843f2335130603084890906463cb18918d0522122c8ca86ed01320284754879f0b6a4db470884730b321a3c248849f0972041c094812704ae49bc7f980571cf6130442c88090f6e1914b1982ad05920dec8bf479f813201842448483231e58c48c682910f66202494f87f109823fcc0338127011e011430e932a8983215c2f3841b0b9a122c2448061232a120c8c7802f00ae39eca8c8491102a4abc23891550a56026c64b919109821e7a3d9c29109061224030918f0c8a4b9415793f300a200747f985ed0f661fa48aa47b380c21224241918f2c62463404c8e7b10a200bc2f3841b0b9a122c8ca809b0c561e5445986910f6622ec7a284d69177464428384c1098633ca3d9c52b23221a5c8cd45ed89061224030918f0922205495785ec8c8b018424482f9060a17b67b8915481331224030848b232a120c8c791970132437432291250bf21a3430f85ad0bda0bd444a87f1253e21c43d984751eb6146cae2968723211ece241848900c2463c00d80b725ca45543d7c2f91ee11bb631b853108e9191603084890906463c322849f0dda0464259464580c2122404c90dd09164654241918f0c8a46342f8805f0f5e12443d991550c7602dc8bd8f5b0a3657148c8919309da36fc22447e9816e18ec17447b3891201848cb868d091201843d784910c8a463402f85f10f662024222c85708891ece24480610916465404c90dd006e19148c687af0922026c241918f093a0a4416583110fd20bcc7118f7105f61eca3f4c05f0be2106c3ca885108891ece24e95c50a563ae4ae2812b0922017c2f880a11d523fcc3d984b90b1216648c986a70356135c22284eb0f77591442a47b38922017c2f88037020e1ecc0668eef0f711ece096812f1d463a9c0fc87e9105e232c61247af80c21224322918d00be17c420d809921ba00dc7518483231e4abc8aa82f3013618ac8c986ed0966041c0938ff3035601f43d787b3253e4a8c0ee87910f763dc4222812d019a)))) (q (q (ReplayFast.packedGroup 6 0x109c280824d094a09143ac8543050e10140c08dfd1bbe141c0148545082e1084077842f1c120e4c2df81f504b215d42928a45147628943ca8459114a317444780ea8a4b09640fa8425084e150c20b84210a1e28dc50f8a4103b6116432d8c5d01d61da444b83ed0fca52644e2442f8b6215b41a6802901de149421184270a0206041438ddf0a8a16542e18259080a105c210842508b231740758897107e16e41d0842e8b73292c9f18a468a4b108ca998761084a109c280824d094a09143ac85431bfa253c4a4895527c615b44ad40ef88460d34a998761084a109c280824d094a09143ac8543050e10140c08dfd1bbe141c01485450b7203bc25686bd129e252448d825b0a491af61a68423084e140407784ad005216e41438405030237f46ef85070a8a09642ca85250b87108c2138501048a1094a9987590a862812292c421084a116462e85248b2b108ca998761084a109c280824d094a2802292c1db0af6105c0758897107e1eb40748933124610ba077c029069a16e421195330ec210942138501049a129412287590a860a1c20281811bfa377c2a28417084216fc12c80ef148a28ec512845918ba03ac44788a512e21652077c181084210942878a37143e116462e81db0af60964202841701d6224c44b886b0f5a53bc07489b7062624ba075c1db115e14943a4813b2a22147c43d80eb01de003a2dfc417084210944a98959129e2524716877904be076c22c879518ba229444787ab0a4a03ac077813b0f3654422dcc5b10727108ca998761084a109c280824d094a09143ac8543050e37f46ef85450726254c49b8959129e25243bc857308b2256c38994eb107a27bc135839b08250e4e21384210726143c4b5822309c90e4e21195330ec210942138501049a129412287590a8637f46ef85070a8a29144b78a3b144a09942b986bd14962294458888f107e3ff44f589ef07d60e4a2d8c56f12c90d363a3834d1466562451a876f0a8a108421284270ade15844b38a1114521c4c0ed85b11256096c063947b0de61adc27294c506ca27022d8ca11146a12b451793e3095228621a6c747146a15141a68a2d0ade15844b38a111452242c0ed8a1908b24f8c9868a2f112e12b43f294f312550d3601487470a8a170c2d885bf084216e421389ef069a25a4272896702a205d4413894b0fbe20dc9dd897e869b27bc1358a35064215142108427138226ec51488dd069a0d4c27288f3044620f44b387e3128523765148a3511ba35949ba838f13a11d1e2a28421084e15cc2b6856709ca259c5168a2902a2097c0ed874712e31e044f7496982f64df24b0c423084a109c92184ed2469242e6e484a9094e26d4495942f145d224690b84ed242120862a29382903f5524a5846bd84ca15cca678a4a885f37644f742d988b24c32143c423084e141c4e64029885e0d240148dfd0d7900a69be822312ca10bc16c83490032088c014817f02a215144f783a70ef609742098839107a207c3f182870406209c28489bd137628f216cc42f069215140148019084a109c16c838d26fa0544111817f13de20841de896f112220f43f1938d040627aca058a3a91234e5ca258891148a292c3b6890a90430d2400c8223005205fc4f78151071a1514410896704ba585c413c425084e4e3410189e1281628a2410c9ef0a8a109421388212906258412e840f107a1f8c9c682031392502c4e9482193de151441388210fc620d49cb89bd12d2080c4b88d638eea10424dec5450e7a242c2b3896b146e080e12e81db040525a64f789bb145228f44e99483104220d49cb944b146e15bc4b447378e261dd439b49bb884a109ca05856907ed23762e185b10b7e16e44a58a29146a1c4c6b142d9885e0d242e18029137623741a182d914662b7c1fe42d98b860d24014834507aa0f2c2108425084e26f474284ed248a42dc8b982d924493a162108423084a48dc852921505b245ba4dec421084610944de85dd06ae476c83e915d2396027477482ef0c623a1442149bd89da0d5c2108425084e479c840915f239e0b6604e847d05de18c416c92e71ff123762178423084e26f474b835711b93a5e2118427237613b48d349bd885e10842128a11298a0d5c8d8907908fa466a4ddc22326f923768c084ed23051af69be802900323a5a217c421084a4df4111842f13760d8c46e86bd236241e4759919a8d7b4df4111842f13760d9446e81510b7e16e40ba85b10b86252c4b389bd06c6108421386bd20de464401c86972a1e0bd48cc4eb388fa284235ec5db1d661a5c35e932511c6001469949bd84b2151421084250a1e28b42b0856d142228a451a876f27f61bcca6248dda6fa088c21789bb02ea0d941b18ddf0846109c28389bd11ba41b4aa382f5231126f66ef8423084e141c21088dd22fd26ee014801902fe37f44e0442f885e0d8c4dd495f8dae5372217c029003210942138ef51df20d940bf895f034207144de84ed20e646a47fb85df2a8e11f402b842e937b108c21289bd23393be677a84231d6613b48c091a700821bccae14eb3884e3acc8394ef58842108c213919109da4632777d4a929a53b360629378937b41c423e89bc9d67551c17a91b89d5f0c4c0474ea584961daa751c2f521053a5e111817e9d2b177ca294a0f823a0c7a501c6d70709171ea5a85c72432120c849497ba30a) (ReplayFast.packedGroup 6 0x253e3c095a48deb174c37a494b831e58da4a4c26b14ad250e056957c927f1b446d3492f80320be4012939490fb16dcaae482f808240c2408c3b327cd119e163956886570b1caef40f1824a03c413d827d0d1a049caf340f1933e03c419589b10aa64e0c4cb432b895a269a142d495107103c6012828501e20b341944303803209fc13d82fb1346269c2e285b30b8216ec4d48509125d03c648f84ab095a09fc1f7802504f6276c4f189dd04d6198407883030526271c17d89df1dba142c284893f08ce27a2194c5c50b6617042dd899a850b009417c831507de0fc401284ad09560a14194832b132e3f3c4d0432b895a12ac1f8828105090ca601289e313ea28741d18c871022203c417883510fa103c3a093ee850b00944e189b91f9e26fa141c28505060cac194933a92831b546d34303a8524bd418149378dae369a49ac3510d32543a499c83d081d24c63c68804925f119c4d7491f804a0be418a48dd83ce15a49ef48979dbe12ac4d0487d84fe09ec93d84112852098c1c68983123e25421b6c2f9062d0a6617c9302804b0db401289f5136621f41899627112e0db4012827b136621f418989830532007c13e8017011e563a44bc36d004a09ec4d9887d0626260c346801f002e023cad8487d85320db44d9887d004a287413f827b147e196c18f8127024a260c44b826312a223740ae838d123f0e5c5cb89d491bb00941b68a3f0c9a284a44bc36d136621f40128a1d0cb60a6413d827d2b1e574a14cc36d134e009649789b3123e03dc14c8659024a049c18980251356265c3be826b28524e0cae9883b11b219fc30388dd0916267a012c9ed123e049409388971366247ca14883b11b24e0c3c0892f01ee0a6432c831310fa0b1c33f80250b8211cc50b85470aaa154c51c896d289a2922497c9b3123e03dc14c8659062626144b9897704d6574c326897c925b171413f85b30b8209ec2dd82fb125a0ee41dd8956925b09fc13d82fb0b8a16cc2e085bb172e280c4ab492b8326020a48fc31f123e25dc00f827b04fa005c34689971256022cad896272b1d24ae13d827d136619a4188824d047e265c3468977004a005c49595b103963a34ac7492b803e005c047491f863e50a441e87c927061e0413589b304f609f4334868d06220394b13891f021e24ac496491f803e005c48f89211256023c44b492d92e650744be492b80ee09ec13e8e172b62122cac7899e92534ec41f9492781d25352492c65b2b59248e0bd8226923b44dc15d920a923744c415d91fe9233098c1d7859492170bc4834489784fa1492449c2672b291b6e7f69034880309fc13d827d048a091ca15436d936621f413d827d13fa225c36d86690622039412389270b820094239836d2c4e007c00b8401132e25dc064868d011e2372200c5c1004a11cc133840112e60324a22810d130e1f043e394e510d220ec4c0845929621d0c24b4401ac4e007c00b808f0b8a16cc2e0827b0b7609f4346889286db09fc13d827d125226844f882670192164c20094450f821f1c513882d107653949d88a1b13ba15ec0ef871729621f9c1e8877b081e0db4511838d1406273a46ec27b114b385cae647cba0aa0ae47d946db912e170443e802508e6589c3e588a511ae15c446e890b12ba032436d490b90fa031c12d86db1342269432d80e908b250b246ec921123a032c36dc64d10fa42bc36d8459125227c4133891929ed1b6e43e8a1b125a1b6c4f948d78f0e158c38e873e914b1e1c2e0802508e609fc13e8931144226ac402943112da08eca7293b113ee28e44f3854f1afd1f2e43e88dd10fa229448588d7019242bc3e58a270db627ea3e5c0c910fa1dc448d89f10cb603a43e5947d12c5246ea22826712330394ae9865905311f2e32d80e908b21b6c3e589f304c227e42b2891b1281235e4948925126a196ca0088d72ba62474496826313f2159448c891b8e9e4dca485c8a510fa24844d089b10ee2531c46f883f2962265a46ec931144227dc4d58a49115f03a4a2248978626049444b48a58c9a19244d848978b6616ec093861f12f217142d985c104f616ec13e8893ab62563c4cd4891875e582a43ec1030cde0a620dac15300f206d2435c555270516e60f885b8906319b4188482b8f161c12413c04527b51f9613893b88f5b00641809346885b0964a698557106251e445681ad085913deb09887d09ed1eae18283168f3708843b7c0ad28091da632f874799e64fd2277c5e90ba613ba302c6d30c091c9e63c890d18cd1c8e023808e8d7b155c48645c380321c8c39396288b7f097c12e825b14f116e613f827d0e520fa22d8c10301f20c522cac77f1cdd009e90082f122c1008673390088033008400c92e9004d164e064810c8a871e0c38345259f6237da279c82b0fe510be3c4831a885b1dcc2c9442783b6153c3a54425a59242c491084832135108e074941c8843098caca441782a6250a202c57309cd0e4e47195be869b0ecca1f402987520ed463e402789e655d40138028850f09140e640eb8a3232f4216402993fe00a42108423084e0a1c075834d09060e4c84842878846109c143896108fa42d427690a2872713b4846434d8842108c2128427112103ae244847b01d50a1e2108423084e488c276921281df11f490940eb88461094213909d09da429a014c9ff08460d34a998761084a)) (q (ReplayFast.packedGroup 6 0x1d744d788bd003a27447a093ab1a591d76294805d09be3c7c2ef82230b02160c2ba872d1f560bd42448901108e4c1c7278d9b1ae102561a8852900ba0d240618ef31f160c8426d89ab034207144e480951bf614a402e8fab09be3c7c24489011a32210c4e98d2e812b14a402e82230eba092c02480949227016c19089af0a520174024822306921d74125809587e602541f440c3871a030c1d183ab0ec61d543848cb8818727844f3852900ba277c1ab8e791a5e276c26f8f1f0bbe010421888bb109a1edc0618daf13ba244c74f49e786960d5c76449df93be27824f1c2f31c7127861aa83571c89277e1c6876304a20a441c4834b06920d5c764948d07aa3a7c4ee852900ba137c45d8f1e93bb0bc47d549db86ae3e2a15fc6f1057d0e8601982c30a390e7e1d0839f1ae527561788d9a85b717e402292e500560be404b82da93a316142c389d093a721c469649d18bee11524e7c4ed0f42553ca8849cd939a0ea41d18ae0939b2aa41d28ba8939336bc1a88d74936b34244da8af8898300fc26049c79b2a35b46c787a189da1e824e2ce611b1e0ae40c142838b02161414181a49387071404949c18b0616144d18819134a38aa4dfc5dd06a257024dec50919f526d62858cfa857b0af47c849b39d6213b475649af9bf60d446e049ab9eea0d4475845298a5226ac2c08ce0935726bc4da85290b0626f44df89ab136e0ebc4d94995932a331457183ad18d126fe2a289c0937b26d44df83f10a52160c59b89ab0a1626f24dfc9b50a5215142c189bf13822cdc28589aa93831d743aa873e937f14a44df933318d126fe294933318260a045d549bda66626da4dac9b5135d26ee08e89b98086352c04749b58a8a092c9ef816f136926de65f8549198d26d612885810486161c7e681ca93672f3c2a48bc69363006c04749af935e14a45a349af8a52160c2a58cde935b061ca7149ab96062bf24d4c9a716ba15245ab49a78a96155c69049a586b63dd24d1c9a11c8a0d4470749a186b60d3c764486380aa015c2cf45298b0e160c294846f0b0234f443148698022352a294c52910c621a44d08f5908f23c624d0c48508fe3bf2434c5ad257d218e4318df509023d62431c48b08fe375a294c5ad0b06161c97d84711cd214a478c848b1b9914a624284871be9125e1c4838b07720d1222cc1db08b212344318869111e125c3a48528933f0b1416194ba93370d6c8754997a1920bbc8be4993808651a24c7c55312191b6664f8f44820303f408085ba832f1b640cb850093170314a52498786b6436a40fc26703b6207a4c2c7971c161a861b486a0930714349ab4981899a1402350c6150d4202024bfc25104aa01d24bec34d039525de0388ec092e7031c9614971818a500a4b7c6ab044d1d0e086874328861f024b6d3d3262125ae32d864d2ba525a6080802a92cf0ee4a31495d81aa035c1a649598eea193ca0f493b899a527c2b39570927301a4391493583b6097c5b646d989fe3d1436c8342899704cc265492d8496379a490c3df07ed245e2b0859d047a527a47bc5f90c3d225e0188e468bf717ecb00473587464e3a00cc0190e69044600c811090f30064b2641ef803207ba0bcc01902f11aae00c944e860300641804663803258520afc01902bd02e600c80b88c430064a6b45c980325362079c01901e50cde00c83368b830064a0d45bb8032528a2dcc01928d513de00c8662870f006499a40e38032038a1a6c01925010c0e00c928480570064015429780321722141cabf050221e463e41998d5614b426b40f1807a24d200fc483091244ea00bc02505f20c5400b8959003e0e5c4cb40918daa1c2200fc9590122009417c8317132e03c44ae825d081e20d44078896802f02444ac827f003e09ec00b898f069a262c1818199172e24e41d48283052e248404585b8869b256413d827f131e0bec4d1838709ee0d344d645b980f23f5a1a6c9590a1a1b1c0c3899710220b1c1a643878b8a16cc2e085bb131e259c49d428386da0092048c283004a0a4c4ac85b30b7616e41418025052625641c3828304f6024447b8fdc8b7318844c784f784fe09ec1dd8a02870f259c4c742d1857643ea141c92d004a0a4c4ac827f003e09ec00b898f13160bec4d18303172e280c0cc8939135a00a42868283052e022cade429781e20fca141c0250526263c0cc899304f609fc50189ad172e24e417d89a3122e0a5c13e89ab065a18343bb9165230e421c27b82d101360a0a181c959004a0be41c68387077a0c5c18a8997135a03c43bd83f312ba10442dc825d107a269445684ad134e0c0c2a595f4925b009417c952e91ef256413d827f004a0a4c4c782fb1346259c49c818705f20e341dd8317062a265c4d6892d04c60d3436382c111ed259e13f827b07722e5a4b2c2f105ea41424acc95912c7009417c8f0c925b12b4496481b82621a6440d4199804a0be413f827b0b7609f40cc4961a2460bbc82e4387804a0be418a802505f20e1c078831692b744847ea43878032009417c83170b8a09fc2d9827b07820f241f983fd0dae0e1c1c582510541256601282f9062a049413d827d2bce009417c95068fb7098c3ed419987060664122875907d1255e17d83c692ab415415d908692a70924752487d8b5e21f216cc54d05b1118e23e8462857b0af475d49518e3a49323ebc0410fad) (q (ReplayFast.packedGroup 6 0x2b4c36680331e063774009928300b6210c42686a925161fec73089c505720be496d8afb1d15003e25a845d0186003c12a812b027213b4294805d0b0a160c3d081370446268c070828300ae12fc22142839b5e0d6c6b441398a5201740018f311b5e35f41ad84df1ad104de007845d0f42095425a80c30256092c04a83490a52017409b875d09be3aa43548e54826f003c22e87a104aa12d4061812b09da268c09b813881c3092c2c1858701c20d6c7008e2705061aa2070c5830b0e03847af8283803611c209ccf1f06b6386a09bc5e1049616145778b4b251e054c00886a91c0104ae21484e500824a0c42188710f4213b41258095069214a402e815104461d7407086970992002c0958447117a125400181371aea1aa44e3413789da0104941884310e21a5c264800b088e12540018139098a212444488d30f42177c1258095069204dc0d782a50d52355416786e505050b3e22385ef0bd614a42bb82ce854b111c2f785eb0a5215dc6a88db9054a0b3e28886b90e261dcc64242a58b02161437294b7091239ca09bc4ed0b0216145878a9726b61bac64b40e1849602547648daf1cf23cc43548002801f030c25a92a31086003ca8a80e0801f2154444929b10b21f4c22e84ed0836030c25a85290b0216142c389a3026e39146d78133035600c40aa8057001e13242638b0f160a4d6c22f869f0ef224d209bc24b06920d6c2ee86971ad204dc4458e00826f015c01988590ff61e9442b841b0be20ae43f582a50516189c17c82cf16be381a070c8590ff61e9442b841b049602541a4852900ba0544111875d09be3c7c6be8ea90bba1a5c019805715a6373402d86a91caa17c415c87eb054a0a2c31382f9059e2d7c74140c388ba12d412a8325026e094412181cb0a52017426f81a104960d240618f1f1afa3c0c019805709da1a5c070935b1106223494f92a310e21edc3d08447099235cc72a85e5001a0a041ba82af291a0be418283cb05a63a0a070c24b06921b941ae88590f6e0b6c070435d8dca092c1a487a101c32c5472a40c384a2090c0e581510342025406180410bbe10c44218849254622240708f7506ba36bc2768f3126b6207402b85130ef223bc22385ef0df503862ef804104a2090c0e584311092222442192a30342092c1a480e11b1e271c9ad83750dca0f0a070c5df008210c44248889109a1edc421929f02e614a402e822302a20684125834910de35cc1638281000613bc9ad8e6106ea1aa4a469363003636a41e582f901c23a2c9ae8ddc89df092c1a486e50d661bac2778b151cc113be4248889108621c40d0858509da132426285130272325c597413784a2090c25a81cb0a52017426f83250872068422e8255012a15dc7648d551d62272475489b30d2e00cc02b946d1086213442492a310e21edc444844708861324262807d26b6144c2f585ef01d204dc09c82690dd6147c291932c864b094412184b5039614a402e84df0342117404a84ef064a2724754886f161913be78f8daf10de34ba192c2510486072c0b9852900ba137c0d087d51afa3bdc19282db0f6e231c2c584ee8fab17741258041086221143cb87d511f621bc2cf800313a21aa472b48fb9b22360c4e884ef80061bbc27747d5808210c442687b710864a7c0a888fb0faa35846c1858b00b51f56028804110de02042cf87d50502000c47e858b12fd23f612583490b0a161c9c98375291a4d8c1e583d505f24d7474348fb803614a4070805c8c4b3d046fd89d100b5117625a88fb1c6218940d08d950a52017426f8f0911fa1174437c03310de4a0a47ec52900ba137c7848d950066025475a824b0692160c2c392831086213494f87b71ae60b6c16382811cca000c1ba86a9291a49e49b1801b07aa16f417c8e8f08ee23047a54625812a3ad447d8e31028214a402e8223096a365412583490eba22f426f8de31e12016c3548e6505721d347c344b591fa189412a89a109ca542425a49a184aa092c04a83490a5201741118045038a05fc36684df02563b247588ea90d2e177402093ab099123f612a824b012a0d24294805d0b0a161c47e8223008a0714366875d1d6a113c4d948fd8c4a38c42c389c1096a13b49708e208c4b09540a886252a121392312c8fb0eaa16042c287630e0a1894adc48fb86b63e2a312c7550ec61c144d0824b0692189458a8e6c90df4c3c16d474d85ea122449e42db8066015415c808084ab14a402e84bb09b62702125c0c31dda030c779835b1c2a14a402e83490ec60254750825104960e24a4683cb0446090c26f8ed10b06161440c8ed71ca221bc73e85dd0e9a1a5c2c382f1212a371c0248ad32796074476a92e11e4217c4769424b81861d344378e7d0a520174779835b1c2a025475081410bba09fc1a4825504a21d54121824b0ec623ec1e587091db60a0c77684df03a218ac768806705b60104973843091f714a402e822307e521be0618ef306b6385404a8ea1069209443b183d5291a3fa41c485bd11f51d3643780c31de6160c294805d0b020d6c3a68e1490df030c77980030b9e12542c18585012a3a8440c8ed70d2e107c2c3872d1dda0d6c02d8dc710de4bec35c8ed511fa238a489c02305d5025604a81510642268a04ac32113460254489475d802251fa04ac52900ba088c26d832106920d444d58f8b012a137c78f85df0082) (ReplayFast.packedGroup 6 0x32b2371ca4505a6318c1ed929d0b0a1b8a631c2e70b7216f40c986e297d72fac5d48bbd10421cfa5fbca45255e2fdc5fd8c6318ca01340e74c65a51e05d42d68b5f06cd2fee7ee8e5b17f5318e6488c5da98a2ed25fbca4511f22fdc7ee8f7d17f70f141574bf7a55e56dc5f694c517ee004c17283ed1786193c9004bf780a64a3a5f6caab17922f3438a8baa97d732445f4cba9176a2f0c4c78bbc833306642724b89855200aa4cec2e705ca16d44ce4b6d966a155463c4b6995ca56d46694b5d95f22b8454a8b7315e12d5e656933319c12cde126823f03992cbe11f824d01fe07440e68045011d2ca60599366962b0d941024b1187aa0d042de8dee89fb13f41694b0daae64a3a582c63d052d2c0e97183f8954b0ff455283f88a47148c30f4afb815a12922c2c58509c92bbe1ed929d0dc52b7e19a83f882d305a40154ad38cc61c1229ac3df0a6a3562552c35f07d1291631c8a44952f05144d04a578e525042312c043273a18924f8c01b13e1292e12b8a4986fe0b4a523c01101b929161ee82e69483254423a485190a24b4a378d0bb0de242fa51fc00308a528f603782ac947709bc113438b8eb20f641c54a1f8e76287a51cc5bb039528de1c4838b06be0f2251ac2131211150e36b83bb0a8528ce3c18576945f546c45e4a2d8772501a4e5cb2717662ad45f38be113962f3a514c3c50565289e1be82d2832f1f3c0cb44598a9e1162512cbeb0dba0a5a511c26514a128861758a038b6a280a4fcc9f91fa206b481548b3a98622ca50fc73d05a5287684186ef210d286e881910e94334104826847b2089285e2fd845094270be4012840d05ba0f6c1a68256942318dc1694a0584124d82501c5bd0dc527c6011819e89df13bc10b820d13e128061ed83f28187030c65a486f80e221ba4ffc0cb019229724fec0c5167927ee3008e3493f306c40d49114866f1b840ce8587066d27de10d821104ad27d61aa951693e7012c96649f1833e095a4f7c26d25390cce3318332831317440c449ed838e06fc2c349eb838e27a60df825693cf01542f48f9a93c3161c06e49df8d56095a4eec121022a095a4edc5d30bb243124e9c26f03ca089a071c0e30e7d27461a69312845f08bc5fb8bfb073631f24e4cd1d18f907be0f7853e938f522447749c5806e1f443de92768f9b04cc58884ed1a661f323f6c5dd007a1fb24e1c9c321ea136487c49c389be13748fa48cf913e233a4e0c5d90bba447a4d9c3030a0126be34b950c9357592428849a9911214424d2c2f50c523a4a115c629045502c605a80b10a51268e2858aa89343147c1a1492387ea248c1fc44778a7211da4c9c99321460bbc8b6499385e20bd4831497f8d0a48b223bc63708ed25de09889888b8710242e182d28273027409c4681a55a1a0440c4935859e138a497c3df04ad23f65f6835b069e470247dc1270e4523be6158c230a12309a463c5570a922d3245ac1ed03d200aa445cbfd18ce31dc6298c6527aa31e2437c4fd28cd205602481bb0382161c40a80db04161252431c40b0322095a42bc3bd15bd05c613784c482c305840b8892e909f09cc07b82568e4b11ac3929673094920be1dc95a0903b0f549564815923e161c02485c101b51f563c385630b391eb613a87a7832607323d2c92f06211dae18287e880df01bc0358256829b05343578dba8ec7015c16481a9006202023aac68d26291bee1f082568d9b177c68f46b58bb64e7a359c35324d11aa605982568d4f1a7c6148c1f0c9230b2351c35b2a8d1a7ea098ce30c9e342a2f5c2570d5617aa313c391171231f41cd8b8a8007000c4bb46258006264a2fdc0030bf517d600187ac8bdf000cb0f45eb80064cda290c0030a4117960018da08033000c00c45b980062ca22cfc00317d1162e0018e4882bf000c0af4587800655fa2c2c0030d4d160e00196028b03000c9de4577800658aa294c0030f4d148e00185f48543000c150451f800650f2277c0032959131600194ae828f000c0a344bf800616e225ac00319351256001933e88bf000c631445d8006213a1e2c00326d90e1e0018aa486bb000c998433380060e1a192c00325690b6e00192b2827b000c09e42d380061daa12bc00304ad0b3e00186a725dd0a960228d568507000c105933684ab000c4bb845083ef2da44d4412f825e07dc0ad42518ba210c2125c11f1f85090e09389c2827f0a4c40a4139a65600e4a9b4003916a000a09bc3bf2765016e2db85af0c3d000e02d8002801f1fcc3cb8db6800736542c085870006003c2c08587092a218c16388070ba604fc3f981070f2e3e94309412b8d460cca070c1db192d0256019943880b71d543b1805b0e0a0252061ccb10a162b8204ac00f04a216042c28243297a072c0ba805d98ea31e42848c7c80b716042c3954080075504001400f80b6003c02e858b1c420d6c7a0405d818611743aa85810b0a1d8c38294bc80b712d422e800f01860d24294805d09be088c3ae805b1b5e35f447d85dd00821ad202dc00f01860d24294805d09be088c3ae824b012a016c4e88ead1dee2b4c3548dd11cae0ae43a68f3a80b7003c06183490a52017426f82230eba054412582510eaa1d8c001870500b6167c14883c506d20e2c7058ad3251637344178624801f030c25a8255049602541a4852900ba003c75889c1134a363c111875d09be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc4256805d0652045c1e08127024a4c441c681bd0625045e20586d70bea369a042c05d065205fc04283f90812045c1fe83bf1a8609cc1c684ad052753b447781d6822f09cc08b808917ee27a2042c4ad0109075e31e8c268143083c4ee408582fe09cc172808503260284a76811902da13141fa40a1832607d4139805d0652041c08e8117010e02240e286cf17ce25bc3b283490a06136426880a103ae188401d8097019a1ef43fc8d5c810b05fc139805d065223bc04286cf024a046414983f5078606442624293871a0d949a882928d9f09cc08b85c913d10b960bf838d00ba0ca41df83f505ca4c440b7895d062727c478942e78bf628fa172c273022e06fc262417f862605fc1e483c706ca0d7c17284ad02321a1c094868f05ce2e142ba840b0d9e24d251acc2d18222cb45b98c2485cb05fc1e4835f06ca0f1c1c6826f08160c4c02e84ad0d9e049408c86870d1e0a4c10981e712690a4e4f8822682ff0b9414981290d0e046402e832907f2198420483fd0776350c3c483130e0a58343ac817f03e2334c49a417f87f21024552817f04ad274e4e983f485271a3409284ad09561e24189805d071e58341c683c1185a0d941f582932bc615142a485531476079c61842e580ba0b946a1838d095a13a44f8c5452bc51b6697b8a348c7b4ccc60842e584de0c4c02e84ab024a0464343868d2c1a1e2438283290eb21d9436b83c106ca0fac2f182e515a618f497b8257044e27c42b484708cc31e2434287010b850a4e5fa8c3d0cc20a4a367c6d905f50a4e6258c1717ea2df46208c09181e1dd414986ce97272af4617850b18652bde5c98ae107622bda68ccbc3177a155c58f4b238a8e15545914cd3895a15d2662c2c72409325e6c287b0945b2abc5d68399173914be27484e5042614bc2ba433587fa0fe419a8a2c98e7153c2a58ce097b32f642a78b2495d333746398ce4805300a464b83a307562ba264bcc9718f932f689682bb23a9326e16282b722a1325e1da83b1159531de33495ca98e714246704c6f8cc6170a630c40904ad17b61c885ec828f04f40a384e4831301042f4818898a70bc417a906883130aec0c449e78582279a5fbc0870b9222d645a83f897cf0fd41fe83c9037e17925ccc5df05724b625c9c3b5075e32e25c2c3fd07f20d7c52b4b0d8a16337256bc34d005604f40e64a49947a0b0c292488b99ca56ec5da46e3858640aa0c0c2f523ad0176346805d07ce06022dccba926662ef21f3c789071f1b5c3824181824a060217fcba92b662ef20c0c05d0f1212b42dc81810626049c346852505fe1c1436982af2bce2ed45d48bbd121a263c2a2937f17850bfe1618b8d17520e3c5cc42e38f121c143b286e2830316e402e84ad0956049c3468313023204a43c482cb15ae0f9c1e0838d255e1c14b0686c30eca1b44369844d055e0b8c52481cb03020a046298c6118e60a4c33082fe85c71d9413e85e3052e222c1ed82e304ae0d340de804e91170fd41f9944d0502222a56bcba9177a2edc7e78b84949309f40de813d009a095c03a80b3005516e62dc868d024e0c4c02e84ad0e160efc83287890e0a58343698a45055e579a2dcc68d00ba1e24a8184ad00ba0c4c093868d02521e2438583bf071a1c14b0686d3055e0b941f58aef2b620bd445242e585ca27c42dc4a45977a2aa42858bb893972f84ad98bb28dc71e24382960d148905fe4f882e90b5a4a3c0088015033d01f620483d506ba0d9a02ec127024a041c25584ad0626046434686870d1e04a403e817f0dc6272c43183b920ca2924b118f452b720a0402e4a49abce24b4adc49cba0ca562cadb96232bcd1b8e37189ca948b1d642c149cba0ca0a54a5e417f82fe0b9e173840b148a0f6c52547a985f6588c7a246fba97a562cb1182fa85cf102c17385b90c7229220bfc17f0dc74d34431417fa55e1b8c58687a913961beca5e8beb1456267c0bf46fb88161bea0bfc40b17d605fc55189f915ae0afa551cb9315452b5e17a8ad697272a9c1d38ab2857f0bd47dc417f8f522c3421b813d009a172c2d6817f05d2006c1ea83ef25ca2e4c327914b24ba497c15f91be97272e4c55a83ad17cd272e1a49487297a11345f58a2b07d62674327899f07da272a4ced02b24ba0cac91e46e3a55e102c371899d0df7067437d92ea933b52f42e38a2b17d51b8e957899d05ce0b94ac585b500364b947ee85c717d901f6094868d024e0c4c09284ad020e1b8c5fb83c7078601f40ba8c6f2bce31da637c2af18de0ab203ec1350a4a00d491783c703420f0c64b95e7055a014479e807c992f0d9463bd4ed18c756e48324bfb979256cc5d54bf7824e049451e839117ee17b63138c7d076217b25fbca3d2bba23e251ed16705ea0bc482f46e382521a3c34681270626049425686e307860f9c3138bf7147a56e45f54bf78c4e0f0cadb8beb9d464802371c1290d1e1a1c3468119024e0c4c09284ad09561b8a577cba9176a2ef49c78b1e947b04a409392ec87cf3f7472d8bfb079e0f9c51e46e3a55e2fdc1e386e317d62c3457784090f530b9c3d482e495df291457782d2961b16ac2da8b0c95df2bbc6314beb8b7a16bc58646e3878e0d945228beb172a0d9452282d30dc616d436e82e707da0fac64283c518ee56c2642cce119ce2d1c2ab8c6498ef193c2e38d0d137a3422632cce12706) (ReplayFast.packedGroup 6 0x181c5de8a45177e1b54a6f8bc313922ea26fad00923c6475c90780571cfd287650e908a9bbf0b0c8144dcd85be0c5263fc3092af131ee3248b789817433415c8fc686e70dcc99e4bf3a4fa509c04149c9a72e20ec46c8b1092f727245bb89c912f62ff24e6c68d0b5125ee4e4897b15760ea44f849c9939a00a44e68dcd139a0a044e480291bbd2d6e9bd80790a1e2a0a566c31f062a03dca4d8310939b27345f9897b0a8a2b345de8b5b17512b3602990032b7a134414085f9159a187c03c805d14e12fce4bd854517e629145548bbd0daa0994a6f8bc30e161c2430387891752302c5df4bf392f61514385860705022b345f98c790daa099438487890f06319c63d8c7f1817192c9e387491815379e969927d09fe140430094269bc70be418a4dd7907e1052588c64b0cf525ee4bd8b111b9a375c6efc05309a24e24ade4dd792f62c446e68313050227226e6d5b724064804adb8b7705ea420c092820521ee0d6c5c64b11805225ee4e68dcd2406400c8fe870b00a61d4c72c960724021ccc6eb805d0f12247c17e87090aee0bc417a866322c2420c31d8b1125ba25ecac64dd780a6187c2fc95bd17ca2f8498e8bb29b9b273472c96071b9a379c6ef8de314e22b3463f80791bad379e17e900b200a40243998c2c9bc70a046efca450daa37761a287089b9b3964b0389cd00ba37345fe8bf318fe31ec32592072b1a3cb41fe4dcd9cb2581c4e68dcd010a0ff47968c27184a30b42a495e29baf402c8028733201137364e682811b9937462f095e49b9b2ddc02e8e592c0e29145de8bc3177e192c90385491a323cb45dd4dc9972256cc5c543458f120c7a0a2c14506892fde346831e97974fac5e54b6997ee2da26e3c68d0e15370623784e50a5613a2206c53709c50c5e2068315862e0c526dcd0bb05ea49726d7ccb90c1a32da6bfcd7f08a5368665d8cb50a9232ca144c2bb0511365615d91529b2317749334d8f8b6a4dbc4184d8585022eb218bc05d062d360e1bb83d704ad35fe9a185fa9afb066416942f781960bda10ec21d0426095a297c4e90ae60c2c297821d04ad35d629b84e09ae709fc3554c2f8432083c12b4145828a30ba63ac27b06f617aa580c78b160131a61e483c10f160e3a567c1e70ad228ea50dcb77185618346144a199432286c241848922010e8e1d18ace98c328442374c4197164ccc5c84bf398f22b342858c74959f2b3c1d78c6896af2c345ab4ac989ca13a4116852b1fd505260a4814518c20d02551ca1108e918ce319863706ba0a7a1d1c3a907462b8a508c6331421273656489cd1882319a014c02915462fcc3b3c3b30ecd2fce5f98bb09ae328cc1e04d6d8aee28a2586cb0d19c135a62bb83c09acb308c55d850d185535860208d609a97414c0309128803f44fc00f9056980715545aa4ba38e92509236fc66329bd10b624d955324fd0e765548bbd163e2f0c2168ba285cb0e74172436b8dbe4fca198c3311562352c5d7433186d60cc245ac5b50b5a187a1cec8b518060e7455c4adf95be0d9a6b0c039007a41026acc75b22ea2a926abc7590e9e1c126aacc35157a304c38a8c32800f4cbc0034d51976a33943068ce29a970ecc5f14af795ee57224c1c77b13052a5e27484e50ac2135a2c6c775124d10c62e8858d0861170e3c485c2812b0b1c04a43a186ae0e824d6c50b1359260e1d98982892f064424b49598a9a2562048c3bf0121057e136815e93c7093c54b412f806e04ba4eac5d913a9269e2aa89a690fb00ec4f147258b7a21f2335c66b0e49213e206884e905f0644417417f852205fa21fc5cf087d34f617a8e929a6709b4aff4d2f85824a82696cc332666304a1dac3b52bb513de02e891f09ed347e1b38b2b09c9347627284e90ad2135a4d8c0131361334e0ec949898830ebc56649919e1e51744c84c3d80364b92564c9cd17192836564925e940f14ac40c4945941a281c4a24333aa0a0cca617c14904ad303e80084892011302e3ba9420981351641034b05a4b248ec151902689ef13dc5824139890604e25fbd4c915c12fd61328ae28b1f154c2c74be797ce3edc23d8fbc97cf122423e901e83330664274458f8ee64e842c74b0d961a2baa58dcc2b18220e6c6024ac58dc2522255bc9992005289651282d294130c041ae46fd84c61bf24f4c4c304e601bc42792e493bb02d423840d781aa035c015495d983a154c60943d987b20d7c2c5417187fa05c41fa49299e8a021245ac3af072e2ada367c3a3076231f20bbd333189105960b28177005517d6aeb82c7141112b661995b31825021655d8c270a16308a02ec05d16ee1b3c3468129024e12b4042805d0e161bec2fa819126c917d62fa81d68df74bb447746cf8d1a12b4042805d16ee1c2c1da863d8626075a310c92907f917d6a0a8c1b072e302a268d1ff058e400a1dac3b518360ebc56243b587620ed455c44ab96fa2de49bb85530aaa2e0c1f88b1a878b1aac45a4399a116122c9044313ab5230aa172cb7515420e645b842b585860adc7ec429385220abc0bfc2b5078902160bf80850f0a017425682e504e6049c14983f30e3e0e344f8873e85270e341b283bf05250b962568085071a0174255868d05ca0f241e3835f0df6075a172c38d1b4e27c49bf417f810a0fc40bf83c907860174194840b0d9e064413781cb02320834431417f810a)) (q (ReplayFast.packedGroup 6 0xe46575899f15510e26a6290ab00fa2ed219ac0210537049418f878d277d0906b11838883373f741828a4882fb56e42dc402180425064120870b0536066c010831f26ca06440c9817d16fa2e045bf8b7516e22dec1cd8509263905f6010829b063e4d940c881cf066a04940be4335862a008414d831f04e6073c15a84d08667284c1f9432d82ea05cc50983fa853700840e7816f04821c2c14d84b10cce008415a819b062a0c445bb8021039e12c4333832d03360e4432f927d1bce4bac370833502ea0a84956429b84821c2c0108315060a0be419682410336073c1708b9716ee0cccadc829a8667008415a84b1062a0c140c9959d039e017448f833289ef21bc2524391a0ca28f4adc8f4519210a6e5f583912ba20a6cad98bd5176112c602e84b0865b00840e7816f155909065fb8021065a55544a5961b04821a343e5424f824a2fda120c021269a09045fb8273049e0d8c1968753056a252c0e7827d2a82129405b85ba849f1a34010819326ca0c7a120c241049e0742267c7590da213da196c021039e181c0cd868d063e4d940c88193065a04940be8b7d17022dd45b88b7b04d60e6c641432d80421a3418f894b062a0cb40e7833382ea05bc2dd82dd07e50ad611f93a88337066c38583328337008418b934d033600840e78333095605bc15a44ab895601743e542b580420c5418382b504e6073caee84ce89570c5418f8b2f095513460ba84cf87e605cc50942b5862a0c2401081cf0666005c18f86190c2e05d415a44ab8d0a0c421b1c5f7147d0cce08484d1062a0ccc1868021039e12ac0c8927526ca0c7c1b188ef25d61b8426781751fd20a841fe43ab8d9e32e41d58c668957042426883330042073c0a8927d02de0d8c37d88ef138e08f41398de713021d6418f8c2b165a309c6088a6b09b6309497188250a96207a1b1c021039e0c54199816f060a0d8c0928a4886c70c54199830501be2922199c1091fb90b861b18da880fb01f47d9419b8bf2066a15ac3f307fa0b7c199417d82fa28f20cdc9e917ed05f60ba85ec82d30b84188407d858e421a010c07d0e1605a40be807d00420ed40cd42098cde370c08195f88337286c8ff417d80fa1c2c0b4805d00420ed417e900282d301f43858021062501f603e860700420ca43468623116a05a42f0861f0dbe17e415a8b7d15422dfc5c182650efa165c45588d918f619ea0b4c68d0c46008403e897b194a04943a9819b02fa05a20cdc021095625ea0b4c62315422b0c55e956705ca05a472c8a3282fb0d240be83af182105f6ab38f8123a105a63718649158e0ebc60e407d804225ec194807d0bc20214189897f0daa537c3848789116a187c2fc85f72c421f84b408245047a066c0b484dd09b20824491407d8d1a0c5c010897b0212021436a94df063e0c54092807d0bf22fcc6f38929033a58c460f89092b4e136c297407d8daa0c7c18a80f70ea60ca49fe8311140a01f40be9551016e49aa03ec7531cb201f468f4a05863e281409285f70c3e35bc515d4c5183d28169fe82e4866314cc6ba4169815637bc0b4820880430cc43858a590bc20cc4515802112f62c448328753116a187c9cd85f7095e10dc50284a496234e9452c42b5856a56f252cca59173e0084588906494b325ec0108a2b16220d245ad4389a7fa113479285ff071126a606580c914b10cc65d78a2b004225ec1a48b1120ca2fac5cf8331062a0be44d4829a97ab0bd4378429ba4ba40ac8a5880705362c225d7ca2b0c452d6e18f810716b640ac8a592290bbe511a5adc2f50bb23ee4a23905896230494515831e866f19bc19b4a2b9b8e28aa14ac45300360a52556c05d01bd291e2989342945700845158b9f148e4192268c4d1058a377a523ca2b173e0c54185866900ba00844bd802711f2568c06f820f043e12d41b34a2b80421a342fa8bc115522ef438a8ba8866f040c188429580ba291c22941df950603145a74021955a52f45568021175e077c182829513f1077e52495b68043077c0108a2b1bce13740ef80211456379c025831700ba247c4bd8b11052a0aa4ad18336962325ec0ef805d06ce2cac1f580de945701744bd93fd01be05ec1b383eb269228aa010cbaf062e077c02e891f12f62f540248021052a0aa419b821504f100865d78de717aa136c5888aad03be01744bd95b7099a05ec56082b30b6a23e40108cc516b62bc454a854b15e52f560ef805d269213a25d7cb11155a3f74adb4ba7ab5633825cfc30506292cfe03c8a8a804300846f780ab0d360822588c68d03bd2ab66e381de94572cac27149f9860a2cfa4e4c01b03e601ba4d4c64d1455077e33c81de8f971d4c3f041df83be1f2c52487ab2bb20adc16182f51f5d1f2e33c81df147a1eacaec81df05ea1f2a4d1c21f26bd2416991890c91bf508c661413d83e6000a08ac115024204f23f0c31f062a046418846c190921bbc4d446bb824a4d220b4c04902d119e6092831e8b43482c1639008882b1dc432580cb0ab2081c3f087e311b22414a388678873b1b042d086ba83bf56dc385897b13922ef40ef860713460e7455686d529be2ad458888df1bae2a9a1cec97b13922ef40ef8a450daa537c5e1864b13f22b6c0bd8d5b25d60c841ce41df9562142c5ea86d529be2f945cf8baf1ab651dc9758415174e32ac5ed8321106a077c96849c98e16) (q (ReplayFast.packedGroup 6 0x2f243248be094731a1c19f4a3797164e0c5c84a2b85e241aa512c9490c322b92237c40b18c211c4237837d02d1101e130840692bb4ccc4ae4a239fb6229424595b093c300ec7d649b7a01e40342418fb4832f3d140cb49a181be086c4f04923936e154c491461984d2288a06cc91f0056186406c433f867e268250aca5706f21ff2505ca4d152528163fd8d3893ff332c2a68cc0924726dc2a38cce83ef248c0fb8b5916d615345b249fda1760b1c7dc497b92f631f24f4d0cf05723f2a0b0c23f049a05840e649c795ba3252040c7b5001602024d3c5d32b32185230cc6ab029d0a0e30c89c68493092414142ed95820bb2491c9a712450a262e9828887b31d3c1ec413985ea04e220ac569082905a607d8168861f18d41874477816a11da4edc5451211272648f805d1415271e3c48c6e8db3083c36c428384760a0a40dc35310350f663ad83d891670e3445949a998fe0b4a4cfc0c716f10b9e17382d28eff1dfc213430f861e503a401c80310851b0e3a886c2931748248fe86ef240925ee59983b31521248eac2892284a708fc1294969802611d24b1cb4f1696142c54a495f80ce1c8a156d27d1b860ab2490cdbb0b6e38720a5c14b00550cfe204833e90f301a477243f787ee102449042ed923e0bb443c492184ae2484169494b89c2244c26b49239a4e153c6a24913ab3613a2485d17b094923e63a4867c917b097c2cb482584ea28e21d5c78b15a5045645e8115075517f62a3855516990f961bb837907ca254c12b42ad993e0ab42fe806b0949207e07e89688f9b14245e247cb96462f6205cc0b903951d960de82568e1b0984a734709a0320ae48a246fb8bd21e721f2c25707ca051237cc7b325a60f0a371c7510dc514f60f3853c8dc71d643b08a248dbf49e41a1818d0395101e20396828d9f031c08546c38eb21d843b28a24829305241a146a9866e49f46e1447d82de4daa1f1c47d0912494a173c63907c6244c2cf4253848e094c173468598262434619466f963a031c530413d9afe006c00e813c8c4f1bcc37b90c68c3f09a44c541df8a5e4e0c0ef4617862a1a1c188460b8ef22b643bc86f88bf3193c35f42558006095c12a80fd005502be05786a88b43161ca02458b8282162a298c4eb21550cb602e832c89d727fc275452f93fa29d227ccc1d2666312a279ccc72666349a267c6d3099d03164d48b21018a299226ac0a715f513465348a6f0766293a0bcc23f02f2089a1c4c38909a2121c244920689a34224242908489571c7c1f9441589aa3ca21dbcb752b662df21daca9b23ad0eae17688bc87372f245d58b21178e152c48643918b0e036a1c4d1d723a6122c83d432997822aa42868bb885cb176495d828e833745fc1a891d882db0ec4683416b87562ea45c683a7178101f634b87cc804305b4385816b16ee008403e8277033605b47ee82e5039e074426185ab086d0b960b6802100fa09dc02e816b076a1684a1886a680fb05ac010831f0f1a2ddc010819b00fa073c142c27509be167203ec16d02d600841da880501be2cb460f8a6b018e01f2117c01d1391066e0b6870b03360ad49a6802104ea218c0b58b1b045e0c7c0b6816b0651066e117816d02d6008418f83890f162c04386812505ca1b0c36a8c1f0336565c5bb8c291576304460282c124a20a14210438982da08bc18f816b076a0ca60928c1f1436565a17ec4cd09f23182117c16d0e1600840b582fd039e09d415a934d10c60ca40ba822e865300840b5816d05fa073c13a82b5269a218c3c6859d1fc20e2418a82f900ba19cc0cd8b77185629ac6088c1f180a308c3bd82672b2e104c3058d2f27210bf6010816d00ba05ac17e832916020b940cd832da9b6037a194c16b00ba008417e878d076a4efc0cdcfb3181e307a0b6c16b00420ca4084816d0bc21a340cd416d804204243c5816b062a1a3445a831f0ea609dc2548119278a04940b68a2b07224d34431894b2c3612ac0e7802129b60cb21c8c95f05c905b63c58317255e11cc23787e1003614c46b6416b82d605b43854389824a3f0a0b6c16d0042374c0b681cf02d60084b1682230d1a0ad49a6827510c607440c7961b02a2181c34f95d9176a2efc58f841517850cd61db84f3051905b6010816b02da17843468963033722d433194dc82db0084346829b02da00840b594dd0dae2b6c18b802102d61e2ca6e86d51cb2160c18f8277020e28f43d5819b28621a7a0cdd5d91be905ae010833503360ad413a934d10c6073c0b58a3d149205d4313416b8042066c15a81cf062a05ac196416d8952129c18f416b84ea15c40b5816d070b284c1fa432d84ea374c196419b82120cd4010819b1492149451e906503622acc37b9179155619343278ab1156a01742b889a91215066e0cd833515ee2faa0cdc109066a00841c48315063e1eac17c819b020e09dc2549431255e2f2c1c884d1005223e41cd93c50ea228dc1c2824507aa248a1cdc56f07351346844920b226e402402a8d1716110e4657b839087f72f0c9f18bba872353146a88a15210d0e260848335004219cc02e878d094e201418a82f903360c145da89a90712276c1c8802911f20e6c2ce823d070628dc1ea875916050e6e2b684df15bd0e468438fb31a5e41521c4d2af02120cd41c4839103620e6c21294bb133e0d5c80a89a91f690e6e5cf8fdd1769) (ReplayFast.packedGroup 6 0x95a0aecf5502ba305a3e6c15d12ba305a0bbc17718351e8e84692110906484a3c3c00100ba232a181c4e909ca051c2b489f70606135a39ec73d0b8d06666a4890d03311d969f0807e8e7b17140d58a188e4b000402e8ac3188e313438a8c188b8317040e64385841a1d921c1c38506290bfe32693fe84fb09f417f436b87060daca0346df8bc62b4a36dc5d927824042200c9fd08022c1235cc05d1ab21f82306cdab058e398a2fdc7872789114e2fd8452827304e492445df83ee3f6a2e4d52117c61df45ef45c597ce26da2d9c60d1a191276680860d19fd02ce24e80b28a731294059c0b50166254a291c09d2c69148658f8b530c1a2d421f1d30b12010f8658f8bb7177e2ea45bb8a59176909ce4cd91c9069e447a0e9c5df03a505166d892ce8173458c1789206816714e423a40899636075a043c30d144d013e05983e12ac60512000c127024a00040b7827329da021c02e804f2622063402d8d1c809f021c000816f009e2b3c13994ed00ba34cc98893f7039e2e542b9856f031a02241df878f062a139468e82cf0b8a0c249e480b8811309cc043800102de073c04493110322013c699857327ee1ae418a43d797962dda1cdc5990f1d00060928127000200820bec17d17790cce15b913c8003049c00042db8a6627720b9c3e309064872000c17304e60004a188d4283d331945a38c7319bd05ce000817502e607a413983150df203dc26d82da86632f345fd87cd179107b67ed839a83d301740f488b504e607b400081bd010e0c544278315095e370c290833108e907a602e8087000205d40de817303da005c08c8315109e0e341fe83f303d255ec5008a57078624fc4a58545095e08e624895e3026a2b642928993100623fa0f6c00102ea06f418a884f0232280432f8311066e53020ccc8df182502260e581910e4a1b7a000c08904e6072ca768b9527ee4d4404384e909ca06340cc81ed173e01741af83bf06920e34b088239000107b65528d590e7a159c167408984e6072c0c8935127ee021c02784e50f9e022200bc01712f107a61f983db03d207b41eb8b89285503d615494d101e9053e90290fb03fa421a091ca9b1461021e093808681e71e8c93f86dd26a9021e043802081130c541998620810f148c08e85230112021c0df812301e635cc427831481e7148c0448273024605bc04381bf133216cc2e4896f09b2053c07985b7862e095a1a0c5e506be083c43183408a470494091816f04e62b3c2918b9527ee53b49a888630fca0d7c36f85b70b7a16bc139805d095e28fc947801308ea324c25246b987ea0f0c5098d571f3d148e091816f1a6615cc9a887e5159e09cc9fb805d095e4d4443181cb29da2e5429186b90db623f635395b08db7130c15685ab0b6a25a494746b984e634cc2a294ed0342017435c88fd0db656e247ec8fd1cc5148e2f0967506c6242c29148fd8d4e266c88f8e6b23911ae613993f700ba12bc69985450396063c9a8886329da2e5447e86b90db70efc51b46b980ba1e3c35c917b062a0f0c6e183eb1afd1ae61c690652bc503d622680f48d53173c35c407586ea01d2291c5e111ee48b43f044f786ba188a1fdc3fb2181048e08c812302e605d426f827305b512b65a885591a150fee9308139249d0b6e18b83151a860fcc16d871f03da0fecb0383c28803122c240924a87f710041fe83f31b6a284c0f48b89062109f60be93331b5d05f6683860d1a09048e291835f077e09cc09381cb26a20174b0883fb02fa3564556805d024e4fdc13981cb0a460efc1af961107f605f49a88d590fc2130c2da85ab031e27eca76865f062a0d244318b95020e4a3c009827d024612bc3548475170a287c56c88ef160a12b44fe848b1339048e13e8273024e148c1df835f00ba58441fd817d26a235643f094ed0cbe0c5417c83490342041ca1884a9156a2b6456d86db0bba048a13ec1270a460efc1af805d2c220fec0be805d14360b1c292417d84e609f40be93f704e64d4443189f9047356c49fb827326a2218c0e589f9114a17d418a8309069253b45ca805d09ee08e417a88ee8473229493682730342041ca1884a907f24abc1e58139235e27a411c925489ef35442458fdb0d4e50c41f68a1f095e4d8427b43fb80ba148cb0883bf069209cc09381cb26a20e344be83fb1ab20174556d2bf0b56130c3f043fb871a049c2918349077e0174b08897d04e653b402e83fb18c60eda1fdd43109522e141fd497d84e609f4000817d809602ac4be400184e649b4a76800102fa0edcadc8db882fb49b40d0810709524abc55940018f6209cc0d087f90f6a05f4a18805d020e2f0400086a715592b762458fe48247048c0058057247e42846ce910695b7431c75f926695b3314c8bc4abd98362cc461a886b18912ad65528b8507a50ede5c08b7b16fa14241db4ab395621fe43da8001203a40cc09c8fba95630a349b88d90955b40ac37790368d731bbc35c452384e6049c0e5818f27ee4d444318b9500ba0f0c1fe83f30f061c7c5148aad0bc2148a556c31505f200945eb8da70fc2284c16f84350cc50fee5db8bbf163e0fec5da4a9b856e453253ccc1f184a15346164a658322072a0fdc1fb0a1229920fdc1fb1a01299667c8b4a94b309744b54a4d90c60f0a30cc9490c3128964a48a2504c229e2501c1e324e6280c5514a4997ba)))) (q (q (ReplayFast.packedGroup 6 0x21143cb884d0f6e210c945809f225617a402a82bd1c161a848c540a3814641e40d1c2f52391028e09289f301464562068c5d3013e44ac7628d77051234e413e81b91ffe0d24016907921da047c40a82491cb901ce03983b6813f027c8e380d10eaa3ffa068d1c901a241e433c809f0d1a471a0a5c0670225034604f91c700c2034204fc09f2316052c7ff85d3062a0c148ac82f903460bc43158d770fe24a7c46f82d720f200244d18c8f21d9068e18a830522b2052c7ff809f2316068c1779079134643b40d48355063a095e0fa935e83470c54182915902963ffc163809f2316174c17c8ec71d8635dc3f887f3253e1e5c46091b103462dbc1b3963b20f2241c46a41a382963ffc18a830522b20be46bb87f1253e23048d887f30f2e027c8c582c70ba63b1c761835521da58ec83c890705ae168c317862d0c2a1b9c309409f862a0c148ac809f01470bc48e4409f84ae052c7ff8315060a456417c8d770fe24a7c95188c1013e469c00782a30eba39ec1309460813f052c7ff82c7062a0c148ac82f91aee1fc494f88c12362095c83c80ad0ba60c2c7628ec71d86180c9cc91c90c560b5c00480a3013e0804233810704c2117c87681a30fcd095e0a58fff058e174c18a830522b20bbc13e87f1253e237c8e4414b862a0c148ac830b05f23b1403391c9122e036483c8f7100c22024974884b008e3fe48cd40d980ce09ec0218651023a1ba40df81c711b603640a58256922f47240338315060a456417c918b122e4ba246ac2d70b4618bc3168613134e1b9e3bb86e711a9245e021804520f243b41aa88ea801f174c163800f1aed1ee62e9800f03711d762e982c700ae080218ec75d100d034606891c911be2024425868d1ff21f348cd40d1863a4724019810705ea241c06887b9253e237c18a4907813a026c8d8876b22b1237e5cf82f91ee24562260c1ab0981236e4f693288ebb4b1c0ab42498eba018c0088249042a12522d0cb15043e070c0de85a091274c6c46d89e0909f00fc01d904e900711d48f543ff87fe224a400c055057208023e6c5e111ed1ea62be857b1a251e3e982931a8edb4d6439f4765807254fc13e474ba5f627741134739808a0732392cc4300a51bfe51882c502451b6658680cb12c51ae61b282268d3f00041e0415f824e0082045c045011606ec0af43e587ca0522344c7cf29c2524a304c05d123e1c0450485c307e917bea4d960681e703cc6f844b1895e24c425944af896212ba2e4c001063d16ce455823527a1163e03b802085d30ba41694181830241ea290d49b13510e8e1d18bab15560e945c744f980761822279d03b05e2413226bceef1fdd127624e8cc104c62bfa24ec26b17e90f361e6922688ab122423d909c879b0f34aa5922888034a1c08543fb812600821e6c487090a42f21dbc5f717f10e6e38186890c450ce62b084cd122e16743ac9500855f0b4c1bc85ee84fb00e41454201806639d2047c015003a023a0f0c585152d06662b884b882fb0df4157415d84b6031c100413991be193c42740f5973e17d204bc13903ea0d241c6800100ba041c1f883c7024a0c5408c80f50f1e05f42a2821d033a0dfc1bd819903c22294ad8815d06120b4ca4d85d905ea025c1e6415d80020c44ac786590e4a2afc0ae41e1871a066402e878f000217241db81a51796272c0f0830905a61c4439c858f120e57dc5d641e1800206948324199800201745f681992b6105f609c83f100ba03d43c78119062a09bc00083c7024a0d7c1a4838d1476079c0f0817d173e0c2417d893482fb28ec0f381e31e2601743c78001078e0e34083942b06fa2a8c1cd827d0002017450d8daf02fa13e42a3849c84fb000402e95b704f9078651d81e7000201746aa8bed03c22e7c17d8fdb2b6252dc694864b09e5078602e8d5115b103d609c8119062a00041e3812506be12a42b7836907e20d24000805d020e3c4c51d81e103ce4bdc1fd86d90736286c2008b9f16520bec19c94d10b5a03d422a84d7251e23f4936805d020e2f2c3e688031c1620043da87648803041c1cd942b0a4a588c195899287f728ec97b81e7069201740838d5107f610045cf8c1f176a12b634f95b088032b6453c430d86f624bc043413986be0d241c68001061a0fb41e38125080212b45cf936105f6000402e8107297a09f409c44ad880204941c6800100ba12b456c852104fa35445b4886b02f912b6000805d0e4a2af450d83130eee1bfc2088c1088034f0c186439b8b660fea186c00100ba0c5408c8129078e0fe4186878f07360c241ed83dd14950e6e02e878f07f204a4257833706f6021c1ef8e3e861b0174254830d173e23f44ac430d80020f1c08c831506be0c3435c824528550c365c284a907f200041e381290232049418a805d06f60df4b11830d04ae07544ee83df12a61db41cd87a912b2100456c85211aa236bc256874a880300040838d650802307a4acc05d07c124fe16385c48b6716cc240848b24a516ce856847f218912b629085590b6612b208ac21f0229242e26681f68c7333d49c38c9885d318e417448ff843e0d94517477f99022ffc6458c6b16721dfc644432386464a3a465cb53197234045b98d0c909f193466c4803a04a3ef23e6cfdf229e0cac8a14139a4ba04e485d44f9921a275c684895919f9057627c86490f9a0572027c377009e) (ReplayFast.packedGroup 6 0x19cc0c2800f2cd6442216ac2bd21b201744f942bda23e03647e986730d1a447415e904f030a0bc400782c1a2120b5464f42bda23e1a3488e862b034e0bcc88f80d91fa619cc4a3800f09060c3488441a7824203641638fd281b30af43aa911d01b2019c86982bb00d244242f380510ba619cc88f82c1209e00e469e82f50f3a18ac31482f9034d0b0606c805d10d1036606c910911f60b020d3d0d90fd2444206cc05d0696036433982bd034e44140f59111134a447a0d3c05d034e0d2e827804327b5069e06c911f05ea24f206cc755223a174c02e86731c820b1415d893921fe434c88292ff0c0659ac0a190d901b20af40d3911e857b01742179105058244249ed834b057910be02e8673223e10bc82784830916444488d81eb09b24424889911709da1c8c3aa911d0bce174c0288067088e434c95182bb117e3932217c05d10d20174391434d923e390423f9111015a250c965849f069a30ba1b3c19300ba26821a5c489223d0b068828755223a174c339834b058236da1a5c755223a10e402e82c5057643fc869806718ee27ec049808f037e1414720868f1af90c360f5911085ab048402e80df13720c2c7208c2f0432083c7e9830505aa101c88f42d5858e19a4339800f2212180c93e9399096a0d2c1b38b6e82431a3488e40cd862a1a3406683cb256e1d547e982f9060a0c2c86c911f063e00cc4e08121069223ac092904e8243041c72083f307ea028410e872d209e2b7488d40cda23e0c543aa8fd31c820be4182830b019a4364315842f209e00cc4e082f105aa4a7c3f8828f06920c7c000812109420f04381830c885f02ec3aa8e2310121a3442587cd220a175c2448892819b0c1486c830b256e0be4217904f01361d547e9802f223e0bc471188eb10120d2434687bd07e60c7c0fa8107019910be3aa8fd30066390461783f3223e27041a4862b05e20a3c99c82d484030e340c28407058e015c019820105161e4ca1b800f04c21fc43bb8d972c7d101e1788b9f21b10e7e03392e8870315c406f42df86ba0082160d5431189069e315904f109e0bcc0d342bd8086413a0eec0432cb9072e18282f91ee243620c2d0d3057a072c16f8381220a07ac888911f083a18a48278381220a012c16085e900aa00cc69c87f125160a9c3fc87b50ba61e74721807f1002041c0c28407259a077486c4381858222ea16fd0d3057a072c01982c11a721fd498387f90f7a1fc495285d3223e0a8c3a69104854707ac7d3911083970b042f48055006634e43f8928b054e1fe43da92a300ee44240e59437001e111c151839f0e190af615e904f05ea447a15ec38121a6447c09285d300660b0402a85e905e243644f991051f220dbc15e8843109a21141a482df21fd0e068698381085e413c092911f05e243644f99349220a121488d442f8ba600cc06489e68703193488f434b86f60e0487f834b013d1026241910a87d30fa42ac8553169d0fa66018d088707567c47a806300ca27da16fd28b0f6e2612141c617063d072e7e9875d221104161368001081207940b782df0506072c2f281cd092a1c042e4891f0b86199c33489b102090a0e16f816f0002247c14181cf0cc21722141c3eb05be05bc126826d1b7e079400081bf275e39643a9828307d20c4421789e2850706fc3a982df0002247c18f8dcd05050b7e385829783ca0a5c0df85e505be355c1f48343860e0c5216fc001123e0b7c2de85af15a61e242e442df852e0004136816f1b7e0efc0478342852f05bc9fb83bf04da10240008bd7052e0d141f2429787de05bcb3e818d2cfe4fdc1df81e504da000448f85c90f12355c38283e90da61b4468e831507060b7c21a82968c270b1465e451f861219c227ec69f0041128600083c887cb147c1f2449384b2097455c44678692124a22fc75b2add10ee00088050f1a0c7a0bec7590ea205fc0be431d8ea20de419f428986221e9411f824d0e71068e37184fe827b2a1453f8509150503461c68020814b1774019835705860a32046c0690119028e09393da813f027c89580a305720aec7ff8755238d028e051919b008247242ec945501a1028e8e485d901a21fd498380a3034641e40928289234e07ac8d88629014a19cc32a847f26924712052c289234e07ac8d880d10fe24a7c05181a320f2049402592cd22b24d3c1e580a5239218a495f92a51d8a12e425984910942555c23f8469238a146c2b7856d0b3616649a0839109fa04f2144c0d10fe24a8c144831d21d90a2604f912b01a21fc494589d900be068c83c93a5238e028c3fc87b505123ffca1b875d001e1d8c3bb86c9112e23b4a7e4289813e44ac06887f12516276420d81a320f24e948e385e9024a028c8e485d90fea4c1c95292a31d8e3b0c1449665236218a423f92b1264e1fbc39787710ce619d436588b909661a94248843a8347028c8e485d901a21fd498387f90f7a1fc4952928b2546027c895803900c23e9c8d881eb234e060c17c831d21da0a240fe952703450a2604f912b238a1364144431d813e44ac26e8289a3821e848dd41a38fd24562068c0d120f240448e440d181a2093c8e340d181a2028c8cd8e950692068c83c831d1ffe04949a48289238a12148e4431d824a3b1418e83b791b64bf218ec04306923b148c586f5273a43b4102869b014e14a20d1c1a301a10a2602085d32636)) (q (ReplayFast.packedGroup 6 0x412c02690c702b600141a4835106ae41dc843827f0282065c17984df09ba09242de85af133202d4269868903de09141238074816b050413f864108ea006c05a8325019a085c27783770bd509260a082f326a64f347f4853f0c820c9410b8d82800b07ac85090bb0492431c2ec84df09ba430485987330d2e56fc47188e910e21fec2648005051d092627684dd2165056e20d85d9014e191c56c815b255e4d8482d849107aa17c402f90770d3211143f5415b8ed62b62091c0a703d642842ec8123218e0d6c44a87f10fee1fd495188d3260e056c85984d9218242ec399890f073a169c2d286950d261bcc3758653210e07ac8508deb1bd237b4953865b1c763eec4cc812711f626c404985ad00c611d429b89ea82b7176407690ba8247106c2ec80a70c8e2b649b087e907960f54182907720b617c440d90c6814f029c20e862908f6120c2ec812302b2425c124864f15b2137c26c90bb209642cc863803d075204cc34b80ed02b60d6c22d86bf0fda4284471966b0f221fbc14e905a8493029c23d848302b2425c09185d90492137c8254249a176431c44a80ed09b242ca0dfc11f01bd05ce05591de810300f43f6951701021fe20adc4ed02b5058e32795be82b70d6c2ec81330d2e03b4264889510e2193c1c941598d76048e053847f024649620a6c11f02630c741244123814e11fc091848313464302091c0a708fe498c053847f2232120c86084e3024606840d5902f023e024a091c0a708fe4464098835b007a11ec91584832182012c7c685d9022a470c357814d023e048c14687f90fee1f444698157073a07d4379898b11ea06fc0e383908247047c47d809312be01940318ac1024609b41a0414d814e11fc2ec848321820d6c817803d026204548e1815905863f6c1af814c82b317641ad8125007a0a343fc87d1191a055a098c35b007a029c241847f218211ec915864f112a1fe43e881590262470c0ad825702ad056e0d081ab035a40bc902811f06be02340b1415982b224440ad81a1205e07d408f88f482c7065c340411582621a6462c40f3823e4d22054c11f070613640258df101e6069c1b384b8814f029c856848b249e05cc26f910d014e42b4245924f02e6176417a8359249249540768894814f049406f80a7243a1214112924e814f3d4402583d9221a137c26e9255249e49043998115000205bc0ba8163063a501480e80a9014e0e8419291ec822b137492084df249e495408a901d023e09269c288f502f6092208ac7331ea20e848f6836502290f669af8225249e07d402583d924aa00f4399835b112a1fc43fc87f725461f44469815b02ae243c1ce9249001606840d585a50a1a4074223811f011a48ca1ecc2f1187245c21d4c35b0baa1a5c967887b10e21fec47185f911290d6626c924081db1fdc46987f9007a0d6c34b840301d903662ec80d8869b18d428f4249862e09221a5c3170b410c8e2e88db6863b0c5c40a41438ec20c72046c047011901ae0358142861b28942c4861885e71d7c1ec41698cda05a2172c40b18e906d61d481b485870b0c66242d59542000452f42c186b22e8215ec2770ac257f2151c2750ac21672115c03905c9072e2d993a283630314596899f14bd061612c825b04ba2942090c6ef1195046e28185010bfe1142066c32504da0e1203fc07f0ef21dec65a407f9a0e1e0465c402f806e4c6c42687d309f200340aa400fa23e00bc882811b209e1d34007911d0eaa01fc7e9400fa23e00bc882811b209e1d3400782c705763f4c8698eb9005e4414066911f0bae046c82784892636210c94f81ca8237447c0179105001e046c3aa8fd300fe048449e840721a60c7c0838b98824300bc882911f090a1aec88d411ba23a003c08d8a0f1fa5046e88f802f220a0b1c0c28407117503360178041220901fe15c82c321a6033487f402f824200bc3aa8fd30236003c03f80550f9a434a08dc02f0eaa3f4c2f0800f057223dc869407f805e1d547e993a5209e06c4936807f02361fcc808911e8363003c08384b8824300bc9d2904f223e0bd44e085e10eaa3f4c00788f70c46434ca6d82b90f322c7c0638bb4805f00bc7e98121209e047c6a68e41005e3f4c090904f001e047c25c84b3034e442495f85ad223e011c88e8dd3222e06c410084ed2226136488d962d069a338c53d8ce5195a1bdc1ff420199ee33743248cfa836337c426c94f0834f047c48f804700d20c8c04684a3032609d494e86ab0721048601c911d0ba6447c17a812120221fc43fc87f525464a943de9307054644240d3911b09162ed20d3c02f1fa644742f3800f09b2445c88984ed0882124409384b2824300bc7e9812702410366241809d202203641154121805e3f4c88e82bb12be434a06cc62909060bd43b285510db500be88f80d9209e447401790ff05ea0482017d11d01b2413c2e6802f05ea35dc3f887f90fea4a943de93070546442488b82c90dee06c49b441218b9a00bc6bb87f10ff21fd495287bd260e048415191088243173410040d9a23a012c00781252cba27cc88890d9223e0bc46bb87f1253e5954460400fa23e003c86c862b024244142eb81a701b23f4c33982f1128e1f5c24487f30d1a413c3cb911d1b6e0b040c2400fa23e03647e986730d1a44740c2966b2212101c00741218242447c16a904f057a436417a80d91fa6) (q (ReplayFast.packedGroup 6 0x10deb28964e80af113478b800d086e3ce402b8da508863e742f08468888715f42bc858280af113478b84371e7200342bf857d0af2015c22188551112144428986ef03563e746288e3c886f113478b81eb1eae10dc1748da488d311344cc8f16886f113478b809d001a15fc2bd857d0af210dc2e585e11f3a1bbc16385111106222495288c308d2168c30a44378afa15e421b8f6f09ba38f40d58513110e226c2ae84d91f2510deb2084371c79113600685db00763e141fb84631f3a3d5c2d08f39089a594c7b745a1801a15f42bc8f65108621249518889054a144c6d281a1276511362bf857b0bee126c22684cd19d5167e245855a8b0b15fc2be859f10aa16842c28f328b4315f42bc86ef2a761444b258f268b3f15f42bc929b1112593c28886ef1ed5162e7bf857d0af2591c71b45878afe15ec2be8d111a1d161622180571b3d160e37789ab2a75157e0938d5e87ef15f42bc83f68abb15ec2bc84810ab902062e78f63058e0d6c0d58080898f15ec967965b10f511ee377851088c315fc2bd85791876129c62244498d8652ca1fbc6c11ec908de44f855e81231fec450400d801a3ea2039c4af0c7e16641d0400d8122003478e82371bf212240398f3f0c8a0a92039c2371bf2003478e80910bb21d3423182b9058e3d7473b80731f4508de0068f1d2a8a08da152c57f0afa58f2127c47b08c108de11b824f1f4508de0068f1d0122201c6bb834905e23a7409280ab26921a6c7cb800f090a0d3cb21809f103a3dca006c0910066176411b8df9274a012c7d182c7001a1fc414581250b0500369d28fa30afe15ec2be92a3254a21c473d8f3f03d63d74314846108d211fc0068f97098e13647b94237812215fc2be82371f4617841528f3f00ae0fdc3f892a308850fde0489011057225d473b42a5846e3e8c3468dd0846f0bd4048857f1aee1fc495192a51cf6119479f81eb1eb902466d681271b5a16146fc84491e3a122411b8fa30d1a4ecc08484b909661e2c21d962d04ea0a9443c84a32cf230340c983ff01220fda152c109276615f44958cdc846f36b42c28df908923c7424482f5046e1d142be91352022357415d82c5069239dc7788067054a003c656834f29aa027c54492ff032d11262c28df900720bd42ec95091f46161c7ae81eb1e7e11244af8e768893179c2bf857d0576017c14589030891161ea848fa30b0a37e42bf846510c21fec4af9011057639da2c2c043023e160cb328f5d01e63e5c23f8c1e8b070bc49668e9c8b032be41d78cba8a6f099ca554211808608441b345299442116a290ccdb195a339c53d80e90eea500a07ec26d0002247c126806301fa170228fc16f1a650c5e18b8332864b064c13683250e724bb2282c2d30e3a101a281c06f072913de325867c89df0bd427944d38f622ac2264c4c9001e0d3c04f44c986a2261a1e8c4ab0e7d07660ec83d0897f201c0198880892b12544aa4333997a184c19944b5856e0b148a74495856e0b1482d4317862e24742448954862f0adc162905b0912453a054c3170151025e18b809684370c5c10d445d862e27aa0d3c317034d0e0e18b838281630c5c05841a3862e068a22dc3170a410abe18b82ae88a70c5c22943e5862e0f920f0c31703c1021e18b808688a30c5c5014445862e13da220c31713ed095618b825488730c5c6bf42fd862e0bf21b1c31706c508be18b822e885f0c5c5514147862e051a10ec3170439106618b8632881b0c5c617440b862e2842203c31718c1100e18b8ad681430c5c05043ff862e287a1ecc3170b090ede18b862487430c5c50b4395862e28a21c9c31713dd01be18b806e859f0c5c1674003862e000a1c8c3170b3d0e2e18b8586870b0c5c2c14367862e16021b0c3171c7d0d7618b929c86b30c5c2944343862e12fa181c31708b90b4e18b82d285f7527c26695e885cf01a408942df820a0fd215fc6d7077a00046ee429f9b5e2ea20bec31705bd013e18b83650686013c1ac83c307920e145008862809f0c5c1b28b9f009e1c04381835d0c1214841ee831f002602dc1f983f50d3e5134111871905f64a644a540af857e40aa027c31702820d840a1804f0e0602bc0be82e706ba162c1bb838a815f18d41848b5e809f0d840a0814306b2013c1b083c2809f0c5c1bb804f015e4e6c18383030d160a7a1acc1c307910d062e986fa867b0ecc6ec432784b60974571800114ed0c9618b826d13bd00660c8801885471e341514323862e011c4cc89b10b0216b423a8e1108190ba602380a2852f0cf414b83c2805f121c0fe802e85872cfc5e4418b8bae11ec75588c083130aec2f8805f0082175c20c8ff903120b0c49e836f1086190c17892a325161fbc4518447030627646438395064e062c4098f3482fb0c5c3628305003605f4174431da8e60c8a124c31704910c4e2988001152a2bac0658aba861f0d941e44303862e0c3c17442d186b602020c2c18514b6282a161c5d128dd0b0616890cc835306a4160409780ba188c04b429d8a5645ea10dc21b015a14aca9c86410b7a0c0a146c001012e102c1e341458266051213fc25d1bb1095eb0e8a5c849304741db41ef8aaa2cb20b1c12701a1056e18986d50109048e20586e108b90336023839e816b0d7c49040758baa03b4060404d8bb221ec43887fb11c6058c14740059bd6029c0f590a10246) (ReplayFast.packedGroup 6 0x504b2f8f5708f24c6c111884d0ff60292048c04d0442059c01a81730346086c0248f93012259747a64223801a05041a58eea8443003478b804d1e16080477d803b1b96068cb2f821b809a13a20b3c1a3009a00ec00681671b963c5c7858d7b0402077477d420188fe22620b3c2010346247c026821b1f2636641108e33008202447a680ad0ede082c10a8167068508860268f93034600fc04881dd1e99086e100800d044200fc0a08da500863e142d0821a844308041108041001a05047c24221801a088471e8da500820fdc7ce814b048616847388eeb1e720adc1ab8ee306de11e47ab4221801a176c2428221113a21242154201809a01040b941a38346049401d855e8347013401d81a3040105062ed8140834700d40d14221890a156a100c1251b95068e0928173801a176c01d8df31bca0506242878f0ab501362bd857d0af201340a08f0702e6080470c81a30002047c6bd81ab04422c4c2668b0e844300042bf857b0952158458341a38346037c026420189b605ce026814104023864024800d1e02593c43a885d02e63a04b348c071df5080600681411e02593c43d87d31e0e01340998201122203cc6bd420186b600320d1c22500990506026800d034605046c98035044238bc10096530d6a3d8c421852b25464bec152849b1e5508866c98035001a594cb2b414183460134006823d04460504024822109b64f2c6c38f43006a594a0a0c223001a093c1258d8702823892127c035007e359a125c05d001a15f42bc83f72ca63d9442488890a221bcc12581410b1638a470984192a7108f60d1804d044608f46c3879b0497359c006803f07ee367c2be85790d6a594c42188491b1a4a8c444852b2a72144497d85ad0dca126c6c0844d271235aa11ec00d006a51b40a088432ca64a8c152823d049638946d18e2884971e6cb384223801a088c01a81410122594cb3042238446369211ecf230f36387a10dc0a31e7108067c28e2f1e9200fc04841a384023e14026811f123e010c006824b1c5e00fcb2980911ec6068c7a44201809a047c7e182011c7a086c7128223849e216c6a3421b809a047c48f804305da086c2724201801a013408f857d0af21ad442488890a2606841c141a384360bb2026c03b001a37cc6e5804d1b6600fc0488dd509ca0a746de82f10d4505062be857928da06ac74d4091849e216ca45404d80765964020803b1be60034219964f009a4a6c1ab88491b8a51b41218d5e80af15f42bc847a8077003402b85d5012200ec24484332636212444e859f02823d9c2bc81a30ac233820d1c57b19bd0506048800d00ae175424484630282068c2ae84db1c49068e01d85d509124c6c424889d0b3e21343fd8843253e4cac1a483511d6e4ab440e83cb1c463a420a0c00d00ae024401d85d509124c6c1cd884c8123068c0a08057001a136426e80911c661ccc2cf88a1113a227c3fd88cd11ce4cac7f889bf0692381440e8e0c8123003402b84690282068c26c84dd0402024406087f125463de40f58f2f0afe15f42218f8f2a1258f46cc409180ae024400642019e9a3894048c59f012203020d1c14108d2015c00681a31e86593c43d88750ff6226c2cf8f4d09be030471241a38282015c006857d0af207ac179823d040212bc23681a31a2a122c1118f2f001a138c7bc8c5105c1088e2be85790ad2159c11141a3895e19acb408df104f6140427f8461048a1d6429f84df1c5e25140d18435136509ee793844d1cbe09ec17e8f6b0bc2112217ec4431ec508060f5820129661d4419c420191ae015c2bf857d040233a2170c4431f1d08062be84a7040108f62bf857b0afa15e411e87a91a6a34ac2538d370c9a30fa11ed17b03d615fc2bd82e1047a0bf46f88b0685fb15ec0f582e1017612a417e84df0a0237c41228afd14aa1f940638a9885fb15eca788af0847b08f474482fd1fe2233c2cf423d8d2e593c28084ff047a1d4436e859d09be118470f803910ee113470993991bfd1186b27887b07371fec06042fd8a0e3d9c79384df089a38a427f8f631cbe06ac36e936f1b190bce42c88550ff64a6c44e964f0b3e3d9c06084df1c510b862bd857919f9088e69f8b610c92031c69d805d151905062348efb00ae0034111848b1e160504780829d0a563a0417087f1253e388c1e582f31d4e2cac40c8f45093612bc2cc82fc85e7003402b84691df6088c0a08f0109163c2c17087f711a614ac17a857f0af615e44df864905e635046988599100a12a45b380c7151d0bce295846085c3030426d8e18828300e42bd964f075221cc0268e19110a0d241a883571d4e3b3c0a082f302863c1c17086e50dde3c441cd86230d060b4a170c57d0af21442111c2f5007217542c18f012c9e290c43d88751e16202c3df87fb260e03049958e1906a23a9c1118cad05c23a046cd8e2309ae549a2c1c55d1e161ccc2ad88a1113a227c3fd88cd11ce4cac7f889bf06923a0440e8ea68abb15ec2958cde88d3003402b84830afe119442f889d0ab611a4785929b2c9e3c042c384830af615742b68561094e34844c68c308abb15ec2be85792cde3452234c57f08ca217c44488610ff617542be857908d2137c17a80c12656354c71786b70a2111a6241857f08ca217c44e855b2536593c7b3857f08ca21843fd80c109ba38ca226c57f0afa529a02bc0571f09))))) (q (q (q (ReplayFast.packedGroup 6 0x14c90685d3007a0bd480887f10ff21fd495192a50f7a4c1c03d8fa701b101f6066807c80f7483427685e7088e014447d4055a40601dc05681ab039e2bac9078055252e2bd202acaeb00ba4d245298abb0192422a019c0ad09b2480c8fd920f0266107ca84900b03564e9484585e1007a176417a868d11ee44e402a803300f61fc43fc87910fa202f40aa40d9a3e207ac8f240ada1fa02b406c827b04e102b606c80ad21de15149d285e10d1a40fc47b8039053a270c00790f7054a43342ee827d0fe21fe43fa92a3254a1ef498390fd1f4e43cc0f587a121e102b687e802104aa40fc08f80ac84ab0a742448c1e84971a3412540d9852a40fc14e80d921f243bc24390fd04aa3e02143c127276658b425c40d9852a40fc06c868d050d036614a903f050e43f414a903f21f20b0406c90f303d643c420d90110fe24a2c95185d90bc223dc94c9509219a00547e381830be22764168886d1c750b461b4929f0c56388c3f783cb065e1a441a390da85830a1c34682a58bc223dca848c0a853b0bd487e4299a6320a647b84295824a02b62c789b91f8d012e056804b1db10a2e3728430850f43f413dd0fb001e09ec87b40338bb200ca13dc27b0c0e1c2caac427b8906122424590f321de43e426c81eb21ea10fc87842718d7640fa12ad0ef001e177426482f50912095486a83d526c243cc480809d0c52211c27c930703ea195c396846684ab43bc24482f5001e177431583e306921cb443e909503ea2342129c2df07f9093e20680de832b271c5164029871a00a4127805d0329093e1c6824b82be0c7a0cac5730f061cfc3b6891f06020c7a050c0a1032a035a014c3f1005108f63259424847703a429b423784760a1a03ec07d193608ca03ecfdd008e028c11b84950072137c26c807d12360b0448e823d00ea44ba03ecc43056e0b141ab914121a201f48a3423d857608dc24a84d909be47dc03a82c0846f03cc7ee4233abe64832112c5cf058e0b42103c6ef007a0d6c3f694390fee169446980be82ff05fc9cc41af992612bc08494db021219643038001035e081c59684930ea60e342ca8c10840f06bc02e834d0cb2049c0688125024e149408484af0252181c000805d2bfa41942a283e1040e2bac57082ff15d9081e48c81ab167a32b4065864d040e4c8433d41af80ba0424257834d024a04a40938001044a1494010838d2bfa151457a9065035606bc5a88ce3196e032c604840e844b01746144223ab620bc44ad405788021452024c68d04460cb402b8049095d037632795b08093017426a80dd0092012c6c580df0f120f64b068d1c84471a0c5eb4071895e024c4d8843b2941015e346878900ba01c4382891f0da6086c02b8ac080e31a3403892bf0b56583414a40718d1a1e2402e87050eb21b5410d886f04a601c427442218d0e0b4a10dc7590daa114a10ac35f12ad082e03184a4840b00f43f687f90fa21fc4438835b0a3a4b3c2a892d68403374c25741df953a2a4c1d38a908347112c257408b81160c520b9c3c105561f820b3c1bd03760082006c00d2659051600688e08283003445b411b80ca4e1206dc06f056502a649189fe814b16fc0ef9383197629d4a4b861f114e08c4a32409987d233841f480990aae339a04cc3e9168d02466848a83169e32d46138775010325c41188ecc80e7046c227407188822b0202bc071003a0124105821504a900ce01982b90515013619c87510e9e0bea01dc49b00d201ca01ac56503ce09c4113400d8076015c0268db31be600d400680811bb613646f08de5040237540f58dcf088602646f695091abd020601d8057009a36cc0068df30af608cc3a2803d06b60ea4040843726f232b2026c03b00ae37cc01a800d009a376c34b84df2c9e37846f288710e66238c3548c511bd902062bd83a91485015e01a800d0102136405280571f0a3de41008f49012259946c94091806a07ac79580911c5e00342bf8e7b2cb6216202bc035010213640528091001a110c05480571c6638f470f820103d6389202bc00d00ae596c44640a9801a00d404084d9014a110c377809101b602a470f40db806a020426c800d03d6036c6cc8d870402369206dc0350096028a054c00d0af615e46c08f2f1e72047c39982011e460d6c176839d03ea08dc47340a5812200d49d2800d1f3a38dc7bf8f8f04023d4c0f58f33013259946cf40998afa15e40d587bb054902060488035274a00342bd8099010238dc7bf8f6b006206ac1ad81448103024400680811c5e131c7b140818122003402b888310e2593c0408e28813302442718035274a003404c8f6b1ec6363422189991e4e16ac054952881330034b27887111c626ec0068697012200d49d28d9f1b26359c1ad80be8123049401a814d274a012c006809102820264b27887b0ff60294773821f11fe036c0de81c30715026601a93a5029a02440a0800d0d2e15ec2be816702e602647954173897616120b3c035001a07ac26f964f10e6221402b8f491ef208047c24141801a1a5c01a8d9f1b263694377964f10e2238c26f84bd1b31024601a80912546137401a814d274a00342be8d8d1ede3daca8c8f2703d6137c7a182011ecd024601a814d274a00342be85790fe2220c0268f631b1a3dac37788070a2e0d240d08204809b137401ac1670346013400682210bb600d40b9821b0122) (ReplayFast.packedGroup 6 0x253401892d72a6a4b3a0eacbbb29b62f04000804d17522aa45dc850d0d8e20420cacb1f032a15645e14195963e0cbc19e85450f960654198831e832b0004557825900ba2f745d68b7d27ba032c326896b107220f441b8bd110fe208c3f18867101a0bdc165834303aa07c40ff8ba502a20b345c39175066e0a440ca8bc106824c2427384570852123a0cac71d0f060a542bb8bd3032a53345ce434380ba2f749ee883910fe000455792b9068203c45e0434189761334a658bd2867b15142fd833c867f0d9404b433d8a8a2c7c2a7831f17760cc638e92e2865f155458f432d9fde4f3c9f243278ab2516ca25432380ba188c000802107920c661b2828c85ff0fcc17f83fc86130b1c81040f383ce03ca178c0e504624af418841bd837a0bc417a906682871d640a14301a98622cc01342ffa6fe0a8215ac6690f49047e241811e81fb03f415a40ab802602aa17ec259064d0bee131833c85e7091c29c41fb8b1207ea176d5ef08dd0b860f3845085bf12d448e42d185760d02059c40b01650b060c8836a856704741db42a79746574a152c3f107910a7618482eb0e360b4a12fc25f0aae192c27b874918bd0a5636a893a85131ff41fa4287a6020a163e3883b081d01963c6805d00c908ce119878d00ba0084032c8fb01260194142968484670a1c119805d04e22fb414481cf001a2e6c4af93fd06610a265f684dd1be20cc2143c02101b21a1c119805d04e2266447d84af12be26c42d6872500ca06e4574898108e909ee4cc88fb095e26c42d68a41037108ce02e823284e30364385425587920f0c13a8a648437086c3824233927200820a1c1431f8102ae01180ab0f49000e24d84af05b618fc2cd859900060e820fcd43b0ece2b541d38b1883872a741d28b42837b430c1779176837706f40e185b6823706ec08d414982921c2c6b0950924d905269368127029208cc2594149805a09ec48f926d011e207c13882331ac254240fc813709c6266425c85ab0b5e166c415936f0292303412a427b824e49b2138cd6124da08cc26c828684673584936950917ae49b40fc8d61026e08cc9b7878900ba00b404793b325d224e419f81c7064606e4257962d09b2095601e803919aa40e4823903d139e410a119c05d0cca54244af89390c0908be33486650cce30f4ac0421798320174534420b8eea59ec39b4207838e00041914205935e1fb20fcc3bd276506e6034820a835723bc0ba87a6834f06b44fa4193835608920acc7f7051d014e05885ba804f163c801802700862fac0bc8c1e804f009c2c7839f2005009e01380530b1e2ada013c02700a6163c80181270326246c90091d10fae1fe442581591202420a0acc02700a6163c80181270326246c8e887d70ff2212c0209201008659740ac40278b1e400c01392fd17d5064e48f868d276604244bf88b5011e26c418c83450cc6116c144402797d602ac01341798b1e400c02989992acd0566a4591e882ab1ac495b814fa76600820a2c20d042e16da097c26701d21d0ca01404d8ac20132096c26d02de53b2079c193286503c63c1895081db13bc27982ef21ad0366084868d0bc223dc9478013133217cc566817c80e7128c03940c1884e29aa05fc37b0fc102f64cc85ab2a5102e66b883c8811b039429b407d8d9a003a03dc22f0565016630796630a3101561238178806725944b0400d801a049ca8480ad00aa01f426c899900a600cc3f685cb01da4d248404055815a00f4006812712be542401985dd06b6015403d87f711a601648428733143a0e7202cd509024e257c01e85dd06b6015403d92bf0e160164029407b86b600f426989b912a901661ad85dd024e257ca8480470fea4c1c02c9205210e1ccc966916513aa59740ac40598fe61e5c3fb88d30dde02fc1ce85a50e5a1ccc84286ff259a184462780b918690156844920b226e247495f85e90f621fcc02987972986380c30891e30ce64be40d384b8801b02b402a803306b6177426c80bb024e257ca84807b05ea03043f887f90fee1fcc94587d111a61e5c097808d03fa07e40a78ee122661bfc4c591fd0bd202fc078839d0c2204b434a86930e6219d4006814500b220a41b882a6811b1f444e281570916068490286ff1316023470191e080f7482c48e820724010156093895f2a1202b406c8033133202f42e5835b02aa07ac07991f9123a04cc02a8b0b019601ea079c9990b5a122c17a807b01e647d20aad1ef23ce01d48f440bd8b96120c05e91f8823f176417a876481e71a5c09985d5006e0bd41ad80c1131240b43f887f90fea06840fe92a510e21ef4983932909963e9c28d880281b3266406c80332a1202b4029870b01e647dc17a8ca081e7266403a805281b3049c4af9509015a47e490580330b9e266405ec91d0fda03b4029407b9332014c26c85cb2a1200f41ad828f00fa1fcc076879723ba47dc3778e0280ab081490340338b1e402c0238033015a049c05e807b259a015205ed209007a483c2ec80472a12049c4af9139046606e43f887f925161ef405e91f103d659748f2908b0732060c0fe82f92a4e1fa48b440bda41e1764a84812712be08cc0dc87f5260e11fc05e93271a9a037c339843b097102f6845807b03fa12043b2407ba1160bd49074055a2d20bc49074033815a00cc9078055201613648fd807d00f603cc845407b9332)) (q (ReplayFast.packedGroup 6 0xfac9b0828d0776058c02e80f524fa2f5c3f040f580b612bc2a293610106016c09382388133020c10984e8810f0b1c862408585ea14945cf95cc8107021c04281af0002057c093808307821b5c06c8d5717ae02e41c6805b01ea02647a2819d25a6569c4858fdb06ea59ac7e0409980b600045868099136903d60928087010a057c00080d9035e355c5eb8127010602e41e0838d00b601740a38b0d018626d44c780f506f60ddcad888a5091619247ed8c8b09be183207ac05b000212bc07c815f010603640d78d5717ae02e4092812906c203d4106821d09c5051e96980f589ba13644e9408783be02160af800101b206bc6ab8bd7010602e41c6805b00ba02145df8c41010e00940a3925f24b60d6c26f9114810b057c00080d9035e355c5eb8127010602e41e0805b095e03e42fa837b02e1020e0af8127035e036402e810706920eec041808501ea17d493e86a7133903d60af808300b60e342dc408797924c745d540858776355c5eb838d00b612bc6d396070da60fb41f885b900df049c02e85f501ea0ab44fd8129010e14cc0374083824a06bc0af83bb01b2049c02d80010252077c0418da71282021436983ed07e21b6445280f100f5020e0ef81af02be0eec06c8127071a016c000805d01062c3406189b5131e35246b195b110720a4431c40998002016c061898f00ba27944b181dd0ab20a9c682408383be06bc0af83bb024e036402d86d503c20264041879f2b4e49f44858fda813307840ef81af02be03646ab812700b612bc02e8245013213644858fdb0f562a9204cd6811bce126ca04809883c3077c094812502be049c06c805d03c2091435c84d91bce23f20f0c15f01b206bc0ef83bb024e0174041927d11f9077e0af838d00b606bc06c8001148a25045f441dd80b6017432486bd1a0906be0af80d9024e0c642504147977e1924524890d176503de49f80e3814e514202dc315024e0c8c0d7812701c609dc07b802100ba4f0c15e8147088a22d402d872b07ba1f8495b83df0b6d051e3c588051a86051cb3381e081c7049c09280210f16038c254800100ba041c06c8c691aae599c1a48385278620140ee87ab095a0f820eec99315b20cac29240e3824e008413b80e32bfa0752071c05d095230a41c693c3000215bc07141d5824e0c8a09dc13b03a9038e59684930d4e038a0eac127000207520d7c127035e00040108c6917ae0cfa0eac0970791072651e81c387b64d8209dc365094104ae09d812a837f098c15341ada0aa44dc244912c834f023c1b389b103e5069631d8830833f25ec0ef83ad0385066609294c4830f0094af041738f1a4dca091c9731265047693e82b10aed045e2a9928881c730844928c1081af2ddc5da8ba914c62f0c4578bb681ab0664052c68d0ae6355c97140998aea177a048c0990122578c052890d167902d6185886301b502862878026813f342438a8cba80fb0b04a7c400f85ea28aa005c00b001e0114974806722a60adc121920e801f003c3aa9266801f003c918800b05760b148a9920f00ce4ecc97481a1002a01f405a809e801f002c023950925d2499c0338d948017002c86493b30002298c5da80c916ed002e5da80d52a12499c08e895f22a617a4050925f0262003c01e80d7241e0c041aa86f5035a069c19a87f10ff21fcc005928b0fa21e5c75e8157282e184206bc11d0126071c0df80250422499206ad23101aa0474098800f10a6092490740d5a19248c406a812714c6032445d40d5a4620354864893d06de0bbc8be87e90c764d841838b2907aa09cc1ac93b281ab432491881d324ae10943aa92672b2624f442282ef0f2e45f45cf9153262e3932050c5d9200d021e094807b0fc10156000805d15ce2d040a98c6c800b0014862404f8ab225ca026c54d0e6d00c63ad92e2804b15140ca8031009a01540af83f107de0c54137800100ba0be4012854507820f2436b8783009e0a7406b808701425242027c3f100020f241e086d7062a03dc13782f9004a1514009801b01aa25bc17287830a8a36d4188804f0e09035e00083c90f061b5c18a805d05f200942a2842f053a021c06b802b1b6a276c0b9843501c5021e18a82a91b6a1f8202ac1950a8a00c402a8117062a0c7c04380290cd21e142b8838904f6008208bc19500620fc402a8315063e0be401283c1022e0f22043c31f07e2021c02483c8810f0864159802080ab065401883f1032a09b40b78031063e1e1418a8545009a048c02a917b0e96040c19b818727be49cc38d960705c2021c15481c90e4605ac1c441878e4210342da84c280ab065402a89bb063e05bc024896c80ab06542a2816f1a66151418a82f9004a01540cf81870505067e2a293df165216b44cc89da82471514136816f062a0c7c334878505f20094a7687a704924f7c02a81e30246061c49682830bde0f0a0c3c95f13b5048e939917b0246363a026d44d07e20134000816f11ba0774078896c809b51341f7936107e201346da826f03ce0c5407b85b700ba00a438e841527ae15c405c87e100de067c51981a5004d013618a871d063e19a405c83fa806300c40268bc2806300c418f8931032900c65e18031009b154c5de403197860654a6d8bc1000201740fa854d03aa2aa414f83b31776013417d88390fb221fc47883d717722efc19486fd030e1b1c4c194cb251a) (q (ReplayFast.packedGroup 6 0x1dc3e3847d01520432070d60516ed032e53183b1150902fea068b52815314bc608409781923042041c2a3196501be12d82671679016e07e832480ab174c64b40238bba081200ac5c900b600740c688fb2622016c00a8789003a23ec0c680230002247c41280d91aae015413883bf17ae0abc47d84df27ee0ef43e787b3095e114c94784a50b5a11d407883d51709016e3c4805504e20ef41df8a3880ab137c1388055000217243c480d9010602a402481a10dca052404b8e630ba601bc17184a7071a016c06a8aee815300046e9827a812f09c41df8083071a15146e98726810709c41df825280df398c74c8dab0c1a4da202dc2e90c19015606c8bd6805309b41c98362803f07540b18029012e007c041878300aa24342a2937f07a2537c07884e104de1a7c08c80ca80ab025c3c1800102c601545758029003e020c02d805d1902348c6198421106a20b403785451b6a581c1e883ef0e221c741378ca90452346c092811918b6523c9fc8c9d0596032c51e831109ce0dec0a2406f82c600a4000805515d6017402d8d23084220d44168c33012e01bc1f78125195215ccb03871d1a364fe416581bc80df058c014800100aa2bac02e805b1a46108441e87e3003e320404b8b4702a6080c0788d1a80ab01bc00f8097024e0fcc38f80210002007c037805b13ca0154014809700ba1a7c25080b90f060e3c07886590c0e1dfc2ca8c2905022efa037c097003e020c02e8573024a04646da84e907de0e24484814526c202fc34f40558052025c00f8083000224342a284e1122613a45688389023204a434f84a10f0603c406583d08053016c0148c17003e36146354029800200a455c801f15960a0455340298052007c6334029812e038401480970f06007c02a854507a101561328055267a22ac46c877d015200a404b87831822016c1c7860701f219fc32c8a330e3a07a202ac0a904ca016c02e806f199a03d45a08055082e152c0ed87410fba1f7c44788a70a4e164425d92d30f0d03d604b80e18ae6025c014811904de01bc05480830196020c27040cb9b6a1e0c167819d028a13a2037c02901e2025a014c0a91822025c00f800100ba00a40fc8cd70a1e392c45488a70fb221fc3ef806f199a03845a081b30196330a070c05d04de3f240f38119097616dca65819d199101be02e802919ae016ca908001003e07e40548c11012e020c02a806f199226b46a7815109761012037c05b00ba335ca908055023209bc000801f03f206742628cc3079201ba02ac01f00ba2d0402a80e08053532413294fb114e1f7c6088097003e0004014801f000232b41e480f4805300a44ca952d033d03d6a7d88ab11b2020c09381070c9a197480491d70cf64a4c0928199035a1dac51e40a9803e049c27e409781ea025c00f80010745025e07a805b0002017424e80970152151409d890d0272331c66188f927e104ee660813b1a4d02a600f80f500b600040a380a907ea53842668b56828f03d467340a9812e000402d80f5093a0174054813b027232fca5f8cc0827724346918d49054d02a604b800100b603d424e805d1a5202a432581470c0e07545ab801f02ae1c2a04bc0f500b6000461b8c331a5a1a145c985450a92025c61840f582be03d41c6805b024a020c09d89db2bc504ee07a8001003e0f04092808300b604ec1e684af093624a209dc38d00b627c207ac01f0d3e04ec0ac805d00b603d46a4801f024e1b5c18a815502e20decad8870307ea05ec22f87e082f70b7422d41718232007c0b841598232007c00083c106ee05c20aac05b000201745d68aaf17c200940df8bbe81eb04940aa80f501060f320aac15901ea15a4092815522f641920acc01f07f903d607a805b0002030c00f8157800204640b8819d078103d61c6890d0a8e1514999898f01ea025c68140f580b600044da4097803e1334a7083f480df020c092819926c228f200fc09701ea0fb48ba801f0106049c0ab8021071a0d940ac806f02f6000402d89e50daa056c4b180c32706103c653883d0fc63622037c157024e03d401083bb071a025c02d84af07da45d400f81af0e760ffc0be86d300de061a0d7c083024a0f320abc1270042049c19f409781ea45d4041812702be0d9404b81570e0205ee1ff84e882af05ec0af812706ca025c1dd80f52c12055c4a096070da60e3407a83ed22ea007c02d8001095e5754586806e82f7049c01081598a8a020cae341579b4e03d20aac083024a171a0a3d5af0cf503e6326837281eb017407c80f500b6341207cc0f5003e016c00089e500ba352465a95d30e9203e207ac155003e051c07a825f0aae4e0c02e8cb681eb2cf407a938282ab007c041805b000205540ab8a9f168a0ebc48693330a8a142c0ac8b6282af007c02d815682b3242c2704157997621ac6424155964e2ecc4358bce828f007c5968147170630740008ac7075e24342aa8c36828f007c5969497116220fc7f78c13165a017496a8c2881f333846138d0907d208f207ac553168d007e1f8815f071a007c02d8be8803f049c010805b02f6007c041809989d21514632401f82f607d41a48083024e02640e981250ffe0fac08c831501ea171450c873d0b8e130415c801f02ae2e7c962813502b103d6041826f00ba4d8420c92730b6e055419b8dc081330494041812701ee02641378227024e) (ReplayFast.packedGroup 6 0x15c018826701ea3764253883d19c22d3c3e480c70d9e14dc03b8231039e0544ac140f9832203e207ac14f017b0644257809184ea00040e8406595da108c55d405b803e2f045428d0d26f61634677403180ca016c0c880f9006101960a7805b80ca016c346893680b70244486854500ca007c02d80bd1b6a1e142c482d30e3a17f40f440bd8f0a0fbc34382a505a61c640c8816f2622023c24b895f09d1016e13587810122104c41e88ad266601943968589003e1b841be837f297a04f405e8ae9271e016c1f78315262233cc104403184d61e040488413107a22b4999890d00ca162407e80310dc2016c4358ae8806303f42a28785021203d401882d30e3a17f411993a6821300c415040f590a225440fd4091871a03f402b406580ca03d40c88091071a03e600c847c812303d400f8781013e16244c7933301222ba403280f503224c4400f8781013e24342a48545131e05bc7a282e71af2337a07ac01f0f02027c2c480f500ae263c5d3933281eb1e2436b80f5071a1a3438340f5803e1e0404f890d131e152466f801f0f02027c4c7858928ee2d5a032c01f0f02027ca06858900ca03e407a8a95075e263c64240f9803e1e0404f940d0b12015c01f890d266614244639477169503d600f8781013e03d4463938281eb02441c68049003e1e0404f940d0b1203e407a80fd8dae273207cc821243d03d6032839716750246024801f0f02027c2c4890d0a8a03d490f809081eb2434079c549131e337a04fc09f150d02fe4b88c26817b080404f40a196a633940548cee813f027c5e1826719ce028457c858100f222442098927046a20e441e8cf10fb21f2425381b70d9e02f44da8b551a061b5426694b30ad2126c29e40a1813e02841c68dc68143339c04f804904ce104c41e87c90142342405e890d1a0623741f440a1894e10ec67880a916a9027e02b80a1013e340c49880bd99ce5474684409f8142343402b80bd1a12027c999890d137a151407940bd978610ec2538af9112203a467840a199ce099c02b8413107a1f245aa80a919e2028425383e88143099c6738057082620f44b98b54813f343404f8af880df09a4130806f196a10ec570408b94f629ac3278a868113007c18f408784ba2dcc19684830e1d01a60438fbc80cb2ef45d48d192705006600c800100e201744d8806900ca05bc006868d0112044c18b8186811301940b7805d123e00444e840699b8e0194136816f00d2518c2f64071800e307a034c0071b8e000403880690002371c003806504da06ac0134071800e371c02e807114de022426880a1149d022602e80071b8e01c45378673042e068404483b105a9022613680071b8e00040d5933280e3001c6e3807116360194136816f12cd01c60008dc700ca09b400381ab04d2006403b8177266602243bc85150e8e0fac27888ab182a1f1c104810f01ce2fba034cb7d18920ec460b401980ca09b418a805d123e019c04581cd00321a3426186010b5201a40038b1a80d30194136805d123e019c04581cd0d1a130c30085a9062a2e7c18583250296009c0008a3d11dd00fe65c80bf1a0d00a610484ae80270bac14140078d1a1c2c02b89bb1b8e009c03880650026070411f8001095e199c2488dc700520174252800d147a0424056853120fa41ec843876b007e094400390548027004c0008dc700ca009c11b8b3706ba03f4431800d147a56e44fc868d062d004e0098001095e199c032805d123e046c08080f8802701744138065017a004c51e949b0f4e01a43478452817b01749ed402980ca05bc13680f500521e9c05e402981ea019451e8b9f000212bc6e3826d0946043407e835d00520c5cadc8178821b05bc11b40fd86ba2ba401340f580ca0004257866701e903e62db81c9094903d607e84a5147a23748bd407180ca01c459b823700020ba451e8b9f01ea00a41c995b9062e2ba207ac06500ba28f45cf874705d230040478071015a0684298907b0d9a41b41ea868f072101c602e813100ca0704022816f06ce05d45008a3c80cb017404940019b8e042402e84a700e2024c6e3843b034226c403280f508e6000408640f580ba024c0b984a700e2371c07a843b04ea0684032831502c203e4083810da98a0c4c50e8ce4820f371c00040f98b6a0b6c05a81a481eb0174049843b1ba60ff2070ca612706299a065c305079d02a60639456812f2a1c53984d714b9000657b800100ae0c7a02dcb5316962d3c284894e80af05ac57b8175192206441c680a900ee016c03f805d00ae032c0e6826d012e10f407040a99116015c57b8c9103220e3423e809700b601fc02e80cb015206542aa816c81530204070405b99222bdc0c8816b071a016a04bcb1f07622d4a02bcc9115ee06440b5838d00ae016e0ba968480af2bdc648838d00b6015c3b4802080af017453a8cb504d201fc65c805b2b0e165c45587c7114e21943ef88a910fe32c46488af702d62ea4054888b0cce03d459e882f00ee025c02b40f58d8e09a406385550d9e043416480e5046208d430584a502ba13d422b81330352123202dcc9115ee05ac65c807f196a02a4445838d01ea2b14a438ca300fe068c65a86731392016c59e8cd1182103d61c686f71e8a05d424d81cf05d20b9c34680e281530e341208caf01523d14ac340a980ba29d4074826903220e342cb84f11156)))) (q (q (ReplayFast.packedGroup 6 0x304632818701261cf4452846b00f5035657580fd152a048c57040cb8ada53fc06c937f1b4d01b6126806c8017002c81b40bb86760a5a055c16f12d901ce1a9811480db01b4039407f858e12fa035c089005310ec1368029042612bc333806b07720fc41f58315020608741c9818f0d1e01fc252820901b6291c1ca407f8ad210e2035c43b095e16c40358029042609b4526406b820a0efc06a83f480b71a3c1104029805205bc21d80ab00b61e1425786670a3e0444274402988760fc4024816f071a09b411381e507ea0ee403595e32bc206f434680cb00523f6c02393a680d705bc1c6826d044e07941fa83bf00fe487c6d08411106a20b404f80bb1a0e309c6538cfd27f21a34165806b20c902ee90f80f2805305bc055826d07d6147c05182270176019c0148314815705bc13683f503ca0124113404f943a189c378404b96da1c9a024c29b01120c54334824926be083c10f82190d1e01240278119081a0e4c431896d07d612bc055817f24fa0ab431b84d5009608b2055c0f5015614a208cc04f04924d7c1269310809f0224024868f05360c549af83c7009e022418a8669081a0dec1bf80f50156116a08bc0310785007e053925c8027007c009405d803e017204fc01f013d022e00f808a81c3007c0704113803e069a06bc01f01ad035600f80d48223007c13d4017802e1b7a029c01700a5043600f82988217007c1614109803e1482080c01f036103f600f818481f3005c0b240f5803e0a0a073c01f0961023e00f808e81cb007c18640df802e0eaa062c01f0189030e00f84ea8183007c29840bf803e19ba05ec01f2c3102ee00b83c48153005c20140a5802e0402050c0170221025e00f831a8127007c13c402b802e00aa048c01f14bd023600f8a62810f007c5354085803e29ea041c01f151501be00f8a6c80d72b64377800e80470d6c011405d889e1eb425b400f801e265a02dc05d01be01340248571062a086410783f107860f24431804f820612ba026c05d0042006406f40318d1a007c018804d009e024c2538caf175229d4570807901d201bc08787c1101e016c0358cad0106304415d95b104464abc0534083975232b47ef8c110c9e02141c08cba80d70a441bd8edf18aa0aac608806b060a093c292405b803e00c402683fb009f129c53a8cad195e01bc21d8b3d018e515c3e0888f1ba610ec59e8cbb05b2020a026c04d009e0afc02b404f803e01341c683fa809b0134018801f175229d465a8c1100de016c5708079009e32e40528cbb0ee6045c656405b80623044026803101f20ee463382811751013e0e58e4a809b00c465a8b3d009a013c3e388ab010e01fc02d40878062525c42b8cba80b732e445e87952b0e51dc659404f80622cf400f804d196a29d465680c71ca608c415f807f2435013600f8031167a29d45d48ae100f201343678cac809b00c45708b3d196a007c53a8ba90f8a1f0c3e387d90fbe22aca4b8e4b197632e436b868d0a86319c0da8417018624ec6594031803e00c402d838d009a013c0c28087177a2a0c5798079050a0422043c087094e007c026804f030a016c1c6808d081e20f43e4809101525862048c6cf01e9023600f818504ae0a1c5a44087803e0134027818500b6297453d8087011a2a143bd88d701822a02046ca53071a1b5c1dd8a71081e20f43f1868701720a8438e8a731502153c669408794f6294c52e878d06d22a1c7f78559107a021c3f18a81011a1b5c1dd8a7119a629cc34387fc811b2a0452e8a871fde20e443f8a5307922a141a483390ac229fca6584bb1322538404b404f809a016c1c6801f077a0234253804f14ba29ec53e8a8504fe20f44198dd3150e0b641518a80809f02346e9804d011a016c1dc838d04ce103c41e801f094e0ef43e480a10ef6027c04886b704ce1e349b982a30a8a082c5a6804f19bd024659a804f18e1023602d83bd009a0e34018801f15062d3c683827f107a0234684804f19c10236018804d169e016c1de8d07071a09fc41e808d19fa007c5418ce118e625ca046c78512a10136048843b0062016c67083bd1a0e0e3400f8a8304ce376441e87c9009a164c613404d812210ec018805b017a33840268d0907de329c3c28667077a341c1c6801f1506099c6ec8835105a20f43e4826d01ca039c4318c5703ce33f4613871701920bc4085837d00ee0c0c179812d0cbd013621d83bd1a0e0e3400f8a8304ce376441b88e5077231e403f826d0d6e013467e88dd03ce02ec0468862817b007c018809108762a0c02d83bd00fe06441c68ced124e01dc9884091806224c4670803112622ef400f8a8315e601e44a4805b071a02f41e480a51a12024447940bd806224c45de801f15062bcc03c894900b60e341dd8d071bb2024641e87c902160324613405b80b603e40a7405b80b61b9402b877b012200c400f814f280e03f419082671bb220d441680bd169e043467680e9017d0436133866719c2031c29b8231064e34243c282a105a6329c38881d8817b129c05e4109969e1b3c67040f5a602336a054c0a915da01e45db405b8122007c02d89cd1509016e048803100b62734683405b81ea03e4253857129b6015c02d40f584ce00c407a80571a0e129c14280a081eb2734048c031003e1b5c0a7819101fa03d40488d0681fb06440488a8281eb1dec0a780f90dae) (q (ReplayFast.packedGroup 6 0x1ca4253953d0d1e1a343b5805b0006004c36a838f00320f041f68b57006e03745f440138002004c00cc0290181004e1e483c707d6562c2fa80c4800f001c004c00101a1001e003800100122ed2003c0070002002601c868d0ed62292003c025255e129caf040038042000601c867300ee1d5c00c8013008a011c0088007005a00bc00080ad298a0e24125842d0dda0024001848923c61ee401882df0d1e0e1a017c011020d00b60388011a766023c3ab801900260114023802f005a004401d8cad168e0e3403b8905007d00ee216892b1591004600c8013002200ec01e87890d1a086a01ec02d195a00645a3802f071a01dc01f803d121900fe6568d2501061dec21e8c1e807b151400c8013008e0114274403b805e12bc33385b1094900b601c80190026011c01d868d01c648bc34780451432276c484802f095e199c9d9838d005a068404795e100620aec156803f022e00f42ba872d07da0e4421280731a9500fe33393b3038e0e3400c80390b6204dc1f2804b069e352a01ec03901c600e42e38909084a1bbc01f8567006d00ee9d9802f095e127c22e80190026004434781c3016627ec07a402fa76600643ab878d094e4dcc01792af08e2158c5c2402f8d1a00bc9d980190026011c9178589034200e433985c701c600ec2f3805900721bbc212403b805e129c3c680190026011c008803900760e8401e845501b2428a01dd3b30d1a0064009803b08ba00bc01c80470182010401e84552145010601c80e30b8e4ecc3c69373094e006493f92f900da16d42968dd301be0484212403b862a4ecc343878d26e6071c00c80130eae023c018803b0a6a0e1a01dc24700760c4201ec0390f4500be00c8b4727660bf4656878d26e615141c6802e80770f6c1fc87d503e500be0428b4680271a3497480632766004c01d84af0082010c0e18359007a371c003922f034201dc01c8057000202b4001802f2bc5010e974806300ce03d201ec03b095e4ba4031804100ce4ecc22e81c301e900ee18a93b325d2019c04782b504ea0a8c97480632766284c0894013a5d2018c0338757011e4ecc4cc85ad062a0ad4009803b095e09d4509403b862a4ba403380a3276600e46e1803d0076030424a40418cce06e201ed3b30076371c01c8bc10202013a01dc1c5040d00669d98029003100e6024804c806f32ec6848781013d00ae3c483bb0525009e824840922290036292804900410026acb920b2be2029a001c009147a0034001905f20fe18c40208429211253140c586ad05f219cc04b400d801228f424a8b768013010484385d121122e7c24a90550bd200340138d390012556a013d0890fd20be45da864d2a7a0c7483e400d892a10a462e4009808254f4957907d0922062402f88a30c9a281442c40038ed628f484580210d46019c9d980530159000612580010042000c8e6800920f6010c06691d5029a028c05691cb007a0034896805f1bc60b42006c14d173e456c18a80ad05f22c5c8ec40098006000401091d7019a186c9388009173e456c01583148013000c010800124e2475c8e68629019a186c896833304fa047c0488d3d0fe2096c94592a5062a119417c81830931000e0018001004200248ad831523ae599483d80cd0c360be447583490056009c0068b2c804f59941c4803b20f6031c8e58027032e01bc2768a07239d00ae315809b05f20b5c94f88c900f64c62004d5610007000401091d7019a186c8ea917f013a599483d803900560114056834f26561fc43fc928b0f7a00dc8ad876b0fd244b419982f90bd21e740c180092396000c8e9838925bd00deb32907b23ae45fc0158045015a0d3c99587f1253e599483d91d71bc63dc2015d66520f645fc8eb80cd0c36475405487f10ff21fd494f9307033600ac199876b1fea456c3d7807c8057036c3de928b2cca41ec05080ad0056456c315803701dd00aeb32907b00721dac3f480b7225a0be43ce818300a2472c015849b2a623abc02e40a1902e599483d80a105f21fa48ad862b23b213ec07740a1807223ac8ad876b26c202dc89683cb0f3a04ac02880a1239d02a68bf91d720224cac199834f00ce3fd405681c100fa02c418580a8813b00048bf8021019a186c8e6809d20f621048ad80cf01e600f406940cf800241ec3f880cf26bd03ce147834f01a7053405640cf800200840668019253e0db4460409d800200848eb91cd0c5210748bf80cd0c364754765803924e20274079915b01fa1fc43fc87f5254a1ef49838465019e034c7d093270cae03a4389825b021e19dc33a84990f8205042f3869d0fdd03f68088b9f066503ce00091d70c3603cc0cd932a81e71fc43fa929f260e0432077d1d30076472c20d85e70fde1a648ec40db8bce028c8e540cd830221041da400d80320222000c0db0042542438580cd004e003426f814d05d24ecc26e80011be22ba4adc849509161bfa06dc0212a120334385830105be2f0201bc48b006d033e2418522806f07f401b80ce81b303bc91a40d5a0363ee4241902a810b0214207883d01824b0a040c08519ca1dec0408c1e8173000421d8dd31a85000613a800102ce0742000c1c500020222049c56b243d01ee3398088802f355c5eb870b01721c2c0248da726fe1514369878307e20fb41b28137002e1c2c1b294ff095d005e3858017071a0e3c06a8089094e) (ReplayFast.packedGroup 5 0x1ac3f88101007242f48549075213e1074314869924fa1fbc2f490588013006400380390002283400380190072000c346801f0042007400d80ab058e0024013825506b63722004c019004a00e401080b909be0022010c003003a0064346800700720f241e393b3061e0d241af8369003e006c0138a0d100e1fc440b86b320ea01848df401d80321a34003801f0006000400d82c7003a0e340c34009801242e200ec00100321a340038039003e006c1638021004a0072010c0070032000400d868d003e000c01c85c7058e008425386e50ce6137c013959118d20b8c506834900aa008c2f384d92471008601c962d002a171a00cc019195a56cc670843b094e03046e98108803300640108931168d00665758003071a32b40178cad01ca2bac001838d0031008600393b300420d2405e803900590086010800307821b5c0fa805b09560ff2017d3330215008605e80010006001c01c83c9015e0d24010402d815e008601c867320563ee480d86290455007692390b90906496a00dc03901a9004e0c38bb4800f001c0014009817e009407095b3018e2c92003c01300360efc004868d094e0e340038c27183e578c0eb855302b6369c01b401b800e00242538031071a0f040148b2d15de2ff46138c1f0e6a304200cc40f107a1f2499987db290a020a009c009094e001c1c68c27183e18f4009802903dd004e1c695e2802300e45114009800e307c0038087000e3084257878d000e115c5bb8031180a04fc5f8800900220f4c238801b072900466088b7701d2235c0978c2d01861dd421d889100c9002625792af0d1a19a40038b770002002401c80f5122a05a4452864101fe030c07c80348013000c18a8669255e002448a863700b61d44009831101f611c4123868d002200641e183790c41006695783150cd2002448a8637062203ec238805b0ea2004c0788252802735a41e440118072024c7e083f50176050a004c22f255e0c5400883c907821e240044011845e00444ee853325ee0bfa008c01307860c5495780190da627ec3688011003a36ec310401980260f0c3c4822f080e14141444013862a4abc1be83750556004402d84770c41004697b826d0169001e0018011000d00261768577142a1c741fa4007800e00e43468ad90d1e00c400481eb1326179c0098019078200a4129801507a1006637280390a4a2b641a48094802700e456c80130a49002600380390d1a00c4292831505f22b64339922f1a5e00cc93e89930012004e1e383c303420d2403f4009800e00e43468ad900620c5417c86730a4a48bc697803324fa264c2f381350ffe0a2a003c009000e4abc000936122f6))) (q (ReplayFast.packedGroup 4 0x7c25380e70181007e00a8003003a0eec09b801b000e12bc15680110d1a0074004960d1489007600f8002802300243468007007203dc00895b1114a136426f80a709060c24384807513d1006e60f80bd15d6000c9d9801b003a007e01883c6803b129c3c68cad00060e341318015081e20f43e48365019620145a380d7001a2e7c34695b1202e022a00dc01500064ecc0068b9f00121a3400d960d1619006e10a94b6802b0054346800307920f9c1e0400b8906002a00ac003022e000400d801d003e00e400a851f0d1a2f5c17f401f8d1a000c1c68007007203dc0c3401d8036000400181a10d1a001c01c878d26e602e412a801501c6109450c82250b89006e00080030342002401c801b0b121e3405c937304ea1a1c93693f704aa00541f286e518e203ac30e401b895e1a1c00080030012001c014801d27ee4d44252801f00362ba437c84d90d0e0bfa00dc00300521a3c346838d000e00546ab811d0e7e150400d401f81320076001868f003a045c34685e3000600a400385b10e0a06ec50084ce803b000c014868700020024346838d000e137c26e80a50df21294574865f1aae581c29d801b83ee07b200cc30924a9002600380390032171c01081a10006006434680070072007c2e9800100360b1c004834907720d7c403807f141a) (q (ReplayFast.packedGroup 3 0xc00a836506be0004009801103421a340038039114a56c4241806113d225dc00c40058002000c00a801106ca0efc5cf80050016002461540058072000400380130d1a000c07b8011005203040024009801200e4076800d0326003a005c01300121a3400386ef00320b1c01c800b1f7d004e0088003005200541df8bc1071a2ed4009808d17522c7c253877b018e08ec5db4011802202343468015003a004400f84a70036035c5bb8bb7002e0fc446b80c901d210a458f84591775004600a8003003a007c34684a7026e006c01c8d5701ce00440158305004201a4011808b170a28d45ae80790019008e2b696068043) (ReplayFast.packedGroup 2 0x44803900061a3400a80110772004c000802906ca4d443478005000e4dcc13a873b0a060022003c0150022000c014800100260ee43468007007212bc156800981822292002c003002200140148c85000600540088029000a2d1c65683bf26e615140404005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35463 : (runProg 6 (evenMask 217) (s35463,get4 s35463 0) p35463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h84 h86 h88 h94 h96 h100 h102 h104 h106 h108 h118 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z6819,(R u1 Z3 1)⟩,⟨Z693,(R (R Z4560 u36 36) u100 100),(R (R Z7680 u108 108) u118 118),Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6108,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3722,Z6976,(R Z165 u36 36)⟩,⟨(R u18 Z875 18),(R (R Z4863 u36 36) u100 100),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1933,(R Z5555 u102 102),Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u40 40),Z6311,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,Z7129,(R u79 Z344 79)⟩,⟨(R Z1153 u24 24),(R Z5027 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2237 u108 108),(R (R Z5781 u36 36) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3106,Z6547,Z3106,Z3106⟩⟩,⟨⟨Z512,(R Z4234 u84 84),Z7569,Z512⟩,⟨Z1381,(R (R Z5206 u84 84) u86 86),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5995,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6680 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R Z6862 u122 122),(R u65 Z27 65)⟩,⟨Z715,Z4638,(R Z7747 u122 122),Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6136,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3749,Z7006,(R u1 Z207 1)⟩,⟨Z936,(R (R Z4921 u84 84) u86 86),Z936,Z936⟩,⟨(R u104 Z2009 104),Z5645,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2930 49),Z6404,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z393 88),(R Z3986 u86 86),Z7304,(R u88 Z393 88)⟩,⟨Z1235,(R (R Z5064 u84 84) u102 102),Z1235,Z1235⟩,⟨Z2304,(R Z5810 u102 102),Z2304,Z2304⟩,⟨(R u127 Z3162 127),Z6570,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,(R Z4282 u86 86),(R Z7600 u108 108),Z565⟩,⟨Z1404,(R Z5245 u84 84),Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z6020,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R Z6706 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3620,Z6891,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z745 79),Z4712,Z7805,(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R Z5404 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2756,(R Z6166 u122 122),Z2756,Z2756⟩⟩,⟨⟨Z256,Z3794,Z7031,Z256⟩,⟨Z980,(R Z4948 u86 86),Z980,Z980⟩,⟨Z2099,(R (R Z5721 u96 96) u102 102),Z2099,Z2099⟩,⟨(R Z2991 u42 42),(R Z6444 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4078 u96 96),Z7367,(R u65 Z440 65)⟩,⟨Z1283,(R Z5145 u96 96),Z1283,Z1283⟩,⟨Z2345,Z5863,Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z6600 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z602,Z4400,(R (R Z7626 u108 108) u122 122),Z602⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R (R Z5275 u36 36) u84 84) u100 100),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2536 113),Z6052,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,Z6732,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z113,Z3670,Z6936,Z113⟩,⟨(R u15 Z763 15),(R (R Z4773 u84 84) u96 96),(R Z7849 u118 118),(R u15 Z763 15)⟩,⟨Z1892,(R (R Z5511 u36 36) u100 100),Z1892,Z1892⟩,⟨(R u63 Z2826 63),Z6272,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3837,Z7099,(R (R Z298 u86 86) u102 102)⟩,⟨Z1065,(R (R (R Z5002 u36 36) u96 96) u100 100),Z1065,Z1065⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R Z5757 u36 36) u100 100) u102 102),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u127 Z3063 127),Z6477,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z488,Z4140,(R Z7429 u108 108),Z488⟩,⟨Z1317,Z5179,Z1317,Z1317⟩,⟨(R u106 Z2375 106),Z5956,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3257 127),(R Z6654 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4492,Z7656,(R u79 Z645 79)⟩,⟨Z1490,(R Z5309 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2570 113),(R Z6083 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,(R Z6778 u122 122),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R Z6827 u118 118),(R u1 Z8 1)⟩,⟨(R Z697 u30 30),(R (R Z4576 u36 36) u100 100),(R Z7684 u122 122),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5348 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2654,Z6117,Z2654,Z2654⟩⟩,⟨⟨Z178,Z3729,(R Z6980 u118 118),Z178⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z4870 u102 102),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1943,Z5577,Z1943,Z1943⟩,⟨(R u104 Z2902 104),Z6327,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z354,Z3880,(R Z7144 u122 122),Z354⟩,⟨(R u88 Z1159 88),Z5032,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2248,(R (R Z5785 u36 36) u100 100),Z2248,Z2248⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6552 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4255 u86 86),(R Z7576 u118 118),(R u15 Z530 15)⟩,⟨Z1392,(R Z5222 u84 84),Z1392,Z1392⟩,⟨Z2454,Z6000,Z2454,Z2454⟩,⟨(R u127 Z3295 127),(R (R Z6686 u108 108) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R Z6875 u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z726 15),Z4676,(R (R Z7761 u108 108) u118 118),(R u15 Z726 15)⟩,⟨Z1712,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6147,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z7011 u108 108),(R u65 Z225 65)⟩,⟨Z960,(R (R (R Z4927 u36 36) u84 84) u100 100),Z960,Z960⟩,⟨(R u104 Z2065 104),(R Z5676 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),Z6412,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4018,(R Z7330 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1241,(R Z5075 u86 86),Z1241,Z1241⟩,⟨Z2319,(R Z5815 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6580,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,(R Z4300 u86 86),Z7606,Z579⟩,⟨Z1408,(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),Z1408,Z1408⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6025 u122 122),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3341,(R (R Z6711 u118 118) u122 122),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R Z6896 u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z749 79),Z4726,(R Z7809 u108 108),(R u79 Z749 79)⟩,⟨Z1791,(R Z5413 u86 86),Z1791,Z1791⟩,⟨Z2767,Z6236,Z2767,Z2767⟩⟩,⟨⟨Z263,Z3810,(R (R Z7036 u118 118) u122 122),Z263⟩,⟨Z990,Z4966,Z990,Z990⟩,⟨(R Z2107 u42 42),(R Z5740 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6448 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4092,(R Z7389 u108 108),(R u65 Z449 65)⟩,⟨Z1288,(R (R Z5149 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2351,Z5870,Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z6611 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z612,Z4424,(R (R Z7632 u118 118) u122 122),Z612⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5281 u84 84) u102 102),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2540 113),Z6062,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z6739,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,Z6943,(R u65 Z118 65)⟩,⟨(R u15 Z767 15),(R (R Z4788 u86 86) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,(R (R Z5533 u96 96) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z6280,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3849,Z7104,(R u15 Z309 15)⟩,⟨(R Z1072 u86 86),(R Z5010 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R Z5762 u36 36) u100 100),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨Z3082,Z6484,Z3082,Z3082⟩⟩,⟨⟨(R u106 Z495 106),Z4172,(R Z7433 u122 122),(R u106 Z495 106)⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨(R u106 Z2381 106),Z5960,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3261 127),Z6660,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4506,(R Z7662 u108 108),(R u79 Z656 79)⟩,⟨Z1499,(R Z5313 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z6089,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,Z6785,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,Z6848,(R u65 Z19 65)⟩,⟨Z706,(R Z4600 u102 102),Z7733,Z706⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2669,Z6122,Z2669,Z2669⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3735,Z6995,(R (R Z191 u84 84) u100 100)⟩,⟨Z917,Z4907,Z917,Z917⟩,⟨Z1977,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1977,Z1977⟩,⟨Z2912,Z6335,Z2912,Z2912⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3884,(R Z7151 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨Z1181,Z5045,Z1181,Z1181⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5791 u102 102),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3124,Z6559,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z544 79),(R Z4263 u86 86),Z7591,(R u79 Z544 79)⟩,⟨Z1396,(R Z5231 u84 84),Z1396,Z1396⟩,⟨(R Z2476 u40 40),(R Z6009 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3317,Z6692,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z6880 u122 122),(R u1 Z37 1)⟩,⟨(R u15 Z732 15),Z4686,(R (R Z7768 u118 118) u122 122),(R u15 Z732 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5385 u86 86) u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),(R Z6152 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R Z7015 u122 122),(R u65 Z233 65)⟩,⟨(R Z966 u84 84),(R Z4934 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2966,Z6428,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),Z4038,(R Z7338 u108 108),(R u1 Z414 1)⟩,⟨(R Z1259 u17 17),(R Z5086 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2329,Z5829,Z2329,Z2329⟩,⟨Z3188,Z6588,Z3188,Z3188⟩⟩,⟨⟨Z585,(R Z4310 u86 86),(R Z7611 u122 122),Z585⟩,⟨Z1412,(R (R Z5266 u84 84) u96 96),Z1412,Z1412⟩,⟨(R u113 Z2528 113),Z6030,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,Z6716,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z6917,Z88⟩,⟨(R u79 Z753 79),(R Z4740 u96 96),(R Z7813 u118 118),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),Z5418,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2774,Z6248,Z2774,Z2774⟩⟩,⟨⟨Z270,Z3817,Z7065,Z270⟩,⟨Z1038,Z4973,Z1038,Z1038⟩,⟨(R u106 Z2113 106),(R Z5747 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3045 127),Z6456,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,Z4106,(R Z7396 u122 122),Z459⟩,⟨(R u18 Z1297 18),(R (R Z5154 u36 36) u100 100),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2358,Z5890,Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z6618,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4448,(R Z7647 u108 108),(R Z616 u108 108)⟩,⟨(R Z1470 u30 30),(R Z5288 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2544 49),Z6068,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z6746 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,Z6962,(R u65 Z129 65)⟩,⟨(R u79 Z788 79),(R (R Z4816 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),(R (R (R Z5542 u36 36) u100 100) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z6287 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3860,Z7109,(R u15 Z320 15)⟩,⟨(R u18 Z1083 18),(R (R Z5016 u36 36) u100 100),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2198,(R (R Z5767 u36 36) u100 100),Z2198,Z2198⟩,⟨Z3086,(R Z6491 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z499,Z4188,Z7465,Z499⟩,⟨Z1364,(R (R Z5195 u84 84) u86 86),Z1364,Z1364⟩,⟨Z2390,Z5972,Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R Z6668 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4522 u96 96),(R Z7666 u122 122),(R u79 Z660 79)⟩,⟨(R u94 Z1545 94),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2610 49),(R Z6094 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z6792 u122 122),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z6857,(R u65 Z23 65)⟩,⟨(R u94 Z711 94),Z4628,(R Z7743 u108 108),(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5370 u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,Z6131,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z199 1),Z3742,(R Z6999 u118 118),(R u1 Z199 1)⟩,⟨Z925,Z4916,Z925,Z925⟩,⟨(R Z2002 u40 40),(R (R Z5613 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6344 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3974,Z7167,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5054,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5806 u102 102),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3151 127),(R Z6564 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4271 u86 86) u96 96),(R Z7595 u118 118),(R u79 Z555 79)⟩,⟨Z1400,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1400,Z1400⟩,⟨(R u104 Z2494 104),Z6015,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3322,(R Z6700 u122 122),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3616,Z6885,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z741 15),Z4698,(R Z7782 u108 108),(R u15 Z741 15)⟩,⟨Z1765,(R Z5391 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6160,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3771,(R Z7027 u108 108),Z244⟩,⟨(R u18 Z973 18),(R (R Z4941 u86 86) u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R Z2986 u42 42),Z6436,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4058 u86 86),(R Z7342 u122 122),(R u1 Z424 1)⟩,⟨Z1265,Z5111,Z1265,Z1265⟩,⟨Z2341,Z5855,Z2341,Z2341⟩,⟨(R Z3201 u30 30),(R Z6595 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z591,(R Z4378 u96 96),(R Z7621 u118 118),Z591⟩,⟨Z1423,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1423,Z1423⟩,⟨(R u113 Z2532 113),Z6040,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R Z6726 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R Z6927 u108 108),(R u1 Z100 1)⟩,⟨(R u15 Z759 15),(R Z4751 u84 84),(R Z7843 u108 108),(R u15 Z759 15)⟩,⟨Z1873,(R Z5475 u102 102),Z1873,Z1873⟩,⟨Z2806,Z6262,Z2806,Z2806⟩⟩,⟨⟨(R Z294 u86 86),Z3829,(R Z7081 u122 122),(R Z294 u86 86)⟩,⟨(R Z1048 u17 17),(R Z4980 u96 96),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2167 106),(R Z5751 u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3056 127),(R Z6473 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4116,(R Z7422 u122 122),(R Z483 u42 42)⟩,⟨Z1304,(R Z5161 u102 102),Z1304,Z1304⟩,⟨Z2368,Z5915,Z2368,Z2368⟩,⟨(R u127 Z3253 127),(R Z6624 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4464,(R Z7651 u122 122),(R u15 Z621 15)⟩,⟨(R u94 Z1480 94),(R Z5303 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6078,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3434,(R Z6774 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3704,(R Z6970 u122 122),Z158⟩,⟨(R Z810 u96 96),(R Z4855 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1929,(R (R Z5547 u36 36) u100 100),Z1929,Z1929⟩,⟨(R Z2881 u24 24),(R Z6292 u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,Z7114,(R u79 Z335 79)⟩,⟨Z1129,(R (R Z5020 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2229,(R (R Z5777 u36 36) u100 100),Z2229,Z2229⟩,⟨Z3092,Z6538,Z3092,Z3092⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z7486 u118 118),(R u106 Z503 106)⟩,⟨Z1371,(R (R (R Z5199 u84 84) u86 86) u102 102),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5990,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6675 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z682,(R Z4548 u96 96),(R Z7676 u118 118),Z682⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5328 u86 86),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2624 113),(R Z6099 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R Z6813 u108 108),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z6824 u108 108),(R u1 Z4 1)⟩,⟨(R Z694 u30 30),(R (R Z4568 u36 36) u100 100),(R (R Z7681 u108 108) u122 122),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5341 u86 86) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6110,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3725,(R Z6977 u108 108),(R Z166 u36 36)⟩,⟨(R u18 Z878 18),(R (R Z4864 u36 36) u100 100),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1934,Z5564,Z1934,Z1934⟩,⟨(R u104 Z2891 104),Z6312,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3876,(R Z7135 u118 118),(R u79 Z346 79)⟩,⟨(R Z1154 u24 24),(R Z5028 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2238 u108 108),(R (R Z5782 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3115,Z6548,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z517 15),(R Z4238 u84 84),Z7572,(R u15 Z517 15)⟩,⟨Z1388,(R (R Z5207 u84 84) u86 86),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5996,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z6682 u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z6869 u108 108),(R u65 Z28 65)⟩,⟨(R u94 Z716 94),Z4642,(R Z7757 u118 118),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6138,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3756,(R Z7007 u118 118),(R u1 Z211 1)⟩,⟨Z937,(R Z4923 u84 84),Z937,Z937⟩,⟨(R u104 Z2010 104),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),Z6409,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z394 104),Z4000,(R Z7305 u118 118),(R u104 Z394 104)⟩,⟨Z1236,(R Z5068 u84 84),Z1236,Z1236⟩,⟨Z2312,(R Z5811 u102 102),Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z6571,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,(R Z4290 u86 86),Z7601,Z567⟩,⟨Z1405,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1405,Z1405⟩,⟨(R u49 Z2514 49),(R Z6022 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z6707 u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z6892,(R u65 Z62 65)⟩,⟨(R u79 Z746 79),Z4714,(R Z7806 u118 118),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R Z5406 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2757,(R Z6167 u122 122),Z2757,Z2757⟩⟩,⟨⟨Z260,Z3797,(R Z7032 u118 118),Z260⟩,⟨(R u18 Z984 18),(R Z4949 u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2102,(R (R Z5722 u96 96) u102 102),Z2102,Z2102⟩,⟨Z3018,(R Z6445 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R Z4080 u96 96),(R Z7368 u118 118),(R u65 Z441 65)⟩,⟨Z1285,(R Z5146 u96 96),Z1285,Z1285⟩,⟨Z2347,Z5864,Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z6607,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z603,Z4406,Z7627,Z603⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5276 u36 36) u84 84) u100 100),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2537 113),Z6054,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,Z6733,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,Z6937,(R u65 Z115 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z7850 u122 122),(R u15 Z764 15)⟩,⟨Z1893,Z5519,Z1893,Z1893⟩,⟨(R u127 Z2834 127),(R Z6274 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3842,Z7101,(R (R Z299 u86 86) u102 102)⟩,⟨Z1069,(R (R Z5003 u96 96) u102 102),Z1069,Z1069⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R Z5758 u36 36) u100 100) u102 102),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨Z3068,Z6480,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z489 106),(R Z4146 u96 96),Z7430,(R u106 Z489 106)⟩,⟨(R u94 Z1320 94),Z5182,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2377,Z5957,Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z6655 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4498,(R Z7658 u118 118),(R u79 Z646 79)⟩,⟨Z1491,(R Z5310 u84 84),Z1491,Z1491⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),(R Z6084 u108 108),(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3456,Z6780,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R Z6828 u122 122),(R u1 Z9 1)⟩,⟨Z702,(R (R Z4578 u36 36) u100 100),(R Z7685 u118 118),Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2662,Z6118,Z2662,Z2662⟩⟩,⟨⟨(R Z188 u84 84),Z3730,(R Z6981 u122 122),(R Z188 u84 84)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4872 u102 102),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1944,Z5581,Z1944,Z1944⟩,⟨(R u88 Z2903 88),Z6328,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3881,(R Z7147 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 Z1161 88),Z5034,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2249,(R (R Z5787 u36 36) u100 100),Z2249,Z2249⟩,⟨(R (R Z3121 u108 108) u122 122),Z6555,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4258 u86 86),(R Z7577 u122 122),(R u15 Z531 15)⟩,⟨Z1393,(R (R Z5224 u84 84) u96 96),Z1393,Z1393⟩,⟨Z2466,Z6006,Z2466,Z2466⟩,⟨(R u127 Z3296 127),(R (R Z6688 u108 108) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R (R Z6876 u108 108) u118 118),(R u65 Z34 65)⟩,⟨(R u15 Z727 15),Z4678,Z7763,(R u15 Z727 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R Z5380 u36 36) u86 86) u100 100),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),Z6148,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z7012,(R u65 Z226 65)⟩,⟨Z961,(R (R Z4928 u84 84) u102 102),Z961,Z961⟩,⟨(R u104 Z2066 104),Z5699,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2955 113),Z6414,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4028,(R Z7331 u122 122),Z406⟩,⟨Z1242,(R (R Z5077 u86 86) u96 96),Z1242,Z1242⟩,⟨Z2326,Z5823,Z2326,Z2326⟩,⟨Z3175,(R Z6583 u108 108),Z3175,Z3175⟩⟩,⟨⟨Z580,(R Z4302 u86 86),(R Z7607 u108 108),Z580⟩,⟨Z1409,(R (R (R Z5259 u84 84) u96 96) u102 102),Z1409,Z1409⟩,⟨(R u113 Z2525 113),(R Z6026 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3342,(R (R Z6712 u118 118) u122 122),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,Z6898,(R u65 Z68 65)⟩,⟨(R u79 Z750 79),Z4732,(R (R Z7810 u108 108) u118 118),(R u79 Z750 79)⟩,⟨Z1809,(R Z5414 u86 86),Z1809,Z1809⟩,⟨Z2768,Z6242,Z2768,Z2768⟩⟩,⟨⟨Z267,Z3813,Z7055,Z267⟩,⟨Z1023,(R Z4968 u96 96),Z1023,Z1023⟩,⟨(R Z2108 u42 42),(R Z5743 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3031 63),Z6453,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4098,(R (R Z7390 u108 108) u118 118),(R u65 Z450 65)⟩,⟨(R u18 Z1290 18),(R (R Z5151 u36 36) u100 100),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2352,Z5875,Z2352,Z2352⟩,⟨(R u63 Z3241 63),(R Z6612 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4428 u96 96),Z7643,(R Z613 u108 108)⟩,⟨Z1447,(R (R Z5282 u84 84) u102 102),Z1447,Z1447⟩,⟨Z2541,Z6063,Z2541,Z2541⟩,⟨Z3399,Z6740,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R Z6945 u122 122),(R u65 Z126 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,(R Z5538 u96 96),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6282,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R Z7105 u118 118),(R u15 Z315 15)⟩,⟨(R Z1074 u86 86),(R (R (R Z5012 u36 36) u100 100) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,(R (R Z5763 u36 36) u100 100),Z2189,Z2189⟩,⟨Z3083,(R Z6487 u118 118),Z3083,Z3083⟩⟩,⟨⟨Z496,Z4176,(R Z7451 u118 118),Z496⟩,⟨Z1343,Z5189,Z1343,Z1343⟩,⟨Z2384,Z5967,Z2384,Z2384⟩,⟨(R u127 Z3263 127),Z6663,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4508,Z7663,(R u79 Z657 79)⟩,⟨(R u94 Z1532 94),(R Z5314 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2606 49),Z6090,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3464,(R Z6788 u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R Z6851 u108 108),(R u65 Z20 65)⟩,⟨(R u94 Z707 94),(R Z4606 u102 102),(R Z7739 u118 118),(R u94 Z707 94)⟩,⟨(R Z1629 u30 30),(R (R (R Z5364 u86 86) u96 96) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2670 u36 36),Z6123,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3738,(R Z6996 u108 108),(R (R Z192 u84 84) u100 100)⟩,⟨Z922,(R Z4910 u96 96),Z922,Z922⟩,⟨Z1989,(R (R Z5599 u96 96) u102 102),Z1989,Z1989⟩,⟨(R u49 Z2914 49),Z6336,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z380,Z3885,(R Z7162 u122 122),Z380⟩,⟨(R u88 Z1218 88),Z5047,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5802 u102 102),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3127 63),Z6560,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4266 u86 86),(R Z7592 u108 108),(R u79 Z545 79)⟩,⟨Z1397,(R Z5234 u84 84),Z1397,Z1397⟩,⟨Z2477,(R Z6011 u108 108),Z2477,Z2477⟩,⟨Z3318,(R Z6695 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3613,(R Z6881 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z734 15),Z4688,Z7773,(R u15 Z734 15)⟩,⟨(R Z1737 u42 42),(R (R Z5386 u86 86) u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2738 113),Z6155,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7024,(R u65 Z237 65)⟩,⟨(R Z967 u84 84),(R Z4935 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2969,(R Z6430 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z415 1),Z4044,Z7339,(R u1 Z415 1)⟩,⟨(R Z1260 u17 17),(R Z5104 u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2330,Z5833,Z2330,Z2330⟩,⟨Z3194,Z6591,Z3194,Z3194⟩⟩,⟨⟨Z588,(R (R Z4330 u36 36) u100 100),(R Z7618 u108 108),Z588⟩,⟨Z1413,(R (R Z5267 u84 84) u96 96),Z1413,Z1413⟩,⟨(R u113 Z2529 113),Z6031,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,Z6719,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,Z6919,(R u1 Z89 1)⟩,⟨(R u79 Z754 79),(R (R Z4741 u36 36) u100 100),(R Z7815 u118 118),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R (R Z5421 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2775,Z6254,Z2775,Z2775⟩⟩,⟨⟨Z272,Z3823,(R Z7067 u122 122),Z272⟩,⟨(R Z1044 u17 17),Z4975,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u106 Z2115 106),(R Z5748 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3049 127),Z6460,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,Z4108,(R (R Z7397 u118 118) u122 122),Z471⟩,⟨Z1298,(R (R Z5155 u36 36) u100 100),Z1298,Z1298⟩,⟨Z2362,Z5891,Z2362,Z2362⟩,⟨(R u127 Z3250 127),Z6619,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4452,Z7648,(R Z617 u108 108)⟩,⟨(R Z1471 u30 30),(R Z5299 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6070,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3420,(R Z6747 u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,Z6965,(R u65 Z130 65)⟩,⟨(R u79 Z789 79),(R (R Z4839 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1920 u102 102),(R (R Z5543 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,(R Z6288 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3861,Z7110,(R u79 Z328 79)⟩,⟨Z1086,(R (R Z5017 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2204,(R (R Z5774 u36 36) u100 100),Z2204,Z2204⟩,⟨Z3087,(R Z6492 u122 122),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4190 u84 84) u86 86),(R Z7478 u122 122),(R u106 Z500 106)⟩,⟨Z1366,(R (R Z5196 u84 84) u86 86),Z1366,Z1366⟩,⟨(R u106 Z2393 106),Z5978,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3267 63),(R Z6671 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,(R Z4534 u96 96),(R Z7673 u108 108),Z669⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5321 u86 86),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2621 113),(R Z6095 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,Z6808,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R Z6858 u108 108),(R u65 Z24 65)⟩,⟨Z712,Z4630,Z7744,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5371 u86 86) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u100 100),Z6132,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3745,(R Z7000 u122 122),(R u1 Z200 1)⟩,⟨Z926,Z4917,Z926,Z926⟩,⟨(R u104 Z2004 104),(R (R Z5615 u36 36) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2926 49),(R Z6346 u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z390,Z3976,(R Z7169 u122 122),Z390⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5057 u84 84) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2295,(R Z5807 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6566 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R Z7596 u122 122),(R u79 Z556 79)⟩,⟨Z1401,(R (R Z5238 u84 84) u102 102),Z1401,Z1401⟩,⟨(R u104 Z2495 104),Z6016,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3323,(R Z6702 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z6886,(R u1 Z42 1)⟩,⟨(R u79 Z742 79),Z4704,(R Z7787 u108 108),(R u79 Z742 79)⟩,⟨Z1782,(R Z5392 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2745 113),(R Z6162 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3773,(R Z7028 u108 108),Z247⟩,⟨(R u18 Z974 18),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2083,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2083,Z2083⟩,⟨(R Z2988 u42 42),Z6438,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4060 u86 86),Z7354,(R u1 Z426 1)⟩,⟨Z1267,(R (R Z5117 u36 36) u100 100),Z1267,Z1267⟩,⟨Z2342,Z5857,Z2342,Z2342⟩,⟨(R u94 Z3213 94),(R Z6596 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z593,(R (R Z4384 u36 36) u100 100),(R Z7622 u122 122),Z593⟩,⟨Z1424,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1424,Z1424⟩,⟨(R u113 Z2533 113),Z6042,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z6728,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,Z6929,(R u1 Z101 1)⟩,⟨(R u15 Z760 15),(R Z4757 u96 96),(R (R Z7844 u108 108) u118 118),(R u15 Z760 15)⟩,⟨Z1880,(R Z5477 u102 102),Z1880,Z1880⟩,⟨(R u63 Z2814 63),Z6264,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3830,Z7095,(R Z295 u102 102)⟩,⟨(R Z1049 u17 17),(R (R Z4981 u36 36) u100 100),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u106 Z2169 106),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3057 127),(R Z6474 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4120,Z7424,(R Z484 u42 42)⟩,⟨(R u18 Z1308 18),(R Z5163 u102 102),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2369 u42 42),(R Z5935 u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3254 127),(R Z6626 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4470 u96 96),Z7652,(R u15 Z622 15)⟩,⟨(R u94 Z1481 94),(R Z5304 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2549 49),Z6079,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z6775,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z162,Z3706,Z6972,Z162⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,(R (R Z5548 u36 36) u100 100),Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u40 40),Z6298,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,Z7115,(R u79 Z340 79)⟩,⟨Z1141,(R Z5023 u102 102),Z1141,Z1141⟩,⟨Z2230,(R (R Z5778 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3093,Z6539,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z7487 u122 122),(R u106 Z504 106)⟩,⟨Z1375,(R (R Z5202 u84 84) u86 86),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5991,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6676 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z686,(R Z4550 u96 96),(R Z7677 u122 122),Z686⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5329 u86 86) u96 96),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2632 113),(R Z6100 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z6814,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z6825,(R u1 Z5 1)⟩,⟨(R Z695 u30 30),(R (R Z4572 u36 36) u100 100),Z7682,(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6111,Z2645,Z2645⟩⟩,⟨⟨(R Z167 u36 36),Z3726,Z6978,(R Z167 u36 36)⟩,⟨(R u18 Z879 18),(R (R Z4866 u36 36) u100 100),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1941,Z5572,Z1941,Z1941⟩,⟨(R u88 Z2892 88),Z6314,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z349,Z3878,(R Z7136 u122 122),Z349⟩,⟨(R u88 Z1156 88),Z5030,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2240 u108 108),(R (R Z5783 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6550 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4242 u84 84),(R Z7573 u108 108),(R u15 Z518 15)⟩,⟨Z1389,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5998,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z6683 u108 108) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,(R Z6872 u118 118),(R u65 Z29 65)⟩,⟨(R u94 Z717 94),Z4644,(R Z7758 u122 122),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6139,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R Z7008 u122 122),(R u1 Z213 1)⟩,⟨(R Z940 u17 17),(R Z4924 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2029,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2029,Z2029⟩,⟨Z2935,Z6410,Z2935,Z2935⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4006 u96 96),Z7322,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1238,(R Z5069 u84 84),Z1238,Z1238⟩,⟨Z2317,(R Z5812 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6572,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z569,(R Z4294 u86 86),Z7602,Z569⟩,⟨Z1406,(R Z5254 u84 84),Z1406,Z1406⟩,⟨(R u49 Z2515 49),(R Z6023 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,(R Z6708 u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z6893,(R u65 Z63 65)⟩,⟨(R u79 Z747 79),Z4716,(R Z7807 u122 122),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z5408 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2761,(R Z6168 u122 122),Z2761,Z2761⟩⟩,⟨⟨Z261,Z3799,(R Z7034 u118 118),Z261⟩,⟨(R u18 Z985 18),(R Z4950 u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2104 u42 42),(R (R Z5723 u96 96) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6446 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4082 u36 36) u100 100),Z7371,(R u65 Z446 65)⟩,⟨Z1286,(R Z5147 u96 96),Z1286,Z1286⟩,⟨Z2348,Z5865,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6608,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z605,Z4408,(R Z7629 u122 122),Z605⟩,⟨(R Z1443 u96 96),(R (R Z5279 u84 84) u102 102),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2538 113),Z6055,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,Z6735,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R Z6941 u108 108),(R u65 Z116 65)⟩,⟨(R u15 Z765 15),(R (R Z4775 u84 84) u102 102),(R (R Z7851 u118 118) u122 122),(R u15 Z765 15)⟩,⟨Z1894,(R (R Z5522 u36 36) u100 100),Z1894,Z1894⟩,⟨(R u127 Z2837 127),(R Z6276 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3847,(R Z7102 u108 108),Z300⟩,⟨(R Z1070 u86 86),(R Z5008 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R Z5759 u36 36) u100 100) u102 102),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3071,Z6482,Z3071,Z3071⟩⟩,⟨⟨Z491,(R (R Z4152 u36 36) u100 100),Z7431,Z491⟩,⟨(R u94 Z1326 94),Z5183,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2378,Z5958,Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R Z6656 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4500,(R Z7659 u122 122),(R u79 Z647 79)⟩,⟨Z1492,(R Z5311 u84 84),Z1492,Z1492⟩,⟨Z2594,Z6087,Z2594,Z2594⟩,⟨Z3458,Z6781,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,Z6840,(R u1 Z12 1)⟩,⟨(R u94 Z703 94),(R (R Z4582 u36 36) u100 100),(R Z7686 u122 122),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5352 u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z6119,Z2665,Z2665⟩⟩,⟨⟨(R Z189 u100 100),Z3732,Z6992,(R Z189 u100 100)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4890,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1946 u40 40),(R Z5587 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6330 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3882,Z7149,(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1162 88),Z5042,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2252,(R (R Z5788 u36 36) u100 100),Z2252,Z2252⟩,⟨(R Z3122 u108 108),Z6556,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4259 u86 86),Z7588,(R u79 Z539 79)⟩,⟨Z1394,(R (R (R Z5225 u36 36) u84 84) u100 100),Z1394,Z1394⟩,⟨Z2467,Z6007,Z2467,Z2467⟩,⟨(R u127 Z3298 127),Z6690,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z6877 u108 108) u122 122),Z35⟩,⟨(R u15 Z728 15),Z4680,(R Z7764 u118 118),(R u15 Z728 15)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5381 u36 36) u86 86) u100 100),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2713 49),(R Z6150 u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7013,(R u65 Z227 65)⟩,⟨(R Z964 u84 84),(R Z4931 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2076 104),(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2956 113),Z6416,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4030,Z7333,(R u1 Z408 1)⟩,⟨Z1247,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1247,Z1247⟩,⟨Z2327,Z5824,Z2327,Z2327⟩,⟨Z3177,(R Z6584 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z581,(R Z4306 u86 86),Z7608,Z581⟩,⟨Z1410,(R (R Z5264 u84 84) u96 96),Z1410,Z1410⟩,⟨(R u113 Z2526 113),(R Z6027 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3345,Z6713,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z6899 u118 118),(R u65 Z70 65)⟩,⟨(R u79 Z751 79),Z4733,(R (R Z7811 u108 108) u122 122),(R u79 Z751 79)⟩,⟨(R Z1812 u100 100),(R Z5415 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2769,Z6244,Z2769,Z2769⟩⟩,⟨⟨Z268,Z3814,Z7056,Z268⟩,⟨Z1025,(R (R Z4969 u36 36) u100 100),Z1025,Z1025⟩,⟨(R u106 Z2110 106),(R Z5744 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3035 63),Z6454,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4100,Z7392,(R u65 Z452 65)⟩,⟨Z1292,(R (R Z5152 u36 36) u100 100),Z1292,Z1292⟩,⟨Z2356,Z5879,Z2356,Z2356⟩,⟨(R u63 Z3247 63),Z6615,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4432 u36 36) u100 100),Z7644,(R Z614 u108 108)⟩,⟨Z1464,(R (R Z5283 u84 84) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2542 49),Z6064,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R Z6743 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,Z6959,(R u65 Z127 65)⟩,⟨(R u79 Z785 79),(R Z4793 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,(R Z5539 u96 96),Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6284,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3858,(R Z7106 u122 122),(R u15 Z317 15)⟩,⟨Z1075,(R (R Z5013 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2191,(R (R Z5764 u36 36) u100 100),Z2191,Z2191⟩,⟨Z3084,(R Z6488 u118 118),Z3084,Z3084⟩⟩,⟨⟨Z497,Z4178,(R Z7459 u118 118),Z497⟩,⟨Z1344,(R (R Z5193 u84 84) u86 86),Z1344,Z1344⟩,⟨(R u106 Z2386 106),Z5968,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3264,Z6664,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4514 u36 36) u96 96) u100 100),Z7664,(R u79 Z658 79)⟩,⟨(R u94 Z1533 94),(R Z5315 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2607 49),Z6091,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3465,Z6790,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R Z6854 u118 118),(R u65 Z21 65)⟩,⟨Z708,(R Z4608 u102 102),(R Z7740 u122 122),Z708⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5365 u86 86) u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2671 u36 36),Z6124,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3739,Z6997,(R (R Z193 u84 84) u100 100)⟩,⟨Z923,(R (R Z4911 u36 36) u100 100),Z923,Z923⟩,⟨Z1990,(R Z5604 u96 96),Z1990,Z1990⟩,⟨(R u49 Z2917 49),Z6338,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3886,(R (R Z7165 u108 108) u118 118),(R u88 Z382 88)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5049,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5803 u102 102),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3128 63),(R Z6562 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4267 u86 86),Z7593,(R u79 Z550 79)⟩,⟨Z1398,(R Z5235 u84 84),Z1398,Z1398⟩,⟨(R Z2478 u40 40),(R Z6012 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3319,(R Z6696 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z6882 u122 122),(R u1 Z39 1)⟩,⟨(R u15 Z735 15),Z4692,(R Z7774 u118 118),(R u15 Z735 15)⟩,⟨(R u106 Z1758 106),(R (R Z5388 u86 86) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2739 113),Z6156,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3767,(R Z7025 u118 118),(R u65 Z238 65)⟩,⟨Z969,(R Z4936 u84 84),Z969,Z969⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2972,(R Z6432 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z420 1),Z4046,Z7340,(R u1 Z420 1)⟩,⟨Z1262,(R (R Z5105 u36 36) u100 100),Z1262,Z1262⟩,⟨Z2331,Z5853,Z2331,Z2331⟩,⟨(R Z3199 u30 30),Z6592,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z589,Z4348,Z7619,Z589⟩,⟨Z1414,(R (R (R (R Z5268 u36 36) u84 84) u100 100) u102 102),Z1414,Z1414⟩,⟨(R u113 Z2530 113),Z6032,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,Z6721,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,Z6920,(R u1 Z91 1)⟩,⟨(R u79 Z755 79),Z4746,(R Z7816 u122 122),(R u79 Z755 79)⟩,⟨Z1817,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1817,Z1817⟩,⟨Z2776,Z6256,Z2776,Z2776⟩⟩,⟨⟨Z275,Z3826,Z7070,Z275⟩,⟨(R Z1045 u17 17),Z4976,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u106 Z2116 106),(R Z5749 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3050 127),Z6464,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4112,Z7413,(R Z481 u42 42)⟩,⟨(R u18 Z1302 18),(R (R Z5156 u36 36) u100 100),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2363,Z5902,Z2363,Z2363⟩,⟨(R u127 Z3251 127),Z6620,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z4454,Z7649,Z618⟩,⟨(R u94 Z1478 94),(R Z5300 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2546 49),Z6071,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z6764,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3701,(R Z6966 u108 108),Z139⟩,⟨(R u79 Z791 79),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1922 u102 102),(R (R Z5545 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z6290 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z331 79),Z3863,Z7112,(R u79 Z331 79)⟩,⟨(R u18 Z1095 18),(R (R Z5018 u36 36) u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2212,(R (R Z5775 u36 36) u100 100),Z2212,Z2212⟩,⟨Z3088,Z6534,Z3088,Z3088⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4191 u84 84) u86 86),(R (R Z7481 u108 108) u118 118),(R u106 Z501 106)⟩,⟨Z1369,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1369,Z1369⟩,⟨(R Z2398 u102 102),Z5980,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3268 63),(R Z6672 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,(R Z4538 u96 96),Z7674,Z671⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5323 u86 86),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2622 113),(R Z6096 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,Z6810,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z6860,(R u65 Z25 65)⟩,⟨(R u94 Z713 94),Z4634,Z7745,(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5372 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),Z6134,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3746,Z7001,(R u1 Z201 1)⟩,⟨Z927,Z4919,Z927,Z927⟩,⟨(R u104 Z2006 104),(R Z5621 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2927 49),(R Z6347 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3978,(R Z7171 u122 122),(R u88 Z391 88)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5062 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2300,(R Z5808 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z6567 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4276 u36 36) u86 86) u100 100),Z7597,(R u79 Z557 79)⟩,⟨Z1402,(R Z5243 u84 84),Z1402,Z1402⟩,⟨(R Z2503 u108 108),Z6018,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3324,(R Z6703 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3618,Z6888,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z743 79),Z4708,(R (R Z7789 u108 108) u118 118),(R u79 Z743 79)⟩,⟨Z1783,(R Z5393 u86 86),Z1783,Z1783⟩,⟨(R Z2750 u118 118),(R Z6163 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z249,Z3774,(R (R Z7029 u108 108) u118 118),Z249⟩,⟨Z978,(R (R Z4943 u86 86) u102 102),Z978,Z978⟩,⟨Z2095,(R (R Z5719 u96 96) u102 102),Z2095,Z2095⟩,⟨(R Z2989 u42 42),Z6440,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),Z4072,Z7359,(R u65 Z434 65)⟩,⟨Z1273,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1273,Z1273⟩,⟨Z2343,Z5858,Z2343,Z2343⟩,⟨(R u94 Z3219 94),(R Z6598 u122 122),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z594,(R Z4388 u102 102),(R Z7623 u108 108),Z594⟩,⟨Z1430,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z6043,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R Z6729 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R Z6930 u118 118),(R u1 Z103 1)⟩,⟨(R u15 Z761 15),(R (R Z4758 u36 36) u100 100),(R (R Z7846 u108 108) u118 118),(R u15 Z761 15)⟩,⟨Z1885,Z5509,Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6270,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3831,Z7097,(R (R Z296 u86 86) u102 102)⟩,⟨Z1063,Z4987,Z1063,Z1063⟩,⟨(R u106 Z2171 106),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3061 127),(R Z6475 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4126 u86 86),Z7425,(R Z485 u42 42)⟩,⟨(R Z1311 u30 30),(R Z5164 u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2370 u42 42),(R Z5951 u122 122),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3255 127),(R Z6627 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4482,Z7654,(R u15 Z630 15)⟩,⟨(R u94 Z1482 94),(R Z5307 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6080,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3451,Z6776,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3716,Z6973,(R Z163 u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4860 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,(R (R Z5549 u36 36) u100 100),Z1931,Z1931⟩,⟨(R (R Z2883 u24 24) u40 40),Z6304,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R Z7116 u118 118),(R u79 Z341 79)⟩,⟨Z1142,(R Z5024 u102 102),Z1142,Z1142⟩,⟨Z2235,(R (R Z5779 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3094,Z6540,Z3094,Z3094⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4218 u84 84) u102 102),(R (R Z7488 u118 118) u122 122),(R u106 Z505 106)⟩,⟨Z1376,(R (R Z5204 u84 84) u86 86),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5992,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6678 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z7678 u108 108),Z689⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R (R Z5330 u36 36) u86 86) u100 100),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2633 113),Z6106,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R Z6816 u118 118),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z6826,(R u1 Z7 1)⟩,⟨(R Z696 u30 30),(R (R Z4574 u36 36) u100 100),(R Z7683 u118 118),(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5346 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6112,Z2647,Z2647⟩⟩,⟨⟨Z172,Z3727,Z6979,Z172⟩,⟨(R u18 (R Z885 u17 17) 18),(R (R Z4867 u36 36) u100 100),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1942,Z5573,Z1942,Z1942⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6316,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z353,Z3879,Z7142,Z353⟩,⟨(R u88 Z1158 88),Z5031,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2241,(R (R Z5784 u36 36) u100 100),Z2241,Z2241⟩,⟨(R Z3119 u122 122),(R Z6551 u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4250 u84 84),Z7575,(R u15 Z519 15)⟩,⟨Z1390,(R Z5218 u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5999,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z6684 u108 108) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z6874 u108 108),(R u65 Z30 65)⟩,⟨Z719,Z4646,(R Z7759 u108 108),Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6140,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z7010,(R u65 Z221 65)⟩,⟨(R Z941 u17 17),(R (R Z4926 u84 84) u96 96),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u104 Z2064 104),(R (R Z5668 u36 36) u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),Z6411,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4010 u36 36) u100 100),(R Z7327 u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1239,(R Z5072 u84 84),Z1239,Z1239⟩,⟨Z2318,(R Z5813 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6579,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z577,(R Z4298 u86 86),(R Z7604 u122 122),Z577⟩,⟨Z1407,(R Z5255 u84 84),Z1407,Z1407⟩,⟨(R u49 Z2518 49),(R Z6024 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3331,(R (R Z6710 u118 118) u122 122),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z6895,(R u65 Z65 65)⟩,⟨(R u79 Z748 79),Z4724,(R Z7808 u108 108),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z5412 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2763,Z6234,Z2763,Z2763⟩⟩,⟨⟨Z262,Z3800,(R Z7035 u122 122),Z262⟩,⟨(R u18 Z986 18),(R Z4951 u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2105 u42 42),(R (R Z5724 u96 96) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6447 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4084 u36 36) u100 100),Z7385,(R u65 Z447 65)⟩,⟨Z1287,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1287,Z1287⟩,⟨Z2350,Z5868,Z2350,Z2350⟩,⟨(R u63 Z3237 63),(R Z6610 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z608,Z4422,(R Z7631 u122 122),Z608⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5280 u84 84) u102 102),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2539 113),Z6056,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,Z6736,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,Z6942,(R u65 Z117 65)⟩,⟨(R u15 Z766 15),(R Z4780 u84 84),(R (R Z7852 u118 118) u122 122),(R u15 Z766 15)⟩,⟨Z1896,(R (R (R Z5532 u36 36) u96 96) u100 100),Z1896,Z1896⟩,⟨(R u127 Z2840 127),Z6278,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,Z7103,(R u15 Z308 15)⟩,⟨(R Z1071 u86 86),(R Z5009 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R (R Z5760 u36 36) u100 100) u102 102),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3080,Z6483,Z3080,Z3080⟩⟩,⟨⟨(R u106 Z492 106),Z4168,(R Z7432 u118 118),(R u106 Z492 106)⟩,⟨(R (R Z1338 u82 82) u122 122),Z5184,(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R u106 Z2380 106),Z5959,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3260 127),Z6659,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4502,Z7661,(R u79 Z648 79)⟩,⟨Z1493,(R Z5312 u84 84),Z1493,Z1493⟩,⟨(R u49 Z2597 49),Z6088,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,Z6784,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3536,(R Z6846 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u94 Z705 94),(R (R Z4584 u36 36) u100 100),(R (R Z7687 u118 118) u122 122),(R u94 Z705 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5359 u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2668 u36 36),Z6120,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3733,Z6993,(R (R Z190 u84 84) u100 100)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4895,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z1947 u40 40),(R Z5589 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6332 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3883,(R Z7150 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1171,Z5043,Z1171,Z1171⟩,⟨Z2261,(R Z5790 u102 102),Z2261,Z2261⟩,⟨(R (R Z3123 u108 108) u122 122),Z6558,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4262 u86 86),Z7589,(R u79 Z543 79)⟩,⟨Z1395,(R (R Z5226 u84 84) u102 102),Z1395,Z1395⟩,⟨(R Z2475 u40 40),Z6008,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3316 u96 96),Z6691,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z6878,(R u1 Z36 1)⟩,⟨(R u15 Z731 15),Z4684,(R Z7766 u118 118),(R u15 Z731 15)⟩,⟨(R Z1735 u36 36),(R (R Z5384 u86 86) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2718 49),(R Z6151 u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R Z7014 u118 118),(R u65 Z232 65)⟩,⟨(R Z965 u84 84),(R Z4933 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u113 Z2958 113),Z6426,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4036,Z7337,(R u1 Z411 1)⟩,⟨Z1248,(R Z5082 u86 86),Z1248,Z1248⟩,⟨Z2328,Z5826,Z2328,Z2328⟩,⟨Z3185,Z6587,Z3185,Z3185⟩⟩,⟨⟨Z583,(R Z4308 u86 86),Z7609,Z583⟩,⟨Z1411,(R (R Z5265 u84 84) u96 96),Z1411,Z1411⟩,⟨(R u113 Z2527 113),(R Z6028 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,Z6715,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3642,(R Z6900 u122 122),(R Z87 u82 82)⟩,⟨(R u79 Z752 79),(R Z4735 u86 86),Z7812,(R u79 Z752 79)⟩,⟨(R Z1813 u100 100),(R Z5417 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2773,Z6246,Z2773,Z2773⟩⟩,⟨⟨Z269,Z3816,Z7060,Z269⟩,⟨Z1027,(R Z4970 u102 102),Z1027,Z1027⟩,⟨(R u106 Z2112 106),(R Z5746 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3037 63),Z6455,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,Z4104,(R Z7395 u118 118),Z455⟩,⟨(R u18 Z1296 18),(R (R Z5153 u36 36) u100 100),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2357,Z5882,Z2357,Z2357⟩,⟨(R u127 Z3248 127),Z6616,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4438,Z7646,(R Z615 u108 108)⟩,⟨Z1465,(R (R Z5284 u84 84) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z6067,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,Z6745,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,Z6961,(R u65 Z128 65)⟩,⟨(R u79 Z786 79),(R Z4797 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u102 102),(R Z5540 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6286 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3859,Z7108,(R u15 Z318 15)⟩,⟨(R u18 Z1082 18),(R (R Z5015 u36 36) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2197,(R (R Z5766 u36 36) u100 100),Z2197,Z2197⟩,⟨Z3085,(R Z6490 u122 122),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z498 106),Z4184,(R Z7460 u122 122),(R u106 Z498 106)⟩,⟨Z1345,(R (R Z5194 u84 84) u86 86),Z1345,Z1345⟩,⟨(R u106 Z2387 106),Z5970,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3265 63),(R Z6667 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7665 u118 118),(R u79 Z659 79)⟩,⟨(R u94 Z1536 94),(R (R Z5316 u86 86) u96 96),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2608 49),Z6092,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3467,(R Z6791 u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R Z6855 u122 122),(R u65 Z22 65)⟩,⟨(R u94 Z709 94),(R Z4610 u102 102),Z7742,(R u94 Z709 94)⟩,⟨Z1659,(R (R Z5369 u86 86) u96 96),Z1659,Z1659⟩,⟨Z2678,Z6130,Z2678,Z2678⟩⟩,⟨⟨Z194,Z3741,Z6998,Z194⟩,⟨Z924,Z4915,Z924,Z924⟩,⟨(R Z2001 u40 40),(R Z5606 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),Z6340,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z385 88),(R Z3911 u86 86),(R (R Z7166 u108 108) u122 122),(R u88 Z385 88)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5052,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2267 u36 36),(R Z5805 u102 102),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3140 63),(R Z6563 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4270 u86 86) u96 96),Z7594,(R u79 Z551 79)⟩,⟨Z1399,(R (R Z5236 u84 84) u96 96),Z1399,Z1399⟩,⟨(R Z2479 u40 40),Z6014,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3320,(R Z6699 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R (R Z6883 u118 118) u122 122),(R u1 Z40 1)⟩,⟨(R u15 Z739 15),Z4696,(R Z7775 u122 122),(R u15 Z739 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5389 u86 86) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),Z6159,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R Z7026 u122 122),(R u65 Z239 65)⟩,⟨(R u18 Z972 18),(R Z4939 u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2978,Z6435,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z421 1),Z4052,(R Z7341 u118 118),(R u1 Z421 1)⟩,⟨Z1264,Z5109,Z1264,Z1264⟩,⟨Z2339,Z5854,Z2339,Z2339⟩,⟨(R Z3200 u30 30),(R Z6594 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z590,Z4356,Z7620,Z590⟩,⟨Z1420,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1420,Z1420⟩,⟨(R u113 Z2531 113),Z6038,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z6723,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z6922,(R u1 Z92 1)⟩,⟨(R u79 Z757 79),Z4747,(R (R Z7817 u118 118) u122 122),(R u79 Z757 79)⟩,⟨Z1871,(R (R Z5469 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2778,Z6260,Z2778,Z2778⟩⟩,⟨⟨Z284,Z3827,(R Z7080 u118 118),Z284⟩,⟨(R Z1046 u17 17),Z4977,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2135,(R Z5750 u96 96),Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6472,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4114,Z7419,(R Z482 u42 42)⟩,⟨(R u18 Z1303 18),(R Z5160 u102 102),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2364,Z5914,Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z6623 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4456,(R Z7650 u118 118),(R u15 Z620 15)⟩,⟨(R u94 Z1479 94),(R Z5301 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2547 49),Z6072,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,Z6767,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3703,Z6968,Z141⟩,⟨(R u79 Z793 79),(R (R Z4850 u96 96) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,(R (R Z5546 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2870,(R Z6291 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R Z7113 u108 108),(R u79 Z334 79)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5019 u36 36) u100 100),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2214,(R (R Z5776 u36 36) u100 100),Z2214,Z2214⟩,⟨Z3091,Z6536,Z3091,Z3091⟩⟩,⟨⟨Z502,(R (R Z4210 u84 84) u96 96),(R Z7484 u118 118),Z502⟩,⟨Z1370,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z1370,Z1370⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z6674 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,(R Z4542 u96 96),Z7675,Z676⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5327 u86 86),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2623 113),(R Z6098 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,Z6812,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R Z6861 u118 118),(R u65 Z26 65)⟩,⟨(R u94 Z714 94),Z4636,(R Z7746 u118 118),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6135,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3747,(R Z7004 u108 108),(R u1 Z206 1)⟩,⟨Z934,Z4920,Z934,Z934⟩,⟨(R u104 Z2007 104),(R Z5623 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2929 49),(R Z6348 u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 Z392 104),(R Z3982 u84 84),(R (R Z7172 u118 118) u122 122),(R u104 Z392 104)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5063 u36 36) u84 84) u100 100),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2303,(R Z5809 u102 102),Z2303,Z2303⟩,⟨(R u127 Z3154 127),(R Z6568 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z562,(R (R Z4278 u86 86) u102 102),Z7599,Z562⟩,⟨Z1403,(R Z5244 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2509 49),Z6019,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z6704 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z6889,(R u1 Z44 1)⟩,⟨(R u79 Z744 79),Z4710,(R Z7794 u118 118),(R u79 Z744 79)⟩,⟨Z1785,(R Z5403 u86 86),Z1785,Z1785⟩,⟨Z2755,(R Z6164 u118 118),Z2755,Z2755⟩⟩,⟨⟨Z255,Z3793,(R (R Z7030 u108 108) u122 122),Z255⟩,⟨Z979,(R Z4946 u86 86),Z979,Z979⟩,⟨Z2096,(R (R Z5720 u96 96) u102 102),Z2096,Z2096⟩,⟨(R Z2990 u42 42),(R Z6442 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z4074,(R Z7360 u118 118),(R u65 Z437 65)⟩,⟨Z1282,(R Z5144 u96 96),Z1282,Z1282⟩,⟨Z2344,Z5859,Z2344,Z2344⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6599 u122 122),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z599,Z4390,(R (R Z7625 u108 108) u118 118),Z599⟩,⟨Z1436,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1436,Z1436⟩,⟨(R u113 Z2535 113),Z6050,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R Z6730 u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,Z6934,(R u1 Z104 1)⟩,⟨(R u15 Z762 15),(R (R Z4768 u84 84) u86 86),(R (R (R Z7848 u108 108) u118 118) u122 122),(R u15 Z762 15)⟩,⟨Z1886,(R Z5510 u96 96),Z1886,Z1886⟩,⟨(R u63 Z2824 63),Z6271,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3832,Z7098,(R (R Z297 u86 86) u102 102)⟩,⟨Z1064,Z4989,Z1064,Z1064⟩,⟨(R u106 Z2180 106),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3062 127),(R Z6476 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z486,Z4136,Z7428,Z486⟩,⟨(R u94 Z1315 94),Z5170,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2371 u42 42),Z5955,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3256 127),(R Z6628 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4490,(R Z7655 u108 108),(R u15 Z634 15)⟩,⟨(R u94 Z1483 94),(R Z5308 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6082 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3452,(R Z6777 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3719,Z6974,(R Z164 u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4862 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,(R (R Z5550 u36 36) u100 100),Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),Z6310,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R Z7117 u122 122),(R u79 Z343 79)⟩,⟨(R Z1151 u24 24),(R Z5025 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2236 u108 108),(R (R Z5780 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3096,Z6546,Z3096,Z3096⟩⟩,⟨⟨Z506,(R Z4232 u84 84),Z7568,Z506⟩,⟨Z1377,(R (R Z5205 u84 84) u86 86),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5994,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6679 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z7679 u108 108),(R Z692 u30 30)⟩,⟨Z1553,(R Z5336 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6107,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z6817 u122 122),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35463 ok35463)
