import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s26247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117005968225271886) (lf 57349) (lf 57349)) (node (lf 66524279136297) (lf 1117005970976735310) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892581) (lf 1098953083654602760) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 1044943972449714246) (lf 3260709) (lf 3260709))) (node (node (lf 13691388045) (lf 13690535964) (lf 13691388045) (lf 13691388045)) (node (lf 680003) (lf 105012756578316) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1098955282677858316) (lf 1925227) (lf 1925227)) (lf 3318163)) (node (node (lf 1319067) (lf 13690732584) (lf 1319067) (lf 1319067)) (node (lf 121509793800333) (lf 1004418178241675324) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 846770195682263082) (lf 8121147447) (lf 8121147447)) (lf 100066497314844)) (node (node (lf 352269) (lf 1135030259721961524) (lf 352269) (lf 352269)) (node (lf 66526963769431) (lf 6272640657369000624136) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606779068) (lf 945857084065988664) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 136352529055796))) (node (node (node (lf 4630585349) (lf 1080987068958376032) (lf 4630585349) (lf 4630585349)) (node (lf 102816351084699) (lf 8265105228598277226574) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 765688909715030028) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 134148204101720) (lf 3424565) (lf 3424565))) (node (node (lf 44531361882121) (lf 136347495333916) (lf 44531361882121) (lf 44531361882121)) (node (lf 1630279) (lf 105014501408806) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 828753596270444582) (lf 7584210991) (lf 7584210991)) (lf 3342697)) (node (node (lf 4362346525) (lf 131955086458920) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644899552838074382) (lf 122608700719172) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 66528305946681) (lf 1098971775352045610) (lf 66528305946681) (lf 66528305946681)) (lf 136350381572124)) (node (node (lf 16040452263) (lf 927851486883987514) (lf 16040452263) (lf 16040452263)) (node (lf 8191345281055680184474) (lf 765686708812726280) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 8560172059089269456956) (lf 2023615) (lf 2023615)) (lf 112163273785402))) (node (node (node (lf 13356032135) (lf 963849490866274320) (lf 13356032135) (lf 13356032135)) (node (lf 68723570860061) (lf 1004406080123928584) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 846753701128798220) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 5838921751) (lf 136352864600092) (lf 5838921751) (lf 5838921751)) (node (lf 110514274869385) (lf 1004423674591936554) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194345) (lf 891803991053746214) (lf 16175194345) (lf 16175194345)) (lf 3539321)) (node (node (lf 30239724216359) (lf 1116994970222805044) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512451469747699730) (lf 122609103372362) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615707) (lf 9002857882564526833714) (lf 8389615707) (lf 8389615707)) (lf 136350381572136)) (node (node (lf 102266796662946) (lf 1117015860944044096) (lf 102266796662946) (lf 102266796662946)) (node (lf 16980386013) (lf 828737105475076104) (lf 16980386013) (lf 16980386013)) (node (lf 17249050849) (lf 103359999246396) (lf 17249050849) (lf 17249050849)) (lf 119859854393408))) (node (node (node (lf 10403029131) (lf 963882480107700240) (lf 10403029131) (lf 10403029131)) (node (lf 2064573) (lf 1004400582834143244) (lf 2064573) (lf 2064573)) (node (lf 13282160193960349040680) (lf 9002902897670079692812) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490127)) (node (node (lf 3959660571) (lf 13422198824) (lf 3959660571) (lf 3959660571)) (node (lf 129206509478091) (lf 1099000916571226162) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224480056519836713138) (lf 6936804527508742930474) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 837759150552727568)) (node (node (lf 7046897705) (lf 113263388508212) (lf 7046897705) (lf 7046897705)) (node (lf 134155184259268) (lf 1044957723861254236) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727329366077) (lf 846777890384609336) (lf 68727329366077) (lf 68727329366077)) (lf 1008913530592428078)) (node (node (lf 135802102669491) (lf 1008923977697722454) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555800609) (lf 891787498379329544) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326221) (lf 1098981670956924988) (lf 3326221) (lf 3326221)) (lf 136352864952440)))) (node (node (node (node (lf 90119) (lf 1008923977362178134) (lf 90119) (lf 90119)) (node (lf 66524816023593) (lf 1117010369023246422) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 7305658327697637818380) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 1044946171472969802) (lf 3211559) (lf 3211559))) (node (node (lf 5301985295) (lf 138546786926620) (lf 5301985295) (lf 5301985295)) (node (lf 1728707) (lf 1004396186532397094) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 7305676356389798494246) (lf 8255266891) (lf 8255266891)) (lf 3473761)) (node (node (lf 1826977) (lf 138546787123240) (lf 1826977) (lf 1826977)) (node (lf 120960038027404) (lf 1044957721713770556) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130775) (lf 8560172049193664806954) (lf 16712130775) (lf 16712130775)) (lf 10939269148)) (node (node (lf 499725) (lf 112162400370742) (lf 499725) (lf 499725)) (node (lf 51133398278219) (lf 7305658325498614562824) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 1098979471933505592) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107214598045750))) (node (node (node (lf 1105927) (lf 1135030264486920288) (lf 1105927) (lf 1105927)) (node (lf 9224227824150620029082) (lf 9150666037728258162766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 6936804511016068513804) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 10035389081661512728584) (lf 1135009369000722460) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 118211393167559) (lf 1004403883382341674) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194319) (lf 9002839861568947552294) (lf 16175194319) (lf 16175194319)) (lf 3457393)) (node (node (lf 6510092321) (lf 1117005965339246632) (lf 6510092321) (lf 6510092321)) (node (lf 999912930287337614) (lf 1004418178912763974) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905775554793) (lf 990885383758381098) (lf 136905775554793) (lf 136905775554793)) (lf 95668450738216)) (node (node (lf 1425552) (lf 123158724870208) (lf 1425552) (lf 1425552)) (node (lf 1810525) (lf 765686710691774472) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 891816085681651772) (lf 2105473) (lf 2105473)) (lf 1008913531397734458))) (node (node (node (lf 9740061023700435124228) (lf 109960826978320) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362575901) (lf 1004418174752014344) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 8560136003903971360780) (lf 6912794663) (lf 6912794663)) (lf 3260741)) (node (node (lf 12282159239) (lf 119860458373148) (lf 12282159239) (lf 12282159239)) (node (lf 110514207752328) (lf 1099000916034355242) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852679251) (lf 91265371340838) (lf 7852679251) (lf 7852679251)) (lf 3391869)) (node (node (lf 100617059360903) (lf 117653516058676) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309248211) (lf 122610311200848) (lf 16309248211) (lf 16309248211)) (node (lf 16980599027) (lf 882803390747803698) (lf 16980599027) (lf 16980599027)) (lf 95668450787374)) (node (node (lf 3825639475) (lf 119860459274330) (lf 3825639475) (lf 3825639475)) (node (lf 1826911) (lf 7453331357280361742344) (lf 1826911) (lf 1826911)) (node (lf 1157563659344281824) (lf 1098981670956695612) (lf 1157563659344281824) (lf 1157563659344281824)) (lf 131954482479168))) (node (node (node (lf 13624270987) (lf 1117004867438575632) (lf 13624270987) (lf 13624270987)) (node (lf 516143) (lf 882810539720867852) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 76971720179724) (lf 136905372803303) (lf 136905372803303)) (lf 3244369)) (node (node (lf 14698111115) (lf 123151745187880) (lf 14698111115) (lf 14698111115)) (node (lf 129206375243915) (lf 1004413779926663224) (lf 129206375243915) (lf 129206375243915)) (node (lf 13724918087124272316468) (lf 828755795293700138) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 112161125957648)) (node (node (lf 3959808043) (lf 136353133035572) (lf 3959808043) (lf 3959808043)) (node (lf 48934106587159) (lf 1099005867393450088) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672121417788) (lf 9002857885863061717048) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 100066497314868)) (node (node (lf 135801968418983) (lf 1008926176720978010) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589668572) (lf 909801898767892488) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522833) (lf 107758045757508) (lf 3522833) (lf 3522833)) (lf 113263389466702)))) (node (node (node (node (lf 1138823) (lf 1008926174237950042) (lf 1138823) (lf 1138823)) (node (lf 94905178124558541550665754) (lf 1117012568046501978) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 6789167508031340363788) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 127550328864848) (lf 3162411) (lf 3162411))) (node (node (lf 13892722831) (lf 4295393308) (lf 13892722831) (lf 13892722831)) (node (lf 1459221259480481796) (lf 1004410480183771174) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 8117333095634495160358) (lf 16846250187) (lf 16846250187)) (lf 3162467)) (node (node (lf 1826971) (lf 119860189937704) (lf 1826971) (lf 1826971)) (node (lf 44535523139655) (lf 1004411581708681284) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781975) (lf 891806190077001770) (lf 16577781975) (lf 16577781975)) (lf 13691805724)) (node (node (lf 1351139265865924620) (lf 1117002670965456950) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 104575551798932480008470554) (lf 8117315064743311228936) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105567) (lf 1044936275868319800) (lf 2105567) (lf 2105567)) (lf 981884785264377910))) (node (node (node (lf 9597689991) (lf 79169132396560) (lf 9597689991) (lf 9597689991)) (node (lf 35738222026805) (lf 9150666047623862812768) (lf 35738222026805) (lf 35738222026805)) (node (lf 958565) (lf 828739302619283468) (lf 958565) (lf 958565)) (lf 3506491)) (node (node (lf 9731940489) (lf 136347495432220) (lf 9731940489) (lf 9731940489)) (node (lf 127008023109831) (lf 891817740988891178) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 8560136018197622521894) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 1368227) (lf 1117015860944044072) (lf 1368227) (lf 1368227)) (node (lf 62128917192783) (lf 108858899480639) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303956185273) (lf 7305739413381651562546) (lf 141303956185273) (lf 141303956185273)) (lf 13423370280)) (node (node (lf 16107552912) (lf 113263388508224) (lf 16107552912) (lf 16107552912)) (node (lf 68725987057693) (lf 801715507710803976) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 891816087560699964) (lf 8658067521) (lf 8658067521)) (lf 1135014320964337722))) (node (node (node (lf 9731907719) (lf 112163608985616) (lf 9731907719) (lf 9731907719)) (node (lf 8389107765) (lf 105012488142856) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 882782498147827724) (lf 15638257831) (lf 15638257831)) (lf 3211591)) (node (node (lf 1515671) (lf 138552156323868) (lf 1515671) (lf 1515671)) (node (lf 127556839309448) (lf 1004411580500721714) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846332147) (lf 945847188461338662) (lf 16846332147) (lf 16846332147)) (lf 3359103)) (node (node (lf 1035923583015338118) (lf 13691846708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810643) (lf 1004423677276291154) (lf 1810643) (lf 1810643)) (node (lf 16846315739) (lf 97863783284786) (lf 16846315739) (lf 16846315739)) (lf 107214061174830)) (node (node (lf 7852204085) (lf 138552156946556) (lf 7852204085) (lf 7852204085)) (node (lf 778319) (lf 8117414143935113560072) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 1044938474623008828) (lf 3285391) (lf 3285391)) (lf 13691846851))) (node (node (node (lf 1155085) (lf 8265105194513416765456) (lf 1155085) (lf 1155085)) (node (lf 11806208975238779568160) (lf 1004413776973873164) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132506789388489) (lf 1098955282677628940) (lf 132506789388489) (lf 132506789388489)) (lf 3277139)) (node (node (lf 10478164998020239958042) (lf 109963377033256) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8634058124478226456770) (lf 122607895248952) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712114419) (lf 828755797172748330) (lf 16712114419) (lf 16712114419)) (lf 981891930814890000)) (node (node (lf 129204361715851) (lf 1008923970718318644) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038389123694614) (lf 6789032397843495747592) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067049149) (lf 891813888537444408) (lf 139105067049149) (lf 139105067049149)) (lf 13691805748)) (node (node (lf 9076653869361651826838) (lf 1117015866312949856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668512) (lf 74774039101448) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490077) (lf 107759388000324) (lf 3490077) (lf 3490077)) (lf 123158994116704)))) (node (node (node (node (lf 1597579) (lf 1117012567442522202) (lf 1597579) (lf 1597579)) (node (lf 138001394393267) (lf 1135030265090900064) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 765688907835981836) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 127550597431376) (lf 3408175) (lf 3408175))) (node (node (lf 13892706439) (lf 117653515960348) (lf 13892706439) (lf 13892706439)) (node (lf 125907840344261) (lf 1004418176765280294) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389533805) (lf 801732000385220646) (lf 8389533805) (lf 8389533805)) (lf 3178857)) (node (node (lf 1564815) (lf 138551887888424) (lf 1564815) (lf 1564815)) (node (lf 44535523106831) (lf 122608700555332) (lf 44535523106831) (lf 44535523106831)) (node (lf 2039929) (lf 8560199070791429079082) (lf 2039929) (lf 2039929)) (lf 119859854393372)) (node (node (lf 11745452199) (lf 8265105215404137693238) (lf 11745452199) (lf 11745452199)) (node (lf 121510733373595) (lf 6936741458422261956616) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 882808886426894396) (lf 2056415) (lf 2056415)) (lf 1135007172595253302))) (node (node (node (lf 11208351879) (lf 963849490866176016) (lf 11208351879) (lf 11208351879)) (node (lf 33539064504349) (lf 1004393985495842824) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547845) (lf 828739304498331660) (lf 16443547845) (lf 16443547845)) (lf 3440961)) (node (node (lf 3422740499) (lf 117661166649372) (lf 3422740499) (lf 3422740499)) (node (lf 8486430125394151096454) (lf 105014769614890) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722695761) (lf 7453367402570055188518) (lf 62129722695761) (lf 62129722695761)) (lf 3252619)) (node (node (lf 335877) (lf 1135002771930906670) (lf 335877) (lf 335877)) (node (lf 1513271052884099088) (lf 1004418179181199434) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1121531563521933496) (lf 7231970451485188653106) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 123156241842216)) (node (node (lf 30240126951443) (lf 136353133035584) (lf 30240126951443) (lf 30240126951443)) (node (lf 14832853197) (lf 7453313342881852227592) (lf 14832853197) (lf 14832853197)) (node (lf 8657969217) (lf 8117477222917199183932) (lf 8657969217) (lf 8657969217)) (lf 113260637044800))) (node (node (node (lf 1138699) (lf 1080973871396290576) (lf 1138699) (lf 1138699)) (node (lf 16912982202) (lf 1004393985764278284) (lf 16912982202) (lf 16912982202)) (node (lf 16577781927) (lf 891789697402585100) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 1515657) (lf 112161863352360) (lf 1515657) (lf 1515657)) (node (lf 12175256455500754599946) (lf 1004423675128807474) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880243) (lf 990883184735125542) (lf 16577880243) (lf 16577880243)) (lf 89619861667856)) (node (node (lf 2751782921) (lf 123158724870196) (lf 2751782921) (lf 2751782921)) (node (lf 16443482309) (lf 122610311200856) (lf 16443482309) (lf 16443482309)) (node (lf 16846119099) (lf 1098976173398622258) (lf 16846119099) (lf 16846119099)) (lf 112163273687086)) (node (node (lf 31339772796967) (lf 1080977173689270350) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 7305793433487435923464) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 990895279363031100) (lf 3227913) (lf 3227913)) (lf 119860190797914))) (node (node (node (lf 9664831626) (lf 3489988636) (lf 9664831626) (lf 9664831626)) (node (lf 11806492703664705568800) (lf 122604942458892) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080992019110461640) (lf 1098955282677694476) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342681)) (node (node (lf 270363) (lf 109963645501480) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 1004410481660166204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712114405) (lf 846770193803214890) (lf 16712114405) (lf 16712114405)) (lf 13086556188)) (node (node (lf 1053937981793255562) (lf 1008926169741606964) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999917328870719638) (lf 7453115184498247565320) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664395965) (lf 990893079265935416) (lf 139104664395965) (lf 139104664395965)) (lf 119859854393396)) (node (node (lf 31339772813353) (lf 963883583645859918) (lf 31339772813353) (lf 31339772813353)) (node (lf 876647) (lf 74774039166984) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 909835983628353606) (lf 3490079) (lf 3490079)) (lf 138552156905596))))) (node (node (node (node (node (lf 90117) (lf 1135020366734786638) (lf 90117) (lf 90117)) (node (lf 35737953542185) (lf 981902380201885782) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925349) (lf 6272640659568023879692) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 111056580640842) (lf 3309861) (lf 3309861))) (node (node (lf 1171471) (lf 117653515862044) (lf 1171471) (lf 1171471)) (node (lf 1614019) (lf 122604942622732) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 6789167522324991524902) (lf 7315742795) (lf 7315742795)) (lf 3375457)) (node (node (lf 1319063) (lf 117653516058664) (lf 1319063) (lf 1319063)) (node (lf 120960038027460) (lf 122608163684412) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986667575) (lf 7305793452179133595690) (lf 7986667575) (lf 7986667575)) (lf 107214597963804)) (node (node (lf 892971) (lf 1117024657037197364) (lf 892971) (lf 892971)) (node (lf 189122443157590) (lf 6789149491433807593480) (lf 189122443157590) (lf 189122443157590)) (node (lf 1139548161054572732) (lf 990893079266000952) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 138551552344116))) (node (node (node (lf 106501) (lf 1117015863829921888) (lf 106501) (lf 106501)) (node (lf 138001260109979) (lf 8855401038958056620110) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 9002776796880513089548) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 1099005860212736104) (lf 3359031) (lf 3359031))) (node (node (lf 10035172900632860393480) (lf 138546787024924) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12027664488512300269574) (lf 122606687453222) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449731119) (lf 8117396146029278461990) (lf 7449731119) (lf 7449731119)) (lf 3195245)) (node (node (lf 6509830173) (lf 136353133035560) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 1099000917779185732) (lf 131405532717255) (lf 131405532717255)) (node (lf 66527500640313) (lf 9002956957358282653738) (lf 66527500640313) (lf 66527500640313)) (lf 136352529055772)) (node (node (lf 16040452239) (lf 1008916280176803898) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029675162) (lf 765686709349597192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 882808888305942588) (lf 1958111) (lf 1958111)) (lf 927843788759089210))) (node (node (node (lf 7305658333200028598407) (lf 1116971880478572560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362575925) (lf 1004410478170505224) (lf 4362575925) (lf 4362575925)) (node (lf 7047274535) (lf 7748479264659274694668) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 1237127) (lf 138551887888412) (lf 1237127) (lf 1237127)) (node (lf 128106595147913) (lf 1044957720505810986) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248952553) (lf 891803992932794406) (lf 17248952553) (lf 17248952553)) (lf 3187075)) (node (node (lf 30239724199943) (lf 1135009369000722484) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512453668770955282) (lf 1099000918181838922) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615675) (lf 7305793456577180106802) (lf 8389615675) (lf 8389615675)) (lf 136352529055784)) (node (node (lf 1089973376620322978) (lf 1135039055815114816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103322218701) (lf 9002839845076273135624) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249018097) (lf 990895278289190972) (lf 17249018097) (lf 17249018097)) (lf 123156241842240))) (node (node (node (lf 11476770955) (lf 981896878617214992) (lf 11476770955) (lf 11476770955)) (node (lf 532543) (lf 860288693293219852) (lf 532543) (lf 532543)) (node (lf 13282196222757368004648) (lf 8560199054298754662412) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539279)) (node (node (lf 6107144219) (lf 13690634280) (lf 6107144219) (lf 6107144219)) (node (lf 113813212455051) (lf 1004406083345154104) (lf 113813212455051) (lf 113813212455051)) (node (lf 2007157) (lf 7231952432688632627242) (lf 2007157) (lf 2007157)) (lf 89619861864464)) (node (node (lf 7046766601) (lf 117661435084852) (lf 7046766601) (lf 7046766601)) (node (lf 1761367) (lf 122610311331932) (lf 1761367) (lf 1761367)) (node (lf 68727329235005) (lf 846777890921480248) (lf 68727329235005) (lf 68727329235005)) (lf 1080959579020197934)) (node (node (lf 101717107859607) (lf 1080981571735781462) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095537184) (lf 891787500258377736) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3375377) (lf 891820483728162884) (lf 3375377) (lf 3375377)) (lf 136352865214584)))) (node (node (node (node (lf 155655) (lf 1080981571400237142) (lf 155655) (lf 155655)) (node (lf 16711622839) (lf 1135024767532761174) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 747674509326467084) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 115454627168336) (lf 3309863) (lf 3309863))) (node (node (lf 9731956875) (lf 95661001654300) (lf 9731956875) (lf 9731956875)) (node (lf 1613893) (lf 1004400584578973734) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 7453250308979743342630) (lf 7181262891) (lf 7181262891)) (lf 3490145)) (node (node (lf 1269911) (lf 13691846696) (lf 1269911) (lf 1269911)) (node (lf 990904631520952460) (lf 105015977803836) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 882798992701292586) (lf 16712130743) (lf 16712130743)) (lf 13086752796)) (node (node (lf 892989) (lf 1116992771199598646) (lf 892989) (lf 892989)) (node (lf 67626206978123) (lf 7453232278088559411208) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105595) (lf 8560280143281303289912) (lf 2105595) (lf 2105595)) (lf 109964250497078))) (node (node (node (lf 2617319431) (lf 1135039058432458864) (lf 2617319431) (lf 2617319431)) (node (lf 9224227824150619963546) (lf 8855446079352376918102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 7231952416195958210572) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 9731956877) (lf 13422297116) (lf 9731956877) (lf 9731956877)) (node (lf 113812943986823) (lf 860290894329774122) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194287) (lf 7231970444888118886438) (lf 16175194287) (lf 16175194287)) (lf 3482023)) (node (node (lf 1319057) (lf 1117010363385823272) (lf 1319057) (lf 1319057)) (node (lf 1071978770998050958) (lf 122608834773062) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905775456441) (lf 1044928579286925354) (lf 136905775456441) (lf 136905775456441)) (lf 102265520603176)) (node (node (lf 1966254) (lf 131954818023488) (lf 1966254) (lf 1966254)) (node (lf 68725987057755) (lf 6789203534629336137736) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 7748524327043827548220) (lf 8658067577) (lf 8658067577)) (lf 1080966176089964602))) (node (node (node (lf 1188972292462395396) (lf 112159850233872) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8389140541) (lf 122604674023432) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 846753703007846412) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 14429642887) (lf 123158993305628) (lf 14429642887) (lf 14429642887)) (node (lf 1044945627757707400) (lf 1004403883919212594) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679219) (lf 1044926379995037734) (lf 7852679219) (lf 7852679219)) (lf 3416479)) (node (node (lf 127005875364007) (lf 123151745286196) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113218) (lf 127558314950736) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599019) (lf 891810590002561074) (lf 16980599019) (lf 16980599019)) (lf 107214061076526)) (node (node (lf 4094074931) (lf 123158994157664) (lf 4094074931) (lf 4094074931)) (node (lf 794719) (lf 846751502105542664) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 8560235109484052758588) (lf 3162371) (lf 3162371)) (lf 136352529055808))) (node (node (node (lf 11476885643) (lf 1135019265948090384) (lf 11476885643) (lf 11476885643)) (node (lf 1564859) (lf 1004410478438940684) (lf 1564859) (lf 1564859)) (node (lf 132506789404873) (lf 990868890010124300) (lf 132506789404873) (lf 132506789404873)) (lf 3342673)) (node (node (lf 14698373275) (lf 131948911951912) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 122607895183416) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936101522781798452) (lf 7748461266753439596586) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 112163273441296)) (node (node (lf 10994736881380318601226) (lf 138552156323892) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 65426915254343) (lf 134155384815724) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792886373586534460) (lf 882806687403638840) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 10939269172)) (node (node (lf 7010591510958326464662) (lf 1117012567778066522) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709958095008) (lf 74772696924168) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375389) (lf 1044942872669454404) (lf 3375389) (lf 3375389)) (lf 117661435977814)))) (node (node (node (node (lf 1335431) (lf 1008926176385433690) (lf 1335431) (lf 1335431)) (node (lf 94905178124558541550600218) (lf 1135026966556016730) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 6936741460621285212172) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 7248478288) (lf 3375405) (lf 3375405))) (node (node (lf 11745222795) (lf 13422198812) (lf 11745222795) (lf 11745222795)) (node (lf 1459221259480481796) (lf 1004411579695415334) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 8560054953404329705510) (lf 16846250155) (lf 16846250155)) (lf 3195235)) (node (node (lf 1237135) (lf 123158724870184) (lf 1237135) (lf 1237135)) (node (lf 61028331806795) (lf 1004413780731969604) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781943) (lf 8560181056392919564330) (lf 16577781943) (lf 16577781943)) (lf 113260637044764)) (node (node (lf 1433647) (lf 927853685638807606) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 8560036922513145774088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 9003056044246666379320) (lf 2105535) (lf 2105535)) (lf 981891933365026870))) (node (node (node (lf 10134560903) (lf 1008885487810871312) (lf 10134560903) (lf 10134560903)) (node (lf 4362575931) (lf 122607492390962) (lf 4362575931) (lf 4362575931)) (node (lf 827461) (lf 7748461250260765179916) (lf 827461) (lf 827461)) (lf 3350935)) (node (node (lf 10805715085) (lf 138546787123228) (lf 10805715085) (lf 10805715085)) (node (lf 118211393151111) (lf 1004411579963850794) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911023) (lf 846767996659007526) (lf 16040911023) (lf 16040911023)) (lf 3277173)) (node (node (lf 1400995) (lf 1117024657037197352) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 122608834936902) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153058410315284712) (lf 7748461271151486107698) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 13691543592)) (node (node (lf 1966224) (lf 119860458373184) (lf 1966224) (lf 1966224)) (node (lf 15101305051) (lf 6936804508817045258248) (lf 15101305051) (lf 15101305051)) (node (lf 8658034785) (lf 9002902924058358759484) (lf 8658034785) (lf 8658034785)) (lf 13423370304))) (node (node (node (lf 13490004103) (lf 927851484065415184) (lf 13490004103) (lf 13490004103)) (node (lf 68723570810909) (lf 122604674187272) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 8560172032700990390284) (lf 16040911047) (lf 16040911047)) (lf 3227975)) (node (node (lf 12416376969) (lf 1008919572671741980) (lf 12416376969) (lf 12416376969)) (node (lf 1663051) (lf 1004413779524010034) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 1044926379995103270) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 1035927981061849222) (lf 113263120072756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443400389) (lf 1044957723190165586) (lf 16443400389) (lf 16443400389)) (node (lf 16846315707) (lf 1098976173398556722) (lf 16846315707) (lf 16846315707)) (lf 109962841055278)) (node (node (lf 7852236853) (lf 963883583377424462) (lf 7852236853) (lf 7852236853)) (node (lf 1843423) (lf 8560136001704948105224) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 103361341489212) (lf 3350935) (lf 3350935)) (lf 113263121031246))) (node (node (node (lf 1946296333) (lf 8855401004873196158992) (lf 1946296333) (lf 1946296333)) (node (lf 11806492703664705601592) (lf 122604942393356) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899593) (lf 9002956940865608237068) (lf 136904835899593) (lf 136904835899593)) (lf 3342675)) (node (node (lf 85837127663781805736280076) (lf 112162400288808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8043708269824413548682) (lf 1004423675531460664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980549875) (lf 7231970447087142141994) (lf 16980549875) (lf 16980549875)) (lf 1134996725959720976)) (node (node (lf 129205167022219) (lf 1080981565829988404) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804116164807) (lf 6936606350433440595976) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719069) (lf 8560199078488010473528) (lf 141304224719069) (lf 141304224719069)) (lf 113262784528436)) (node (node (lf 9076653868811560468630) (lf 1135030264822464608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1098953083654373384) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 990899677409542212) (lf 3522845) (lf 3522845)) (lf 131955086876784)))) (node (node (node (node (lf 106663500660870) (lf 1135026963804553306) (lf 106663500660870) (lf 106663500660870)) (node (lf 103916399583387) (lf 1117024662674407536) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 7748398199865981878284) (lf 1990819) (lf 1990819)) (node (lf 3440943) (lf 1099005860212703312) (lf 3440943) (lf 3440943))) (node (node (lf 13892968591) (lf 119852807651356) (lf 13892968591) (lf 13892968591)) (node (lf 15369576645) (lf 122606687289382) (lf 15369576645) (lf 15369576645)) (node (lf 13429788193594314408036) (lf 6936804525309719674918) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211625)) (node (node (lf 1826959) (lf 113263388508200) (lf 1826959) (lf 1826959)) (node (lf 61028197556295) (lf 1004423676336767044) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926621122649) (lf 909820590465564714) (lf 70926621122649) (lf 70926621122649)) (lf 123156241842204)) (node (node (lf 11745452175) (lf 9150566945342316298294) (lf 11745452175) (lf 11745452175)) (node (lf 120410684874907) (lf 7231889363602151653384) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056383) (lf 7748515319844572790844) (lf 2056383) (lf 2056383)) (lf 1135014320695902262))) (node (node (node (lf 13355835527) (lf 1008885487810969616) (lf 13355835527) (lf 13355835527)) (node (lf 68723570860085) (lf 860280996443275272) (lf 68723570860085) (lf 68723570860085)) (node (lf 134155989721284) (lf 9002839847275296391180) (lf 134155989721284) (lf 134155989721284)) (lf 3473729)) (node (node (lf 5570224147) (lf 119860189937692) (lf 5570224147) (lf 5570224147)) (node (lf 8486466154191170060422) (lf 122606955659306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242088) (lf 882796791798988838) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408249)) (node (node (lf 827433) (lf 112163609231406) (lf 827433) (lf 827433)) (node (lf 1513271053890756624) (lf 122609103208522) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1153058410315186360) (lf 846774591849726002) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 123158389325864)) (node (node (lf 11289920813158069854226) (lf 138552156323904) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16980353243) (lf 828737103596027912) (lf 16980353243) (lf 16980353243)) (node (lf 8657838145) (lf 8560199080687033729084) (lf 8657838145) (lf 8657838145)) (lf 113262784528448))) (node (node (node (lf 5033271307) (lf 1117002668415320080) (lf 5033271307) (lf 5033271307)) (node (lf 16912982202) (lf 860280996711710732) (lf 16912982202) (lf 16912982202)) (node (lf 15503777959) (lf 7748524300655548481548) (lf 15503777959) (lf 15503777959)) (lf 3195211)) (node (node (lf 12416458889) (lf 1008901980485435432) (lf 12416458889) (lf 12416458889)) (node (lf 12175328513094792527882) (lf 1044957721042681906) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 1044926380263669798) (lf 16846315731) (lf 16846315731)) (lf 783715955024183312)) (node (node (lf 7046766631) (lf 131954818023476) (lf 7046766631) (lf 7046766631)) (node (lf 1810629) (lf 127558314950744) (lf 1810629) (lf 1810629)) (node (lf 9298289549712696230074) (lf 9003001997752602951730) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 927837191689322542)) (node (node (lf 93696104730989123407855638) (lf 1117005970708299854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 7453367386077380771848) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 9003002003250161090620) (lf 3260681) (lf 3260681)) (lf 123158725419104))) (node (node (node (lf 112159850864778) (lf 102258474024988) (lf 112159850864778) (lf 112159850864778)) (node (lf 565315) (lf 990896930777956364) (lf 565315) (lf 565315)) (node (lf 1117020816129425608) (lf 990868891083964428) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359067)) (node (node (lf 516129) (lf 1116994970222805032) (lf 516129) (lf 516129)) (node (lf 121509793849541) (lf 891816085010505788) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980549861) (lf 846770194340085802) (lf 16980549861) (lf 16980549861)) (lf 95668450738204)) (node (node (lf 1053944578863022218) (lf 1117012562409111604) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553951382) (lf 630578719991365640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606975708) (lf 1044936275599687736) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 123156241842228)) (node (node (lf 66524279136309) (lf 981897982155374670) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 8560280116893024223240) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 108858899562566) (lf 3522847) (lf 3522847)) (lf 963883583041880142))))) (node (node (node (node (node (lf 155653) (lf 1135020368882270286) (lf 155653) (lf 155653)) (node (lf 66524816023605) (lf 1008923977966157910) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 6789149493632830849036) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 111057922818122) (lf 3326245) (lf 3326245))) (node (node (lf 3154255887) (lf 123151745089564) (lf 3154255887) (lf 3154255887)) (node (lf 1630403) (lf 1099000914021089292) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 6936741474914936373286) (lf 7315742763) (lf 7315742763)) (lf 3408225)) (node (node (lf 1319055) (lf 123151745286184) (lf 1319055) (lf 1319055)) (node (lf 990904631520952460) (lf 990896933999181884) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130803) (lf 7453367404769078444074) (lf 16712130803) (lf 16712130803)) (lf 102265520603164)) (node (node (lf 7315365931) (lf 1135043453861691444) (lf 7315365931) (lf 7315365931)) (node (lf 189124053770326) (lf 6936723444023752441864) (lf 189124053770326) (lf 189124053770326)) (node (lf 1153060609204125884) (lf 1044936275599753272) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 878304194132918326))) (node (node (node (lf 4630618117) (lf 1117015865977405536) (lf 4630618117) (lf 4630618117)) (node (lf 7010609527555859234970) (lf 9150548944137946316878) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 801717704855011340) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 82209907356971112272592904) (lf 102258876825628) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12027736546106338197510) (lf 1099000915765919782) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194347) (lf 8560118003799113007142) (lf 16175194347) (lf 16175194347)) (lf 3244397)) (node (node (lf 4362346513) (lf 138552156323880) (lf 4362346513) (lf 4362346513)) (node (lf 113813078204559) (lf 1004413780866187334) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950812216) (lf 93465736839210) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 138549404860444)) (node (node (lf 8781505959233624260750) (lf 13691846720) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029609626) (lf 8117333079141820743688) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 9002893916859104002108) (lf 1958079) (lf 1958079)) (lf 963877535123947578))) (node (node (node (lf 1122313) (lf 918834389205827600) (lf 1122313) (lf 1122313)) (node (lf 35738221977629) (lf 1004411577682149384) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927751) (lf 846753701665669132) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 1499287) (lf 113263388508188) (lf 1499287) (lf 1499287)) (node (lf 128106595131529) (lf 105014769844266) (lf 128106595131529) (lf 128106595131529)) (node (lf 140753663541480) (lf 8560199068592405823526) (lf 140753663541480) (lf 140753663541480)) (lf 3219847)) (node (node (lf 10847144907794660253702) (lf 13422297140) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14698602707) (lf 122609640030288) (lf 14698602707) (lf 14698602707)) (node (lf 8255266907) (lf 882803388868755506) (lf 8255266907) (lf 8255266907)) (lf 138549404860456)) (node (node (lf 133053122240674) (lf 113263389507662) (lf 133053122240674) (lf 133053122240674)) (node (lf 16980353229) (lf 7231970428395444469768) (lf 16980353229) (lf 16980353229)) (node (lf 17249018081) (lf 1044938474622943292) (lf 17249018081) (lf 17249018081)) (lf 123158389325888))) (node (node (node (lf 13624254603) (lf 1008918476381487120) (lf 13624254603) (lf 13624254603)) (node (lf 516155) (lf 1004403881369075724) (lf 516155) (lf 516155)) (node (lf 13282196226605860044840) (lf 909804097791148044) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3178833)) (node (node (lf 6107389979) (lf 113254932578344) (lf 6107389979) (lf 6107389979)) (node (lf 129207314784459) (lf 1004410481391730744) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727597867061) (lf 7305739408983605051434) (lf 68727597867061) (lf 68727597867061)) (lf 107212047908880)) (node (node (lf 10920940896786378440712) (lf 119860458373172) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48934106587207) (lf 1099000919389798492) (lf 48934106587207) (lf 48934106587207)) (node (lf 68726792364093) (lf 8560136028093227171896) (lf 68726792364093) (lf 68726792364093)) (lf 1080971124630487086)) (node (node (lf 135802102669479) (lf 1117010368754810966) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095471648) (lf 909801896888844296) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457297) (lf 891820485607211076) (lf 3457297) (lf 3457297)) (lf 138551888470140)))) (node (node (node (node (lf 155659) (lf 1117010368419266646) (lf 155659) (lf 155659)) (node (lf 16644513974) (lf 1008926176989413466) (lf 16644513974) (lf 16644513974)) (node (lf 1990887) (lf 8560036924712169029644) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 115455969345616) (lf 3326247) (lf 3326247))) (node (node (lf 9731956871) (lf 100059182432284) (lf 9731956871) (lf 9731956871)) (node (lf 178127595151426) (lf 1004403883113906214) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040943819) (lf 765703201487142950) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 1269903) (lf 113263120072744) (lf 1269903) (lf 1269903)) (node (lf 120960037978252) (lf 122608163848252) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577880279) (lf 9002893906963499352106) (lf 16577880279) (lf 16577880279)) (lf 13423370268)) (node (node (lf 892941) (lf 112163609296950) (lf 892941) (lf 892941)) (node (lf 51133398212635) (lf 747672310303211528) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105591) (lf 990893080339775544) (lf 2105591) (lf 2105591)) (lf 112163273752630))) (node (node (node (lf 4764803079) (lf 1135039060579942512) (lf 4764803079) (lf 4764803079)) (node (lf 9224227823600260169882) (lf 9298167939321234718810) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 893029) (lf 7305739392490930634764) (lf 893029) (lf 893029)) (lf 3440955)) (node (node (lf 9731956873) (lf 13690732572) (lf 9731956873) (lf 9731956873)) (node (lf 127008023060679) (lf 882810541734133802) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943823) (lf 846767994779959334) (lf 16040943823) (lf 16040943823)) (lf 3506545)) (node (node (lf 1843361) (lf 1117012562409111592) (lf 1843361) (lf 1843361)) (node (lf 1071978770998018190) (lf 1004423676470984774) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303956283625) (lf 1098971775352274986) (lf 141303956283625) (lf 141303956283625)) (lf 10939269160)) (node (node (lf 16107552912) (lf 136352864600128) (lf 16107552912) (lf 16107552912)) (node (lf 53332555816989) (lf 6936777487219280986120) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 8117459208518689669180) (lf 8658067569) (lf 8658067569)) (lf 1116999922454822970))) (node (node (node (lf 1188972292932182022) (lf 1008885487811166224) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 68723839311901) (lf 1004423672310235144) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 9002857861673805905932) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 14429905047) (lf 131955086458908) (lf 14429905047) (lf 14429905047)) (node (lf 1044945627757707400) (lf 1004406082942500914) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7718199347) (lf 91266713518118) (lf 7718199347) (lf 7718199347)) (lf 3506557)) (node (node (lf 819750800901554310) (lf 136347495432244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832787653) (lf 12818677840) (lf 14832787653) (lf 14832787653)) (node (lf 16980599003) (lf 9002902918560800620594) (lf 16980599003) (lf 16980599003)) (lf 837765199141748782)) (node (node (lf 7852171315) (lf 131955087179888) (lf 7852171315) (lf 7852171315)) (node (lf 778331) (lf 7748479262460251439112) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 9002956967253887303740) (lf 3187075) (lf 3187075)) (lf 138549404860480))) (node (node (node (lf 13624369291) (lf 7896134284241535614992) (lf 13624369291) (lf 13624369291)) (node (lf 1564855) (lf 1004411577950584844) (lf 1564855) (lf 1564855)) (node (lf 136904835915977) (lf 1044912086343876620) (lf 136904835915977) (lf 136904835915977)) (lf 3162451)) (node (node (lf 119859250946186) (lf 136347495333928) (lf 119859250946186) (lf 119859250946186)) (node (lf 120410416439435) (lf 1004418177973239864) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936103172250566708) (lf 828755795830571050) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 927848735286345744)) (node (node (lf 102816082649227) (lf 963883575726948404) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106488855) (lf 6124949611188743929864) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067245789) (lf 882806689282687032) (lf 139105067245789) (lf 139105067245789)) (lf 13086752820)) (node (node (lf 9076653869361651925158) (lf 1135026966287581274) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 990866690986868744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 107759387934788) (lf 3391773) (lf 3391773)) (lf 119860459233370)))) (node (node (node (node (lf 1597575) (lf 1080983768276009050) (lf 1597575) (lf 1597575)) (node (lf 103916399648939) (lf 1080987069562355808) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 7231889365801174908940) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 134148203937872) (lf 3391789) (lf 3391789))) (node (node (lf 13892706443) (lf 13690634268) (lf 13892706443) (lf 13892706443)) (node (lf 1459221259480481796) (lf 1004413778718703654) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 765703203366191142) (lf 15772246187) (lf 15772246187)) (lf 3228003)) (node (node (lf 1564823) (lf 131954818023464) (lf 1564823) (lf 1564823)) (node (lf 44535523139599) (lf 122608700489796) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577650871) (lf 891806191956049962) (lf 16577650871) (lf 16577650871)) (lf 117660831105052)) (node (node (lf 11142328850567594852366) (lf 1008918478931623990) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 747672312182259720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 1098979471933669432) (lf 2056439) (lf 2056439)) (lf 1008906383028650038))) (node (node (node (lf 11208302727) (lf 109960826781712) (lf 11208302727) (lf 11208302727)) (node (lf 35738222026781) (lf 122608700391487) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 828739303156154380) (lf 16443580645) (lf 16443580645)) (lf 3375425)) (node (node (lf 10805715081) (lf 13691846684) (lf 10805715081) (lf 10805715081)) (node (lf 8486466157489772093634) (lf 909832139498405930) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040714415) (lf 9002857875967457067046) (lf 16040714415) (lf 16040714415)) (lf 3309941)) (node (node (lf 1466531) (lf 1135043453861691432) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 1099000917913403462) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445854497302812360888) (lf 828760193877082162) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 113260637044776)) (node (node (lf 1466419) (lf 123158993305664) (lf 1466419) (lf 1466419)) (node (lf 123709890977997) (lf 7231952413996934955016) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034753) (lf 909830484191166524) (lf 8658034753) (lf 8658034753)) (lf 13691543616))) (node (node (node (lf 13490069641) (lf 981894679593959440) (lf 13490069641) (lf 13490069641)) (node (lf 8389107741) (lf 1099000913752653832) (lf 8389107741) (lf 8389107741)) (node (lf 16040911015) (lf 882782500026875916) (lf 16040911015) (lf 16040911015)) (lf 3260743)) (node (node (lf 1319049) (lf 1117005965339246620) (lf 1319049) (lf 1319049)) (node (lf 58829979639883) (lf 1004418177570586674) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662515) (lf 91266713583654) (lf 16443662515) (lf 16443662515)) (lf 3506559)) (node (node (lf 8486322024707295297670) (lf 117661166649396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728709) (lf 122609640243282) (lf 1728709) (lf 1728709)) (node (lf 16846250203) (lf 945853785531105330) (lf 16846250203) (lf 16846250203)) (lf 109964250431534)) (node (node (lf 11363716799950966136882) (lf 981897981886939214) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1827035) (lf 846751503984590856) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 1098981670956761148) (lf 3178761) (lf 3178761)) (lf 117661167280214))) (node (node (node (lf 9887580933094851559428) (lf 9150593946049359642640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96718788228421268288241696) (lf 945860934504169484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803273) (lf 1044912086343942156) (lf 136905372803273) (lf 136905372803273)) (lf 3424599)) (node (node (lf 10478164998020038606860) (lf 1116992771199516712) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8634004080183119200394) (lf 122607895412792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104933028069) (lf 7305757423382114566186) (lf 139104933028069) (lf 139104933028069)) (lf 1135014318145765392)) (node (node (lf 837765199679471754) (lf 1117010363385823284) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116066455) (lf 7231754255613330292744) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 909828287046959160) (lf 141304224719037) (lf 141304224719037)) (lf 117660831105076)) (node (node (lf 1515577) (lf 1117024662405972080) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 945830695786921992) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 1044942872938086468) (lf 3359007) (lf 3359007)) (lf 131955087138928)))) (node (node (node (node (lf 872488965) (lf 1135026965952036954) (lf 872488965) (lf 872488965)) (node (lf 138001394393259) (lf 1135039061183922288) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 765688908372852748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 134148204101712) (lf 3457327) (lf 3457327))) (node (node (lf 1187857) (lf 123151745187868) (lf 1187857) (lf 1187857)) (node (lf 15369609413) (lf 1004423674323501094) (lf 15369609413) (lf 15369609413)) (node (lf 1957999) (lf 7231952430489609371686) (lf 1957999) (lf 1957999)) (lf 3260777)) (node (node (lf 8191210140627507527822) (lf 117661435084840) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 1044957722250641476) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306077785) (lf 1044928579018293290) (lf 66528306077785) (lf 66528306077785)) (lf 123158389325852)) (node (node (lf 16040452267) (lf 109963645550650) (lf 16040452267) (lf 16040452267)) (node (lf 138003407790235) (lf 7305676339897124077576) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023663) (lf 882808886963765308) (lf 2023663) (lf 2023663)) (lf 102265520652346))) (node (node (node (lf 11208417415) (lf 1116971880478474256) (lf 11208417415) (lf 11208417415)) (node (lf 4094124061) (lf 1004396184519131144) (lf 4094124061) (lf 4094124061)) (node (lf 1892455) (lf 7305757406889440149516) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 5570256915) (lf 123158724870172) (lf 5570256915) (lf 5570256915)) (node (lf 8486466157489704943750) (lf 1004418177033715754) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242064) (lf 8560172046994641551398) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3424633)) (node (node (lf 1315106070263562244) (lf 1008916279371497518) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1728595) (lf 1004423676739420234) (lf 1728595) (lf 1728595)) (node (lf 1153058410180968632) (lf 8117414167024857743410) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 131952334995496)) (node (node (lf 11289920815357227327506) (lf 1117005965339246656) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 139103053766861) (lf 828737104132898824) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050873) (lf 909830486070214716) (lf 17249050873) (lf 17249050873)) (lf 117660831105088))) (node (node (node (lf 5033517067) (lf 1135017066924834832) (lf 5033517067) (lf 5033517067)) (node (lf 16912982202) (lf 1004396184787566604) (lf 16912982202) (lf 16912982202)) (node (lf 1908841) (lf 8560181039900245147660) (lf 1908841) (lf 1908841)) (lf 3244363)) (node (node (lf 101165808402568) (lf 100059182432296) (lf 101165808402568) (lf 101165808402568)) (node (lf 12175328519691862294538) (lf 105015306715186) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 9003056034351061729318) (lf 16846315699) (lf 16846315699)) (lf 878297594512916496)) (node (node (lf 57727112241161) (lf 136352864600116) (lf 57727112241161) (lf 57727112241161)) (node (lf 2007261) (lf 14966161496) (lf 2007261) (lf 2007261)) (node (lf 2072701) (lf 7305757431078695960632) (lf 2072701) (lf 2072701)) (lf 981880387217866798)) (node (node (lf 93696104730989123407757334) (lf 1135020369217814606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555800657) (lf 882780299124572168) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 1044938474891575356) (lf 3293449) (lf 3293449)) (lf 123158725681248))) (node (node (node (lf 112159850864778) (lf 4295295004) (lf 112159850864778) (lf 112159850864778)) (node (lf 581699) (lf 1004423672578670604) (lf 581699) (lf 581699)) (node (lf 1117024664621465800) (lf 1044912086612508684) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391835)) (node (node (lf 221199) (lf 1135009369000722472) (lf 221199) (lf 221199)) (node (lf 112713566560397) (lf 1004411581171810364) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135043461982863588) (lf 8117414162626811232298) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10939170844)) (node (node (lf 8633913991695749628042) (lf 1080987063388209204) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553853078) (lf 8559919828922833928200) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606975676) (lf 101162318168120) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 123158389325876)) (node (node (lf 35737953558569) (lf 1008919579919646798) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 990866692060708872) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 108858899628102) (lf 3178789) (lf 3178789)) (lf 981897979403911246))))) (node (node (node (node (node (lf 548869) (lf 981902379597906006) (lf 548869) (lf 548869)) (node (lf 66524279119913) (lf 1080981572004216918) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 6936723446222775697420) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 111057922883658) (lf 3162407) (lf 3162407))) (node (node (lf 5301739535) (lf 136347495235612) (lf 5301739535) (lf 5301739535)) (node (lf 1663171) (lf 860280998456541222) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 7231889380094826070054) (lf 7449960523) (lf 7449960523)) (lf 3440993)) (node (node (lf 1564833) (lf 136347495432232) (lf 1564833) (lf 1564833)) (node (lf 112713499443340) (lf 1004423675799896124) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 882798990822244394) (lf 16712130791) (lf 16712130791)) (lf 107214866432028)) (node (node (lf 7315218445) (lf 109963377115190) (lf 7315218445) (lf 7315218445)) (node (lf 1794139) (lf 7231871349203642138632) (lf 1794139) (lf 1794139)) (node (lf 1007679) (lf 101162318233656) (lf 1007679) (lf 1007679)) (lf 100066497396790))) (node (node (node (lf 565253) (lf 1135030262339436640) (lf 565253) (lf 565253)) (node (lf 9224227824150620029098) (lf 9150593980134220103758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 860261) (lf 7748434228663000907788) (lf 860261) (lf 860261)) (lf 3506487)) (node (node (lf 10035389081661512728588) (lf 109963645501468) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12027736550504384708614) (lf 1004400584847409194) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194343) (lf 828753598149492774) (lf 16175194343) (lf 16175194343)) (lf 3285391)) (node (node (lf 6509830161) (lf 1008919572671741992) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998051014) (lf 122608834707526) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 113643749955258445145505848) (lf 8560280135584721895466) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 138551552344092)) (node (node (lf 16174669969) (lf 113263120072768) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956382669815962) (lf 8560054936911655288840) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 7453376421863937851452) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1008908582051905594))) (node (node (node (lf 1188959098322862084) (lf 900822189719633936) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 68723839311925) (lf 105012487913480) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986798663) (lf 8117414146134136815628) (lf 7986798663) (lf 7986798663)) (lf 3227973)) (node (node (lf 1761431) (lf 117661435084828) (lf 1761431) (lf 1761431)) (node (lf 127556839325892) (lf 122606955888682) (lf 127556839325892) (lf 127556839325892)) (node (lf 1990771) (lf 909818391442309158) (lf 1990771) (lf 1990771)) (lf 3375485)) (node (node (lf 10847144912192706764806) (lf 13690732596) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16309215443) (lf 14965997648) (lf 16309215443) (lf 16309215443)) (node (lf 8255135803) (lf 7748515314347014651954) (lf 8255135803) (lf 8255135803)) (lf 138551552344104)) (node (node (lf 133053390676130) (lf 117661436018774) (lf 133053390676130) (lf 133053390676130)) (node (lf 1135030266232520908) (lf 7305757404690416893960) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17248952545) (lf 103361341423676) (lf 17248952545) (lf 17248952545)) (lf 131952334995520))) (node (node (node (lf 11476787339) (lf 1080976070419546128) (lf 11476787339) (lf 11476787339)) (node (lf 516151) (lf 860290892316508172) (lf 516151) (lf 516151)) (node (lf 13282196226605860028456) (lf 945832893065330700) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3211601)) (node (node (lf 12550627467) (lf 117653515960360) (lf 12550627467) (lf 12550627467)) (node (lf 120410282221707) (lf 1004411580903374904) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724936103172250681444) (lf 7453313361573549899818) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 109964250185744)) (node (node (lf 1400875) (lf 123158993305652) (lf 1400875) (lf 1400875)) (node (lf 65426915254355) (lf 127558314983528) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672658288700) (lf 846777892263657528) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1135002774548742190)) (node (node (lf 100617327796375) (lf 1135024767264325718) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471083827036192) (lf 8560199052099731406856) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490065) (lf 909834884116725828) (lf 3490065) (lf 3490065)) (lf 113263389204558)))) (node (node (node (node (lf 9518817189505810874372) (lf 1135024766928781398) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1531963) (lf 1080983771027472474) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 747674511205515276) (lf 1892547) (lf 1892547)) (node (lf 3424553) (lf 120952453791824) (lf 3424553) (lf 3424553))) (node (node (lf 11745239183) (lf 102258474123292) (lf 11745239183) (lf 11745239183)) (node (lf 178125514752004) (lf 1004406082137194534) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943787) (lf 765703202024013862) (lf 16040943787) (lf 16040943787)) (lf 3539297)) (node (node (lf 1564827) (lf 117661166649384) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 1099000917242314812) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 7453376411968333201450) (lf 16577880247) (lf 16577880247)) (lf 13691543580)) (node (node (lf 7315365901) (lf 1008916279908368438) (lf 7315365901) (lf 7315365901)) (node (lf 67626072694859) (lf 747672310840082440) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105583) (lf 9003002001051137835064) (lf 2105583) (lf 2105583)) (lf 963877534855512118))) (node (node (node (lf 4765048839) (lf 1135043458626453624) (lf 4765048839) (lf 4765048839)) (node (lf 1548349) (lf 9298276025712291807322) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 7453313345080875483148) (lf 7852564549) (lf 7852564549)) (lf 3473723)) (node (node (lf 88520417976457) (lf 123151745286172) (lf 88520417976457) (lf 88520417976457)) (node (lf 118210990497927) (lf 1004410480452206634) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943791) (lf 8117414160427787976742) (lf 16040943791) (lf 16040943791)) (lf 3539313)) (node (node (lf 15100813457) (lf 1080987063388209192) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 1044957722384859206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641238713) (lf 6936804531906789441586) (lf 136905641238713) (lf 136905641238713)) (lf 13423108136)) (node (node (lf 16107552912) (lf 138551887888448) (lf 16107552912) (lf 16107552912)) (node (lf 68725718605853) (lf 801715505831755784) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 8560181066288524214332) (lf 8658067553) (lf 8658067553)) (lf 1135009371618508858))) (node (node (node (lf 1188972292932182020) (lf 1116971880478670864) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 4094074909) (lf 1044957718224109576) (lf 4094074909) (lf 4094074909)) (node (lf 15638257863) (lf 7305793435686459179020) (lf 15638257863) (lf 15638257863)) (lf 3162439)) (node (node (lf 1237129) (lf 136353133035548) (lf 1237129) (lf 1237129)) (node (lf 127556839325832) (lf 1004410480989077554) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577896691) (lf 1098969576328790054) (lf 16577896691) (lf 16577896691)) (lf 3539325)) (node (node (lf 1035927981531652258) (lf 138546787123252) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16443482323) (lf 122609640079442) (lf 16443482323) (lf 16443482323)) (node (lf 16980598971) (lf 97862441107506) (lf 16980598971) (lf 16980598971)) (lf 95668450885678)) (node (node (lf 4094107701) (lf 136353133691000) (lf 4094107701) (lf 4094107701)) (node (lf 778327) (lf 846751502642413576) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 990895278289256508) (lf 3219847) (lf 3219847)) (lf 138551552344128))) (node (node (node (lf 13624500363) (lf 9150512881256066826256) (lf 13624500363) (lf 13624500363)) (node (lf 1564847) (lf 909832137485139980) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 76973062357004) (lf 136905372803301) (lf 136905372803301)) (lf 3227987)) (node (node (lf 10478020867438799962124) (lf 100059853537320) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 129206509461643) (lf 105015709204536) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104933028083) (lf 8117396148228301717546) (lf 139104933028083) (lf 139104933028083)) (lf 963877532305375248)) (node (node (lf 129205167055019) (lf 1117005965339246644) (lf 129205167055019) (lf 129205167055019)) (node (lf 65426915254295) (lf 6272523563778688778248) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105067245757) (lf 8560181064089500958776) (lf 139105067245757) (lf 139105067245757)) (lf 13423370292)) (node (node (lf 9076653869361651925142) (lf 1080987069293920352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564941984) (lf 1044909887320621064) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473693) (lf 1098986069003206724) (lf 3473693) (lf 3473693)) (lf 123158993854560)))) (node (node (node (node (lf 1335435) (lf 1080983770423492698) (lf 1335435) (lf 1335435)) (node (lf 103916399648923) (lf 1117015866581385312) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 7305676342096147333132) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 1044956066809086032) (lf 3359023) (lf 3359023))) (node (node (lf 11745222791) (lf 113254932578332) (lf 11745222791) (lf 11745222791)) (node (lf 13758963909) (lf 122606687223846) (lf 13758963909) (lf 13758963909)) (node (lf 1126030764498567338) (lf 6789203551122010554406) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3260771)) (node (node (lf 1826967) (lf 136352864600104) (lf 1826967) (lf 1826967)) (node (lf 61028331806791) (lf 1004418178778546244) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150697582724241866934) (lf 9002902914162754109482) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 119857706909724)) (node (node (lf 11142328850567594819598) (lf 1117004869988712502) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139083) (lf 6789167505832317108232) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 7305793462074738245692) (lf 2056431) (lf 2056431)) (lf 1008913531129298998))) (node (node (node (lf 13355786375) (lf 112159850037264) (lf 13355786375) (lf 13355786375)) (node (lf 68723839311931) (lf 1004379691844468744) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 8560117989505461846028) (lf 15638241477) (lf 15638241477)) (lf 3408193)) (node (node (lf 720655664502898824) (lf 113263120072732) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7896134315035445444742) (lf 1004413778987139114) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 7305793449980110340134) (lf 1974385) (lf 1974385)) (lf 3342709)) (node (node (lf 434217) (lf 1116988373152989230) (lf 434217) (lf 434217)) (node (lf 62128917192721) (lf 122609103142986) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153058410315284664) (lf 9002839868166017318962) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 119857706909736)) (node (node (lf 32439284441139) (lf 131955086458944) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103322218715) (lf 7305739390291907379208) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969249) (lf 7748542341442337062972) (lf 8657969249) (lf 8657969249)) (lf 13691805760))) (node (node (node (lf 109960827576454) (lf 1008916277358231568) (lf 109960827576454) (lf 109960827576454)) (node (lf 1548474) (lf 860278797688422412) (lf 1548474) (lf 1548474)) (node (lf 16577781959) (lf 7453376395475658784780) (lf 16577781959) (lf 16577781959)) (lf 3342663)) (node (node (lf 1515681) (lf 109962840096808) (lf 1515681) (lf 1515681)) (node (lf 12175328519692063694914) (lf 122607492595762) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880275) (lf 8560280133385698639910) (lf 16577880275) (lf 16577880275)) (lf 89619861569552)) (node (node (lf 3825541159) (lf 119860189937716) (lf 3825541159) (lf 3825541159)) (node (lf 2007251) (lf 1099000918718709842) (lf 2007251) (lf 2007251)) (node (lf 16846250171) (lf 9002956961756329164850) (lf 16846250171) (lf 16846250171)) (lf 112161864310830)) (node (node (lf 1499191) (lf 1008919579651211342) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 9002857859474782650376) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 8560280145480326545468) (lf 3211529) (lf 3211529)) (lf 117661167542358))) (node (node (node (lf 112709673787531) (lf 9150666003643397701648) (lf 112709673787531) (lf 112709673787531)) (node (lf 11806492703664705601568) (lf 1004418175020449804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465828) (lf 76973062422540) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277145)) (node (node (lf 10478164998020239958028) (lf 102258876825640) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8634058123378647646346) (lf 1099000916973879352) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980582645) (lf 7453331375972059414570) (lf 16980582645) (lf 16980582645)) (lf 10939072540)) (node (node (lf 1053944579064422562) (lf 1135024762163740724) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1108007568553951430) (lf 7305541231908302716936) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224522429) (lf 101160975990840) (lf 141304224522429) (lf 141304224522429)) (lf 119857706909748)) (node (node (lf 35737953558581) (lf 1135039060915486832) (lf 35737953558581) (lf 35737953558581)) (node (lf 942181) (lf 1044909887320686600) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 1098986069003436100) (lf 3408159) (lf 3408159)) (lf 136353133650040)))) (node (node (node (node (lf 73733) (lf 1080987066810892384) (lf 73733) (lf 73733)) (node (lf 138001394393243) (lf 1135043459230433400) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 8560054939110678544396) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 127550597431384) (lf 3162419) (lf 3162419))) (node (node (lf 44531361898509) (lf 131948911951900) (lf 44531361898509) (lf 44531361898509)) (node (lf 1026932878649893058) (lf 1044957720237375526) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584211023) (lf 7305739406784581795878) (lf 7584211023) (lf 7584211023)) (lf 3309929)) (node (node (lf 2214830097) (lf 123158993305640) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929465358) (lf 107764958199876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306077753) (lf 93465736773674) (lf 66528306077753) (lf 66528306077753)) (lf 131952334995484)) (node (node (lf 11745419407) (lf 1135009369000771642) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029675210) (lf 7453250292487068925960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 8117450201319434911804) (lf 2023647) (lf 2023647)) (lf 107214866481210))) (node (node (node (lf 13355901063) (lf 109960826880016) (lf 13355901063) (lf 13355901063)) (node (lf 8389107771) (lf 1004400582565707784) (lf 8389107771) (lf 8389107771)) (node (lf 7986815079) (lf 7453331359479384997900) (lf 7986815079) (lf 7986815079)) (lf 3522881)) (node (node (lf 5570453523) (lf 131954818023452) (lf 5570453523) (lf 5570453523)) (node (lf 128106595147973) (lf 122606955724842) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161132323209296) (lf 882796793678037030) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3449251)) (node (node (lf 1368103) (lf 100059853537332) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 1044957722653294666) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 8560136024794692288562) (lf 2056315) (lf 2056315)) (lf 131954482479144)) (node (node (lf 133603213631667) (lf 1117012562409111616) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101305037) (lf 8560117987306438590472) (lf 15101305037) (lf 15101305037)) (node (lf 17249050865) (lf 945859281344397372) (lf 17249050865) (lf 17249050865)) (lf 119857706909760))) (node (node (node (lf 9597722763) (lf 927853683088670736) (lf 9597722763) (lf 9597722763)) (node (lf 16912982202) (lf 860285394758287372) (lf 16912982202) (lf 16912982202)) (node (lf 66528037642281) (lf 891789699281633292) (lf 66528037642281) (lf 66528037642281)) (lf 3359055)) (node (node (lf 1269787) (lf 4295393320) (lf 1269787) (lf 1269787)) (node (lf 120410416455883) (lf 122607492759602) (lf 120410416455883) (lf 120410416455883)) (node (lf 16309182643) (lf 7231925411090868355114) (lf 16309182643) (lf 16309182643)) (lf 107212047810576)) (node (node (lf 3825541129) (lf 138551887888436) (lf 3825541129) (lf 3825541129)) (node (lf 2007237) (lf 134155384815704) (lf 2007237) (lf 2007237)) (node (lf 68727329366109) (lf 7453331383668640809016) (lf 68727329366109) (lf 68727329366109)) (lf 1008901984982138926)) (node (node (lf 101717107957927) (lf 981902379933450326) (lf 101717107957927) (lf 101717107957927)) (node (lf 70925010313305) (lf 882780301003620360) (lf 70925010313305) (lf 70925010313305)) (node (lf 3326217) (lf 9003056046445689634876) (lf 3326217) (lf 3326217)) (lf 131954818703472))) (node (node (node (lf 13691363466) (lf 13422100508) (lf 13691363466) (lf 13691363466)) (node (lf 614467) (lf 1044957718492545036) (lf 614467) (lf 614467)) (node (lf 1117024664621449416) (lf 9003056020057410568204) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3490139)) (node (node (lf 86441664369572614215221262) (lf 13422297128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121509793849485) (lf 122608163618876) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147479) (lf 8560136020396645777450) (lf 8121147479) (lf 8121147479)) (lf 13086654492)) (node (node (lf 499755) (lf 1117015860944044084) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 630578721870413832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 1098979471933440056) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 136350381572148)) (node (node (lf 66524816023607) (lf 1080977173957705806) (lf 66524816023607) (lf 66524816023607)) (node (lf 13060808272824844976194) (lf 1044909887589253128) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3195173) (lf 990900776921169990) (lf 3195173) (lf 3195173)) (lf 1008919579315667022))))))
set_option maxRecDepth 524288 in
private def p26247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc33a46978d961b2233ec6cb0cf918ae365862a8c2b1b2c30a46938da61a4a2e5c6d30b9519ee369867a8cbf1b4c32f46298da618a2311c6d30c451a5635386b28cef1a9c33b46698d7219a232ec6b90cb9199e36286668bf31b0c2fc400f8d86003a336c6c30cd9162636a85888d271b442c443ff8d2e0ffa348c69507fd17ee34983fe8bf31a441ff40ff8bf203fa2fac5fb01fd172e2fa80fe801f172c00745ed82460f2c1f286850d9617b476a421184ca0842109c26504250e4e1e6839286e30f3c1b8432187a20c8216cc27f05b10b7613f82dc85af09fc16b434385020d0a1f1c3cb07c53b960998ee49db304a476c4ecf84d63b3a1f8c3d307e13af62cb8ebc9d7704c475d4ea787ae3a9a75fc1331d7d3a7e0938e9e9deb16ec7394e7b850e39ea1a5c4df06953a161438e849ccb09f4732434987aa0d220d2c26f03490cbe1ec832e82eb04cc0ba4179826605e20bbc13302ed0a7e141829e873f0f541cf42f9850e0be2179c28705e50bc614382f086530f64194432787b20c9a196c3d9065907b613681ec83e309b40f841f384da07ca116c26b0459089e1358226844b09ac11241538262054a0a7c131029d0556098815482f704cc0bd41c1826a07020e2c13503893bce144834a829b04c40a642bb850a0aea1bfc3d706fd0df61eb837c86f70f5c1bd41eb84da07aa0f7c26d03dd070e09a81c2838f04d40e3417d826605f215ec28505790ae614282b8856b0a1415a42b7850a0ada17ac28705e90bde14382f686ef0f5c1bb437987ae0de24c5c4a913150e9e1ea83a687470f541d143a187aa0e821d2c3d507490fae1e983ea87d30f4c1f443ef87a60fba770c2851dc13b6e1058eda9d6304cc7584e4f87ae393a734c1351cd139561368e549c8b04c47224ef1886a11dc777c40d09f9183e35f860e8c4b1afc3124eed8ab225ea775c4e91dd30a5432586b49dcf0efc4bf4ee58336019c0bc4ee3806a01041664ee18082116c15e4edf812e024c00d4edd881e00540a84edb84da142c06281ee9db30f2c2dd83e287db0f041f64ed7824208d476ac0e101e13b4e074808b02393b46091868f01e217ce32085f29d8304a47604ecf8a9e089a1f3c3cb07cd3b36228847a9d97129c252841c8d7b09b406281ea8d0f1a1c35f86bc9d93114423b4ec7833205da762c1a1098206aa761c58d0b2a15ea760c3cb0b760f8c73b88ee9d7f0a1c24a841c845309ac1144ebd8b1e160275dc03502a53ae622c84550b4d39be2df8e6e8d031a7c2eec6810bb93ade09580dc9d6b03140f84eb3826211440a7422b84d608aa758c49500de05ea757c5ab09ca159a756c4b3095e10721c2c36507090fc62e383f09d57214403988b4852710941494ea98b2a162c29d4ea7818e0dea148c0250521192e340864a9d4b040408580dc9d47130c26085a68ab7102c206855a9a83116c6a042778b5e098c094824b04ed3a862d882749d3f0f2c2db833707c93a7613d829188560a4274dc5490b7a169a74cc28507b20f5c15e4e978a5614c42d3461f8d86187a74ac12b012202da64ec15f02b23272749c431085a37da0edc26703b53a460108291008e175e2eb86449ce7098c7394e8f80420a4273dc06505e5217e19b833110bd39d613185b71cea39ec746c6350c2f1b4c30b4119820e046405b4e8b8d0a3a2636585ec9d0f031c06e45498a96152420e415182620542742c06505e935060988d409d0710d427b84769d0310d429784769cff03f40534e7d81c60e5273dc4a10282065a195c3d901360caa1a4c55106920e8a73cc3cb025239cc1f28e778c7a1a2e346868a9ceb099c0fe8e73825209e2738c26b0aae39be25285a69cdb0f5413585590b4d39ae27b857e9cd3137c0e24e67884e04f2732c449005e0a9a731c0491cc317fc2ebc6c50bad397e19e83608a7b153c2d345398a7a163429c4e5d8b7e15ea72dc18d18690a3613d828c852b09ec14a4e5981623922352c6b90d4902be05780789caf02c403c4e539ca6361c2048407031a30d403c8e2d025602c406e4e539ca6361a2e8c5d10d6613aa72ac515019a07ba32cc6590d86190a729c183031a33b40318c349ca30354067811c9c9f1454066837a9c9b048c07f83e30bea1b4c34145f781fe19f436585f69c9714a429685a69c93018c03c4e4787a60fc271fc2871c7d391622881e3007a054a721c0d71c83034408e4e059c0a0c5418e8dfa9c0b381418c8df89c7f125403782f49c6f001471f458580c606640bc432b896a0caa2c1c5830b16161269bc1351a6d001e00380031c6d38fe26581ba8c1b0f6419545d38ba61832327c6c30cb117362e6864e8c231b0c30846518ca2196a71ec0c70239341624284831a0919c62e886709c77001c000869b88820a922e7c5cf0d3538e623183fb09cd19462e786509c6f120c16d46098d8a1822303c6c30c0d38d622184629c67001c00283408d131a242f2c6ab0bc938c6065801a9c5f032400d4e2d8186006a6a0c04102a5262e1ea82df065523d631486d30d8d23be1318276814701cc05141fb83f608140fb820311e907ee0fd898b03f2241a0fdc1fb040e23ba69bc4d5038934be69b8d2f03a207246a04d37839e34da697cd2f1a6f074c0e58d369a5f34bc0e68d689c57272c19b88509c53164c2c88e27807200f408e428f84f60a3a712c12904e9) (q (ReplayFast.packedGroup 6 0x18cc345826301fa0f2c19b833307623b644c1895d12de25a471284a90daa020c19382a912ea0a5c3c0897b07720c0a3c0c63301c6150407f836907251dfe07e80a90f021dfc199895d12de25a425484c508d611c42a488ec9dcf350416740fd81fa25a263dc12f1edd03f645080fd04922532476c3c50b0103f645080fd1dce3d444bf81230152253478583a9075a25ec2a68f6b1b8e01dc0588bcb030633e463d819911da05646564c7b82f205d424a8c7a9dcf26144b48ee7114203f405482551b860ec47c7c97f1f1b04bc1f54ee791423e340918ee69f1b22847c68f671dcd3e36347863f0d4e25327c5c2ab06593e260c18cf89e6716fc2c04e7f97de056c5c640fd908602a4450811f00e639fc4c280fd130616fc4a68249188202047c48f3312fd3e267b28f0a81fb210c4508073023e253412485b91e463c4c31e80fd0be203ba7c3c3c307dd39fe42188a100e639fc4a64f8591de03cc7c1c5f10c793e0604380a69eff0f141864f6b81523c2c1d4858306be0c3273fc843023e1a9c31e85f10bce09347b580a71cfe24dc04383af12de25a4797897a9efb3d3c14a4f5781be038c7ab4f7b8b1a16542c04f798a1a169a26cc4d90b4d3dde25181949eeb118c2e785fe9ee718f434583e69ee3155c1154f6f8b820fb27b6c0e1046a03ca353c24d0d4d3dae04280a69ed316740d24f67876216bc1534f49849a3d227b2c0a907520eb42c0854d12f53d8e0708543042538f61eb8e3c9ec316c47afc8ef0ad23d7634b86369eb70a5c1684f599316026404a801a9eaf0e944bd4f5582523c2a735c0e301c225ec4a0854d1cd53d4e169831e9e1b16e47864f518b820f0c77f4f4f8c0a19327a6ce2f03e13d2609083b11e393cfe2ac83a69e3b0cdc7854f17818a07ba783c49f1e0d3c4e4778f19014d3c3679186af097939ae16f8c7b81d60e922f9c5f30d9d307668f8c19831a30622e4cc1d031a3492054c261015225a42df85c912fe1e043bf88a118f60ea41d6897b0a9a3d247888f131d96131412b847b089a39b263dcc7b0b9225fc78688a098f7228413080a912d216fc2e4897f0f021dfc63d8843066625744b784a9098a11c423585491cd60ea41d68f491e2625ea735c5c912fe048c117894d1e2a18f42f385f11e7e39aa63dc8a104c202a44b485bf0b9225fc3c0877f04ae153c63d83a9075a3d244bd8f111e2d31ee11785c912fe228409180a9129a3c5431a86170c7a17c40d3893704c225a4476895d1e9a3c744b780890946065c0ca8159030606045fe80b118f53d364b48f4b878a09827a4c3a91e8f13cc2bd4f45852e0b227a1c09b03510e5607283949e830a5c18346d585a60b7c36a897a9e7f028407b4f3d88a23cee01a81509cff39fc0794efd8b8e3bf279ac4ab09893cc622881508d4f16c447745c98152171c79a40a98d4e25fc4b480a90b1e260c2e4857712ba08bc450894d1e4618f42f8866102463cc478583ad12f60a5c186830300e20b4c16f80ef12de03f424f831e9e6308bc450894d1e4618f42f883370662210c4b78f1d0122183416f8f309e73116c15d4e83821a02da353c0a90b820982054c8ed130609844b4822f1142253409085b91e4618f431d85e70d4e3cd44bf8f3b1e160ea41d6897b0a9a3a0c42180a91e7225ba054c087093e02a40b184be9d0725744c1826112d2253411788a11e6a25fc0908f3b1e160eb44bd854d07523a0a79dc22f11422534791863d0be20cc44ae896f078a3c741d6897b0a9a3ce616f83a501d6095a78ec8a1129a048412b854f1e3a037c071897b05be0e9278ec22f1e3a03ca79bc0551d293cd64b482611e670f0c1f44f31875a25ea797c2df06553cb615082c89e5704bc794c3bf07dd3c9e16f8f2581d615641d24f2382423c862dc88ee9e3f04bc7234f1d80e23c6e14b830c9e33179c31e4f179e26257278ac5bb11dd3c4e765829706061314172846b08393c4627d857a9d07015414b82c905a2113c741857a9e1f3a2c0794f0d824608bc4a68f0b8b7623bc784ce77054d3c1e043831e9e0b02444c54f038d4e12fa780c06500fd1abe31f86ae9dff04bc1f74efd825e0fb277dce7d00ad3be6153865f8d161ab22f1c65f0bc53bde2288eba9da719c43244ec78a820e4a346c97b05a61a3275ac11301b93a8634b86849d231a240544e8f825a391a712c4a9131638943064e7d806200cc08e4e7981fe16222f4c0a7097a17a43574e6f89520cb2735c073014603f40794e4d885e3baa71cc4a9098938964bd82d30dab150434646d3810e02a2368c4df038d1b2e1e58e4c8d93108c71c46c584da3ad2361c27b1d211afe1318e788147047c05143ed87a60fb235cc3d51da50a4e01082928d67152c73746ab82623b1a354c2631d411a6e13d8e8e8d1b0f3473e467f84fa1a6a2c2c5bd1cd50f96099858484f3098c13c419584d20652153c3cb07c9099e13e82a683bb099c0ee419784d2065a16dc27f05b519061318e2484eb098c13a427384c609ca138c26304e10d061408340854709f415142a584fa0a9219fc281067d0e461e68390872b0f341ca431f87a20c7a2fac6410be918fe320863e8bd319042f440ff8d1a03fa2f8c68d0be1198634686608c671a3433f45e78d1a179a302c6330c09178631985e08bbf18cc2ef46a78d561aa230ec6ab0c39188635f86208ceb) (ReplayFast.packedGroup 6 0x2da527cb4b07a60f5c1ec8a4f144228ac19a89e110e201547ad4a4f96960f5c1ec8ffd16c20c0417f8b67163a2cfc215900106620cdc4e9886d00aa293c165500187ae0f6451183330622278c4398b2f00aa293e7708a4f153e3ffe01586c29ffb0f745ad4ffb8b4616442624f039e0618ea7aec1290b7615041d5824713b23d742b34a618992132c53b8a611ff30a241a54ff794da3b8452c4e3780aa06ca35ac42f0d621ad430f864b1c6e0a527afc5b10a823d7a79cc0411e7122fe45f88b69feb170c29d453d8b7e14f27f9c0fd08c13a0e0808e829fe3171477f4fef805e05127f6c47908f612a474b4feb88a22dd27f4c19902a12a1e02d8a869fcf06045d44fe5889e0ae27f1c41302f53f8610a8eb09fbf170c2998fdd8b3a13127edc3410016099a7ecc54d073d3f5e0bc840b02a13f4e24a82f69f17016c24182da9da7110401682a496eb077c0a94a7b8886253253ac06d00de08aa1bfc51506fd298e15a82bd006e0b4252fc023003e2dd252dca5f14c6072c5338fd714f6296c1ab8a7494b710cc0138a5b1faa2a06769829494b72a041c4818314b5298e219802714ae0d5c53a84cd017e3e2c53181d902ae3f627c5cfd31f16299a304c13d028e18242ff4fd784d63f5a7c5c26b04da3e2a7ecc13d0376187c2fe4f8582423e127eac0bf1fa93f5e2bc825a9fab13341a14fd383162a02360c63f0d813f462da82789f9f3b4c1a04fcd8056175a7e5c26b04da07027e4c51f09d12a1e1c482dc94af16942c98a57150d3f1e2208fc5897211827d9c0491c771a042304aad955a060c58f4a6f896e06aa328c311000e194471d4a5b94b63ecc5374fc3888211827e0c65105b539d60448e7489a7134c20e45d780420a542eb80489f7f190c14a4fbd804219347ddc5df00953ee613781a89f6f00b40254fb5882613f27bec0271efa04f27d9c26b04de05f624a806f02f93ea600f81cd1ccd295e7d48a569f63122c16d4faf84ce0d047d6c6710ca93dd62138f751ccd3eae21881cd02793ea6136826f1d653e9e23a85329f4b004403d4fa39f0603c27d0c15f00953e3e01b82ba9543017424582dc950f09bc7c74a5794ae2a1c0c18aa094af3e7452b4f9f858a0a7a7cec26b04de3e5a7cdc23512853e661358256911f2244447823711453e5e03181749f2b009c1474f93899a02fc1a04f9189d2180634a860094af2a840c68a569f1f13140d54f8b841a13dc12d4f13806a05324ecc2470d51099613285430d2521662dc8857824a3c4a429c85910a6275c19a885690a70cdc198885290b321644ec833313dd136626e84d89f0f150c2b44f818b8e3bfa7b6c01f02be10c40e88e618096398409e4f6b8056008402585d7051d3d96075855907453d8e2de84f70a6d3c66045808d00353c56028801a9e1f04b42e08f868147028c785cf1904f139ae07085430421389628981f29c4717147234d95824e0ccc7c041dd8a0603040ee4a3184aa05a47b14a2980c604cc00d49f593ea0cc44ed48bf866222fa4c2c12301c60eb478783e29307260c6c885211c45260e28e85231b2915ae24c856a86ff03341bf4877813212a47c5487582f212b4712486f90de28c443b8333145121be4378337066a289a437c875066221ba4bdc4b501360cb21d2c0c1074925be0e08d2e8a8f04a40b482330a8e039478a82130c5718ac31b43c387860a520cace8d032925a60948f1490b727c442d833313b511fe4348a17066e286a23ec47d080211fa4aec34506f5253601581469283124c0bd49378a8215a2346c68d01e123b60db8210914303341be4663818e0df21d0c289050e0e821d2c50303b50b9e17380e9074917a603985e88beb17d43314843874a043430646d58be603ca346c5f10c6117b61d885ec8787118c07ec5cf0c8902a61e188ed1f1e25a436a898511da22844a6812101521a3403882491e2a18f42f880fd130616fc2c08f650a9e3db44a040fd929a22841e1868d049201c436a89850b7623b409080fd066225bc0488e6b1f0a0eb44bd82df0c1a163c7b2468d929a228412486d5130a23b4450894d024202a478a863d0c66210c4c185bf0b020c247b2853f0a9a1a32421c8ed114203f4198895d12de210c1d68f6a908703f4198896f12ba253445081211e2a18f42f888ed052e0c1416f88428dab25a4450894d02421a9c31e85f1049a0ec436a807101ed1b56450894d02421a9c31a8617015223b41d8824d078603f462386d512de0cc44c181a7126e02247bb81871bb11b56450894d02421a9c31e863312ba0ec447686d51e1523b647689689eaf09247c248ed878a23b44b44e25892a18324bfc457057525d609783f091db22844a68121130a1a9c31e85f1049a0ea41dc884392f61dfe07180f0878723b41e1884312ea260c2df877f07d225fa4bac0fd066e25fc2e083e8878723b4421896901fa0f0c4bf8337130616fc3bf48ed930a25a4421897511da25fc71289831ddb171c1f44e2592ea23b44bf88a1129a0484353863d0be218cc07e833512de38940388eed075e25ec16f83eb07d204042c583a49ddb093409086d501e63db40718f571dda2502712c0fd066a25bc4ae8975114238941d78f6b92f60b7c785c2970609389607e833512de25d4450894d02421a9c31e86330daa0c224bac8ed12fe0efc4b448ed9142253409086a70c7a))) (q (q (ReplayFast.packedGroup 6 0x2a32769c1631f5139861eb83d91fed397e2738b698aba09825b3c4eb004e3ba25b2c53304192d86031817896b3045c2cf8d3701b207c25a9c02b1cc12d461ea83d900ca0be259fc3dd06752b660cc81a8958f0f541ec82fd1cf52a1e28e8f6a8acb2dac5b28565161d29ee5a0838916a9298e2af84e6946b1324274400180023fec5114a2787ae0f642218441144d288e0c68181158d1a1e188868693d7110c015815d028923062128294800300040c688c103122c32460c35100460d741ad8b5516d613240018b21084e060456382950c921a545b5826104ae157410a8ad909d50f8609485bb04f239dc76c41b987aa2302000ca23000206e41f085910b3e14cc4cdc3d3133617ec14b89db942e0eb4467499b87aa284414b85fa9183284414b89ea87c3000451181b907c20d5400188c10a3a2d3c1c4899b13b60f542cc859111920ec42bd8a1293b70e24038811b02120f541ec829713aa2a1c595900514962d1c05b80a110a9266e1e983d5133523061e983d516be2d5c1c488c11337400c50648c187ae0f541c089df052e280a34ec69d0a3e1474578469d96be148c57b43e180062d0c34e83e10a3a2cea34ec5910b3e14ca1f0c3e1167517ee1e983d50beb27ac231c9f1075a23021f0c3d3166e0f744f88297142d0f7e1eb83d90886110454a8ee116490c7e2fa831e871b0ff41fc8fda8017002c1a0436b884a058c231430587ae0f64221844105ab2a447708b108373000451180030b22167c299830516262c8c58c851d03720dac54882d51522045c1eb859f07aa20641b0834b159e07cc06c899b03b22b9216ac4430a3a108c13f8389162e2c2416a84c70bf6173c1c5c15b08c50dae5918b190a3a108c13f83d707aa0f647708b1108820dac1c48b1705120d2c5848acf05aa131c2fc86b1039a13a21b5c11707ae167c1ea881906c20d2c584840d01b207bc75d431b871a0e2c73c41b980062c8c58c851d00b609fc51a859f0b2214cc1e983d707920f541ec8a43003a06e45488ee116220b344ed89f113d6279418e831b07c20f7c1c6838b06da0dac73c41b996322c8c28e842307ae0f54221815d0056118c34c869d0c0e003c34a8a7b06c20a241a58b09159e131c0dc84e8860b167c51185910a6600040018425004a0a54321864d0b9a181453183050a3e14745788b3f02b6399c0e6900715ad2cfe0018b1d167603645258ed3150f0c445a34305950e0c1258ec3d707b22a6c7708b2a94c7000c531844308822352531c00316be009421282950c9a177c2cf85910a660c142918af706c22c242068a6301b2295456dc1631f6d298e1eb83d914c62cd2543c42507f6110c22088d5004a0f5c1ec82950c921a54273855f144f2a8c7708b3291ab0f5c1ec8aa51dc22cd2182c025084a09ec03883d515b62d0c14a86430c9e2a1c2fc82d5060a284216ac3d307b20b5451383ad11a92c261eb83d51de52a1e1eb83d507fa131c5438ef316ad2b6e0128425052a192434a8361084a0f5c1ea828906963bcc26384e709d2157c56cc1cd15bd0006511800307ae0f545b2842300022b6c58d8b0916a20a241a58ad916b2132c28e81cd1dd52c26511800316ca000472f8adb80062d9421185910b3e0d545a8853316b2147452783d707b22b0c1b28b2d1dc2401454e8a4d00560574231869f0bba012a561c3d713ca0a5c5044001949e00040028025003a2c6c5268355200a2d445ac8b2d09920d947d74a4f87ae0f642218441153a3b845964a2f87123f52516c4d5038d288e1ab835f031a01c418580030b220f4c1eb859f07aa2d045b18b5d16aa2c841c48425004a280c50682950702190c508866d0a76082c7ea8d3715bd21b617f8e7a8d0f00bc22482a48cdf1a1c2934003949e2cfc5b38483145a2c744368b6114462d4c1c48003145e2da42648343001a001416e86591d39000e241866f0ce2197432482dd00063a72517ca2d163a21b45b08a2316a6293c59f838916ce120c0138e9d0c86193c33682dd1faa017456d8ac309aa071c10a818b1611288e1eb83d505120d2c56d886d16c22d9c5168b1d08560d5c7798b69098e157c14686490d2a0734275486d90da0d445a9486d949e2cfc517864316ce28b458e842b090609fc436835d16d213242fc843d14452d6e01b8e98945f2d9c5168b1d08560a32516c35516a60d7c5b48b67149e2cfc43685990b220f4c2cf83d516b614cc1ad8b610af60e242af8a2f070228b2802c3d707b240122e8c5d10c9140264b38895075a2592803cb4b06c1401601b82c1056d400e14b89e894ff02740d44a4f87ae0f541ec8ffb1586293c5a98ef308260be40328a7f030e2d9a800c4131de5293e43683d507b2293c53f8e7b00ca0bf417c840b14470f5c1ec8b5b14c6288a7fec35d0af93fee1ea83d91eef01bc24a82f89ed727d44f84e73802201e25a5c3d707aa3fe2597c21504ad293e0c68b66945705647b54a2386ca2cba510c1170212015406e4a0781123dda436cffb10d921ce2dd8e73032b0224251819490db21b41e983d7140a21b443983d707b22d2c19889f890e70f5c50348719e0609e232fc5b7066e3a7c32f84be90db046c1eb810907b22d2c527887110da288c19989e31ffa21ca436c11b07ae04241ec8331066e274c7fe886c90e3046c1e983d702120f645108a2b066a27844388ffd80aa) (ReplayFast.packedGroup 6 0x86c0bd5025878a02027b9c5bb1ee61902340c6810091388628f8e208cdf19bc1f35023858600dc7f2502185fe3a1280fc4cb1c99407601b82b8a0373fcc14a50199212095443e5017802205e21e1c4250785028e09280a294b73f2c52d4a638852298a2b5c5ad0ad517b611d85ec96b30eb45ac4a4f884e293a29ec26b0a79405601282949e230f147884f1d824e3c72809c2491e45297e0138a5e9cd7090473546a782421a9a7b3c1231ecd40460968e86852309ec14846418b76190254fc0911cdd0a4e1498a9ea01f109434d500d85fa3c02805c91b0666247a802c42f0529228628a88a0a007112c22685a69fd311447f44f9f886e3e7a7fbc437053d21564f48855066627527edc59d0b2e13847654fcf891a0be27e3c45305713f1601d811c86430224251832094b7296c5344fbf8222043c7d7c4d9038d3d5e0db81d49dd312b420e4ed3824616ec7ab46bf8b761afa730c06302f52dd62c785970af52d962de85328d7304ac35c8f1496b3038c5794b43824603c2579c12301e52a5e347863f1de9280e5a18ffb159127d61e983d513d222ec1d889ec93c70f5c1ea83ad1405231e1eb88c68bf70d7c140827d000a117454b842500020d5c4f185fb14f22d745a78ad7004e13344fa85f91f7d27d6240848316a22cea2fdc9e308ba0d5c1408a9705420b1c14085fb01b227d256dc365099a02fc7e749f5884a009c14a86430c9a19b42ef8adb149228fc4f2c3651f25278e22e8001152e0a4c69b8a2d03be278c4f28425000a299401381611fb5279614082a1152e117451682931a6e077c1ab85fb13c610940028b6513ca2bb457a8ae9004e0d9424182950c861734327826700120b741c4835d15e5279654b82931a6e077c51689e30a461094002802702c20f0a4f1c42516ba2bc40138161052a1934302813d039e060c5818215157d17ee2cf845d0b2214ec21289e316ba2bc40138161168e17ec74e49e38b4616441e983d707b2117426289e30a4627944f889f506ca2d124f1c5a30b22117426283d715da2bd457583650972278a2c3c3930b0e172a561c48309352a5e58c8281054211741ab8b1706ca0d7458d8ac3152e0b32561c3d307ae27841ee8b14952f2c642c883d70b3e117406c853b15ca148c0b0892a94b3135427e4a279ff6060c52e49d38332085479d840b02ed266e2fc848116a117ee32285cf1f8d0a4e1498a9a871b15741e3429385021174513838d15220f5c1ec800114b20d545638a99152a0d9414989d2871b289c14080050b22167c22e8425004e0e3454c835106ae2a74299899b0bf50e3613e8365052a190c2e6866d071a099c2fc802d0992133451c8aa516b22a2a513c2810542117416382810b22167c22e8a27152e2a72513cb75152a289c1404a9786b214cc4cd834d152e2b0a5bac281054211745b2800114b12d9656382c6952f0d9454c4a2787a60f6454b831107ba0a5c4fe499b954a147454d434b833208aa149c311152d0a064cd8f6b02c6109c1eb83d505023ebc144834b06ae0d547d488d505aa07347be428188ba0004730899b1ed6007c213800505020a4c46a84c91dd22a4c5ba85f90bfa293c7698a271f5210345b24b7589022d445ba8b249dd30f5c1ec8ee105262354264828108ba00047308427000a2a8c7e285f90d323ba27e2c48109062d4454a429385020a4c1af82d48527266c7b58163084e00141eb83d9052619142e78ee91dc22ccc7e28b269dd3266c7b58163084e00145518fc5152d0b561eb83d905a93b660ef820c93373b645498ee91cc2266c20583e516b72d6c5594ed987b20f5c770845d000239845518183151339645444b7589160f945594b5b83062cca513c1cd03a23ea476c81df0389266e5138fa913363b645ad8005084e05845ba81d111aa0d7c5888027163a3f6e29183c296eb289c7d4899b1db22d6c2c8859f08ba2dd4588835f11aa14d47e4c51f01513ba622e800096eb289c7d4899b1db223060b08427004e04f4301864b004e2302513cb5b152600d408b859f036a03640f78152860b02c402b4005888611041828f6b000a3ea47ed80d91db1001621e844308820c147b58b5b000a266c76c8b75039e235457e8a2d042a289c0c18ab293372d6c4cd430582c610f42218441060a2a4c22e80011dd23982182c44308823f247d4800507e60f5c1ec845d1dc2073400088d51cc2289c1af8305003e0a5432685df0306013c559809d1c913f6e0e480049f93011408b810901ba1104221843d08ba00047308fc911aa34dc0ef8ee915253f2622e84430882001421e8b649f530f5c1ec8fc896eb0744002c4410886001458e4a4f82c604f2300c6010279266e549803516e9001622184410b3e11742c880050a66235428e8fa9060a0d6c4cd8a4e9f5314741f983fb1dd50f7e27b8260800b0d7c18280050882110c1f98f7d02c603647b54005888611047ed8faf1db211740b080011cc20fcc1fd8f7d060a2b1c1ef835f11aa3ea435886b70cda181409e800506860e241ad8a4e9fb7110c2208ed9163a148c1f983fb06ae0d5446a83051dd7009c7754fc995a23b845454faf87ae0f6454c8ee116513ea61f983fb1f913dae1eb83d9148a3b8451c4b6589c6000473085910b3e074476c8ee91526077c5b24ee987ae0f6415a8e99002200dc7ad807e9db30f5c1ec8ae71dc2)) (q (ReplayFast.packedGroup 6 0x124417851158b2e162c262511388d611c42a446d1819a22847278fed0da12d9627b8b64a22311bc2348548a20306544b4505d8bf6000a484c12d1c4521ee11b887a91ef21f4484824111ed270e2db85af13850d1e2868346a07f143482e43ed825a0fb2802c0212009293e00f8a4ea05f145481f4fed88b640ba18dc3cd06351e061e68780863f0f4418f4f5987b23fb24cbc3a11eb1262625a84a9035523ce4798997131226e24cbc1fd0412265a4c4c201131126468808987932208041048986932326440fe89aca21f35ec0ad8ca08d47126c33386a29953056c65449db93b62842651cca302b6362a689c1831a25307660990be9833306460e818118dd3c0617f8f00982b06340c18c14a21b183c31c510b82b643d2609c18b1825442624682f0a20f06340c18c1ea1b7436c63e4c13831a060c6095065a0ca393a882c0371f8d440e069811ca1ef00d487650f588663df277cd0f7124117262e490f497232e440b1815919ad115622a814e897b16dc77c84bca20323fc48b81ff11e1339e241848519cd30660c18c18a1bb43745b750ff83123082479c923120207fc47950fda1fa057c0ab8b94a1fb2f040ac8ca6a1f730e40c08cf0a1bb063486e4b8f97ee056c5c74b6f831a2dba86ec15921b943e6666815917e143de48f8331123543d6692818118ed42e685c8cdb02b22ffa85cc16302b62e52790c12b016d1abe3578f209f6304a4091887c9cef42e44e646af8d5e39da5fdc05d1f612e465c8815b17f543ce0ac8c0ca1e3057c0ac8ca896fb2db40ad8b7ca1d7008480f4ca58afa0d642c04bbf994a2efc0b0815717252efe8758bbe994b057c0b18159194943be213842d086637d2876c45502a143ae0ad8b829eeb110c0ad8f74a1d313247264b97972e060c5e04c83994e060c64150d982b24362873c4cb09d5439626484ea970b43945e9815b170943960ac81631961196632c82daa1af056486b50c5846a4312487c91712260e0448750e3a1c643860af90e0a1c732840ac8bba9cff437c73f50e182ae2e32649c16302b2324a86fc16302b2332a5b7c18316dd43760c18c02a1b706046954fe79fce2dfa86cc02b1cc517260c185c8a1af00ac86ac42d1cc7007c731813ca1a7342c0bf8da2a1a338b406e50cf82fe374a866c1350035432e016802b19854326216813c809f007c0274e9388563a4a807c18319253d3e5ea8ddd1b4600848078f4f149d3c8e0c18b969983060c671499d805a00ac66048ab89722732453c8a7115608f44ce4f038b723c0c79150c78c2e281a453c2490466229a862c0e11f09430e6e9818d188943060c68c48a17f312c0c08d00a17b163c78f50bb802e01fa4d5c0e3075a2d0a4d3c9a9134e26aa7e6c4331f99266627f8998a1730cc44e24e778b7212f24d3c331134d0f9e09485bb07ce39dc4b444bb8b7212ec3578f208207040c08980b6a0db0a1414182c89c8f04b42c78e46a0bf417c83650b7877615ea11dc333134d051e0178146847308e411d88b28be7094c2f950b59af614746bf4d779aee385428f8e10a16704a41f340a5814a0a9a337c5b309fe0e0433743b7876e15ea858c337136d42be1598042a15b04841228526a1570aac0214f478b2e163c7a350a98b4a168c2ce81f3205604726a9c1cb1aa534ee69d81cd1b91429e22982bca14b024419445278b6a149a851c08d008542864af89590756255a84fc08d0192010a830c5b9212d22a68339060846308c4122824711511f8e3f187dd07021f5a4ccc501133142761d78a0ca13713ec5ba50998856175a84bc121048a41e47c1cf8301dd425624682f4a1271ecc38682450edd4246030805f0239402e8058836a11f085c0e0508d80760ae2845c48f02f14226035811ca10f0a241418360a10b004403f5065819a41940f9508380220ae22f9c541075e038c2f946cb875a038c3655081891e05da83fc6610c7941f62258478a0f7004c15c50798242091413a4eaf84ae16022f9c0f10be63aba83bc4f320ed07b60f781ed0192054283bc5970b1e0f142bd50758b2e16740df907503e50d1e1a3837aa0eb042c1165073826204d40f65071891e2d82837c44b08ed1a36735824101c21a32774c4b11dd141b6833841ca0d7006403f5069868e032e1bd837701960ae2833c289050a0dda832c1350512137c20e5063818a082c75b50619c620df282fc3471d4d41761a38376a0b704b41f849d984062762418c12310612576063895ca0b3019c0bc50578a82038c2b385f301e1076e31281daa0ab08540bb50538b660f9a828c0cd03e5402e1ed900aa09f0364168504d8b1e16742994ed19da20a9a825c037065141261df83e8a08f042c0f94f098b763c2432046bb8d2e1aea340c02d0d023f0a822c2210239410e1d48302a083009c0118c54a07f03340f84fef804e04f2750c01f00462dfa344c01f004e2e6a052c68901491b562248fee8d53048412686a88cfb19f431b40f781c61b5449b40f581ea03e407b456b87623d9c750856a9d170ec47b38e8b01ed40f628c847c8bdb16bc2f6503b8b6e261281cc03d02a540de0308078a06b0c0c03e46d18da207ca819c3bd0af540c6075822ca05f01040a85029807a40a2360c4991249149e13a86c10a4d40b6075825ea057085c0e345258b561394292502983c6054a7b9c1291ee5409e030807e82f7) (ReplayFast.packedGroup 6 0x1dbc06c906c8f671eec14287b306ca34c46a680270a4243a23d9c2890f651eee14182850512351c1b28d428f6f01cc7c247b3984e06346aa479f87521c443f687f902421e260718fa30d4d1dce08885a68edb009c2198a81145d1d462198fee8e17069c76e46ad810e1ab4372c773231a1d2a118cf9b04611b2e12680fa8d5b0214044868b8dbe0e4c3b945f781ee05e22f6c283050e0c1a2e2c15919a516ae10187308b1341b43b781370e6112fe0e890f48943128424f83e38eb246343f443cb8b2a162c29b41478892051a1c9c285050e4292197c3bb1fb103ee07d91a10f9d099623a82c681f71c2c3db80fb22d21f1207dc39301f61f2c2d5919901ee1d44134828705120f2c09183b1065e0f8c341868b0b1209948c7439381ee1d441428287093a128c19387ba865f0e048ca87bc81f703ec07b875104d217143e283cb0b5e048c1d890670f7a0cbc3e080e30a8217b43c087b30d5a12fc3dd84a306df16241b3836f0bee0e4a25fc283050a0a1c85282c7064e1b9422e8475093a1f2419b84be8bdb419c3de80f70ea209a436580c10f12142c76e913081f703dc3a88285050e021404480fb0dc90cbe2e287c50f6e0a1414382890aaa0ee41cf83a10b2e043419787bb0f3e09041d8855d050a0a1c3b6825b0bda36b41888db88b8b1edc2e2904887a30a14143918681f742943dd40f7a3421f3c07b919d232e1f248c687bb050a0a1c12e84991b6236f41888dc681ef46748d087cf232e1f242d6918d0f76127c1e8870b002a00641418287051215543e080e30a820ebc7de8499126e1b3436385f1060e01c457980f70f8a03ec349919912121f2a8ced1a10f9e09543855197834e465a8cdd19b233a1c9a8d0c7b7233f0a0c14383c5060543ce0b190f286ff1e5c1bf88089f0f12647c3519d90520eb440e4fd9850e0a247ec519ba3360ebc1d88812a3371c741d58718a3330a14144850109fe1e241bf87bca32f1edc00c8283050e01e41835195850a0a248c9c0c706f1419e2849066a32313dc843440f85060a1420782c6a31b12d48c6518f8f3e15042aa87c0a31b0a14143809b065d462e06c85389a5305fc0c58d28a3130c2c3f8518789520c9a897c475225d3e6e1268238846308e41188f9a9aff35fc0e78dc8a27744ec19c518588ae14547c7517382460eb47684237846e3e1a882c06d05f1134e2549104855b0a1415684d322e5419628a9064a08b079c82251838a163d8a8c0c32b16353ed62018fb49c4316742c7853a85df025417744ef89de13d420e4e1f9c42387a8bfc26f012601b408e517d892608a28bdc2bd08160be2177c2ef0c1945e625490a6a2ef02448b051738a120dea49fcee105910806100893ea0a7049c8295121818a40e2828c51520a12c6e58d8ee09ea712441cb82f6914b11bc899488f80de12540bc46618a1644c20bec175012a05f211cc88f046208e445245e7881a101423d40a78c7a198419a849f010e3d4c04383350c7a179c053807106113de61eb8f78a113067c0a8503586ea0af27dfc5b101c60ebc7c2454582ea019c844439187260e442a282da9f7b1edc3da801a837702fc0dd4c1582fe30825b1c4991ebd2d268338f1902392cf60d281aa8cb30c4432c440f881e101c23b4b2d8822102423b4b1f8266448258dce4f1a812c1e102824709ca0752560c437089e0afc23d4aad982a342c0c08c5494d32b045348f9d15592b060c68b1e953b031413685150b4e07cc1118fbe94fb0f5c1ec82bf22d52936584836092c32d245838a7d149a45cc5b18ac1167a45e41eb83d906062c6c09b8159153a3b84596831112c12d8e014802b20ba3fa454e4b1ba2f22c6c2198a7d149a3ef434d4ac19ff645ca53ed17714fa2d8c8bc818315823fec03180b1206945e61af8b06a2e745cc56046598cb23e528bbc18d16c51806218860121c92c1e58385990b2245d62bd8260960f2c1c0c58b62a2e7060c5b1517189920d0a8b7c2fd00f545b627c84f1083945ae22782b481d303a400d5169877e0faa8b3c3bf1f19459607585590451458e254907c9e7f17041f6455581d63cfa2a8c5510aaa10728b0c4a90c19457e048832c8a1b1134286841ca2bb06647f646538cd2194a32dc6670cb5456e2e184c4a25f170c8975159858244628abc3252119455601a8fe8a2a7017c032860ca2a301242ef866aa29f1424753514d8b8e38e28a5c4331ffd06ee26681baa293014475b514789060b728a2c5c507d10a9e2db82a69e1304a4784508190a2272c19989c482fb42040be860ca28709b428585a69fa701bc7e9513f808244fa1f5c12d07d5450623784690839389e00b807c82ab389c0aa513f88b60ae21bec51106f9250610e894089b7102c201847a89af136c26b85a691eb11440a9421391ea084a89ec33b227719a4323513989a2133c2d340f3823e095403980f2a26f153c11645e9823e17a2578c24d13552bbe5788aef023944d6744863704e144ce2838505083944c610586c4a25f1424299512d88ea3fd2895c46d08e61522894c5bd0af536260c08ac49a6b34d40e68d88a24f14241be512588ae169a891c5c507dd448609881a49ed33da40f9511f824a23ba83dd07f11dd3c2e78580a6935f104483d495f935e2514125895e935f090c12889aea23b015c01880370659446e15d803b0c19446601b8056a22f)))) (q (q (ReplayFast.packedGroup 6 0xa24141836109c6106414385550f52071c76d8797036e39ac31686211eae07e439d40ff84f201d402d87e300320a0c14282870592395c8c4407580ea016c20c840705060a241c080ff0e460d8405484fd1fb2206412789ab1d1218dc07d83ed04061d0a07fc05b05060a2407f836103b61be427186ff0e4e0b6407d8287051204a44ec82030c723d74310871903aa15540da87071db606dc38140ff81fe1b2c07d824503b61e0a07fc05b05060a2407f81db06c2138c16687e501fe016c144828306c2138c16683ad01c62d0c744868503b6048c14282a704ca20b2153c2a71d3e0cc437a839310090b361d681230b5e415a0edc05b232103fe16680ff03b50b3602d908683b713dc03a805b050e0a241a1855507420e7c1668a2d01be14fc1d88edb0f061ec43cd81b70182140c3a3821103f2076c31643438246016c14182870fb220741a18e8b00e20c2c3f6434385060a1416382c908ea015440b83370de10b362718287051215541d0839f145a037c29f8edb168617ac2f886290d9a159c3c187b111da1e6a03ac05b05060a1c144871506c2138c3ba82791012048c03a84f7101e0ec42d7825320ae201c2aa87a5145a1a3476d81b70f1d01d638a82791012048c144805b05061dd41b08419080e203427e87e30b663f6440380e3075a01d41278ed080eb0a0c14282c9081e01541e8807484f30a2402d828306c21064203812d22463dbc27e405b859a0d0c3ee834300b603ec03881290b760d9c13c863d0be21f441dc870d21262d643ec43678b561dba1a1c05b0cf6006403c42dd85060a1413242cd80b60efc8354269849a3efa131c3c500fd01d637783330ff5016e2f6826305ba016c1d487f107021fdc3e882690aba13dc1dd80750fda0b3422e84750fea128432f86eb0726188c3f442cd85060a148c582cc84d306d476d878d078e0a1c14485550f4206dc3b842638bda098c1e082dd04d217b482d87f90cf61bac3fa84a10b5a0ecc3f68541010a0f3c1d48711023e038c3c0836e810b021c04283e284d30efc3e8426384c609a407b875884eb3a2431b896881ff16ec07d40838be21dfa02dd19501061c54041805b00eb1c441e2872680b7020c13a862705b203fc1e680250c82016c1d4871d0e220ee414787190c8619342a080fb0c9e178409480751eaa3d841998f8a85b303ec12386fe81070d0c16c808286870d0c041c08305ba09d41c0828505121fc41e2882904aa0d743be84e51b9a0d946d942dda32a1b7a041c2dd01060d0e1df83c101f609343fc42dd81060b661d983c1077e1e7c07d4083a32a0ea4143828901060b644048807024615541dd87a50d1a203a16cc08304ea0da416c83cd0032105414482dd06ca09240bf80f702f2306a16ec019082a0a140bf82490bee305a16cc189050a0a24320805b01fe009414786430c92193c336869505ba0b641fa83fd090e12241a18dab062236fa1a1c123079e0ea41b2836706862bec05e80f10bd60d743498db30b5e139a07fc283050a0a2407f436990260ee43f840ff9b360d946cb4083a32a09d41d48285050e038c356836910121ffc8c6876104d203ec090824907a220842dc88ef01fe020c19443698d5a46541d480fb06d21fec1248285050e0db485286ee86db3c741e8880a86d309d407186ad01f60ea41b4836d0b0e1f4c2e586ed0cf7015483645cb8b761eda2c3d18d07261b7478e83d10ec90db612286e486d30db41b482450d150da61d48283050a0a1c1b4808306521f4c3c286ec879b0a141448c3d06ca310a1b4c5bb04c6048c07188ef01ff0f3414282890c7a18d407f858706d236aa1b6c123075202143a5836d100a1de478e83d110590db6131812301c60f341d483c506da172c3418e9f0fea0f443f4436d86d20db433d474b84c61e043a546ad8bda1ab23c2c05505911de612682450f051d2e31e86a68d5b0ea431187f08c830a1414382891b4e0d946db462381c60a0c14281230fa203ec2dd8771048a3b4419982c900aa1baa13ad1950c4609d438a83810e3a189e1df871084eb1ab4311822f075203ec10285b5024209d431c863d0c4217c4583877f0c4e0e043e087791039188e356822f07520a1c144874b03ea03ec311820b0e460fb431e85f11dae1dfc3d6855510310fb632086a920f2209441785a907d9188e07d81f5045e0ea43118715024244d4313c28705123b5c3bf87a50aaa201a311c0fb045e0ea414382890c460e94381812104e218f42f88ed70efe1e142aa87928c4703ec11783a90c4e188c2f886350c821f043de877f0e4e1f162d882728f8308bc1d4857707da0eec38e88130eff04843bf47bd81f61de4403881d0f260e9431186350d521c623ddc5410b62159a3bcc2870512155412d474b8d5a10643a581c50ef220343d9d18304c11de61ae8419038e085414487790f660d9463981811a451ece1428c610302345a3bcc2850ef20744616818119c91de61b281d1051230cc0c08cea8e971ab414282890dbe0d743bc81d10e951de614282891aae0d946a6474b9a620d9469946df85060a1c18387ea8d5b0ea41ae86ad232a1dd2356c22f08320a1c14487b30dfe071c2aa87790e96038c1e7876f20da015436f811f0d5a03c42f585870b960da433d474b84c609a407b874a8cf70a14144807318b5161e33d83cf06ca0db42c347b38f66) (q (ReplayFast.packedGroup 6 0xe2c1e880870b7604cc11983bf10ad09d600c81d504ea08bc1e0872a84eb075400c838b07a2021c2dd885700e209d21e8c37f0e690e2e00c838b0e710efe0388c188033075400c8131034e12ac09981a5021a04d400b83d100f230741ddc261226e095a041c5bf0989006604183bf071607543f780191c4e09d200cc7f306fe1f9c24f81310f6a0eec13a812903ea02c400c845d1cfd0efe1c581d506fe1fbc3f383310fe50eee09890e3016209d2041c083036507761998f5481070e2c0ea808301ee07741e883bb06df207c3e385bb10561eac099825d0e3e30741d8836e877707541e880f7077609740ea808f163e12741c5837f026204cc609849901621f3440188270e4a2e14198845d1e050eee1dd83d1077d0fb6653815b1b210efe0988133196605645ea80b1217d077604183bd03aa023c58f80f70b2e163c7574083877e07540478b1f093a0e2c1e883ed03ba0fd4203881f102a25a4041863c880f04840ea808f163e12742ce838b0976117422f84071022208c7af8b65104d101e24e81210976117478681d506fe0cc43fe88011ebe413427b880287eb0e2c0ea837f0e261c6c38f83311ea907760ee8071002e105c0ea837f05f20ea418441dd87160fd409b81dc87db0e2c0ea837f0f721f1c38487bf0f860cc41d6812309790efe0ea83ed077d0fd61c583f5103e1c7c40a80e31da50fd61c581d506fe16e41fa89691eaa18f419885f10e262d643fe43f590220f8c38d43ed87a201c400b841706fe0be41f6830307520f141fa43ed87a202c40478b1f0b3a04d42048131082204cc14b8479177e2e141308b6504ae08341e69136877f075400b841706fe0be41c5813306120c1c1d483c5052e0f4460c89a7031a0fb21c5c1d507160efc0478b1f0b1e3caa1fac3ed0f8e12643e643ed87da1c7c4158fbf10290fb62dc84990e4a206c1f1c0e31f090f4611783c1079e1c2411e879c879f08cc1248704879b04d40988133021604347b443bf83aa0e2c1df81b2878304d40998225044e04342cb8b1e876b0ed417c43bf826204cc25585c7034a041479443a1a1e62df21cacc0502b22dc21c5c1d50716023c85e8b1e87171ba40ea813102660e2c3f984ab034a04141f8438b871616e43da438b8e1e07541bf87e7066a127c04380730bd2062c42c87b486ff026c25a8b1e83ab1d5c0ea875284eb04cc60c41d584ea0dfc3a7838b03aa1d7c760839387523c6a0eacf0f03a90e2e1c581d504ea3c3c3af8763026630640d783311e6e1d6a1c5c1d504ea0dfc3a7813320b630643af83dd12d218f4319838b078a07542df827506122584761857b16ea0b4c29e853f0a9a1d341ca875c8717075413a838b0af23c6a0eac76707420e2c1bf874f0df6097407b875d075e07543af83930b8e2d8c3b143938e9e0dfc2d8875d01c60ebc3db8f2b0db5075637d876703aa1d3a13ac38b04ea0e4c1ddc0f704b909d600b807906fe1d3c7a8875f04ea005c03c8f510ebe1bec03883a106fe2d643ae80f70e9a038407743a18e9e048437d43938ece1d743a7807106fe3efc37d438b835204c41bf8393030632cc0998c1d01620e2c5ea439382660dfc60e81a906fe04cc0988c8501622e641c5c1590e510dfe3a782430e910dbe03890c486db11d471c43699bb6073469e43678b5a3e1a1a1ccb502b22f5a0eac6a70c7a17c40ea40f781d603da0eac24d0762048c0ea8af116861d343ae80df01ed0cbe16f884285bb12bc0d242d9802a444475142a7907a20e41c0883a851310cc86c428789961ad42744285833206aa141c9f3117a0ebc4f44265a30a1b12120c443084e0e2a109c24711a107e600a85530aae45020eec6fd0ef60eb43bb40fb8246048408f884c81ef04d40998559045902161d8856880b7026c04881a8803316e443840158032162400a84b705060a1c042918d01ee06cc05a80b11c460c1c3f887e90662016a042ca6f002b07e410981f9002a021413280fb00320a143c586e7153e069c3e987550112128c0a081970c3618940ee90670fad005604e8015042606ca00ac015013a0902042c73104261cfa02dc0fb00b6021213cc5c31f4d02162dd808484cb00642858015041619840fc8589225a1c2c02b41f98b1238dc3ef40fb81f600540fc824180ae16220fcc1f904270b7400c41f99c6e162207dc0fb0cf60d9a07cc3c50b0901d607c82128033006403a919f0fed021654b90b2803301d479f8019233e1fc200cc1f9048207e403a8019050602141e28079061902162c4804500b61bac04281271d22414a120c0750482103c1e8919f0dd60ccc3f442418dce0ccc19b87d307a21f7a0fcc67b00ea3cfc3ee80750b6619ec197805b05061dbc3ec870d049e26143e880711efd076e5b78fe680eb01d4417878300b603ec102858901b2090c1308d6281ff01e460e407580ea03ec20c840709fa03fc02d81db210e0ea41dc8ec10fe1076e8cd805b1d8220943be881303b6081427287bb0d76149207fc019082a0a0c144836107660efc07f87710e2205e4129879f01ed076e142828909fe14041bf41d584823b5207fc05b0b12006472b85c880b7465402d4075849603ea02dc05b05060a2403a80ff228a1c741b081db09c61df4414825303aa466c40981f90be21b343dd80fa83f31dfc07d41d580ea016c07f914503b620a438e877d04a6) (ReplayFast.packedGroup 6 0x4dc48f46cb87a60f54364c6c9143228341d788ca8d931b1c46883ab11911b1e1d683b114251aee1e983d520111ae619888cd075a283a35ac3d307aa0f644fd89fd075a2312357c02b005a0a02356c4c909962c5c5a58ace8d4f278c463469799020604696469380d6036c881468da0ca1a2e7f688a08c4f0a5c4f94095812a189a342c43316cd1746217855f0ba23a72341c4350a5e296233ec51d051a192432286950b9e1b2233dc89d075e25e232fc5fd2191190606281f28c6f153481946318a1214da30ec3af0c3918be13887328c5b00fc7e2462988e611b420e46278132006a311c2491ea918861e285828c3b038c763867d0d5117de7f6832b227d17b621b82fd057e0a7a2f5c411081211ea2f4c2710e5917862088451089e010c00d45cb88de07e4277c55101d9119e0888a9c88cb087c12d43f388ce0fcc232445388a6449200ac01509dd16be00a88a48b5b00548b64551802a1542286c0150a1903a600a80e88b5700548954589802a44422c3c0152265161600a8f4c8ad700548894569802a45022b3c01521a1155600a90cc8a9300547744547802a1ae22a1c0151fb5150600a8f148a4b005478c4503802a28a2280c0151d5912f600a8eca8977005474d44ad802a1522250c0151c5d122600a8e2c890f0054718401b802a006a20ec0150839105600a8e4b092645b21b6c5c306d90f463f087db07021f52138c137026a04c413886bd0ed20f443b5427180ea00640c981ab0352095c07b81370ed601d411781f50dfa0484138863d0be21ddc4ba89ab0ef5103e21586c287eb0eb476943ef992a060460743d1803204c4099814103fa320a1e7c66706710f0605f84cd03790efe08787728717092c3e2437f8a9a42da07ac50501e90dbe130807486cf115c81a42ef8186452213ac06522dd08fe2dd89c2846f018c4a04227895a0bba112c0150326006476f40a5824e02920eac3b9132d03fe10290ac81eb103483440f384aa15aa070c099215502460c18ba2810b0244306407581c21c240798075010a03d47a880fe81e704d409980751d9e0f3a070c08500ea038477e841481c303cc09a813300ea3b3c00b80e10dc103ce079809d01ff04cc00b80fe81c301e407040f3847a04d409980751d9e03ca0cbc9691d1a065a080c3c51ef502160428133002e04040c180ff026a04cc03a8ecf07a1040609a813300ea3b3c00c816901e71c14124879c810b04d409980751d9e03cc3ce83cf010a04cc09a80751d9e075439540f3820208f40798019032606ac0ea872d0e7225a42a386350e6e185c50387351e0a1cca0eac13309750406079871b0032103c09a813300ea3b3c00c84090262104438483cf12d2151c5558c850c6a1c5c30b854d0dee281c0ab815b07161c4c6708cff17322a7c1618f5881e704cc00b8079182609d409990fe81c304cc11e8c1c810b005c03c8135026601d476783cf183901d600c8193035207548b38075010a122400c8101044a05a407080f2844b1c141d887a682031c241d887c281c3122403a810103aa021425080e083ab128407ac13321763072079c085094212240998d0109320dba070c0190b62075431a86170c52281c78287a314621c4a03ac0850942122400c801702660384384870502d201d46098079016208fc1c586f680eb150c2d8823700ea3d82070c0850942122400c813301ea1e740b480e1146233f4318862f0c5217c430e86c701e60d9c37187c7077e089207ac48900321a9c31a86170c5228c411381830032122435386350c5228c431e85f1010a12841e0837f01e90f0604284a107a10efe250813322ee3c0460e4227810a128400c813319fa281c3d18d01010a122400b81330932304c3d580791e0245da112ca070f710216250848901ee0f041df80850f221c0409083af0f11021624381350266089c2c580f7091202141d48eff020314041d884bc810b04d40998225010a01c400c83bf091216c406f82270a7e12840988f8502021bdc0a083f4820316c47b0856902521b3c38d863f121209cc0ff8720810b0efc24485b1026a04cc1128101044e162c29f80f70942304c0428f610ad2048436786f70c7e07f43e240858b620ea41f781d50c6e1a5c0424487877e12242d881350266089408082270b1614fc07b84a1002e01e42438c130c6e1a5c2b483a907de021604285018e2e0eac38d40858ad2021425ec3af10210efe09983c10f0e128409883bf0032050439644a18912092c12a870889131f3424482490e49122624486f3003204cc3a284a102821e641e087af02d212ee1c58b9901623072250c13102660efa244c019032629fa243c5b1223e1a9c36b44198032064c0d441d5826a04c4139896903ea075439c44158032103e0c981aa876b0ed417a44078b8e41221fac183190906160c28c9287a300640988133183a32cc68080b102d22f540ac872a878304d40988133044e08942ca9046877f32140c18cb2871704c4099815919090dfe38280730dc108fe00c8133047e05a45cc4275826630720eac1fd0d7a1e5200cc1d500320e2c13a837f07a20ccc36c437f86fe069c39a83310e7909d61c5801903aa09d436c81a7011e2c7c396873d093a163c2cb8129077e1cac1198f550d5e0ea424c8eaf0e890efe07b83c10e6e08bc37b83ad1ea909d613a80190e5909d613a81d50032))) (q (q (ReplayFast.packedGroup 6 0x45c2cf81f115322a4469b8f9515b62a2a2e9c66d13c90fde1d480ef052e0d8415081b9022e167c09f81f11a6e0fdc73285d30ba21a9c58b81d902ae051c305864b051a10ac5aa45d3875203bc14b83610372167c08b813f03e234dc58c8ad703b2174c14686430c0e1baa2e9c0ef052e174c58c43f787520d842e6864307ee2c6414685d388562d721fbc5cd0c86195433881b90b3e045c09f81f11a6e0a842e986a7159e2b54146828f07ee38ca2e9c6570ba60764375c157028d1b9e7fc8d3706c1189e18580ef052e410c0dc8ffb1552060c57a44eb889e0af2185c1b90bf613ac57381110236045c0848aef0dce2a342cf81f10b220c2c29b83571a6e2bb456583650ba23eb47c9430b837213ac088811b022e042457783d30dd62bac09b830a89d71b9c31381b90b3e045c0f884eb1ec6261c375c3d307ae243a313c6e7153617ec59581b90b3e045c0f881570dd62d7c0e884311efa189c58c46eb86be34dc374cb1915ae10cc0e48f7c8dcf1b8c766859f03723d8c27546e3886a1b8a0dcc1b901de0f5c1ec8ee10dce0a5c06c82c889cf139c58781cb15c11b9e0dc86e1082d1b9652a81cd147d1b8e1d48405086e2932370c13f20ba10d42978ecc8dbf114423c46bb87ae0f541ec80110b47400417c4417875216642c8857b09d506e620b86bb03720d7c58c44178d76105c2d180030bf606e41e983d707aa0d5c1af8b1716220d944ef89e1075a22e235dc1b90b46000c2978435082e10cc14686430b9a1aec36f80d906ae1b2c0168a2b153211ec1b2843d04cd1b7e06c86bb08660a3432185cd03722a6c1ab8a2b0d951aee20b85a300061aec2fdc3d707b245aa2fac0590035168e0dc84270bf6056c00285f5051a19142e78461096e06e41af85a302362cf407783a90dbd17d60dc84170bea14641af85fb02b60f4c1eb890f16311b7e7fd83028beb0f4c1ea84eb09ee17d236ecb550ba22cca20bc0ef052e0ea4181841701de0a5c1d483d707aa0f6418682d1058e019401b917a8d9f2a3c0ac8a40882f036420b80ef05423d12365ca4b147229242e8c3651cc9105e2e8841701de0a5c365844f1ce63a62365cb110d772a4c51580d9148919f60ac802b009517461c980ee882f03bc14b83a9061a03bc04e8297075201dc1818ffb16a2105c058801b0052174421986c314a6060c51e45d19642060c55744eb87a60f5414189f5075a0eac46144e7839a074c566448587ba275a185c3dd12b106e60dc80ef07520c2c2428b3514fa13aa242c30b0b2216641d4857b037203bc21884850ba20a5c53e8b3306aa157c5948b2b09921b2c27386b10c9e19b433e8b25071200368a3800d22e119f67fd8ac71566061c53645d181de0ea42758b10890b0c2c0dc80ef07520a2c242855f166613ae35d857e890b10c414686490d2a0a2c18581b9075212141b080ef07522d2c568857f161219f4186448588620734873430b8c4e1b3c36e827d07520d84526833d1696131c185844915462a445458027039a1742185c43106160a345908acf039a13ac35885f9090612145898ffb155d0c2e21886430c9217e434a84eb039a0a4c241848506163fec55346dd8c4e09f41d48aa516d62c8c2248e93051a190c52684c70db91b3e313827d0752293426386cf1d26157c5528b2308920a3432186dd8bf2120c2428a028d9f0ea43138361067a2a8c5b58b21052610c40e68f7d02b2036452946278b2216641d4857b01de0f4c1eb82970d9e0d545aa8b5d06ca1b7431346cf81de0a5c2c88599075215ec1e983d70d9e2d7c1aa862716ae0d9436ec6dd0756278236ec3d707aa277a367c55f0c4f03bc14b83d307aa189c366c9ed075a230a365c3d70d960e044f346cb87a627ca2bfc0ef075215fa35dc30d149a19f62098b508aff29f4181456389961742185c3d707aa2b4c7fc8b3885270f5c1ea8adf1ff22d520dcc0030526056c0dc8427075216642c8830b0ac645d458745638006109c14981b902b60c2c07783a90b4616642c883d30b3e0f642bd8261161a158c57c8297098a2bfc2998a871605158e2af867d16050c2e11783a90ac616642c883a9045e15fc07783d506160a5c17e8355031629ec4f6430b8616118e0c58b6a8617074c7be818b164106e618586bb000603bc14b859107a6167c000853314f2147423181b88d770004542430b80020c2a2b2c853168d158e2b185648d7305bc12b46b586222cea217c42f1dd50c2e07783a90616289c54146a795aa0d9456840ef81de0f4c4b383d301de1b32293cb57039a2b5227fc35716760e245a7449f82b6243a13ccfa500ad03fe008805681df03fc07786cb04f2233c24f88ad0412220224fc0ff01de22b424f82430d75127e09488c70d9609e446784ff0702168c2c8849f0a4d09e62cf84f704f222d207fc0ef0b3e0f5436383ad13c626cc07f8a1109ee09e44e440ff87aa0e0427f89650b46164407f849f88ba1312077c3d50d9e1ad436586bb01de1ae435383ad141e127c12789b30b3e0f541f38f03070211745b28a1081df093c1e983d5141a038c50a811b021226d480981210c7a17c4077807100e621944e58e37016d1b6e7fd8b5d03062afa36cc35f0af51b5e58c8ad7169e1db459d46cf87520f4c1ea86b50d96231c46586b90d7622b41e988cb0b32164412183e7070215ec27b88ce8d9b) (ReplayFast.packedGroup 6 0x4241ec8263067e0c4418f8a6b14e202dc17d9080867f03bc4b08a7305222c5218fc0ef12c20f541ec829110da2c4a153c04b07b2254a148c3011fed098e010857f050e14bc28c804b07ae0f54219828f0c921a541318a8514c213a2131c263050f012c1e983d704cf25544ac83810151098e010828f0c9219dc32685df009643d40ac857f022e00b407789610a32011c1c2809d04160d4403c8a99002223d208bc5fb0096046c0848b27022e29b4120c0b7014220fa08bc5fb099a2c44219804b21ea2ccc0ac8a930dc2060c59a8ab303320f9475984db03ae077c28c828715a1044600f815916a502f627086288177012c5218e4d14a9012e20b811103e2012c05d80ef12c20d6c05e8a43162e007c08b8385069619e208bc1170a32098c32b85df06d60902131c519022e1744120ced9152102f62198027052a192433b86430b9a045c1e18a490d960e140ef8519041902ee08880ef12c20d6c02582a1082e07c40b5829107922b845198ad50dca2b3c35384c9003e00b480286430c9a19242e6866d0bbe19dc13382a306820cfc0238385070611142238087017602f409383330a360c7c1c78e7880970444077896106b6105c0f8816b052203f402586e5159e28ac7d440fd9646295451588d4809703bc4b0835b0096290c58b8b1105aa13240ac836b0bb6177c34a86a104820424077896106b6290c21880fd02360fdc0088b1509ce14641538263016d0a9e1e983d700f229ac05082a689cf397c07e404b8862045c01382950c8a173c02584e714560a0400183f71fd62a4a273cf6b148a0fdc120c0030a3a0902025c027052a19342ef84e7009628dc0c68a52809700a401381370095139e00880fd01de2584131c26304c1118e5298b2114562a8a20bc111149603bc4b0835b1632105c5158b1c882f03bc4b0835b1632292c1e1c01f051e19341a5c5df026e3eda088c0d9022d03f60b580fd08c62c3a07ec11701b2074c077896101fa0d6c57c40fd83a603f452090050c9a177c1488acd022e1664088836b06962a3a1b5c01f0cf903f608b80ef12c2000c002835b01b22c0c57c8a410a3a401407e836a8697077c759834b038107c6077835112c1045e1e1816b15ee045c0e98ae2822f0f0c57a83c3022e060c554411787860a4456581170b3e08540e081c703e2104c3554291836a0a4420b44cd81de0d6c4b04291839a03bc4b0835d07862bdc5af81b506a2149c06c86e5099a2a14077896106ba2dac1ad8b23052228ac32185d311a9133607789610b3204441308257045a018c131441782d6139a1e1c16b099a08bc20b81f50786080c103859f0b2214dc02283d307aa0f6445889bd137e270409189ab0bde26b42f28a21109e0ccc36944cd83a2073c5874417878607440af8a54878705ac20b80ef12c20f0c0e881cf154a2354587835b164610cc01382950c9a177c7db8a550372274c56444178392074457043c383ea167c08b813f03e205ac0e481d1039e2b8458781c1042a2b240dcc18316d505ae077835d12c103be1e181b90b3e045c0b580ef20ba04fc0f88003084e0014000835f06ae34dc5328ae515da2b2c13d828d0eda1334321899b15d10f0e0dc859f022e05ac077905d027e07c4001815b000a13fc1af8d370dd2148c05481c9159e009c1e140ef8bea03bc1d483d707aa182c0e881c9082e2b82305c16b000617d40b080ef0b3e06e42c88535084e3df47e48b228beb03bc0b58003084e06e45728af7051a192434a85f515960734265869d09d117d61d49006882f3fe41b040ef81de0a5c20b457f822e042406e44ff82d606e42c8859f0a750e4e33d83b10756226a185c61f037505ae0dc80ef022e0f5c2cf83d906160a5c313839302d63b8481183f703e200a427f857f06ae182c30880271f2a190c30f8fa1149228fc2fa8f6a8c230b545218157003e012a305c5d50bbe187c3268f9505aa2b3c58b85f583b207240dd457f82d60fdc1d480ef06160a5c1b086bb0afd13fe1d483d707aa1b9a0b5c3930c4e03bc185829703720ea408b83d70b3e0f54588816b005213fc7fc83611a6e07c40138f95006a193452285df1f4113fe1c980ef06160a5c58886270372045c2cf81ef0c1505ae1c9862709fe05ac0e48ad082d713fc1c980ef06160a5c58886270dc606e41d4811707ae167c1ea81351ff20d8469b8a2d09aa07c41078f95039e11443218afd083a184410a8481156611440a8801b032601640b544ff872603bc185829716221b8c0dc83a9022e0f5c2cf83d509fe2b4409a8ff906c234dc51684d503e2083c7ca84510c86107430881511fd212040c98ab30bea05aa27fc39301de0c2c14b8b110c4e06e408b859f036a07bc27f460b95a2072427fd0f502ae057c5498ef714890fde1eb83d909d50e4e1c980ef06160a5c821439387ee2c242098b5101de0e4c18543f781de0c2c14b83f716323e54321864f0db60ea41b086d7167613fc5168aa1157e08545ae818b16050fde371830b075203bc14b83610c4e0fdc0dc860b0262114408b859f0caa07bc26a841d05420b2409880ef052e0ea401a801b05d20c0a32ac30b075203bc14b83610c4e0fdc3058d371dee195458b8ad5149207240af90f48cab19545678a4313ca00b40af801f1f7619ca32ac0271f2a190c326866d0bbe279451f802d1f41182e07782970372)) (q (ReplayFast.packedGroup 6 0x10dc07880d91ec503c6226847d08a2104420680d91fe219841e58537003616a42c9808b05ce0b6c06f80e700d6108c28d894504620484477863d0be24284078452786b603641af82e9089a11442258411081a0b1402b8f9f0d8a149c29e847c8a8b0a9412b85828a7b07146978257054a0982293c12b0a6e164c00d80cf00ee022c05d806d0611146e43c8891111a227c44b888b1cea227227fc3dd050513b64ad895306622562274c3b1075622ea222c44d082204ac05682a70176151c2ad836f81ce006a174c2c5088a10dc23c8f9f09d20bec1af85c301b20f2c29b857b06de161c174801a89d30b1402b8f9f0162139e1ad830889b310dc162916308ad135e1e28f9e86eb0dd44bf42f780da0bda119c26b128609bc49c894f04b208cc0b48aab1f3a299c0c68b0a899b09b406280ba897704ac04780ba88c705948868ef488af457c88e4453892a04cc22685870bce3afa223cebf060d111621b82c508f5108e2808417844a069220ac199111d0ff601e803901750fde2118e34823709bc136811b14ad0f6604d8e6e87af01ac05d42b98b3a115c04282b883ff07ec46e80a903fe237a000c0010c590f56000845287a7000434943c98002105216cc00105b10f0e000917e871f0004822438d800215121c2c00116910dae0008fae8697000484843418002135a19fc001227105560008154863f000477d431d8002450a16dc0011ca10b560009002854f000475142a5800214f2151c00109b10a4e0008e7c851f0004359428780023ae2140c0011d2d07c600084ba823b00047254111800239c207ec0011c8503ce0008e4081df00042d340bb80020472052c00109ae3bca025c5870a6d002e188802d000b454419c4003800218b415c4001800606345ae80bb000606340128433052a190c2e68a2301de25841a883d9000a000c00090230dba455455140038176001402580ef12c207c4219802706a2002c001811121ea0a3c82e81610c921a5406c8aed15ee1a7451a400b87b2001481180bb009643d400580a5152604c401a801b00c62d6a052c3d9000a408c0ab80d915cd002e05d8027051e190c2e680ef12c203f41a8800b1672029454a85d11675029607e8005026200d400d8063156e060c5a0400b8176009c14786430c9e173400280a506221a1c5fd8a89014a02ec013828f0c86193c2e6831100122fec33680ef12c20d441408abd157e0d9400580f28503455400241f1950602ec013843301de25841a88a770516012c1e983d51d3a19240c1869514ba0d747fd8a85060e0e3487240f386ca0c44151400987fa0fec16d8009054902965a380f3014a0d940f88b4481e703cc0018281022302ec025910a81e700141ec9023164d029608880a5166e3fec07e8a7303022aea052c31d01e60014022804b01de0f4c1eb80a912aa25c42d9805510820294039889881e7012c07789610b220f4c1eb859f12aa258c4b883c5113225dc7b3868f0c7e0a1c29b912d09c603cc4b9428780960f5c0fa86a91291098e50088690666285a05dc4cd017506e628e816b86ca282205dc0bb1631045e206840508f102ee0b58b23022e02ea08dc98f028224f205dc16b009616442cf80bb0a6e02a208bc0050a420364572411180960f5c1ec896c81770364002c111000a133452140058222292c00280ef12c20a2c0b58a550a420d440888a551492132405d4111800a05ac0af804b01de258487a811106b62c8a088c00502be012c87a80ef12c210c47b68111005a0d6c16a410989921a1207ec0ef12c20f541ec886c800b15fc07e80050212133458c41099496012c14582c905422c740ac90f4800b292c002800301de258408b8603021206e4025875102b22a6c5ae818315b22afa084cb471496001400185fb1656007c077896102360f4c08483d507b2027405b807105222c6421982950c8a199c13182ff16ba2cec0c5831113aa275c45b903b0671098e1ea83d91cf61ad44e24117968e292c0028003003e1774325811702b22a6c3708b5f086203bc4b0829503732d7458c8291031a29e208bc005000617ec595802d003e012c07789610092028453c90f505222c62002c04b07a60f6400286af02c6293c2138e630bfe02742e78461096e159207ec0fd022d02ee52180270175045e02580ef12c2045c2718431099a290c013828f0c921a541a88a490992439405d855d00960f4c131838103722272131c55d00960f5c44c81b984aa0984520411781de25841ae8a5481fb045c0dc80ef12c20d741ad8f2d01f909060719172837303bc4b0835b022e06e4077896106a20904025843102222a4454c84c916d21a12120c3d707b224fa0dcc11700960f5c218811101de25841a883d903722264473893f00961b3c5488a990992095434241b9809615fc08b81b907a602a41c083d907ae138c2cc859111d215f44c0893f0d9e158423141b98a32012c120852f08ea007c26681b90862098c35684e90d6e181409e81591e5a0b52131c5190a5e11d40dc8431003e012c1478e4d0c92132c264869509da1574130826303160a4a131cb0116962b320dcc04b164643d40ac8aa503720a1456442418b22167c0b58532822f03bc4b085910b3e045c143835d0a65045e08b824100960f4c4ac804b01de1afc4a2424180e2012c08d81090481045e2bf82a7022e03bc4b0811b07a6) (ReplayFast.packedGroup 6 0x19142e6866706760ce418780031d9a3fb47988435173a00441fe8311173e1ad681082f9073a39748164003816628ec26d86b5089e000c15a86d108ce0832368cf23205e264235acb81173a1a1c5cf9021174a0f745d1468d811a02c40d3868d1bda2fc435a802900563cc466646b588662fc4353c09d0d851a3604680f10162069c26d809d0c2e060c2168d070d1a3fb4347cfff19191a360c1818b19f2341c55c842d011a02c430b80b3098613040d3809d153e344401685d702be05646748c8d1c8a3acc79881e5069615fc84280ef073a18d610f83030aee097230dc55d0935185e0c18ba08713060c5cd41fd83062e7208dc0b1011903c626d808d034e2d82046c11b02063adc04684750282046c08c80f10a5611bc23484c3098219ec16c81f102ef08e460e411b81b2023408d902308ea11a47c79177006e050407880ad098618c48a7835302ed046e54f80d905d2023423a814101e2069c79e80ad0dca046c028817782ee135c3838a5a82ef006c03682da828309c4397411b860e07f448540f1834e1304261808d111e45dc0b3813308de11a423a845d028207d429589750cf605dc249831d01de04640788045060e1c0408d893b071226920a0c1a7011a223c8bb81410c1f040c75b44e7831a31621c5c4e7053d0596099846908ea05d415a850905cd0506447846908ea130479e901d05d20c1c0a089c5121607f435a86ee8283223c18384751e7a01140b3845d138a242c49d89a5140e186c30b860f0c6a07f40b2838b0de205044e886a70d1e26320fec9a503fa19844c646658042011c2ef864d1f29023633284c3034e1c2474a812b016e022c046870d08d611c434682bd05920a5c317801a8d1b145434681110da11c362f5801a8e171b940af81da8e13040c1068eb68e0f06346c4466580aa17ac02881a71e7a02b405a84c30982199413684cd01b2006c35e80e706d51c161748ac109b11996332805513220364372438987122632376c96707c2251a332c6ed025602dc04680670266006a003c31106721994335864f0bbe001c02346b58d6a35c2381c3110be11c06480891f123621cc46c46ff82be2fe2087c10f1ba51bf670986fb831a31a237cc6f521fa05640c68c048deb2dc40c68bc08ddb015437646f38de2359c0c48c388de3062c0c68c288ddf30c40c68d7c8ddb069c26d90591e42069c26d817702f2039c135905905b50f9e47f83e712251bae47086e991fe244c48688d704864402373c21f22e908060ff80a904120802372d0fb031a060c60846e39cb6361a36ed075215108e636e82388a2f113428b46e18292006a36ec24904aa08f44cf417582ee05d420590828db716fc2be46d7884e1a02128c243049e0944459465980ba122c32c46d39c76013a367c1050226025c02b80dc82f701ac0bd46cb892e107235fce690ab118a615f900d2149154e2ab85530c511aee7668e2483e311a417381f104b91ade2ce858f0a6d1ad61888d748d67113c1be467b84d603bc088867a8d63125c28646afa2a601fa356c5950d5917fe2ff838c8d4f124c35346ad892e18fa2acc55920611aae1a5807e8d53000415e46a7843a05da171c2e30c19147e63a851f18f11a7600082ba8d37031c1a5801a8d2b0ff40a645778ae215da349c63f01dd1a462ca821903dd1a3e2de831c8d0b0a1c0a9467d83ca03ba33dc553083919e67bc8511083919ce1d888948ce30ccc4d8465d8aae107232bc9831c3d15de2bb80ee8cab30d428e8c368ca7086c12e463f8a26143c20e462d83260064137816d0436122405d462783062e9a259c193003212cc25786118b5a4132248c49101dd182e0e68c248c03086c12b45ff843602ea2fdc26f091212ea1bac03f06e917e62fc85fb1bbe14846e845fb8a3e148c6ea45f99ad2359428e8d628beb35846af86871ab9055609f8a57017612840aa45f1885617be89d869a8bb7092c12488c28ba7241c1c0890280130ce433285cd0c9e00242fc45cfa032092412588888b97194c19c43cf8c8a0c441e745a78b0e07c22cfc425203516662128ff32029164601584431f6515fe05980ab01751596018904a8ac3109c2168c7c8ab716f42a2c4ad0af514f62a8842282e705cc00d43a381d20e8a293c551073d146e0e8855f0c01135e2d085930a6d132e2d6804a80d301b403482da86930d2417c44c99c2a07346a742e986b60ba2231c2a3038903c607882e91f3e0c0426b82c5002209ac137817504b2229c60e44538026004423485ca85d30ba402880f0888b111462f81811a2911160c1818d182d10a6260907c8847124417c42e981b20ba2208c84713420ccc4d143ff9f720c7a174c2c501e210dc174847b09b606cc261803100223e7c7dc82d51cae0ffc184439d873a0be21ffc2f9073a0b6a1c4c1fd0282118a11dc23b10910ba60d984c306be14dc0788013086e161c1628035006200447cf807903520c2422982dc8467132c11942e784d607e407742338852157c34885f90d4a1ac424d8a63096e40f2006c429090609fc1c484c90d220ffc32e8671001903c61ad80f08463062c087c18918ed03c607882e906be11342258545058a015c07882e90a4e08c41aa8233081609ac0d3817704b6166c0878f8107460e4c6948b0484630b1402b82e901e2033c22240f18a4e0d6c16282e9089a0d7c23e8f9f00ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac2003c4c30982000c238846b06ce023400181a707820b145608a9f12ea060c346846b08e20fe435184c1096e1ab400386bf852e01fa003c09d00ee23cc3808159000d1a8e04e8c8d21ae056414b86e68d1b062c0c1800307822b04162808d034e11c423584b7013a1a8c1fc8b9d1702194c8068b9e87f3130c26081a70266018c5b08f97082619ec1fc868c8d47130c26086171796291c099806316c23e5c209821b0cf615fc1fcc48707f10f8e4828885124e24c446d85b5024241ec19040f780e200642f482710e8205a42da87390e560f7407b86f707c61cda30dd1770006023426184c108e211ac30d8367854e19ec1b3461b8b2a125c28682bd210a3d2c181441f85fe409c032847108d614f435143f98942145a1b3c56b04b9005e0598011002e0d2c12e83670ad60a9a1e0c18b085a060c1e0841f034e023425b809d0c36321c67980b10d122e6c86b8159005601242ea85d90c0e19a4352833906760c3c1ed86e700ee095c130855d09360fe42408d05129a408417c81d70d7e3d9230dc1830782107c04684b7013a3e5432286470cce1a9419c833b061e1c343688a570c3601943838c8f07ba1c3c648470783061b4421687068c37062c0c18c85085a12dc30d8c8a8e1b107c04e84b700063e54322866706760ce418786470d4a060c1e0808d0d6a0b0c51d8ba307ba2e9438680650e1f0bfc7a982f3054e0e642f5470d8306062c5cc842d096e2e7c30dc4830c351ad604686b500051c160588b808d870abc00d46538d0e0c442e543c1831610b4099808d1f3a018c0d38f97111e046c8bb8b610926059c001809d07820b244ba82a70bd6086c11086530da2435c0ac8d39039a1b9c6d2835d0605194e04e8cab003600a436143c1831610b40468f9d034e3e5c838888f023645dc1078b610926104c2408003096e0b2426182a70bd603ac11083c104363e545e243c180c63e7409986430c8e187c352849b0aba194c5d6801b055e145c05281d707822f322f5c0b30bd51ba65c38b8917161a3e01383cf1d39107e046809d083e02c434786168d6b02c4164468f830610b43478d06883f023400180b1031610b40d3888f22ee2d8424984811f2e3e7425b809d05921ad400f841f02b200ac02490990bb23664352861b8c360982373c90112460814380441f9f3a069c7cb8b610926223c8bb818b0d6a32b420f821b054e00a41b3857e8d6b2f2c10d86a381660a9c2f5c57f00020d9a20fc42d013a1b0c65d4003811a17ac0018ff7158210dc3828ecd00ee107c346d0a30035122e00f8c951a2a346c0ac800a88cf011c5ca8be3005e2fa220fc0770911001e6448c8b005a001a1cec18321ae0564374414397422e745d28b9f09060c4445b80f10762275a017c48b005d03c63518338805f01741888fc10d0d000e34680f1034e136c04684b7013a000c0178143027e3b347598fed1e62295c20f8435153e00a4008803d098215fc23381e5054e0e740ca90d30be317c40bf8d151a3619661888635a2763e522f8cd011b6219646de4467813a119c6b68df702be15660e88e6288cf069c7f6809d08ce175c0af8cf102fe359a233ca9f096e02747ca85d70c8a057c3338d7106720c4435a8d74828700bc00180f10bce023404e80ab01661564227847b083e10d40a1846714d2342c65f8df702fe43640e68da30be23522233c44f08f6107c078809d08ce3ffc3094467813a023405584c1098602cc31a9177089e11ec21a820d099a119c12b86e705760bfc84246359fca00a433241438ab2113c23d841f013a000c017804521fa245c47f8143197e35b410290d88287069c02290fd11ae113c23d841f013a050c81786350575050e4c888f1194e050c2eb46358052175a2acc08d013a03c4001802f003e1a340d384db0bce2a7c86586651bca342c65f815911ae012448681690baa0c4447c86071bce051c03282f903ae07142ac4613992a05fc6594609992a06440ac861311ae431c486402f80061a3407881a709b6023425b809d008e05fc017813f1e7a3b347f68f3114ae2f7c5ea8435153e2f8c008803d007202cc05d8f950c8a199c19c83110d6a2fa2017c08d01e2000c023817f02362f7c5ea80ab0982130c059802f089e11ec21a8609041a1334233825705760ad4373908505fe45da304c08d005e113c23d843518022f0487e89170a422fe2017c433004e02cc05585eb17c600bc106909f099a018400d402f972a11240178bc121fa264448b88ff03ae0814304404781622ea2001c0f1034e136c046809d0306062c05886890006011c09f8ecd1d663fb47988a57086a032454f8029002213042bf863519e634343538ce303ca0a9c1ce81948d4f057c0e890d48c6b023402380f1034e3cc40c180b103161a240018029085a1a9a0cac13f14ae18d481340478306062c25b808d01e21a3405886890006179c04e8195089e11ec21a80ab0166011c5348c8719e6343486b81d1039a338c66f85f1a05603ca023c09d0be23a74187864d1fca177c0148046832b060c0c5808d01e2069c05886890006027454f870d190e435c0ac891711fe235c48685b5040a0654139470d885a060c04e86d10e0f322401686c28da300ac36846f183063224641802d02be4262368c1592131000e34680f1034e136c04684b7013a2e6c51d8b990982130c0598e9d0c86) (q (ReplayFast.packedGroup 6 0x124c18e811d05023acc70e90fd1afa10c42ac40058006069c046809d0306001c07a85ed111e03dc058804d0bda060c44780b10d123fb425b809d001e0c3c0a18c87071205640158004828744ec74e40f7834e03d4447808d000e17b47f68183013a341c64680b10da2185a07ac007017f000c0d3846908ea170c0469177056a26bc2608165001e166c24b80f50ad1003e059847508d20ad42848fe50002114c15340078006069c2378469011a2a7c003800f00ca04c409f8eb30a7a295c28582a6814b170c75984c10639003e046800308ea001c0178183023602740d3888f001e013652b8a3b0da229a2007c09d011a000c23a8a9f0236001c01781a7111e01942378469009a13040a0853d023a0a044ba800f073a1bc2026c1a7111e11d4032818308de11a438284c1028214f414089751e46055c375402f85fa3fda003c1830006170c04684b7013a069c26080b3005e001c7598f31063a114c1fe402f94ae3e745588ab50ca62ae2007c42d0306321c6608d0d03a24362003c007011a02cc26081a70306046c54f818b085a000c2348475096e02744ba8141001e00bc00f839d017e3fdc1488077014a323c0268485192102fe6438cab196e32e411b800b05023272017c09d005e3fdc1488077028602965b084930502159a017cbdb170e194c5ec400f8316060c04e800f073a26746468cad046e0f7c1408ccf0d4e3282007cbdd0522185c5e58be517c22e345f681331f2e0f2410a827f090611245f98233175d001e26081a702362a7c0018475011a12dc04e89750316060c7ca864d0c8a1814333800706721bac09b800f02be05640268b61005e124c1408c9a809b32241888c8a805f05640af85191f2e08dc10a811d050243c48758c96801f0a2c7ca86450cce0ce432185cd004e1ba40ab801716c2003c24982810be9005e5cf83111739003e28c8f97046e085408e82811786407c5d54007804e062c2168183000e0e744ce8c8d195a175c11b828121c5001e0c5861717963e5c11b8215023a0a045d78bf321c63eaa001c02f0aae000c01782c31582001c25b809d009a005c007404d861e017405f83390cd6199c2ef86451f2a32fc0ac802b009901765f8863517bd003e017800f05a625d4150805d003201d42f482710e721cd4190822f20fe25a202ec09d0006001c0178ac10586069c007888f05a625d4150808d096e107c02e80bf037605fc0528cbf1be237cc0ac83dd07c502967ca914b0c8a335466c8667167d01765f88bdf17f22ff47ca83dd2279003e001802f05862b04003809d001e005e52b8a6922962942007c09d0006001c0178ac1058645dc4ba808d001e02fc00b8303075201740dd817f014a17a413880f71d821ce2052c09d000e00bc560800f22ee005c181805d0c3609ea02ec08d00ee02740018007005e2b0426184c1034e11c4235813316c23e5c209867b0bd6086c0758221003600a415780a50a2e075c02e8cbf1b4605641e285ce80bb10cc7ca914b0bae190c64c8cd1026e0c2a00bc09d011a000c003802f1582003c8bb805d04f618bc00b427b837605fc309914b1b45005e059846b204e1aa426184c108e211ac81385eb0afe19ec00b84868377342c8a58c94817f37b487c8fcd1999017604684c30982069c0018467005d003e0468003000e00bc56082c30166130c2609177034e25d45f88bdf17d22fe413d80271f2a190c30f864f0cb601dc0dd804702fe01745508bd501ee0e1c00d8029055e000400780a501da2fd410b80bf176106ee26184c1058611c4235813316c23e5c209867b0bd6086c075822100362f545d882af0396145c05281d703762fd232dc003005e0b0c0038bf917e2027425b8ac117be3e54322866706760f745fe86430c9e2fa4260917712ea11c4235808d0cb6011c0bf8aa117aa03dc1c383c7210a15dc2b886b10579196e001802f011a130c260846788e211ac0998f970cf6409c2f543f9a19e34921b3cd1f02fe371a017c08d0166069c00186b5005e04fc7988a5707fa0a5c813402f8d6a0234806808d000611ac23880b107f2001c25b809d08ce0d9c24585d102b200ba2e8ccc3198e0f0618883390cb62fea017c09d096e02340018007016211ac23886b507f2119c1b3848b2196007c02485d50bb21734334833b078200bc6fe83dd06b637fa017c02f1cca381c1c0829712450f06661800b198d0d9e003808d000602c423584710d6a0fe423390cb003e130c260809d1bf643e46668d1f169a384c024817f078217546e383670b9a0d042e88e0c88cf119c5f845f18be2368a346cbf117c62f7c32c8be8827713bc00f90cb027601242ef864d1f2a37946f38653197d04ee09d8159197e330c66385ef862217ba277cb9517c6194c5f44007800e13bc2abc1a71fd913be003813f14ae04c4001808d0aae069c7598f31002200f434684c1098615fc806847108d61ab41df867b09dd1a3600381a700063cf416445578006023403186bf0d690b5e19c865b05ad0f0613882970e650d9e238846b083a125c2b5855704b9001e0c5818300060f044ba8ac1153e0b1404681a708e211ac25b809d0d1a0fe43518367000e00642f482710e6a440439c4367a01a321467a865319ed001e04683c1201a023400181a707820b145608a9f12ea060c346846b08e20fe435184b7013a001c52b8ab50ca6) (ReplayFast.packedGroup 6 0x60c216818d183e058c13340bf9d0602fc13b415d82ba164213bc593013a10b40c68b7718ba007c0b18591181208ce148813982561a5205fc20d111e3a0c081858d013a10b40c68233027202fc13d827703e60a4609584cd1c52019c7eb423382ce0b3c37541ef81ee000c0d3858d0b7e170c25b809d04660a440f790db088a076c0af82b59d421b5a0f7c09d0522040c44782b503de09dc0b4830b18be06246d8430b8616057c0b08bfe86173a841858c7d16fe1584340430b831236f40058bd485230a446b842b5859e2642148cbc11b220a262138ea1014908ce07b8003034e16342c985bf0b8612dc04e8233088a076c372815f031a1584133427f88421a02133c183003e1a0460f42339d06040c04e888f04ce08cc13b81ef02561a545df81fe846706340b2823304f7062c6248c3f16e6058c328800a84ef085412e42678dea1bbc0c68c2f185a30dc2b08651014906de60e8189182903de07b8593036e03dc02a82378b7e064413341b7815a02d409d416998de06246e3413b8266014406980bb00d6006a07bc0f7015a02d40d38a9f0b8605a40db8c5f088a35c40c48007027636c20dbc0f7015a02d40d385930b7e170c25b81b700aa08dc133c95f183908de03a809d00a2006c03584cd1322099a0dbc0f70006069c2e185c7046e1b940038055015a02d40db84cc846f02b405a8055046d099e34a811a846f164c2ff810b0b1a04ec4c886950cc6361c6c8849f194d08ce0c58c3c832302b405a8593036e034c05d40f7896e000c0d38a9f0b86171c07b8191031a06ec02a820d114207c4118c90f03ef04dc13341f1846231120ddc5bf04c106de2df8141032f01440cac36f04b9064605680b50b1a05a40a68445032206346164191800e06340c5813b187905a644786e5000e163483985930d8a3cec06284cd0a8e102c882414d84fa02740a686ef031a30bc61b856109060c44220800882cb062c620414d800e01543628f3b08020e2a09dc58d0d8a274c78b411b9afa35d43298ca681ef12dc00181a7153e164c2e3800481eb07d4046c6c5000d01765038e8d04ed003e606865318c5001e02a8990800b027400280070596003c2228e01111e0172007d0ef2082003c16580f500ba223c0528fe680bb0c1c34681631215003e6fd8bf1014a3862003c00521de027405a80ad000e01742228e0118be37944478189202a0c1c6fc86450cce0ce419d8e0506260b1c007405d800e4104877809d01ea110402e888f155a03dc80d816102b630e40468c0e81ef223c55681810b3205840ad86e5011a325202ec09d21de001c07a830700ba315432c8c6480bb0624163805c81eb436c63e8df5111e40541e78e08800f30646378dfb1bda3864220859902c2056c3778ccd006a05347eb81e307ad0016877809d0306063400282cb14be02fc0038c5d16ee058c375400794be06340c5818321de001c44781db014a307a003c30700ba001a05fc18d09ce2dec63680a582c61a02002c18d030602d40568005111e11145568c1f004e11042cf816102b61b94601808d9e7600d40a681e3081602ec03682f501130be41cc830c800b02d40568005060e02240c6818b013a315c6278c5d004e3e540a18645062a0c4c333833b00aa003e49d89a5001e242a044c18d03160274003805500bb271449d89a51396242c18c8317001f056c0cb400798a61a3c6314005831a062c60c84e718a231046368441004e167c0b0815b0dde302c79d8035029a102c0f1817b0175000e260808d001e001c2f68003034e001423a84b7013a02c4044830f00ba0294136826b14ae29a47e5815905122b7447881b711f1029604e84b7011a000c2378005034e001c7f6800f0bda170c058847502820224187805d111e02942ca81f104f5029623a82a705020dd475b408988ea050444780650bda3fb423784690b8601c415a853d0a12029415382e702fe095c585404d82fe2f52007c0bf000f001400181a708de11a423a85c3011a027454f811b0982003c032802f028214f418e8eb301ea001c52b914b14d1001e0468003000a001c026811b098211d4007802f08d2019454f846f028214f40d385c3063a3acc07a809d00e202940bf82a7023a0a042d7897521fa243446b88ff1226022425181971216452c17f82e51be237cc76184fe81eb2f7c528811d0502300487e84bf178102965628d0b1752325430482810512073c678400f811a02cc26080ab000a001c026811b0006069c23a85c3096e02740a080f51fee01dc05284ef091617440ac88d702d223e417381f9001d029623485c3014903d600184750282023405984c101560014003804d0236069c23485c3096e027407a817f01ee3acc798850b063a00442f8819502a903de25b8005000e046c04e813a81eb34546858ba91a3610cc2f740a59d663cc40aa8453063901360038a9f000a000c0d384750b86023403884b7013a059c7ce8063111e422c5b080b109260c7408e82811d6643f448688d711fe281c30c813b0c2a0a440c88e5d0bb5001e54f80050006069c237846908ea170c046809d1bf62d3405884c117e200b40a0800700ca00bc29e8ded014a0c74140843321f223c46be88ff03ee398a003c005000611d404e808d034e37ec05884c1000e0d9c0a08b4d08de170c0f88595001f125c2d7400797e200b45a685c316c2))) (q (q (ReplayFast.packedGroup 6 0x382200ec02d2172175a005d07121de002404e8bff17be1104346817f00ca3f3c5ea80bf04ae2e5407581548013027402380a51a55001e0018017098a069c0029071016212dc00381fd1a2600248768029084202740c1818b003e058c67a8049213209842ec8d030aba40343528ac31a1d00260018017098a069c0029071000e344c05881fd096e02742108183003e05746444007800600140588017098a069c83880b3094a169454f84b7013a001c876801107fa002c210844104fa02740f1861704ae03ac7e78008801712dc00181a7153e005c26284a5000a02c400385a5016643b41fe801120e202743138139030610b400f8233003a409c0078257060234640758f811a4e120c188800b01e204dc1c9401d813a060c00f82331a12050c18882571a3203ac7e74007a0e20274003842108820074007827d013a185c004c183001100760038441013a09f48388389003a02fe01380f6803b060c3824007a0e2027409c900f000e003c0c186531a31003e17e8e84800f41c48078627013a060c3688d08800b000c0028007002e13140d384b7013a003c7008c5f17c6111400e84272116057400890ed1985003e0018005000e005c26281a7096e027400790ed0022422c0ed828921b5003e007827b001e223c14481ee801f386486d888f04ed001e0028003002e13140d384b7013a001c222908b002243b40078421031a302413f8b76801f063462e40078006069c00b84c5000a3a0c2d2800721da04ac1fe4007896e000c0d38005013a001c4478266800f06342b0800f000e02fc32980a516f102fe0528b7a800f02945b640058006005c26284a5034e12dc87b8005000e380462f8cc3088a110c0ad84270312008c2308db10d4241543028d4b1cce072406c8d70800f000c00b84c5094a001425380bf000e042c610817f01ea312a085c189183a03d62ce853b015a02d42d2805501a6050408581970175001e0018005017e436c60c81a7002e131487b80ad016a12dc07a8561181e056c7e186990b9a181c343814718ca075c003811b187103d625b8003034e005c26290f7000a02fc60c809d01ea02b405a859d011a046e2ce820d00a2034c26681f300da155207ac181192a194c68d40bf8006005c26285a5015a02d42ce813b0006069c00b84c5000a223c05f8003002e053426240bfa1ee167425b809d01ea046a002c003002e131405680b50b4a16740028445017e04ee09d853a817f000c00b84c5000a11140d384a5094e167405f818d185a062c0038c3d20aa07b20a7c027088603da002c9750006069c00b84c521ee167454f80050a76053c0a6c0ad016a169409d400f801e31b2002c003034e005c26290f70b3a12dc002814d017e02320a6c59d111e02fc0a64005896e000c0d38a9f002e13142d28004821716740a0810a829f060c0c68c1f1806056c02a86ea8217005429940f782b6167a046c08d0dc902fe87b80ad016a16942ce820d01a6133409d81f31826085c12b4017953e000c0d384b70b1a164c2df85c30b8e02fc058801701ee053c5f18e01016602ac04e801f084e058c0ae8cc3021607fc2ff85cf1b61053e07b8be31c0202cc055809d003e109c0ae8cc3029e07fe68a817f04c236c20a7cb611f2e102c0a740f781ee0b5c0ff430b8782382216bc09d04fa34ac0bf82611bb90ad61e08be883ff03dc5d4817f04c22f5207bc0b301560274099806301ee07fc15a84890bfe01fc13e82d71bb90ad60b382cb00ba42e408585ff12be04dc7a741ff96c2102c7cb8063013a053c85c82b503fe364413ec427014903de4478063026602cc055809d0d1a12242ff8bd505ae01fa00bc003017e02c42e385c30b7e164c2c68a9f034e12dc00b80f70306062c1308cf4802f12dc00181a7153e16342c985bf0b86171c05f80b101ee0274130830a801309f45cf801709060022185c1e30467060c216818b014a33fa0f1c18303162e6209cc1831a39042e08581e3027103de05980ab046603dc0318167026602cc055818b06160c4c0b1805d0596122414b86aa862709846d7430b80c604cc5e384890bfd0b5e14b895e81ef2d842058481111e018c09980b301560274216818b01ee0c4c24485ff00fe006c18090a3027e02941858dbb1bae0c4416b80f107560ebc46940a5803e0292189c18b111e059c165839d00ba058c1858313205217fc6d087031b750c4e662870319790c2e6e28ccb205217fa07bc18b16c2102c4478063026602cc055809d01ee12242ff8bcb1792006c18880290b9619fa119cb6108163e5c031809d029e2efc15a81ff0466327c6b78bb7052310b413fc01f02b9017648688d711fe244c02e8918829f053c1c781ec84672d842058f9700c60274216818b056a053c5df82331f861a642e681ff0522007c13f4291911e0a445dc868717050a460ff8bba8467223c07b802d052208ca15ac13303da0e3c2c24291803e00b40a78bbf21aa07ec0058d72846704cc6bd8dc502be17fc86a84a103f503de447813317a62f9c5f785ff0ca6128481c8b92817f000c0d384b7013a03dc05f823321b6111413dc28903b508ce7418593013a09ec7008be3084e3a840ae8233198509ee4478e830b26027411990b903de0ad470c82779c12194c66d41ef89de2fc205fc1ef01ee000c0d38a9f0b7e170c2e384b7013a02fc222826783b6) (ReplayFast.packedGroup 6 0xdd66e98dd1097237021a4c4c51c72425219dc22505b905a6636818d1c3105960b4818d02c906de60981b68633102c75d82dc82b7056c6eb4253863206ca109c213128e2254126896a848b000c0d54213842626ec12988ac842709141094339896a429a198c35106250c864c490a68637000c18ccf3503510c5e170841c862b16e44f74313a3023fb2185c59d0d590bf62008eee85f30b9c17842f78152238422f895a85cf123424842d7891a12c43084287850e217c433833313fd0b2e47488e5066223aa15bc31d0d09095612a8249129d0a26144888e856b09b434942ad8a263cea148c5130a2a18fc17082bc851325ec71f428790ca27f419a8a14850739dc4e5427f917e22f213ec549065909ee2e182e683ab092c0ea41ff892a07fa0aec4dd02b909de26c82e884cf0cd4783424b8006106205fc13f017d08de1d7874a846b0cac7f64233909619c44da420fa016247a0c0c00308320602101c06707a50806033806b05b507fe03783b48113022418341fd860e0be40fdc3b9061907be35d847a83db07b40f782050276248a0f7c901040e26e20f6c8e30276251a00ac5a7002a135a0ebc91f1ee624020e1c72f0acd06f604689131e1223fa0d3c87f1232093447f41978b8614d20c8c19111ee093411a88fc8323222443d887c830b104c249851701dd060625e86ca82ff12f407741798cf203ba0bac589050105ce890812b07fa12ec0a84167995a05645e5415d8432070a0aac349083905362b5858106ba1b6a09dc203041202a2097cb8f02c6171208dd1150af9046608c816102be2f4a08ccd6502c62eca027c04f02c2055c65841118b2a1ac2085c12b00ee159a07bc5c31c42131207acc9d176903c66c28163177902e684d80b8817f295c14340b99e8e12f205ac5c3098214ac17340b38d164142052c28309d21b32046c91912260ec443f405d825e02da027cc9b02b63592026cbd102c6375a01fc2511122092c451403d845608e200ec0e905ed003e743890e800f271c00389ce8017055c66e40078702272a002c1fb0401000e0038003034e00742e184c520e202c40028fed096e027401e800f000e12dc0018005034e3fb4058801d0b8613142539071007a165c252804d013a42e42e7800b084e00fa026c075002a15f201ec003003a170c00b83df0a65007600180070162069c0028fed096e027401e804d00ba007485c85cf21722f546ee8cb3084e013a00ec03d0006001c05881a7000a3fb425b809d003a003e00781e30522022e0c5818319fd01762df84c50b2e3292026c00321de00f400380b1034e00147f684b7013a013402e90b90b9e2f546ee804f19650176026800321de00f400380b1034e00147f684b7013a007400781e300ba06145c2405d8b9e013c3688da0809f110c369404d800600f4023c5bf098a165c7fe8580807f002c309827f17a900f600e803f04c2001c00180470afe02c401e8ea4807f01340018005007e45e40dd84c4809b00740018047000e02cc05580b1018e38f4752803d04c1011e2c985a5098900f60018007016602ac0d380051fda020c12b86dd041900760018007016602ac0588017034e00147f681671f3a018c5b08f9710ea102c14781110b8e00742ff803d0a063d6c842403d80ba257c5c2401d807e031c15e400f8306062c642400b9a5605fc6ee4009809a2ea2003c0050006001c2e184c5001e000c00385c3098a38e428c8009034e00147f684b7013a040c00590b921b6076c1f9869f0bba007401583ee803b007c024400b894a04cc8458011214e3f1c168803d225d001e003812b0012000c0d380051fda12dc04e90db0016046474190b903b63a54000804f0bbe1a84023801d0579011e00181a7000a3fb4005812b1d06046400b81030e1207cc09a8384803b10f421384608017000c0038017034e00147f6808d0006001402a84d3098a08dc003c12b0006005c00281a70266223c8bb800702323a0c08183850015001e0d3888f22ee001402a800704d605d200bc58d1fb9002e7418119001602da004c003034e00147f684b7013a002400b801d21ba2dbc88380470a320fcc34f85dd009d011e74184a90b4a069c0028fed025602dc000808b214e1c242aa9050807b10e4156401d802e069c00484a520b23c8200bc009000a003e02a84d28013000c26285bf00120984609400980123a0c0818003098a170c2c981a7000a04cc007820d02561334000838d02e63b92007c0090c1d002e0008ee508160af2004c0550012304c00184c50b8616340d380051fda06440464009800613142c98055000f001401b80ad016a069c4479177203a0adc205817900d638f2002c003034e12dc54f8017098a001405880b3000e00247008be320e234545988dfb0b4a127404e801f084e058c0bf815d1b62330c22a90ed03ae00a4008803d07fa012435585d50bb2177c12b861f0c9e19a4350820f01d6085c2eb8339067611841f98fcf1a9637947028fb10b660fec21f8df9060206f45508dff01720c6a004c003000a02c40038017098a069c83884a5153e12dc04e8009001e002c00e827d0616386200ec2b517e1002e04e804704fa34aa004c003000a02c40038017098a069c05980ab094e2a7c25b809d05960504005827d20e243bc00485a5013a38646fa817f1bba0074876801107fa095c07583c11f9e)) (q (ReplayFast.packedGroup 6 0x11d40a58e49092a124448540058086001423e81a903660bbc75b80c5018e23d408281a520de0c8421b82c8820b00140d9809782560bbc02183d2800b010c00a8003098200140d481a5012e04140a4816d1e72243c1968835121a244c43f88ff066609241f3416d88a2448400184190982130c1228e550a2a2284153913f00360dac8a98691036d041647a8e7313221b9204bc245000a130402181a9034a11c400184c3012e04140a4845108323a9400d816d036e098412b913703d219ea0b6c08122a60a5c49f410589820a4204bc8f51ce6040a002c4970009010e0828eb4800b000c00a8043000a40bc35e8e49121e2cbc0874005808606a426d8ee50006106426180151c92025c00286f30dde095c130816d0a9e006c48780c70d6611ec78890af2101025e4c886e2808706a4238800308321304261824500861b1435e863f02de0daa021c0031c9206a420c8245002a010c0b9800504ae09840b6854f1cba006c1e2848901c2025a0b9c0050de5010e0cd847108d6000c20c84c10986132c19f80c300860abc0c2841c812f083c377402191ce02a41c088e8802b06a400a80210a722efc0cc8ea91c42025c1228ea502e606cc83182ef1a6e0adc11685bd04ba229c08c4173835200540108bbf03323aa471082450006170c14a82b6802b06a41388021048a3a9400a84511d8a06640b981b303da0a56739870a83db170c47a82b71db60f2c0fc8a2c8297170c23485af079214da07ac0f5000600f424540f5835206cc367814a802b025c01081ed01ea1c2c00a812b0352066c0fbc62d04ad00560d4819d004209c40d9846f08d200520f6c1ed00060bbc01e84d883db06a40d986cf1c92052e26081a481eb121c37940f1889e1a72048c5b7048100f635b843520f9008604881a901ea06840cc8271012e091475280210e1603c40d991150106098401e811881e305cc2fd807708020a7a010c0f1018a3adc0d981a901ea02440cc80970e1601e403284b7004204ee09d89ad040e2512010d0ef088a2e5c6738cc100420a5432386a509361574130895f023103c604b8091035203d46a081a1033203c438582711d4a000c2fd807722be261c141842681e306a407a819901221c2c6a080971ce6054c22c866303ee03c207acbbf012306a407a81990e16052c07a80971d9a11f40d48199000601e403285f7114207dc0488e52829703d404b847d0352066400188f51ce6261c37240f5812e11f400181a90d9e13040d290fd1c92121c1ca409781ea025c1228ea5029605cc22d82ce829703d40d48199012e06cc0f6814b0e160a6603c806501020b441678017222a0c4c14c8f1709be06020f6c0971dce03d65df8097848a3a9404b845102e6128c07a401584ae09840b7801481eb03d404b84511d4a09140b98e73035206640a48103800a1b9207ac09708a23a9412281730946025c2288ea5048a05cc0d9809708a23a9412281731fd203d424e86e5052e07b207ac09708a23fa479884ab08e223d4752824502e604c416480f502050a4626184510262395428a8285854619ec0e34103848a1b940db81ed060e0c34148857704c103d603c806501020cc41814097835203d400880c305de025c2f08079008603840d982bf08e2130423a90e321fa069426b86c50a1e111c131823304120e5207ac271097e12ec23a81b31d6e03d4081850309160d7c35b40f584e212fc07a84ba811f3adc063808f02560ce42b340f588ea06a423981b3011e11b40958eb701ea0a14245858f081d0a160d481b31d6e140c142840f0b7a0982207c271081d12fe0d480c50d8a3adc06e859d0366041423884bf0c7d12ee25d843709a606cc8378eb702061366281848a89a706a426084d30226069428184d689a7130400181a901ba041426944d7800a1be225dc4d7018e044c0d482710975132e21a846b0986130426544d783523adc06e81b3020a1304269d0fd034a3924002839489970cfc20e84bf82e2006a207c0c30226132c00d84af02e305c40d240f581ea43f404e80b70a062e5c207802b190512ee00d83398592113c15e8339065601bc0d244b992f606a2252c32d01323cc2251c4750365128616a841c893f10dc764431d896a127a078c0f102c20c721fcc3f90316060c67d409181221bfa24fc09b0349127614b8080892f06640d4449187160c1a19dc1a903c705bc19d400983c60022246cfe90332405a142c285036d122e0d481b3011e0692142c285090f43f40ab815f031a2db2215c97b03591096212842b1b21121621a847689071adc240c1a9036602ac0d24479891e124c08e44678232062c22244618316358222fc0b7036511260328302872b06341ca44459b22058c5e044419b020d945024235846a3b8221fc3b9065d10b632a8c3a884f35ec0b18bba88430a5c48f441f86aa0de21fec1d31ac10c760af8bf685bb3aa4710853b063a141c2c3903902de0b721f9c16f03510fbe0e481d11ab10f8e03183e1833a422a048c15f01210f4e28180b6879f023c0d443c19fea06ca1dac3791e710ebe001883e86f3393c6a0837706f2116481c43ab832606a21cec3970a6d0e662278478872f170c0d943938d8224821c7c549064d09be49883371079091613781a9848a06a21c4c18918f90e1e8608ddc870b0c341838397084507c64e583e11349043e087818d03e1) (ReplayFast.packedGroup 6 0x21dc113400181ae16fc1a885710aee07b41ea82bd0022000417980ed04360412021c26108320fc4827846b08e2010c7e5820d03c2130c26082848087413c238846b07e21064106905b01a2035c06c826d059202441b084c309820d0402182dd06e60abc34d80b320a219ec0cc8176808710641b084c3041a09b426081f5068a1544021807706960554181404388ba1064186810f02fa010c0fd409181b20b2482d83f1209e11c4235835103da0e9c04883c6874f10641a884c30a8607b41d4820d08ba07d41dc817d074e010e09b8042844f089c00d417da2ca15440be82eb05690fc623a8fde874f07ec37643378ad6445212ac18318450416082830b041908d673681e122c907ee19b80a882fb08d412a832b02f90246238841903f639cc04884ea83f707ec7a0830d06a2150c1d38ee11eee105c0d442e584da0be417982f103ca024a0aac43f07360b940aa4255861607cc08980c922c213aa01fc255007d07060e0846287cf21941c08860871f0df41c780a88403080400d415b82b632ba1ebc333070227e219cc42702be05845f742ab92de0aac697826b054505e60bc905e82e31b1c19c4093812605c21e9c41900061fca088c59d022108de0908236879307d432b43bf925a0eb449843a7849e0b8a155c1c51a5d093e15583208487093c12188ae872b42c442541f7896a026c0fb4393882e06ba0bcc58d02f10e3e1c781d11afd0df66bb837d21690e3e1fe8d7e86fb14842918e1a824f049c41843699b1e360c28e8d8a8673427450c433792ce0e044b142bb8c1a0ca425882ba8663221444383811105097e1958fed04bd0a46148820c8643025419641c184d60702171c01b012a0b8a189c25b04d602ec23280ee85bb3bcc1b042cd8a1a198a14cc38112e50a5649a89310762221a148c63f0455097e1948327013243b20fbc1f7077e02ea129c835122a0cdc4894249995605645e2423b9c562732116c12b0a4a02da115c641041908a60bc837a8397072c69d4223997605645ee42058a3a3dd20fbc0bb0446071a0f6d14f1c9e08320dec1bd06d1072e0e98d52837b074c0e58d5a82f316542ce85a102f1046e2df811a834f069c0de41c390ca01cc46541918a42148c63f4173932a264c199884482a716fc18d414b895a15f2033c06707ad04ee1a58078821718341c780990575041e4ee885d066627ca082c5070295040e4408073106d031e31b8f76818708ec4d4408d998235b203dc4f309f6107203bc34b00f5019609d88ff11c2081448b403b857645ac01d82e10c19017688d916a808720dc48f8923041e2474093866e802b0d6c7764005802a24240024015800a0054021905b00ba06ca01ec83500e621fa00ac065000a06a400a800f036631ec1304015800a005423e800300ed0056002808d00063c7c7c6858f007a0b241a88f010626459c00a409780c601fa01ec3010079023600281b300ef171c824808080cb0014096804300ca117c82d800480cb01d400280771d4a041409680430176030c2669011012e159c04680c70006042c63d899100c9031e82d81b2811b04b41f88e8f0b1e454c0a982ce80ef06a47528105000a04b402180bb0186133447a8e47034a025c1f8845e80cb119c2e783931acd00f624f801580fe018c240400f8b8e3cd2002c005001e388429c8043018e3adc0d48b1f002a095c13085bd09ea0b7200ac005001e388402180c703522c7c29c835720c634dc09582ef1d52023408280151d4a08a4081848b056e35042de8191016e04ac752856722a60b3c03b80651df20e9c01e4103818e010c0958005001e38840d48b1f012e02da063c08d0365003e0d48193003202340d98eb7018e031409582ef020e08bc002801502e6040c2b3806500ee0cac77c8153059e003c1f34173835202340d9812b020e010c0fb416d8c5a097a083c08d0086041c0b681b313123adc24580c51a820cb20b6c107011a001400a81b305de3adc09580c702a60b3c00783f882a73b84190848a820f01d40468043012e3c840d940979c92018c0958566811b001407b8097011a001407ac1b701e3000c0dd8252812f001400182530b7e06a40cc80170d8a02341308172812312a4001915300f102360018e49000a02347fa85070a72000c03c806509f2052a047c0c711420df40a9408d800601e403280431c92001400a8ea5002e44540d48253095616fc0d282610456064404785f70cc6243c48988ff011a3b02047c0031c920014167845b05323502002c0f5008606cc0958005016d00f6489891510fe0244488400581ea025c0d98eb7018e04ac002810500863a94047803d01e20cb2047c0f5012e06cc002906305de23d431481072176023c0d44107802a03d404b81b3025601dc2b386f70e723adc0638005008601d4117841b020e0bfc16f87371de60d8427184f7059a1d12083c3030c1a0d7435b4097820e010c09580b7020e04ac00a8097038601dc4854097820e0bbc75b80c709d6001483188f5012e03d4164835f0905025e04b8106822b04cc1e4410781ea06ca082c107022a037207ac0030832001412284c101ea19840f68149035103d600a8043000a04142608475000605b407a8d41065a30640c2c835121a0ccc489416d800a005408284c1048a000c20c847501ea39cc0f6414b8b2a14140c0410589820914001841908de)))) (q (q (ReplayFast.packedGroup 6 0x197408e427784f606ca136c20b0f650876285820b00220e7210dc24504350826141800321010486104812101ae083430084cc82430914140821d04ad047e08f812104d700444254067848a019c00d40af848a02ba128c4a912f612920c4c251031206346f042519902062c626424f895201748c3424b8b863cd2124c853052e0a1a121c55f143908fe14b800084630044079905b210108b65608000806f00dc160817c8383192c8024139849604e2009c013049d05fe2e0822c827f16740e0403980724222049c4af012504a60018419027e295c2df817e824f04a4008812682171524085413b848a04ea02ec44f00b908b62a683b6845325644a984ed06660eba021c0431c39089e11385b30b6a26a2113c9f10b7626b2110c03502f9086e140800482ab00440aa42178b8614da108c1b3035212ac0d240b7816e259a104c19b035108161228340840308040c6818b180d08066598189181d07360e6820483fb25ec0fe41fb8c5608420e0c58d03c207020f5cea91c420ada0f1c26304660824107415f8862007c0e8815f02790716260832082fb004402b4155a2b209da057d03701fe02bc18f414b8b1a08aa0a4c6c3115105062b9856d067e128209cc29709520aa41638327207e11c423583168123328c0b080908077000c20c84c3086e0afc2278341083a0b9c1b9803b053d04be00184190a5605d413d82588003000c000412b802206ca035c39f00d503e6303865e81e727344288335138903861588178817b0c2c0f940bb9c3a063463840b79eaa251a056c1eb055a3c5a055d05922fa0e32035c6c9172101861df888680ab1b940b0810480a333bc0c18d8c8087060c6904021834219f200ec06b04423f8c0e34011808602c400e906300060184596804300c20074062812b04da0d2c038801100060274055857f0352037c00d902700a21784014814922d21984851847d08ee0abc21a85670c4207d401f814b00aa008409b803f015205541c080bb093225da010c021066202dc11f90970ba501860bb801d0256149426680c5008609b41a5801b0d5601c47ad916901be03140d4814900a219840328201170a39fc453895f025e03ac1e280ad17220f74121401d808602c4002801101f20b240308075048a04ac02180d10696006c1578d4101c21aac05580f305a2000c2278e81003a0f1405e803f84a200fa05ec01101f2091409580430156018403a82d105923504001844f1d0203cc068834b0d5606a4106852b00360384157801d017a071426385190052459c04e814102720b2c1a1842f049100761b0801d060502f61a883b901da154c0f180bc82ab25f44a5889d202604847c14139813a004403080f900860b44095824501a21aac03a834b003600a40a58141041a0b246a09167015603cc09b809d0022010c0d480df048a07d403a8071000602dc1ee81390772015407681830aa60a040ce80090cca33ca0a5cbcf0cca367207cc06100ea03440958043048a0d2c00d8029015603cc06f817d22ce07d40388011000602740d4820d01f205040a581170a5e18840aa897b056607ea0aac15509d9052e259814a81f3229c4af854f01f1052e02180710402018403a8011000602740a08b851a820c8427689a7029616ec18a420191fe2384489887f0b76425a0fdd16b06563cbc17f82dc828336643328bca827332bc6cf8a2b17a1018602180b100c1043e4b5867312cd0186030800481770a6405440b7920a24bc830888480c3010c0558043025602dc0308f9901e502de021812b00fe09841e2820d07be043a056c959128a255c1fa8892808702ec17780b7008601d41228201036d010e05b8043015a039e12282da80873a0c12b81a90086064c00c40bb81b202da03bc3c705b901566d18bd5145632ca028c2570436039c10b86e11ed10076036839b0b4500460fd80b103f602b4122801106b60faa008c13903f6014402a8011053e10242028403000601dc1af835505b6010c00e81c701763a9c15c919281770aec114401183f6015414e80cf06aa02ec753858d0282004205dc1fb019e04e41af800300aa01dc29c9169053a014409580ad048a089c05d42298a7208c429c822905ee13b4708422987de34d2113c38b00da006c09983d10b9102460488ca283f704e400241cb848a02ea0bbc3ab003104e606c813900ea05dc14b822d01a204ac0bec2450d5505de1af835b0272036403a822d00e214947c6835501a204ac001900d03f605f47e580f30d56037c14e858300ea09440bb81ca83f7036409c8075045a40341af835b1f1a0d54068812b00060914355829d0b0601d40d4832b09da00fc0e5cdbf1b8636d46e48dc7014a003421e852682fb036409c8075045a40341af835b0b0601c42928f8d0256000c0e5824501e6037c0bbc1f503520cac0aac14b134e16e42d889f682730d6c06c835f0256098412b813904d604d410b852501f904e609c80ab021d052e4d3909704fd04e61168e83026644da087c2450352098412b80f30a9e039c08791290419043e1e6826104ae2dd431686e1034902de09583cf016d041688390da816704e470c4077886e01da048c15719ad01de1cc82768087039c2a040119d4e464c1148511203a00dc17082b88003106402180d905a203642df837f08ea11ac238856b098208340a582c90af609b415a83c50002) (q (ReplayFast.packedGroup 6 0x4bc010820c82bb077c0ae82b91d65077684780fc81bb037402980688277004406b80d1027504d609f8134826f061409b82288363260c1e4831e8303062c860415189520aea03bc47500ed006600c8a58826b04d414241478a720e3a055c0ab0395050688482e4827309141f64123886a0502056c0c50159045e05880ae813f0b7c12f400b85ba058400540578022027c1ed8209075208ec02b854d0952210c72e82eb083201ec10e828680af015c4e840a79f1e001204fc9c9075a0b9a030c09f00c224c479f8146813f01844988407124501860308907028e248c1ed8061052a24d4443809f02a224b2030c0a707b604e4499888702460ea40308f2512463c9c1698929022e01cc13385e31b29048e09c8933110e0f6c008826f0301029e44388fb047a241c08b83db027224cc44381231e3a25a41d480611246027449980a703623cbc49441d5867e3a9209cc1391245060631189068273000c41e888700e604e4496826d120d04e6001883d110e01cc09c89291b2a179431d85bf0a9a0ef42c0822f12d2241a09cc003107a221c0398907035209b4797892c813f000c41e8269049a3d547608333013e245c4948237027224aa0a8c931000620f40a88935049a3d541998929131604340ea4151800620f41de854d1e660acc11781dd1251051e0d9814722ce248a0a3c933126a241c44389311e92045e008883c802b416c0a88277002a045c0a3801701060904491891f06fa198c1ac891d03020e04707424184ee13142d48083222a005425b83d3028e0ac419c803506be0d6c1aa837d05ce084c1d18a170482284213bc015098209dc19c8277002a130425584a71e760ac213bc0150982051c491835f06f9060648f892500af0ec41734015802a015c08b800305aa02660c082ce80af08242548117065a026400180570009045e00181168303060411d8293041106068ac8419028e0604029827704c6078c13d42878172020a13dd11506be0d541ad836907460adc3644277812a39ba0c0c28722b210aa0a3c35f02a214e208bd159000904561f38868821f0d9c0c58f8881db32ec0a38de2817f15bc2ba82a7004202fa05bc48f092609da03bc0d90302045c23780110832170c025811502fa00d488c80cf224e035413d80ff02aa02dc484807706fe0cec0764077a05a01da05bc0d9022a06040be80350cc21adc2e183cb055615f401f89090022446408780b708ae08220c0c17d0022035413d846f08d2170c29482d708260abc156845303010b5e23485c30832090e260828e822b05f400880d504f603fc0aa84690b86106408a82430a520bbc15684a90111090e00880d902fa045401a8661006211bc2e184190096125418c81a8822b05541834027804e008c628406d812a006c306806d039503be0778ea9022a14da027c23b230e4202019c0d9009e00cc17481b986be14e2027c03305d20d7c1aa835b0bf2013c00882970582090c16b80171dda0ddc1318da91b9236fc0dc8dc485af00cc174835f06b600441f583448487374c6e78dd506ea157c17b404f86be00cc17485f902fa00d40278916806700cc16084b880670d6c0198439086e0a740ad858305ae0d1c1f58242868f37644558dd684870d2c12183471ba50d2e6ea834787ba272a121c2430abe0dd41ee8a1885af160c6e38dc31b92157c4e8415b80060a4a019c29f06960b7c17d807502aa00dc0be8457006600d42c78ebd0a920b5c1a383e9014a373c0ad890e869715940be43458bf221bc1c74343870e062c1c44341886207442908f9102bd01a6034801a867f014c1b743358022106404a916086630c74846432f824e03ec4574327852e061218fc6e31b0e00440c18e4919d90c5e4848852862b0a0c23d42ff84ea0e7a149c4a9223908660778219052502167f68b90805f00bc21b9163010a3d0c30640298052435217cc30705cd0bde50f82b714350bce72b8004842b08547308413038d0bbe29482ad051d0b9e440813711290b8e2df80010536151216ecca91b25017e03c903700be039a16dce131c1e2fac7058e15003e146a065c0cb06f6044c8b042d986b61b6215dc00308320b8a0f4c4d1099e0a020e2c1c50845006669b8a2d042a13ec26a81a900320aec0f4841685ab055400241519f3e001205fc0bf02a10b2e00c81ac8593000c20c84bc857f02c400240198326006428042bd81a2033c00242bb8aea15bc077428f886a0a3c20e42b99db2068413b42b7a22a397215ac1251e15085e13b84da822f045c2828216856712a419742b1a21e055c0b08cca848b055c0b08cda80d30914034403b848a00ea0a0c245028107ae12281ea825f091409740ab848a02aa010c24500410a16122828483ef09140fb4115848a0452157c24508f10ab612282e68553091417c4175848a05d2153c2450d090a8e122857e840709141014299848a0b62149c24506d50a3e122833e8507091416a4281848a0a9a13fc245054509ee122829284ef0914140411d848a047207ec24501f903be12280ee84db038c1fa421d848a16fc2a682d4837f091400184191cba0a3c03d41979db6065c516821c832f06fc105850b002209b40cb81b284db1984285801108323b1413b41bf9db606fc13686610416004420c84f904fe114413d841d0a02123c7b88f3d1d4909fe105850b00220f0213dc24508a2) (ReplayFast.packedGroup 6 0x319a056cc71001a0984597855d04ce042204dc1a9033a006413080830255025e04d831d003a1332044c117000901fe14e81788083058c63e401f831a076c24b8b7c801b01fc01f800d00820d7c00f808905aa087a044c519012d01b60bd8c18803f007c1af80ad09922382020c07f007e0034020806d01b20b3c09d915d183101b603f803f001a010403682c106be03a410f406d80fe00fc006801f063e0d7c1ad835505b50106162800501121464068401f803e1464059835f083e010403680d185363b2410684c103ca03ba036c0b306be007c20f82d5008304c4074837d00823b8406880d704be0c8c03640e9859e03641be40b3803e14641aa837906b60fac487409786fa10dc766401f803e0226030835b06be09840988ec322522d942d584370251010e36482970149007e00280d902aa06e4030400d807e01fc04b800d06be007c6658ccf0a3a087c00f8ccd0276022200fc0b3008614741af80e90276036460c8b2f01da007c0e68d51031a3092076c0b916f503a604b821e80870d7c05d80b7008502ce04b80b302d202de031813b05e5003603f800d06be3852006c07f012e384466484431c260d54705801106b6383c0068e0304ea1bea04bc2d5012e14ac085409780220d5421b8419021602dc087403f80fe025c0768437007e0d540748271021614ac05b8011021f043c085811102420e4a088c52b016a0a6412d410f80ea165c26084e1059502de2958531002202dc10c81ad034603f4105908e821710dc008810b027e2cbc05b906f0725042e115858d0b2a0b6413040e9812e0d540768075086e04c4074849f1d9a08340ef81e50a8603be7228451026200e406b84c3050215ac18940e981da025c7228451026201d421b85310a5600e406b820b1d660d6c0d0855b062500fe074807f01da025c03a803f06b6160a01fc0ed02aa00fc0b340ed812e036404b8e7f092e04ec60c40ad815a077c0cf81dc81d3125c087409785aa025c1af8146812f0b5419c82b1006a05f40748039033e103404b81c706aa0d7c1ad8539052e3d941be83eb01d903a616a8339056200d40be827101ce075407481f906be0d6c29c829706fa03b64ed8e1702c235e2067c00302b902de26084c3043102b60ef8ed91d6611548ad81aa812f02b4158407f9bda042c0778d0700fe02dc6cc82151a8a072404b40b7839e025e09d8d6a80ff03b405b8deb17ba293c2fe8607019e044403f8097078a03bc68383f304b9025e07780971a0d01fe0778d0701da02dc6f58bdd149e17f430380cf092a018c181807e822304746f640cf816e03bc6838b6107ca033a076c0ef1cb2341a067c19304a902de0778d07016e37b40c68c51057e392205bc0cf01de341c09980b71bda04ac05a8e610215033e067811101da35aa088c0ef1a0e055c24b8cba819f018400c8def019e03b60768ded022204760c58d98822303bc683820307c20482076cded003237bc0778d070222102c225844f08a2088c07681231ad504466f680ef1a0e04442608123000904460778d0708ee100c246822301de341c23b84031bda04440ce811d01de341c091c18b0242366208ec477080604440c98bdd01de341c2468cbb005600646f78d6b02be37a42fe8607028a0fec1a041119bda03bc6838b610217063462840ed99762f740af85fd0c0e37b40778d071bc603b436a819320aa2d840b240ef830637b2067cd6b0a4237a205cc0d9031a2fc203dc34f06f5019e008841900ce0c7200cc011036601ec00c835f0022106403a84350986130406784db08f6001405c8315089e09e407f8123043a071418140cf823a03bc18280cf01aa00c422981ca80f710d403d8019089e11ec294852d002210642d684f106ae0ab48a7810b22d502260c68c0a80f701d4002807b00ee04aa03dc019086a10a4088801101fe055403d841909b611f4166905b01110446008911c811310d423d844d05020e1400386fc80f703bc00880ff086a10a40aa841901aa05f419083ff0062044426d847b08fa02e422684c3043a01ec04482a88223004403b831681df01d4002407b89220ca41184019803203bc008841906ba06cc2b58f32803303bc03d8011083201d421a85750ade0a0c0a680191d4a014c2428069050213cc0884019802203bc2ba856f0506053403d843500320eea0a6c4190352095c0ce816f051d03be03d80b9886a3bc40f484fc80f701d423684750a5a14a400881ad032e06740774075825614bc21a820d00ea135434181e105920a9451640758a5e08340628011083210d40f7846b00ea3ed4121407580ea10d4297820d018a07bc2358011083215e42b580b900f606fc0f281a90d72105a03ac4350a5e083406281ef0022106403a84c3029901d62978fb505fa01d207cc30906b20c1a03ac075048503b68708bdd1976351400f81d9039203e4076412982621144256847b0dbe0a7c0ba9077025109b6227800303520cc410842698a3a0fda133c60b18e109566f58cbb13d62f72126c95f170a00f643f891111fe246401e82688487130c121411182220c2c28b41f99e7e096a04ac09504f907ae26081f90435065e0cb84751c6e00120cbc005032e0e5c02981eb1c42105a0f5cef703d502b60568f12848b063412a424184a60a4c0c2423d8362087e29c806082bb06840ae84970776095c0d9821f0986))) (q (q (ReplayFast.packedGroup 6 0xa7416f80c7012a02447a380a480c700dc1f5812d05f6018c4bd80e903fe03741d98225018a0c6417840238046024c047803702aa0d6418480998132033a047c0f90029008e0aa818d004501c60028071011e004c0ad408f82aa005c7fa905b021e0a5c05a407180e20d6c1f580ec80e300dc07d400d801a118201ac0051afa03440aa80371ae20c7c01a8d7500a6039429c81b1047a04e4047807105f60d340b58d8080e335f41f5829700e2004c05a40e59afa03440298037063e05541ac8d8d07d603941ee8139011e0a5c6b8831f06a61102072c31f1afa36341f583dd084103460aa8221027208f408a809386b20faa01ac0051afa055416980371ae20c44049813904be00dc01a808f1ae20c7c0aa835f0a7206c4512836506aa3602049c15506be08f2045c9091e7e0fac17389d1139e254408f83b30be62722033c08b136e416c033408b896e04aa033c26b134a26d4033867100260392039c013049d019e007812a8077130401d40498b86052a012c08b024e01240814023885a064428f401b88e2001402982c3011e03440d480930035004e25481250d5e12a400980670b8e16fc0928073004a04842c5836d001e006c064833505da2b0453a86c90472008a092c297004b12a4009815100ce16fc254801300e61abc012407380e60182012c4a90026019c2e385bf05ce0494090830f04260092092c17100e7006c1768334804b003c25b8c471b3e37640128073028504860dd8066822304840d481110639035600c800080cf12a42628013057a049400282c301aa06a41288066824b12a4262801906da06a411683d8809304940244123895604bc1254011802205ca03fc17700fd04760bb8148820f0044083409582ee025208cc011049900f6008803c822f004409b41158022090206ec17701b90446008815c809f0044027410f8022216a084c01102290266008809882070044197404b82ee012a034c17700d103fe00882fe81f7004421540f782ee0b8a079c0110205030e00880c281df00440f140ed80220922074c01101e5039e008821081c305dc07040bd82ee02f2072c011072903460bb82cc819f004411d40c982ee0c82063c01104a502ee0088eaa817300440c240b58022098a059c011041d02c60088232815f05dc05a40a182ee18fa04ec1770a4d022e00880fa811305dc2a8408182ee15a203ec0112231006e0bb801a80e3004423f4063802206ba026c011106d01260088832807f004443540338022218a00ec00902c60072016c4972171008e00e8023188d00ae23e84c3041a179c06d905103ee06a2004c00916e606345ea4009816e0022011c18d006601c4861845d059e008c2ef86a1036e00cc5ea816322ba0804134835f1bc1008e03881b700662f54050816300460124015802d040245746d8402f848a1a5a001c02f00064092017c02f00060202017c04d056e01f40fa8063000610640268e5d0b12160c117854f0a9614fc2df86370352003c01f8f0f086e033c0178855044e030c148841101ca09cc0da81fa80fb0224031c00308320cdc72e804d8032009a020d15d036d00a60208b7e803b0d0c02f80291bba00746d080b3016100766ee8dc5003a02cc045834307c6018c13a84c500fa171c0d4832b064d00a60d9801d809a02e462480af00662f4c04e8ddd011600740148502817301c41a1404d815e00cc02640b1817243d2057cda1013a02bc65880b122962f4a058c0b1070d017e058805e8173022c00ec18100c604ec6b281c903a234fc6ef8555003a34dc06482a31c9102ce5c280af815e3772026c1191bba2e141af835506b637446ef8dcb06f201342c1855f02763124059915d030e33fa059cdaf06ca282c14b89e6815f125c04540ad88ea03da03cc00303c6003a032c07900ca03dc056807700ca01e2056c003015d02a6737806c81370c241a6830680f3000c05780d507fe1bcc30086e480db08240074061a0b60f1a007c0610276003a030c0611832000c02f800480c3001472c800e807f000c03c84490101009e0018419050d003e0d4806d001e0a5c145803f0006040c013400f9832003c03085bf00da11ac0018419003211c42a283a9004e026c0548f3f05ce070c0398623109502a60638306813716fc0cd819908e211ac05484ab000610644bd860d05863afc24a800504fe0a42030c00f003201b40308001000901860368003083230640b2819b00a60654073400f81660364002800f00da02a460c81991cfe0184168816502d202b428e809b017502b60b2822f03ea0a5c0eb40a988ea092a036c0ad015201b405c800480db01b40018027020602b40aa800301fe136c0fe8003223101b605680d109b630640b2806d0336039a068c0b921c6066460c40b9815a12ac60c812102c902b6255800f010602b405981f5034d02ce0b280051832066c255808301aa05b2056c0271832125c15890df017102a6001841900ee06a425581eb0436162412c8164804f009c638812b003231b460c8497181612dc0a780b2804f138c01381d3188202b460c402781522dec05980270382180a013c0b308660a2c01380d1027902a605480d9186102a605981d10152230463640a998d214840e8812b00ee02a2068cc1902b2125c60540b3801a0592056c00d0516009c6388b2f18de02b461282670ac631aa056c0ad06a2) (ReplayFast.packedGroup 5 0xc1c1708081040a000c0578eb1076a09b2001c5c3000238e400c846f0c62012c1708072800300041af8011000e0004001800b001a06a40098029217206640db826101763b8c05f40138352004c003800b001a058c0ac818d020a06646064013800e002c00681db003e00b2003c90b009a000c03381f50026416c059891b123e021c2dd80f30569000682d800f0022000c00581f500023f7c00a832b000d0056059800b00da0b3c168911500020d541ad8b1b056e01aa008c0d90005002e00580030022005477640118116002e008800f0982000c000800b009e01741a881ec802b0d6c06a400b80220d6c0054011800200447fb846b086e0d5404e800300ea03dc23a8013001e0054001820d01ae02d40fa80b1099a010c012821301be3f447d182e6802b000c0088ff708ea083406b800108d610dc26084c3026a04340898039017a042c0cd80aa80230004005833500d9002e06a80038036005c002905b004a0034000801505f2019c0058013001e02b402980ef016a000c7e884250c7218f433a86250c660b1c150831f051a190c324864f0cda19dc0108ee10212429c1eb86c5010627f450280111332286404380c1074a08dc7ea83708043005c0338013001e0d8c753811d12ba0e0c19e805907ba008419980330c3a054c01f402193f6038c1c8401b8016004c002905b0042019c0078475016a16d4022801500360c7c08483d7001a000417c89fd010e028a003c013229a003c48584a90106005c01189cb00ae07c400380c912ba01840424021801a01dc03c400b80460012000c00d0002002c010806f1c7e10541a4801312162efc1d090b9031e2e147f080488043002c00680f4801700340058075004e06dc260802f004201b401882f1222e085a010c021001611d41064021805e0034013800b036e06a426084c300ea0504018806d08e211ac0448281004207840d2810d077500c60bf8260805f0034013800b036e13040884027801638fc1448eb11fa60c9407580fc80170014000c00f001a008c0098e3f001601dc0aa80190b9200bc00086e520b6148405a40018002008a005c00d0046004c71f81b7001e041401380db0352034c82d831b02460f0c2df80b505ea3ed400540278046004c007800d20b60154059402382fa00c403e905b0151003602f813b0009002e017851d0b91000e00180051ada06346158e590119000e0028035001a01c4095800b00460c040aa905b222a000c05b805100860d5407f4023802a04aa005c037002a008c01b829705f6055482d8221022a0244013815b020e157c1af800a806f008c031803702aa03b402d897b065a43dc04c82fb052e)) (q (ReplayFast.packedGroup 4 0x2c0078017018a07cc36281a9012e3cbc06d8118801f002400080110032046c00d800f013e00544af801311c10056004811b20b602940de400f8012046c007905b0029006e00c835b0012046c007905b002a002421d8001001a0c1c25482e10192038479c40198012005c00580030002003402382fd1f6a00e400c84a9065a3ce4066807f00f60c3200cc009008e003c82d82290172041c06182470027088400e40118012003c005800320b600340ef81e700221354009810f045202e410386f28027005c0018001001a12a404182fd09fa00e421c832d061a01ec0534011801a0104008905b001e12e411440118012004408d800f0972004a008c00d008100260088009000200340018ac1061a0d441da40098022113c001800b00123e3c80e918504ca0314015400980060044560800500320004006830709861304005826d12be3ac40048235007a056410040198002000c0088ac1001a0c1c2608101054a3ac413640158452004e001905b001a043c08384e503110046007905b035225ec08b400b800608340328003041a0012001c003000f416c08b800e8007170c71c80070972002c1da800280170004006803b0135000e25c80030b8638e4057852b08d212a40058eb122ae039a005c0cb00b9001e25480c90952170c0008e39001a) (ReplayFast.packedGroup 2 0x25600040068003000e0c1c002800b1eb50016004800300020a5c0008003001a0c1c002800b80a601a2004c00300ea08fc000400780060a5c0004003800601940028003800e002413082570006153c14040038b7e00240008003041a136c2ca8f110141002607880078002001c00484a90106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26247 : (runProg 6 (evenMask 217) (s26247,get4 s26247 0) p26247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h76 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s26247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1403,(R Z5794 u38 38),Z1403,Z1403⟩,⟨(R u113 Z2525 113),(R Z6883 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,(R Z7794 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),(R (R (R Z5064 u38 38) u78 78) u84 84),(R (R (R Z299 u66 66) u78 78) u86 86),(R (R (R Z299 u66 66) u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6094 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z7036 u118 118),Z2700,Z2700⟩,Z3756⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1968,Z6512,Z1968,Z1968⟩,⟨(R u63 Z3025 63),(R Z7442 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4138 u78 78)⟩,⟨⟨(R u22 (R u18 Z1082 18) 22),(R Z5583 u90 90),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2248,Z6764,Z2248,Z2248⟩,⟨(R Z3227 u118 118),(R Z7676 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R Z4416 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1490,Z5824,Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R Z6944 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3566,(R (R Z7848 u108 108) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z366,(R (R Z5113 u78 78) u90 90),Z366,Z366⟩,⟨Z1765,(R Z6286 u118 118),Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z7336 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3800⟩,⟨⟨(R u15 Z761 15),(R (R Z5282 u38 38) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2003,(R Z6564 u118 118),Z2003,Z2003⟩,⟨Z3087,(R Z7473 u104 104),Z3087,Z3087⟩,(R Z4182 u78 78)⟩,⟨⟨(R u88 Z1162 88),(R Z5664 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2343,(R Z6786 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z7694,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4480 u38 38)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4820 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1510,Z5988,Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R Z6985 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨(R u15 Z531 15),(R (R Z5155 u36 36) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1848,Z6336,Z1848,Z1848⟩,⟨(R u88 Z2892 88),(R Z7363 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3864⟩,⟨⟨Z922,(R Z5530 u90 90),Z922,Z922⟩,⟨(R Z2107 u42 42),(R Z6624 u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3127 63),Z7587,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4246 u84 84)⟩,⟨⟨(R (R Z1282 u73 73) u90 90),(R Z5748 u96 96),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u106 Z2386 106),(R Z6827 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3293 127),(R (R Z7713 u104 104) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4870 u38 38),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),Z6052,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R Z2670 u36 36),Z7008,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3686⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5225 u36 36) u84 84) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1900,Z6448,Z1900,Z1900⟩,⟨Z2961,Z7423,Z2961,Z2961⟩,Z4002⟩,⟨⟨(R u18 Z985 18),(R (R Z5551 u38 38) u90 90),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6692,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3195,(R Z7636 u104 104),Z3195,Z3195⟩,Z4356⟩,⟨⟨Z1371,(R Z5775 u36 36),Z1371,Z1371⟩,⟨Z2467,(R Z6849 u104 104),Z2467,Z2467⟩,⟨Z3380,(R Z7732 u118 118),Z3380,Z3380⟩,(R Z4582 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1412,(R Z5805 u38 38),Z1412,Z1412⟩,⟨(R u113 Z2529 113),Z6923,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3500,(R Z7815 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5072 u78 78) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),Z7298,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3761⟩,⟨⟨(R u79 Z746 79),(R (R Z5267 u84 84) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6524,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3050 127),Z7450,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u22 (R u18 Z1093 18) 22),(R (R Z5599 u38 38) u96 96),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2300,Z6770,Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z7681 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨Z88,Z4720,Z88,Z88⟩,⟨Z1496,Z5835,Z1496,Z1496⟩,⟨(R u49 Z2546 49),Z6971,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨(R Z378 u24 24),(R Z5137 u78 78),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1796,Z6304,Z1796,Z1796⟩,⟨(R u127 Z2840 127),Z7342,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩,⟨⟨(R u15 Z768 15),(R Z5290 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2025 u104 104),Z6580,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3099,(R Z7484 u118 118),Z3099,Z3099⟩,(R Z4194 u84 84)⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5713 u36 36) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2348,(R Z6791 u118 118),Z2348,Z2348⟩,⟨Z3264,(R Z7698 u104 104),Z3264,Z3264⟩,Z4500⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4849 u36 36) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1514 22),Z6008,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2610 49),Z6989,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3637⟩,⟨⟨(R u79 Z555 79),(R (R Z5160 u38 38) u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6348,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2920 49),(R (R Z7378 u104 104) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩,⟨⟨Z960,(R (R Z5536 u90 90) u96 96),Z960,Z960⟩,⟨(R u106 Z2115 106),(R Z6640 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3151 127),(R Z7595 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4314 u90 90)⟩,⟨⟨(R u18 Z1290 18),(R (R Z5756 u36 36) u38 38),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2401,Z6831,Z2401,Z2401⟩,⟨(R Z3316 u96 96),(R Z7717 u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩,(R Z4544 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4874 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6062,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,(R (R Z7017 u104 104) u108 108),Z2678,Z2678⟩,Z3691⟩,⟨⟨(R u79 Z659 79),(R (R Z5231 u84 84) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1907,Z6464,Z1907,Z1907⟩,⟨(R Z2989 u42 42),(R Z7427 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4014 u38 38)⟩,⟨⟨(R u22 Z1025 22),(R (R Z5557 u38 38) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2193,Z6708,Z2193,Z2193⟩,⟨Z3201,Z7642,Z3201,Z3201⟩,(R Z4370 u90 90)⟩,⟨⟨Z1382,(R Z5779 u36 36),Z1382,Z1382⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6861 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3399,(R (R Z7749 u104 104) u108 108),Z3399,Z3399⟩,(R Z4592 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1470,(R Z5809 u38 38),Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z6934,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,(R (R Z7824 u104 104) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5104 u78 78) u90 90) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6256,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z7303,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3765⟩,⟨⟨(R u79 Z750 79),(R (R Z5272 u36 36) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1978,Z6536,Z1978,Z1978⟩,⟨(R u127 Z3061 127),(R Z7454 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4156 u38 38) u78 78)⟩,⟨⟨(R (R u22 Z1100 22) u24 24),(R Z5615 u36 36),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2317,Z6775,Z2317,Z2317⟩,⟨(R u127 Z3251 127),(R Z7685 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4757 u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1501,Z5869,Z1501,Z1501⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6975 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3595⟩,⟨⟨(R u88 Z391 88),(R (R Z5146 u78 78) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1808,Z6314,Z1808,Z1808⟩,⟨(R u127 Z2849 127),Z7350,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5308 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2038,(R Z6593 u118 118),Z2038,Z2038⟩,⟨Z3115,Z7569,Z3115,Z3115⟩,(R (R Z4216 u36 36) u84 84)⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5717 u38 38) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2364,(R Z6816 u118 118),Z2364,Z2364⟩,⟨(R u63 Z3268 63),(R Z7703 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4512⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4859 u36 36) u38 38),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u22 Z1518 22),(R Z6022 u118 118),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2624 113),(R Z6994 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3644⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R Z5164 u38 38) u78 78),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6416,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2943 113),(R Z7386 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5542 u36 36) u38 38) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6660,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3162 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4328 u96 96)⟩,⟨⟨(R u18 Z1303 18),(R (R Z5760 u36 36) u38 38),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6835,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R Z7724 u108 108),Z3324,Z3324⟩,(R (R Z4556 u36 36) u38 38)⟩⟩,⟨⟨⟨Z247,Z4890,Z247,Z247⟩,⟨(R Z1627 u24 24),Z6072,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2685,(R Z7021 u104 104),Z2685,Z2685⟩,Z3703⟩,⟨⟨(R Z694 u10 10),(R (R Z5237 u36 36) u84 84),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1918,(R Z6476 u108 108),Z1918,Z1918⟩,⟨(R u106 Z2994 106),(R Z7432 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4032⟩,⟨⟨Z1065,(R Z5573 u90 90),Z1065,Z1065⟩,⟨Z2215,Z6719,Z2215,Z2215⟩,⟨Z3213,(R Z7658 u118 118),Z3213,Z3213⟩,(R (R Z4388 u38 38) u90 90)⟩,⟨⟨Z1392,(R Z5784 u36 36),Z1392,Z1392⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6867 u104 104) u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3456,(R (R Z7761 u108 108) u118 118),Z3456,Z3456⟩,(R Z4608 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1480,(R Z5813 u38 38),Z1480,Z1480⟩,⟨(R u113 Z2537 113),(R Z6939 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3538,(R (R Z7830 u104 104) u118 118),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5109 u78 78) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1750,Z6272,Z1750,Z1750⟩,⟨(R u22 Z2768 22),(R Z7330 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3793⟩,⟨⟨(R u79 Z754 79),(R (R Z5276 u36 36) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1984,(R Z6552 u108 108),Z1984,Z1984⟩,⟨Z3071,Z7465,Z3071,Z3071⟩,(R Z4172 u78 78)⟩,⟨⟨(R u88 Z1156 88),Z5639,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2330,Z6782,Z2330,Z2330⟩,⟨(R u127 Z3255 127),(R Z7690 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4778 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1506,Z5968,Z1506,Z1506⟩,⟨(R u113 Z2575 113),(R Z6980 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3616⟩,⟨⟨(R u1 Z420 1),(R (R Z5151 u36 36) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1814,(R Z6322 u104 104),Z1814,Z1814⟩,⟨Z2871,Z7354,Z2871,Z2871⟩,Z3854⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z5430 u90 90),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6608,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z3121 u108 108),Z7578,(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4238 u84 84)⟩,⟨⟨Z1238,(R (R Z5723 u38 38) u96 96),Z1238,Z1238⟩,⟨(R u106 Z2379 106),Z6821,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3273 63),Z7708,(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4522 u96 96)⟩⟩,⟨⟨⟨Z194,(R Z4865 u36 36),Z194,Z194⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6040,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2635 113),(R Z7002 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z5213 u38 38) u84 84),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R Z1893 u38 38),Z6436,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2953 113),(R Z7393 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3982 u84 84)⟩,⟨⟨(R u18 Z973 18),(R (R Z5547 u36 36) u90 90),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u106 Z2179 106),(R Z6676 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3166 127),(R Z7626 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4336 u38 38)⟩,⟨⟨Z1343,(R Z5765 u36 36),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6839,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3353,(R Z7728 u118 118),Z3353,Z3353⟩,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),(R (R (R Z5059 u78 78) u84 84) u90 90),(R (R (R Z294 u66 66) u78 78) u86 86),(R (R (R Z294 u66 66) u78 78) u86 86)⟩,⟨(R Z1631 u24 24),(R Z6084 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2696 u84 84),(R Z7030 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3732⟩,⟨⟨(R u15 Z726 15),(R (R Z5248 u36 36) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,Z6496,Z1923,Z1923⟩,⟨(R u106 Z3005 106),(R Z7437 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R (R Z4124 u78 78) u84 84)⟩,⟨⟨(R Z1072 u86 86),(R Z5577 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2237 u108 108),Z6723,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3222,(R Z7669 u104 104),Z3222,Z3222⟩,(R Z4404 u90 90)⟩,⟨⟨Z1396,(R Z5790 u38 38),Z1396,Z1396⟩,⟨(R u49 Z2514 49),(R (R Z6876 u108 108) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R Z7774 u118 118),Z3465,Z3465⟩,(R Z4620 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4646,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1405,(R Z5802 u38 38),Z1405,Z1405⟩,⟨(R u113 Z2526 113),Z6917,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,(R (R Z7798 u104 104) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z300,(R (R Z5067 u78 78) u84 84),Z300,Z300⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6096 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z7295,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3758⟩,⟨⟨(R u79 Z743 79),(R (R Z5262 u84 84) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6516 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z3037 63),Z7444,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4140 u78 78)⟩,⟨⟨(R u22 (R u18 Z1083 18) 22),(R Z5584 u90 90),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6767,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R Z3228 u118 118),(R Z7678 u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4714,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1492,Z5825,Z1492,Z1492⟩,⟨(R u49 Z2543 49),Z6945,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,(R Z7852 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z5114 u78 78) u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1787 u36 36),(R Z6288 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2826 63),Z7339,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3811⟩,⟨⟨(R u15 Z762 15),(R (R Z5283 u38 38) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,Z6568,Z2015,Z2015⟩,⟨Z3091,Z7478,Z3091,Z3091⟩,(R Z4184 u78 78)⟩,⟨⟨(R u88 Z1165 88),(R Z5668 u36 36),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2344,(R Z6788 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3260 127),(R Z7695 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4482⟩⟩,⟨⟨⟨Z139,(R Z4824 u90 90),Z139,Z139⟩,⟨(R u22 Z1511 22),Z5992,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2598 49),Z6986,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5156 u36 36) u78 78),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1854,Z6340,Z1854,Z1854⟩,⟨(R u88 Z2903 88),(R Z7368 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3866⟩,⟨⟨Z934,(R Z5531 u90 90),Z934,Z934⟩,⟨(R Z2108 u42 42),Z6628,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3128 63),Z7588,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4248 u84 84)⟩,⟨⟨(R Z1283 u90 90),(R Z5751 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2388,Z6828,Z2388,Z2388⟩,⟨(R u127 Z3295 127),(R Z7714 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4871 u38 38),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6054,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u36 36),Z7013,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3688⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5226 u38 38) u84 84) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1901,Z6452,Z1901,Z1901⟩,⟨Z2965,Z7424,Z2965,Z2965⟩,(R Z4006 u96 96)⟩,⟨⟨(R u18 Z986 18),(R (R Z5553 u38 38) u90 90),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2189,(R Z6696 u118 118),Z2189,Z2189⟩,⟨Z3196,(R Z7638 u108 108),Z3196,Z3196⟩,Z4358⟩,⟨⟨Z1375,(R Z5776 u36 36),Z1375,Z1375⟩,⟨Z2477,(R Z6854 u118 118),Z2477,Z2477⟩,⟨Z3392,(R Z7734 u104 104),Z3392,Z3392⟩,(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z1430 76),(R Z5806 u38 38),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2530 113),(R Z6925 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,(R (R Z7818 u104 104) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5088 u78 78) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z7299,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3762⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1975 u118 118),(R Z6526 u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z3051 127),(R Z7451 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4148 u78 78) u96 96)⟩,⟨⟨(R u22 (R u18 Z1094 18) 22),(R Z5606 u96 96),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2303,Z6771,Z2303,Z2303⟩,⟨(R u127 Z3248 127),Z7682,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1497,Z5857,Z1497,Z1497⟩,⟨(R u49 Z2547 49),Z6972,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u88 Z382 88),(R (R (R Z5138 u36 36) u78 78) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1798,Z6306,Z1798,Z1798⟩,⟨(R u127 Z2841 127),Z7343,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5301 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2027 u104 104),(R Z6584 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3106,(R Z7486 u118 118),Z3106,Z3106⟩,(R Z4206 u84 84)⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5714 u36 36) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2351,Z6806,Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7699,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4502⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4850 u38 38) u96 96),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u22 Z1515 22),(R Z6012 u108 108),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2621 113),(R Z6990 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3639⟩,⟨⟨(R u79 Z556 79),(R (R Z5161 u38 38) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1867 u104 104),Z6404,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7380 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩,⟨⟨Z961,(R (R Z5538 u90 90) u96 96),Z961,Z961⟩,⟨(R Z2135 u73 73),(R Z6644 u104 104),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u127 Z3152 127),(R Z7603 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4316 u90 90)⟩,⟨⟨(R u18 Z1293 18),(R (R Z5757 u36 36) u38 38),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6832 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,Z7720,Z3317,Z3317⟩,(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4875 u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6064,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2679,(R Z7018 u104 104),Z2679,Z2679⟩,Z3696⟩,⟨⟨(R u79 Z660 79),(R (R Z5232 u84 84) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,(R Z6468 u104 104),Z1911,Z1911⟩,⟨(R Z2990 u42 42),Z7428,(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4016 u38 38)⟩,⟨⟨(R Z1049 u17 17),(R (R Z5558 u38 38) u90 90),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2197,(R Z6712 u118 118),Z2197,Z2197⟩,⟨Z3203,(R Z7645 u104 104),Z3203,Z3203⟩,(R (R Z4378 u90 90) u96 96)⟩,⟨⟨Z1388,(R Z5781 u36 36),Z1388,Z1388⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6864 u104 104) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3451,(R Z7751 u104 104),Z3451,Z3451⟩,(R Z4600 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1471,(R Z5810 u38 38),Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6935,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3527,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5105 u36 36) u78 78) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6260,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2744 113),Z7304,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3767⟩,⟨⟨(R u79 Z751 79),(R (R Z5273 u36 36) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1980,Z6540,Z1980,Z1980⟩,⟨(R u127 Z3062 127),Z7458,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4158 u78 78)⟩,⟨⟨Z1129,(R Z5617 u38 38),Z1129,Z1129⟩,⟨Z2318,Z6776,Z2318,Z2318⟩,⟨(R u127 Z3252 127),Z7686,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4764 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1502 22),Z5902,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6976,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3613⟩,⟨⟨(R u88 Z393 88),(R (R Z5147 u78 78) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1809,Z6316,Z1809,Z1809⟩,⟨(R u127 Z2850 127),(R Z7351 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,(R Z6596 u118 118),Z2039,Z2039⟩,⟨(R Z3118 u108 108),Z7572,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5720 u38 38) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2375 106),Z6818,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3270 63),Z7704,(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R Z4516 u36 36) u96 96)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4860 u36 36),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1519,(R Z6024 u118 118),Z1519,Z1519⟩,⟨(R u113 Z2632 113),Z6998,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3645⟩,⟨⟨(R u76 Z599 76),(R Z5168 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1871,Z6420,Z1871,Z1871⟩,⟨(R u113 Z2946 113),(R Z7389 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩,⟨⟨(R Z967 u84 84),(R (R Z5543 u36 36) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2170 106),Z6664,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3163 127),(R Z7617 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4330 u36 36)⟩,⟨⟨(R u18 Z1306 18),(R Z5762 u36 36),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6836,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,(R (R Z7725 u108 108) u118 118),Z3328,Z3328⟩,(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4891,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1628 u24 24),(R Z6076 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2687,Z7026,Z2687,Z2687⟩,Z3706⟩,⟨⟨Z695,(R (R Z5238 u38 38) u84 84),Z695,Z695⟩,⟨Z1919,Z6480,Z1919,Z1919⟩,⟨(R u106 Z2997 106),Z7434,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4046⟩,⟨⟨Z1069,(R Z5574 u90 90),Z1069,Z1069⟩,⟨Z2229,Z6720,Z2229,Z2229⟩,⟨Z3215,Z7664,Z3215,Z3215⟩,(R Z4392 u90 90)⟩,⟨⟨Z1393,(R Z5785 u36 36),Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R Z6868 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,(R Z7764 u118 118),Z3458,Z3458⟩,(R Z4610 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4706,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1481,(R Z5814 u38 38),Z1481,Z1481⟩,⟨(R u113 Z2538 113),Z6940,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3539,(R Z7831 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5110 u78 78) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u106 Z1752 106),(R Z6276 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2774 u38 38),Z7332,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3794⟩,⟨⟨(R u79 Z755 79),(R (R Z5277 u38 38) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1989,Z6556,Z1989,Z1989⟩,⟨Z3083,(R Z7466 u118 118),Z3083,Z3083⟩,(R Z4174 u78 78)⟩,⟨⟨(R u88 Z1158 88),Z5645,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2339,Z6783,Z2339,Z2339⟩,⟨(R u127 Z3256 127),Z7691,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4780 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1507,Z5970,Z1507,Z1507⟩,⟨(R (R Z2593 u82 82) u118 118),Z6981,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3617⟩,⟨⟨(R u1 Z421 1),(R (R Z5152 u36 36) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1815,(R Z6324 u104 104),Z1815,Z1815⟩,⟨(R Z2881 u24 24),(R Z7355 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3859⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R (R Z5464 u36 36) u38 38),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6612 u108 108),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z3122 u108 108),(R Z7581 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4240 u84 84)⟩,⟨⟨(R Z1259 u17 17),(R (R Z5724 u38 38) u96 96),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2380 106),(R Z6822 u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3274 63),Z7709,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4866 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z6042,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2636 113),Z7003,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩,⟨⟨(R u76 Z608 76),(R Z5218 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1894 u38 38),Z6440,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2955 113),(R Z7395 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3990⟩,⟨⟨(R u18 Z974 18),(R (R Z5548 u36 36) u90 90),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6680 u108 108),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3175,Z7629,Z3175,Z3175⟩,Z4338⟩,⟨⟨Z1364,(R Z5766 u36 36),Z1364,Z1364⟩,⟨Z2454,Z6840,Z2454,Z2454⟩,⟨Z3355,Z7729,Z3355,Z3355⟩,(R Z4574 u36 36)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R (R Z5061 u78 78) u84 84),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6086,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2697 u84 84),(R Z7032 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3733⟩,⟨⟨(R u15 Z729 15),(R Z5256 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1955,Z6497,Z1955,Z1955⟩,⟨(R u106 Z3008 106),(R Z7439 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4130 u78 78)⟩,⟨⟨(R Z1074 u86 86),(R Z5579 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2238 u108 108),(R Z6724 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3224 u118 118),(R Z7670 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4406 u90 90)⟩,⟨⟨Z1398,(R Z5791 u38 38),Z1398,Z1398⟩,⟨(R u49 Z2515 49),Z6878,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,(R (R Z7780 u104 104) u118 118),Z3467,Z3467⟩,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4648,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1407,(R Z5803 u38 38),Z1407,Z1407⟩,⟨(R u113 Z2527 113),Z6920,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,(R (R Z7801 u104 104) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5069 u78 78) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6100,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z7296,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3759⟩,⟨⟨(R u79 Z744 79),(R (R Z5264 u84 84) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1972 u104 104),Z6518,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3045 127),Z7445,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4142 u78 78)⟩,⟨⟨(R u22 Z1085 22),(R Z5586 u90 90),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6768,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R Z3229 u118 118),(R Z7679 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1494,Z5826,Z1494,Z1494⟩,⟨(R u49 Z2544 49),(R Z6964 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨Z375,(R (R Z5127 u78 78) u96 96),Z375,Z375⟩,⟨(R Z1788 u36 36),Z6292,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2834 127),Z7340,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3813⟩,⟨⟨(R u15 Z766 15),(R (R Z5284 u38 38) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2016,Z6572,Z2016,Z2016⟩,⟨Z3094,(R (R Z7481 u108 108) u118 118),Z3094,Z3094⟩,(R Z4186 u78 78)⟩,⟨⟨Z1181,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1181,Z1181⟩,⟨Z2345,Z6789,Z2345,Z2345⟩,⟨(R u127 Z3261 127),Z7696,(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4492⟩⟩,⟨⟨⟨Z141,(R Z4829 u38 38),Z141,Z141⟩,⟨Z1512,Z5996,Z1512,Z1512⟩,⟨(R u49 Z2606 49),(R Z6987 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3633⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5157 u38 38) u78 78),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1860,(R Z6342 u118 118),Z1860,Z1860⟩,⟨(R (R Z2906 u104 104) u118 118),Z7374,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3868⟩,⟨⟨(R Z940 u17 17),(R (R (R Z5532 u36 36) u90 90) u96 96),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u106 Z2110 106),(R Z6632 u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3138 63),(R Z7590 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4250 u84 84)⟩,⟨⟨(R (R Z1285 u73 73) u90 90),(R (R Z5753 u36 36) u38 38),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨(R u106 Z2391 106),Z6829,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3296 127),(R Z7715 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R Z4540 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4872 u38 38),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6056,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2672 u36 36),(R Z7014 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3689⟩,⟨⟨(R u15 Z634 15),(R (R Z5227 u84 84) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1905,Z6456,Z1905,Z1905⟩,⟨Z2978,Z7425,Z2978,Z2978⟩,(R Z4008 u96 96)⟩,⟨⟨(R Z995 u24 24),(R (R Z5554 u38 38) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2191,Z6700,Z2191,Z2191⟩,⟨Z3197,Z7640,Z3197,Z3197⟩,Z4360⟩,⟨⟨Z1376,(R Z5777 u36 36),Z1376,Z1376⟩,⟨Z2478,(R Z6856 u104 104),Z2478,Z2478⟩,⟨Z3395,(R Z7739 u118 118),Z3395,Z3395⟩,(R Z4588 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5807 u38 38),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2531 113),Z6929,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,(R (R Z7821 u104 104) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5102 u78 78) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6248,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2738 113),(R Z7300 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨(R u79 Z748 79),(R (R Z5269 u36 36) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6528 u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3056 127),Z7452,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4152 u36 36) u78 78)⟩,⟨⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5608 u36 36) u38 38),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2304,(R Z6772 u104 104),Z2304,Z2304⟩,⟨(R u127 Z3249 127),(R Z7683 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4436 u38 38)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4728,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1499,Z5865,Z1499,Z1499⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6973,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3593⟩,⟨⟨(R u88 Z385 88),(R (R (R Z5139 u38 38) u78 78) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1799,Z6310,Z1799,Z1799⟩,⟨(R u127 Z2846 127),(R Z7346 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3831⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5305 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2028 u104 104),Z6588,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3108,(R Z7488 u118 118),Z3108,Z3108⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5715 u36 36) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2352,Z6807,Z2352,Z2352⟩,⟨(R u63 Z3266 63),Z7701,(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4508⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4855 u96 96),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1516,Z6016,Z1516,Z1516⟩,⟨(R u113 Z2622 113),Z6991,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3641⟩,⟨⟨(R u79 Z557 79),(R (R Z5162 u38 38) u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1868 u108 108),Z6408,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2932 49),(R (R Z7381 u104 104) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩,⟨⟨(R Z964 u84 84),(R (R Z5540 u90 90) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2167 106),(R (R Z6646 u104 104) u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3153 127),Z7604,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4322⟩,⟨⟨(R u18 Z1297 18),(R (R Z5758 u36 36) u38 38),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6833,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,Z7722,Z3318,Z3318⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4877,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6068,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2681,(R Z7019 u104 104),Z2681,Z2681⟩,Z3697⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R (R Z5233 u84 84) u90 90),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1912,Z6472,Z1912,Z1912⟩,⟨(R Z2991 u42 42),(R Z7429 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4020⟩,⟨⟨Z1063,(R Z5560 u90 90),Z1063,Z1063⟩,⟨Z2198,Z6715,Z2198,Z2198⟩,⟨Z3209,(R Z7650 u118 118),Z3209,Z3209⟩,(R (R Z4380 u90 90) u96 96)⟩,⟨⟨Z1389,(R Z5782 u36 36),Z1389,Z1389⟩,⟨(R Z2503 u108 108),(R Z6865 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3452,(R (R Z7752 u104 104) u118 118),Z3452,Z3452⟩,(R Z4604 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4698,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1478,(R Z5811 u38 38),Z1478,Z1478⟩,⟨(R u113 Z2535 113),Z6936,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3528,(R (R Z7826 u104 104) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5106 u38 38) u78 78) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6264,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2745 113),(R Z7305 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3769⟩,⟨⟨(R u79 Z752 79),(R (R Z5274 u36 36) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1981,(R Z6544 u104 104),Z1981,Z1981⟩,⟨(R u127 Z3063 127),(R Z7459 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4168 u78 78)⟩,⟨⟨(R Z1153 u24 24),(R Z5621 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,(R Z6777 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z7687 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4774 u36 36) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1503,Z5914,Z1503,Z1503⟩,⟨(R u113 Z2569 113),(R Z6977 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3614⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5148 u36 36) u38 38) u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1812,Z6318,Z1812,Z1812⟩,⟨(R u127 Z2852 127),Z7352,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5312 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2040,Z6600,Z2040,Z2040⟩,⟨Z3119,(R Z7573 u108 108),Z3119,Z3119⟩,(R Z4222 u84 84)⟩,⟨⟨Z1235,(R (R Z5721 u38 38) u96 96),Z1235,Z1235⟩,⟨Z2376,Z6819,Z2376,Z2376⟩,⟨(R u63 Z3271 63),(R Z7705 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4518 u38 38) u96 96)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4863 u36 36),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u22 Z1520 22),Z6028,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2633 113),(R Z6999 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3647⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z5170 u78 78),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1885,Z6428,Z1885,Z1885⟩,⟨(R u113 Z2947 113),(R (R Z7390 u108 108) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩,⟨⟨Z969,(R (R Z5545 u36 36) u90 90),Z969,Z969⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6668 u118 118),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u127 Z3164 127),(R Z7621 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4332 u36 36)⟩,⟨⟨(R Z1311 u10 10),(R Z5763 u36 36),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6837 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R Z7726 u108 108),Z3351,Z3351⟩,(R Z4566 u36 36)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4899,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1629,Z6078,Z1629,Z1629⟩,⟨Z2690,(R Z7028 u108 108),Z2690,Z2690⟩,Z3719⟩,⟨⟨(R Z696 u10 10),(R Z5245 u84 84),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1920,(R Z6488 u118 118),Z1920,Z1920⟩,⟨Z3002,Z7435,Z3002,Z3002⟩,Z4048⟩,⟨⟨(R Z1070 u86 86),(R Z5575 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2235,Z6721,Z2235,Z2235⟩,⟨Z3216,(R Z7665 u118 118),Z3216,Z3216⟩,(R Z4400 u90 90)⟩,⟨⟨Z1394,(R Z5786 u36 36),Z1394,Z1394⟩,⟨(R u49 Z2510 49),(R Z6872 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,(R Z7766 u118 118),Z3460,Z3460⟩,(R Z4612 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1482,(R Z5815 u38 38),Z1482,Z1482⟩,⟨(R u113 Z2540 113),(R Z6941 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3540,(R (R Z7832 u104 104) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z353,(R (R Z5111 u78 78) u90 90),Z353,Z353⟩,⟨(R u106 Z1755 106),Z6280,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2806,Z7333,Z2806,Z2806⟩,Z3797⟩,⟨⟨(R u79 Z757 79),(R (R Z5279 u38 38) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1990,Z6560,Z1990,Z1990⟩,⟨Z3085,(R Z7471 u104 104),Z3085,Z3085⟩,(R Z4176 u78 78)⟩,⟨⟨(R u88 Z1159 88),(R (R Z5653 u36 36) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2341,Z6784,Z2341,Z2341⟩,⟨(R u127 Z3257 127),(R Z7692 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4782 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1508 22),Z5972,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2594,Z6983,Z2594,Z2594⟩,Z3618⟩,⟨⟨(R u1 Z424 1),(R (R Z5153 u36 36) u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1817,Z6328,Z1817,Z1817⟩,⟨(R Z2883 u24 24),Z7359,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3860⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5469 u36 36),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2083,Z6616,Z2083,Z2083⟩,⟨(R Z3123 u108 108),Z7584,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4242 u84 84)⟩,⟨⟨(R Z1261 u17 17),(R Z5730 u96 96),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2382,(R Z6824 u108 108),Z2382,Z2382⟩,⟨(R u127 Z3291 127),(R Z7710 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4867 u36 36),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z6044,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2647,Z7006,Z2647,Z2647⟩,Z3665⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z5222 u84 84) u90 90),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1896 u38 38),(R Z6442 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),Z7396,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3992⟩,⟨⟨Z980,(R (R Z5549 u36 36) u90 90),Z980,Z980⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z6684 u108 108) u118 118),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3177,Z7634,Z3177,Z3177⟩,Z4350⟩,⟨⟨Z1366,(R Z5767 u36 36),Z1366,Z1366⟩,⟨Z2465,(R Z6841 u104 104),Z2465,Z2465⟩,⟨Z3357,(R Z7730 u118 118),Z3357,Z3357⟩,(R Z4576 u36 36)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R Z5062 u78 78) u84 84) u96 96),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6088,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2698 u84 84),(R Z7034 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3735⟩,⟨⟨(R u15 Z732 15),(R Z5257 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1957,Z6500,Z1957,Z1957⟩,⟨(R Z3013 u90 90),Z7440,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4134 u78 78) u90 90)⟩,⟨⟨Z1075,(R Z5581 u90 90),Z1075,Z1075⟩,⟨(R Z2240 u108 108),Z6728,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3225 u118 118),(R (R Z7671 u104 104) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R Z4408 u90 90)⟩,⟨⟨Z1399,(R Z5792 u38 38),Z1399,Z1399⟩,⟨(R u49 Z2518 49),(R Z6879 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R (R Z7789 u108 108) u118 118),Z3488,Z3488⟩,Z4630⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4676,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1409,(R Z5804 u38 38),Z1409,Z1409⟩,⟨(R u113 Z2528 113),Z6921,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,(R (R Z7810 u108 108) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5071 u78 78) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6234,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z7297,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3760⟩,⟨⟨(R u79 Z745 79),(R (R Z5266 u84 84) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6520,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3049 127),(R Z7446 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4144 u78 78)⟩,⟨⟨(R u22 Z1086 22),(R (R Z5598 u36 36) u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2295,Z6769,Z2295,Z2295⟩,⟨(R u63 Z3240 63),(R (R Z7680 u108 108) u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4718,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1495,Z5833,Z1495,Z1495⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6965,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3578⟩,⟨⟨(R Z377 u24 24),(R (R Z5128 u36 36) u78 78),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1789 u36 36),Z6300,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2837 127),(R Z7341 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3823⟩,⟨⟨(R u15 Z767 15),(R Z5288 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2024 u104 104),(R Z6576 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3096,Z7483,Z3096,Z3096⟩,(R Z4188 u78 78)⟩,⟨⟨(R u88 Z1218 88),(R (R Z5709 u36 36) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2347,Z6790,Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7697,(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4498⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4839 u36 36),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1513,(R Z6002 u104 104),Z1513,Z1513⟩,⟨(R u49 Z2608 49),Z6988,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3635⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5159 u38 38) u78 78),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6344 u118 118),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2912,(R Z7375 u118 118),Z2912,Z2912⟩,Z3873⟩,⟨⟨(R Z941 u17 17),(R (R (R Z5533 u38 38) u90 90) u96 96),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u106 Z2112 106),(R (R Z6636 u104 104) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3140 63),Z7591,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4252 u84 84)⟩,⟨⟨(R (R Z1286 u73 73) u90 90),(R (R Z5755 u36 36) u38 38),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨(R Z2398 u78 78),Z6830,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u127 Z3298 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4873 u38 38),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6058,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2673 u36 36),(R Z7016 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3690⟩,⟨⟨(R u79 Z658 79),(R (R Z5229 u84 84) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1906,Z6460,Z1906,Z1906⟩,⟨(R Z2986 u42 42),Z7426,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4012 u36 36)⟩,⟨⟨Z1023,(R (R Z5555 u38 38) u90 90),Z1023,Z1023⟩,⟨Z2192,(R Z6704 u118 118),Z2192,Z2192⟩,⟨Z3200,(R Z7641 u118 118),Z3200,Z3200⟩,Z4366⟩,⟨⟨Z1381,(R Z5778 u36 36),Z1381,Z1381⟩,⟨Z2479,Z6860,Z2479,Z2479⟩,⟨Z3397,(R Z7746 u118 118),Z3397,Z3397⟩,(R Z4590 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4692,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1447,(R Z5808 u38 38),Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z6930 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3510,(R (R Z7823 u104 104) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5103 u78 78) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6252,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2739 113),(R Z7302 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3764⟩,⟨⟨(R u79 Z749 79),(R (R Z5271 u36 36) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,Z6532,Z1977,Z1977⟩,⟨(R u127 Z3057 127),Z7453,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4154 u38 38) u78 78)⟩,⟨⟨(R u22 Z1096 22),(R Z5613 u36 36),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2312,(R Z6774 u108 108),Z2312,Z2312⟩,⟨(R u127 Z3250 127),Z7684,(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4732,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1500,Z5868,Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z6974,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3594⟩,⟨⟨Z390,(R (R Z5144 u78 78) u96 96),Z390,Z390⟩,⟨Z1800,Z6312,Z1800,Z1800⟩,⟨(R u127 Z2847 127),Z7349,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩,⟨⟨(R u79 Z793 79),(R Z5307 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,Z6592,Z2029,Z2029⟩,⟨Z3112,Z7567,Z3112,Z3112⟩,(R (R Z4214 u36 36) u84 84)⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5716 u36 36) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2358,(R Z6811 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3267 63),Z7702,(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4510⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4857 u96 96),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u22 Z1517 22),Z6020,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2623 113),Z6992,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3642⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z5163 u38 38) u78 78),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6412,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2940 113),(R Z7382 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩,⟨⟨(R Z965 u84 84),(R (R Z5541 u90 90) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2168 106),(R Z6656 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3154 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4326 u96 96)⟩,⟨⟨(R u18 Z1299 18),(R (R Z5759 u36 36) u38 38),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6834 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,(R Z7723 u108 108),Z3320,Z3320⟩,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6070,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,(R (R Z7020 u104 104) u118 118),Z2684,Z2684⟩,Z3701⟩,⟨⟨(R Z692 u10 10),(R (R Z5236 u84 84) u96 96),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1913,(R Z6474 u108 108),Z1913,Z1913⟩,⟨Z2992,Z7430,Z2992,Z2992⟩,Z4028⟩,⟨⟨Z1064,(R Z5564 u90 90),Z1064,Z1064⟩,⟨Z2199,Z6716,Z2199,Z2199⟩,⟨Z3210,Z7657,Z3210,Z3210⟩,(R (R Z4384 u36 36) u90 90)⟩,⟨⟨Z1390,(R Z5783 u36 36),Z1390,Z1390⟩,⟨(R Z2504 u104 104),(R Z6866 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3455,(R Z7753 u104 104),Z3455,Z3455⟩,(R Z4606 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4700,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1479,(R Z5812 u38 38),Z1479,Z1479⟩,⟨(R u113 Z2536 113),Z6937,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,(R Z7827 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5107 u78 78) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u106 Z1749 106),(R Z6268 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2750 u118 118),Z7320,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3771⟩,⟨⟨(R u79 Z753 79),(R (R Z5275 u36 36) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1983,Z6548,Z1983,Z1983⟩,⟨Z3068,Z7460,Z3068,Z3068⟩,(R Z4170 u78 78)⟩,⟨⟨(R Z1154 u24 24),(R Z5623 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2329,Z6781,Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z7688,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4456⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4775 u38 38) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1504,Z5956,Z1504,Z1504⟩,⟨(R u113 Z2570 113),Z6979,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3615⟩,⟨⟨(R Z401 u104 104),(R (R Z5149 u36 36) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1813,Z6320,Z1813,Z1813⟩,⟨Z2859,Z7353,Z2859,Z2859⟩,Z3849⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z5429 u90 90),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z2050,(R Z6604 u104 104),Z2050,Z2050⟩,⟨(R Z3120 u108 108),Z7577,(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4234 u84 84)⟩,⟨⟨Z1236,(R (R Z5722 u38 38) u96 96),Z1236,Z1236⟩,⟨Z2377,Z6820,Z2377,Z2377⟩,⟨(R u63 Z3272 63),Z7706,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z4520 u38 38) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4864 u36 36),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),Z6038,(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2634 113),Z7001,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3651⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z5212 u36 36) u84 84),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R Z1892 u38 38),(R Z6432 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2952 113),Z7392,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u18 Z972 18),(R (R Z5546 u36 36) u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6672,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u127 Z3165 127),Z7622,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4334 u38 38)⟩,⟨⟨Z1341,(R Z5764 u36 36),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6838,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,Z7727,Z3352,Z3352⟩,(R Z4568 u36 36)⟩⟩,⟨⟨⟨Z277,Z4901,Z277,Z277⟩,⟨(R Z1630 u24 24),Z6080,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2695 u84 84),(R (R Z7029 u108 108) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3729⟩,⟨⟨(R Z697 u10 10),(R (R Z5247 u84 84) u96 96),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1922,Z6492,Z1922,Z1922⟩,⟨(R u106 Z3003 106),Z7436,(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R (R Z4122 u78 78) u84 84)⟩,⟨⟨(R Z1071 u86 86),(R Z5576 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2236 u108 108),Z6722,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3219,(R (R Z7668 u104 104) u108 108),Z3219,Z3219⟩,(R Z4402 u90 90)⟩,⟨⟨Z1395,(R Z5787 u36 36),Z1395,Z1395⟩,⟨(R u49 Z2511 49),(R Z6875 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,(R Z7768 u118 118),Z3462,Z3462⟩,(R Z4616 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4710,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1483,(R Z5816 u38 38),Z1483,Z1483⟩,⟨Z2541,Z6943,Z2541,Z2541⟩,⟨Z3553,(R (R Z7846 u108 108) u118 118),Z3553,Z3553⟩⟩,⟨⟨Z357,(R (R Z5112 u78 78) u90 90),Z357,Z357⟩,⟨(R Z1761 u66 66),Z6284,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u63 Z2814 63),Z7334,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3799⟩,⟨⟨(R u15 Z760 15),(R (R Z5281 u38 38) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2001,(R Z6562 u118 118),Z2001,Z2001⟩,⟨Z3086,(R (R Z7472 u104 104) u118 118),Z3086,Z3086⟩,(R Z4178 u78 78)⟩,⟨⟨(R u88 Z1161 88),(R Z5662 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2342,Z6785,Z2342,Z2342⟩,⟨(R u127 Z3258 127),Z7693,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4816 u36 36) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1509 22),Z5980,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2596 49),Z6984,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3619⟩,⟨⟨(R u1 Z426 1),(R (R Z5154 u36 36) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1847,(R Z6332 u108 108),Z1847,Z1847⟩,⟨(R Z2884 u24 24),(R Z7360 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3861⟩,⟨⟨Z917,(R (R Z5510 u90 90) u96 96),Z917,Z917⟩,⟨(R Z2104 u42 42),Z6620,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,Z7585,Z3124,Z3124⟩,(R Z4244 u84 84)⟩,⟨⟨Z1274,(R Z5745 u96 96),Z1274,Z1274⟩,⟨(R u106 Z2385 106),Z6826,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3292 127),(R Z7712 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4868 u38 38),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z6050,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2665,(R Z7007 u118 118),Z2665,Z2665⟩,Z3680⟩,⟨⟨Z618,(R (R (R Z5224 u84 84) u90 90) u96 96),Z618,Z618⟩,⟨Z1899,(R Z6444 u118 118),Z1899,Z1899⟩,⟨(R u113 Z2958 113),Z7413,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3996 u90 90)⟩,⟨⟨(R u18 Z984 18),(R (R Z5550 u36 36) u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6688 u108 108),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3194,Z7635,Z3194,Z3194⟩,Z4354⟩,⟨⟨Z1369,(R Z5774 u36 36),Z1369,Z1369⟩,⟨Z2466,(R Z6846 u118 118),Z2466,Z2466⟩,⟨Z3359,Z7731,Z3359,Z3359⟩,(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R (R (R Z5063 u36 36) u78 78) u84 84),(R (R (R Z298 u66 66) u78 78) u86 86),(R (R (R Z298 u66 66) u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6092,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2699 u84 84),Z7035,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3739⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1959,(R Z6508 u104 104),Z1959,Z1959⟩,⟨(R u63 Z3024 63),Z7441,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4136 u78 78) u90 90)⟩,⟨⟨(R u22 (R u18 Z1081 18) 22),(R Z5582 u90 90),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2241,(R Z6729 u118 118),Z2241,Z2241⟩,⟨Z3226,(R Z7672 u104 104),Z3226,Z3226⟩,(R Z4414 u90 90)⟩,⟨⟨Z1401,(R Z5793 u38 38),Z1401,Z1401⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6881 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3489,(R Z7792 u118 118),Z3489,Z3489⟩,Z4636⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26247 ok26247)
