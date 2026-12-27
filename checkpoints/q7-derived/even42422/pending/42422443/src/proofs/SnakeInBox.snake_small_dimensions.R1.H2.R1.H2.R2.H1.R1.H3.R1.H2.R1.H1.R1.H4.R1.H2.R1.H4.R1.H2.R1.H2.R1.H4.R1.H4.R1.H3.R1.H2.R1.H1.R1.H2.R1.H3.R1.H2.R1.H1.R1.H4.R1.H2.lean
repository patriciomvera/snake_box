import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s26843 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293515) (lf 8707854095871248138296) (lf 155653)) (node (lf 56627600613383) (lf 8043708236831480463376) (lf 56627600613383) (lf 56627600613383)) (node (lf 663621) (lf 738665112055087112) (lf 663621) (lf 663621)) (node (lf 8389501035) (lf 6789068428839538032652) (lf 8389501035) (lf 8389501035))) (node (node (lf 756683911430455428) (lf 138549404860483) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288686605) (lf 1080980466318344216) (lf 3288686605) (lf 3288686605)) (node (lf 7583965261) (lf 891802892548751396) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250681428) (lf 8117477196528920117260) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 936836693155217544) (lf 837761900606865448) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 2007219) (lf 963862685006004264) (lf 2007219) (lf 2007219)) (node (lf 135254360244374) (lf 945860937456959544) (lf 135254360244374) (lf 135254360244374)) (node (lf 14020088513050675347548) (lf 936838887815643172) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506572230805) (lf 981901280086278228) (lf 121506572230805) (lf 121506572230805)) (node (lf 1532061) (lf 954868679756578880) (lf 1532061) (lf 1532061)) (node (lf 942183) (lf 6272631650169745866760) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 1098971775352242218) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1062957271447568452) (lf 1335443)) (node (lf 8486322024707295297670) (lf 954848888546885656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 74773770788872) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 6272640659568023879692) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946263563) (lf 954870333050617872) (lf 1946263563) (lf 1946263563)) (node (lf 91277957943850287122137102) (lf 8855193845887406506012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361361107) (lf 860285396503117862) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549845) (lf 6789149498030877360148) (lf 16980549845) (lf 16980549845))) (node (node (lf 7748434236364146507923) (lf 981880387217866798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 8855419032465845207080) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825607806998102042) (lf 909835982755938374) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1056863) (lf 7674728330355460833316) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 819734300642705424) (lf 778267) (lf 778267)) (node (lf 11806208975238511067168) (lf 8855419045659984740416) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990819) (lf 8707610875103090622472) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 936856480001851440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3441009) (lf 9003074072938827055186) (lf 11074084997)) (node (lf 57728185999397) (lf 95662612267032) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132727140421) (lf 76972794044428) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454063665) (lf 882782497342357516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154239499) (lf 105564055535640) (lf 3154239499) (lf 3154239499)) (node (lf 35737416622097) (lf 963856087936237596) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852499029) (lf 1098983323848310826) (lf 7852499029) (lf 7852499029)) (node (lf 8121131113) (lf 7748515297854340235284) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838921751) (lf 954870335869190202) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 8043645202929371578414) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 115461539561554) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 801731996492890150) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 6862945479326081286160) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 1080981565829988428) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 74773770403848) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 1062963868517138480) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 101166412497032) (lf 1080969471201902616) (lf 101166412497032) (lf 101166412497032)) (node (lf 114912858300615) (lf 936830092729516052) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 8117396131735627300876) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907356971112272592904) (lf 783715955829489692) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 63225878470707) (lf 7600878305864728363048) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470204565) (lf 134153237332016) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255135803) (lf 6789149506826970382372) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 113260637044812) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297257) (lf 7084387493895012302902) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353237) (lf 7305541231908302716936) (lf 16980353237) (lf 16980353237)) (node (lf 2105537) (lf 1098971775351783466) (lf 2105537) (lf 2105537))) (node (node (lf 1351843) (lf 7084369458605781860368) (lf 1351843) (lf 1351843)) (node (lf 127008023109831) (lf 8855401042256591503444) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161833) (lf 7748524298456525225992) (lf 7584161833) (lf 7584161833)) (node (lf 3350935) (lf 7453376416366379712562) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 891820485338775620) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 8855391997673941401616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565257) (lf 74773166424072) (lf 565257) (lf 565257)) (node (lf 7584194637) (lf 8707529812508821061644) (lf 7584194637) (lf 7584194637))) (node (node (lf 2885787659) (lf 878287698908119056) (lf 2885787659) (lf 2885787659)) (node (lf 7315218445) (lf 1080981565829988376) (lf 7315218445) (lf 7315218445)) (node (lf 16174948559) (lf 945860936114782244) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028083) (lf 936825695286984716) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 1080956280485314600) (lf 3422724115) (lf 3422724115)) (node (lf 2007225) (lf 7822347321140702724136) (lf 2007225) (lf 2007225)) (node (lf 712729) (lf 101162049855544) (lf 712729) (lf 712729)) (node (lf 139105067180253) (lf 1062939679261065252) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805813389) (lf 1080981571400237142) (lf 10805813389) (lf 10805813389)) (node (lf 2072769) (lf 1116998268757835840) (lf 2072769) (lf 2072769)) (node (lf 1925349) (lf 7231862342004387381256) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 97863514603568) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3277149) (lf 936857581124190278) (lf 872488965)) (node (lf 22542605918217) (lf 819747494782369816) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 860277698176778252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 6567806579146423091212) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946263557) (lf 1080953530431176720) (lf 1946263557) (lf 1946263557)) (node (lf 131403384938639) (lf 783712102170083356) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206032956583854226) (lf 1062954526560845862) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 891794094777827348) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046451145187346) (lf 1135002774548742190) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 101717107957927) (lf 9298239969427482083368) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 1062958370959122502) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 8707755005684329529380) (lf 974959) (lf 974959))) (node (node (lf 1319067) (lf 954842291477086224) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268019740704) (lf 9298276011418640646208) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852597349) (lf 7231889363602151653384) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 1098986069003108400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 864791188308672536) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132727140365) (lf 860277698713649172) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225898279995991998988336) (lf 945832893065068556) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301985295) (lf 113262784528408) (lf 5301985295) (lf 5301985295)) (node (lf 3288670225) (lf 1134992876326453276) (lf 3288670225) (lf 3288670225)) (node (lf 7852433429) (lf 107758515421232) (lf 7852433429) (lf 7852433429)) (node (lf 113643749955258445950943288) (lf 9002893894868871446548) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 105564055633984) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136281) (lf 963865983540887598) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556749) (lf 1098993770618060882) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067521) (lf 91266444820518) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 8043537100045640073232) (lf 4362346513) (lf 4362346513)) (node (lf 125908377182341) (lf 1117012562409111628) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 8707664918298619166728) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 120953259130928) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 3959775243) (lf 116553870311448) (lf 3959775243) (lf 3959775243)) (node (lf 1071971074416656582) (lf 81370840555540) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846332147) (lf 7305793435686459179020) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849055752) (lf 89620667269148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12282388627) (lf 9150404808059149271080) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 882803389875388466) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980598971) (lf 6789167521225479897124) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 117660831105100) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184553) (lf 8855301946572114755638) (lf 136902151184553) (lf 136902151184553)) (node (lf 778331) (lf 8707493781512778776584) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 828755796904312874) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 864770298393133072) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 9298239993616737894484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 8707773004689676255240) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 9003074055346641010738) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 8707773037675025088580) (lf 1597573)) (node (lf 100616656707719) (lf 8855419019271705673744) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047094281) (lf 891817738707189768) (lf 7047094281) (lf 7047094281)) (node (lf 1135039063399416036) (lf 6789140486433576091660) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 819744752043212816) (lf 11476770955) (lf 11476770955)) (node (lf 7315169293) (lf 1117024657037197336) (lf 7315169293) (lf 7315169293)) (node (lf 131955422773392) (lf 105014367158308) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662549) (lf 1098955282677825548) (lf 16443662549) (lf 16443662549))) (node (node (lf 10403094675) (lf 837765199141748782) (lf 10403094675) (lf 10403094675)) (node (lf 2007189) (lf 8043735271623384268840) (lf 2007189) (lf 2007189)) (node (lf 8120868889) (lf 909834883244310596) (lf 8120868889) (lf 8120868889)) (node (lf 17249050861) (lf 7231952429390097743908) (lf 17249050861) (lf 17249050861))) (node (node (lf 14832345237) (lf 1117012567442522202) (lf 14832345237) (lf 14832345237)) (node (lf 516155) (lf 8855365002464456196160) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 8117306057544056471560) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 909828284765110320) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 9003074066341757288518) (lf 1409392645)) (node (lf 57727649128487) (lf 954855485616750616) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162635) (lf 76972189679628) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911055) (lf 7453250294686092181516) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 1134996725959720976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 819740899189112860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933445) (lf 801734198536060970) (lf 5704933445) (lf 5704933445)) (node (lf 16712130743) (lf 1062930883168043028) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 954870335600754742) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 9150404811357684154414) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241098) (lf 111057654505546) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105595) (lf 990882084955062308) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 6198808649475800924176) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 1080977167783411788) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 8707628889501600137224) (lf 7315693637) (lf 7315693637)) (node (lf 3424553) (lf 1062958370958917680) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3342709) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 1116992771199516696) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 105013292957716) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347153) (lf 1098955282677366796) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892722831) (lf 119859854393368) (lf 13892722831) (lf 13892722831)) (node (lf 7583703057) (lf 7084333443002902364200) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 114362027737136) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 8707809040083765051412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31338296188949) (lf 954870336271843392) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524279021593) (lf 7896161322331974303790) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492372788973043788) (lf 134153237332072) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 17249050873) (lf 945847188192903206) (lf 17249050873) (lf 17249050873))) (node (node (lf 12953329809) (lf 6862972500923845558288) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276495052932) (lf 8043735292514105196622) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 134148204068912) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1677860873) (lf 3408255) (lf 1677860873) (lf 1677860873)) (node (lf 129205167055019) (lf 136347495530520) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071970524325265550) (lf 860278799299035172) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880243) (lf 882782499758440460) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 963877533110681628) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619585683) (lf 7822284270745919422504) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839151175) (lf 990889780932476978) (lf 5839151175) (lf 5839151175)) (node (lf 16846250171) (lf 765702103586127908) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 138551552344140) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957843482) (lf 1116992771199696950) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832771233) (lf 666607514862911496) (lf 14832771233) (lf 14832771233)) (node (lf 3318163) (lf 882798992432857130) (lf 3318163) (lf 3318163))) (node (node (lf 11342749829) (lf 8043645186436697161744) (lf 11342749829) (lf 11342749829)) (node (lf 7047012421) (lf 9150666042126304673878) (lf 7047012421) (lf 7047012421)) (node (lf 15906726091) (lf 8707854069482969071624) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 8117450199120411656248) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3293529) (lf 9002956971651933814852) (lf 1597575)) (node (lf 6715398561535624495238) (lf 756690501989793816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50032947060747) (lf 945860934235734024) (lf 50032947060747) (lf 50032947060747)) (node (lf 138554371817700) (lf 7674584201973245181964) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624369291) (lf 878307490117713936) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 756690504405811228) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 1098983323445657636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114405) (lf 6789140490831622602772) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 927837191689322542) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 8043744278822639026216) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 107759119622212) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980484317) (lf 8707691955289546227748) (lf 16980484317) (lf 16980484317))) (node (node (lf 270351) (lf 1135043458626453624) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 9150539929242110165056) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 6272640657369000624136) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 1062950674377408560) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 1062960569982451786) (lf 4630683653)) (node (lf 31339370061861) (lf 1116985074618007576) (lf 31339370061861) (lf 31339370061861)) (node (lf 42336231399437) (lf 882782499154460684) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 8707628891700623392780) (lf 1974385) (lf 1974385))) (node (node (lf 85771370446980) (lf 95668450738200) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583703087) (lf 8855301932278463594524) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158341) (lf 891817740988891178) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 7748434233061047418900) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 864793393975787578) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 864786791067549742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 990906273606893648) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056439) (lf 765703199339659302) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 8855139796094808195088) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 1080980466318344268) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 882780298319101960) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 1062960569982206000) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 101166412513444) (lf 105558217064472) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535523139655) (lf 882810540257738772) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663525072) (lf 8707664920497642422284) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 13892968591) (lf 138549404860440) (lf 13892968591) (lf 13892968591)) (node (lf 62126769446929) (lf 9150368779262130241576) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470319301) (lf 12818645040) (lf 134704470319301) (lf 134704470319301)) (node (lf 140754200461496) (lf 1098959680724336660) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3825410057) (lf 1080971125838446656) (lf 3825410057) (lf 3825410057)) (node (lf 12416639145) (lf 9298113871936450363438) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 6272523563778688778248) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 882798990016774186) (lf 2105593) (lf 2105593))) (node (node (lf 303139) (lf 7822203192758487072784) (lf 303139) (lf 303139)) (node (lf 6912925767) (lf 8855419053356566134862) (lf 6912925767) (lf 6912925767)) (node (lf 1108016365720617126) (lf 882780300735184904) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359035) (lf 7305793456577180106802) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454791) (lf 95668450910254) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053937981793255562) (lf 1080977167783411736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523155985) (lf 860288694903832612) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 891789699013197836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 1116999920441557020) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416606357) (lf 9150449844055423057960) (lf 12416606357) (lf 12416606357)) (node (lf 135804116066455) (lf 882806688410271800) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419804) (lf 828752495148138532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164982626875817996) (lf 1080977173353726030) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9224227823600260169882) (lf 8855301948771138011194) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752254009504) (lf 666607518621007880) (lf 140752254009504) (lf 140752254009504)) (node (lf 3375377) (lf 9002902914162754109482) (lf 3375377) (lf 3375377))) (node (node (lf 30239724216359) (lf 954842291477512208) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436399625) (lf 860264503768612872) (lf 5436399625) (lf 5436399625)) (node (lf 16846250187) (lf 9003074032256896827400) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 891813888269008952) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 1062950674377801784) (lf 286725)) (node (lf 56628540137479) (lf 8855364976076177129488) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047094341) (lf 860278797419986952) (lf 7047094341) (lf 7047094341)) (node (lf 7584194661) (lf 7231790286609372577804) (lf 7584194661) (lf 7584194661))) (node (node (lf 92368171745412) (lf 89619861536784) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315267627) (lf 1117009263874179096) (lf 7315267627) (lf 7315267627)) (node (lf 5436448785) (lf 909832139095752740) (lf 5436448785) (lf 5436448785)) (node (lf 13724918087124272316500) (lf 909804097522712588) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 864783498371137576) (lf 1204243) (lf 1204243)) (node (lf 16443138213) (lf 1080956277062467624) (lf 16443138213) (lf 16443138213)) (node (lf 1108003719927611542) (lf 990896933730746424) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020102025498824900700) (lf 945846087204601892) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537361549) (lf 1080980471888609364) (lf 10537361549) (lf 10537361549)) (node (lf 2072763) (lf 963875879145537600) (lf 2072763) (lf 2072763)) (node (lf 942187) (lf 738665108900970504) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 828760191729549360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3539291) (lf 9003074065242245660740) (lf 1597587)) (node (lf 1384489) (lf 963856087935844376) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 1062924286098661384) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 747674507178983436) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946296333) (lf 963859940119330832) (lf 1946296333) (lf 1946296333)) (node (lf 96218744414351) (lf 9150341751067296202780) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 860288695038050342) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 8117333085738890510356) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 1080959579020197934) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9150566937645734903848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 990900776048754758) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 882795693897973796) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 864770297587499024) (lf 188431) (lf 188431)) (node (lf 11806492703664705568816) (lf 9150566950839874437184) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8929278100447367282850) (lf 765686706665242632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 990899676335603760) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 1062970465587101788) (lf 13221568645)) (node (lf 57727112224777) (lf 954858784151683096) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1062926485121654796) (lf 59928820162629) (lf 59928820162629)) (node (lf 111225898279995991999184976) (lf 891789696731316236) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723147) (lf 107215269134360) (lf 5301723147) (lf 5301723147)) (node (lf 62126769446959) (lf 981870486714155036) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820693) (lf 105015306240048) (lf 6241820693) (lf 6241820693)) (node (lf 66528306077753) (lf 8117450179329202356244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 981886984287633466) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 8855301942174068244526) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 115455701016658) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058960071049406) (lf 828753594659766310) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 4362346525) (lf 7084306408210998558736) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 1117010363385823308) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1062924286098276360) (lf 16443547813) (lf 16443547813)) (node (lf 3522863) (lf 1098992666072973360) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 1116998268757737496) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 990896931314827284) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 828739304229896204) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429028706310520840) (lf 837759151358033948) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11289920813158002606098) (lf 7822239234749645635624) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364932) (lf 134148203995184) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980599027) (lf 747687705076613156) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 116553870311459) (lf 10537361555) (lf 10537361555)) (node (lf 12953526441) (lf 7822257256844736544822) (lf 12953526441) (lf 12953526441)) (node (lf 14832803997) (lf 7453115184498247565320) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 6789203553321033809962) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 8855256889685120040976) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 9150548947436481200212) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032745) (lf 891787499989942280) (lf 8121032745) (lf 8121032745)) (node (lf 3375425) (lf 7748524321546269409330) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 8707755023276515573828) (lf 1138821)) (node (lf 100617059377319) (lf 9150539902853831098384) (lf 100617059377319) (lf 100617059377319)) (node (lf 7046995977) (lf 860288693024784392) (lf 7046995977) (lf 7046995977)) (node (lf 8389501005) (lf 9002677717688710758412) (lf 8389501005) (lf 8389501005))) (node (node (lf 5033271307) (lf 756694357259911184) (lf 5033271307) (lf 5033271307)) (node (lf 3288637453) (lf 1117010363385823256) (lf 3288637453) (lf 3288637453)) (node (lf 14027448465) (lf 945846088077295652) (lf 14027448465) (lf 14027448465)) (node (lf 16712114419) (lf 8707800028486463782924) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 1080971124227833896) (lf 5570207763) (lf 5570207763)) (node (lf 16443187365) (lf 8043708250025619996712) (lf 16443187365) (lf 16443187365)) (node (lf 8120885273) (lf 1062954527768805432) (lf 8120885273) (lf 8120885273)) (node (lf 16980599021) (lf 1098968476816900132) (lf 16980599021) (lf 16980599021))) (node (node (lf 121506840682637) (lf 1117010368419266646) (lf 121506840682637) (lf 121506840682637)) (node (lf 2072733) (lf 1135012667535753280) (lf 2072733) (lf 2072733)) (node (lf 1990885) (lf 7305649318299359805448) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 1062947375842476080) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3293533) (lf 945864780378947654) (lf 1409359877)) (node (lf 57727112241189) (lf 864783491727163416) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 860278797688422412) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 6789167508031340363788) (lf 16175194287) (lf 16175194287))) (node (node (lf 5167620109) (lf 1080971122617221136) (lf 5167620109) (lf 5167620109)) (node (lf 855780147877691534) (lf 7822203199355556839452) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 1098983323579875366) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 936830091722620948) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981044251920580612) (lf 837769597188259894) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 9298275998224501112872) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 936859779543466058) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 936838889426518052) (lf 974943) (lf 974943))) (node (node (lf 1319063) (lf 981863889643962384) (lf 1319063) (lf 1319063)) (node (lf 12953526433) (lf 954876376337989708) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 7305676339897124077576) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 936857579513495600) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 100060658843672) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 738671709124853780) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225898279995991730552880) (lf 990868890009862156) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9731956875) (lf 116561319460888) (lf 9731956875) (lf 9731956875)) (node (lf 7583703081) (lf 8855392004271011168284) (lf 7583703081) (lf 7583703081)) (node (lf 64327672045637) (lf 108864469516336) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 891794097059708948) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 107215269232704) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 1080959575597350958) (lf 35737953443865) (lf 35737953443865)) (node (lf 51132995575837) (lf 120953259155548) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034801) (lf 1062940778772693030) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813393) (lf 8855193839290336739344) (lf 10805813393) (lf 10805813393)) (node (lf 125358554259650) (lf 1135026961187029068) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274535) (lf 9002812823478508863496) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 1062970465587003440) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 7181131819) (lf 117653516156952) (lf 7181131819) (lf 7181131819)) (node (lf 936862535504150670) (lf 1062954525352886292) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662547) (lf 7453367388276404027404) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 927831143905607708) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 8855274917277769089064) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 909832140035276850) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315739) (lf 7231889378995314442276) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 131952334995532) (lf 12550627475) (lf 12550627475)) (node (lf 1116998273120780456) (lf 9150449851752004452406) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 9002641686692668473352) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 8707691958588081111082) (lf 3260675) (lf 3260675))) (node (node (lf 2751766533) (lf 7600923328666862616592) (lf 2751766533) (lf 2751766533)) (node (lf 8486466157489704943750) (lf 9298276022413756923988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 9002920909869565952008) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 7305793459875714990136) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 936856481612562500) (lf 1138823)) (node (lf 127005875314855) (lf 9150566924451595370512) (lf 127005875314855) (lf 127005875314855)) (node (lf 860169) (lf 891787499385962504) (lf 860169) (lf 860169)) (node (lf 1135039063399416036) (lf 7231862344203410636812) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 878301992559493136) (lf 13624254603) (lf 13624254603)) (node (lf 1351139265060618252) (lf 1135039055815114776) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1728595) (lf 90166933577764) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 9003074034455920082956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 16443023509) (lf 8855392010868080934952) (lf 16443023509) (lf 16443023509)) (node (lf 991257) (lf 936856481008582724) (lf 991257) (lf 991257)) (node (lf 139104664527069) (lf 7305739405685070168100) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832345229) (lf 1135026963804553306) (lf 14832345229) (lf 14832345229)) (node (lf 516151) (lf 9150512907644345892928) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 738665112659066888) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 936849882931986480) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 8707800062571324244042) (lf 2483134469)) (node (lf 31338833174537) (lf 963862685005709336) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921869) (lf 860285394758287372) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 7674611223571009454092) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 1135014318145765392) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719401) (lf 9150404801462079504412) (lf 3288719401) (lf 3288719401)) (node (lf 7852433491) (lf 860288695306485802) (lf 7852433491) (lf 7852433491)) (node (lf 16577880279) (lf 1098959680723877908) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 1080971125167358006) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 7084387489496965791790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 1062960575552520266) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105591) (lf 1062939679261524004) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 6420169578360718196752) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 1117005965339246668) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 9002776794681489833992) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 936859778536783920) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 864793387331960856) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468941) (lf 81370236190740) (lf 59929625468941) (lf 59929625468941)) (node (lf 140753663541484) (lf 7231925394598193938444) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 131952334995480) (lf 11745222795) (lf 11745222795)) (node (lf 35737416572945) (lf 783718699239850024) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330785989) (lf 114355585286192) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315284664) (lf 9002956945263654748180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 963877535526600768) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511308765289750265880) (lf 8043735274921919152174) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12839352759550854397980) (lf 134148204068959) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17249050865) (lf 1062940778773151782) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319057) (lf 7084333429808762830864) (lf 1319057) (lf 1319057)) (node (lf 1026937276495052932) (lf 8855392031758801862734) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 7305793433487435923464) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 1099008059235991600) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2751602697) (lf 3473791) (lf 2751602697) (lf 2751602697)) (node (lf 129204361715851) (lf 138546787221528) (lf 129204361715851) (lf 129204361715851)) (node (lf 1712209) (lf 860280998322323492) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 8707745985290935238668) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697043081) (lf 981874339434151964) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213598867) (lf 7896071247040891846696) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164807) (lf 105015306682418) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 8707628904894762926116) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 12550824107) (lf 8855392018564662329398) (lf 12550824107) (lf 12550824107)) (node (lf 17181671632) (lf 6567707497755597504520) (lf 17181671632) (lf 17181671632)) (node (lf 3326211) (lf 9002893906963499352106) (lf 3326211) (lf 3326211))) (node (node (lf 15369314469) (lf 8855301925681393827856) (lf 15369314469) (lf 15369314469)) (node (lf 4765294601) (lf 9298276023513268551766) (lf 4765294601) (lf 4765294601)) (node (lf 15906726059) (lf 9003001974662858768392) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 882806689014251576) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 990899677141106756) (lf 1204363)) (node (lf 8486322024707362447522) (lf 819740897712504856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385855918146) (lf 945830694914506760) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 138554573168868) (lf 738667311682322444) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624500363) (lf 89619861962768) (lf 13624500363) (lf 13624500363)) (node (lf 91276186993368266130636814) (lf 7822176177757792567324) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 120410953392339) (lf 860280998456541222) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114389) (lf 738671709728833556) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013756563) (lf 954858789453594670) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796951) (lf 8855401018067335692328) (lf 31339772796951) (lf 31339772796951)) (node (lf 104575551798932480008470554) (lf 1062957277017636932) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345131228) (lf 9002839860469435924516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778273) (lf 702640708586242064) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 8043744292016778559552) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 747672308155727880) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 1098979471933243440) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 8707854109065387671632) (lf 4630814725)) (node (lf 26940786647049) (lf 1134999473395925016) (lf 26940786647049) (lf 26940786647049)) (node (lf 59929625469003) (lf 891817738975625228) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722695761) (lf 9002776796880513089548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85771571798148) (lf 107214061027352) (lf 85771571798148) (lf 85771571798148)) (node (lf 35737416622121) (lf 9150449837458353291292) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 936842187357421610) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 8707691946493453205524) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 878307492936286266) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7600923345159537033262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 114356189388880) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 6567806593440074252326) (lf 2056431) (lf 2056431))) (node (node (lf 855771900466610318) (lf 9150287701274697891856) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1614019) (lf 1117009263874179148) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 891787497708060680) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 945870276460675120) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 92919873962120) (lf 927847081589604376) (lf 92919873962120) (lf 92919873962120)) (node (lf 100948774286038799349235726) (lf 882786897200971796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 7231952416195958210572) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 138551552344088) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 9297942731852075089960) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 117112149942421) (lf 6980100144) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 9003074038853966594068) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 1116999922857476160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711622839) (lf 8855419035764380090414) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 630578717843881992) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 936842186350526506) (lf 17249018049) (lf 17249018049))) (node (node (lf 319523) (lf 8043564121643404345360) (lf 319523) (lf 319523)) (node (lf 5839052807) (lf 9150566958536455831630) (lf 5839052807) (lf 5839052807)) (node (lf 66527500754985) (lf 8707745983091911983112) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391803) (lf 7453367409167124955186) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454789) (lf 102265520676922) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053944578863022218) (lf 1117005965339246616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965263) (lf 882810541331480612) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 8707754992490189996044) (lf 2007157) (lf 2007157))) (node (node (lf 936828446616682632) (lf 1134996726765027356) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443187379) (lf 9298023796645367906344) (lf 16443187379) (lf 16443187379)) (node (lf 135254360342726) (lf 909832140437930040) (lf 135254360342726) (lf 135254360342726)) (node (lf 14020102025499227619436) (lf 882795691481890852) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164980977407000588) (lf 1117005970372755534) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581243) (lf 9150449853951027707962) (lf 1581243) (lf 1581243)) (node (lf 17181573280) (lf 8707529810309797806088) (lf 17181573280) (lf 17181573280)) (node (lf 3408145) (lf 936842187961401386) (lf 3408145) (lf 3408145))) (node (node (lf 56628003282983) (lf 981863889644388368) (lf 56628003282983) (lf 56628003282983)) (node (lf 860231) (lf 860268901815189512) (lf 860231) (lf 860231)) (node (lf 16846250155) (lf 6051198665889813790732) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 8707773031077955321912) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 9003074058645175894072) (lf 155659)) (node (lf 88859811120685952419553314) (lf 7896161305839299887120) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436383241) (lf 860280996443275272) (lf 5436383241) (lf 5436383241)) (node (lf 68727060930637) (lf 7453151215494289850380) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 92368641532038) (lf 107212047581200) (lf 92368641532038) (lf 92368641532038)) (node (lf 2885984269) (lf 1135023662652096536) (lf 2885984269) (lf 2885984269)) (node (lf 62127843418129) (lf 909817291058266148) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936101522781798484) (lf 8707773006888699510796) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1543675923) (lf 878307491728326696) (lf 1543675923) (lf 1543675923)) (node (lf 1515685) (lf 1116985074618302504) (lf 1515685) (lf 1515685)) (node (lf 712789) (lf 990893079467360312) (lf 712789) (lf 712789)) (node (lf 139105067245805) (lf 990882084149395492) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230797) (lf 1117009268907638868) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980074653) (lf 981890277923455040) (lf 16980074653) (lf 16980074653)) (node (lf 106994141370981130044981282) (lf 6567779555349635563528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 882803388063301680) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 909835983359918150) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1116978477548142616) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509461643) (lf 1098983321566609416) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 8707610877302113878028) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 963877532305375248) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 9297915703657241051164) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 936853736994242598) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 828743699055116308) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 1080971124630487086) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9298140890235679752232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 108864469794886) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 8707745998485074772004) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 79169937670160) (lf 778255) (lf 778255)) (node (lf 11806492703664705568800) (lf 9150666030031676768320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 6567806576947399835656) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 107759119401008) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 1098999263142936668) (lf 10000375941)) (node (lf 31339370061833) (lf 1080959575597105176) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 1062926485121916940) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991999184944) (lf 909804095509233676) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3154239495) (lf 10939367448) (lf 3154239495) (lf 3154239495)) (node (lf 62125695688721) (lf 1080949679992700956) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433477) (lf 105015708942384) (lf 7852433477) (lf 7852433477)) (node (lf 8121131065) (lf 882786897804951572) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642899) (lf 1116994973108994106) (lf 14429642899) (lf 14429642899)) (node (lf 31339772715033) (lf 9150449847353957941294) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398229021) (lf 1062964973599031378) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067577) (lf 891803990382477350) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 756683907336044560) (lf 2214797329) (lf 2214797329)) (node (lf 5704884293) (lf 1135024762163740748) (lf 5704884293) (lf 5704884293)) (node (lf 15369543845) (lf 1098953083654111240) (lf 15369543845) (lf 15369543845)) (node (lf 3244337) (lf 115455700910128) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 3959808043) (lf 1135012667535654936) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967751) (lf 990873288258060308) (lf 131405666967751) (lf 131405666967751)) (node (lf 7718199347) (lf 8707691942095406694412) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849072140) (lf 864780749122306076) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11289920815357025861650) (lf 8043600163634562908200) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990909030104334484) (lf 860288695843356722) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599019) (lf 8707610890496253411364) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 116561319460940) (lf 10537361547) (lf 10537361547)) (node (lf 16711688377) (lf 864791189114060854) (lf 16711688377) (lf 16711688377)) (node (lf 16980353181) (lf 8117197971152999383048) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 7231952432688632627242) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 9150404794865009737744) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 8855419056655101018196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 8707754990291166740488) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408193) (lf 9002902918560800620594) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 7674755369545411149892) (lf 1204357)) (node (lf 96218610196615) (lf 8043744265628499492880) (lf 96218610196615) (lf 96218610196615)) (node (lf 860241) (lf 828737104602660872) (lf 860241) (lf 860241)) (node (lf 139104396091627) (lf 6272631652368769122316) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 783715955024183312) (lf 9597722763) (lf 9597722763)) (node (lf 7315267621) (lf 1135024762163740696) (lf 7315267621) (lf 7315267621)) (node (lf 132505178595473) (lf 990896932388569124) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664576213) (lf 8707854071681992327180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570453523) (lf 1134999476013858856) (lf 5570453523) (lf 5570453523)) (node (lf 1351829) (lf 8855364989270316662824) (lf 1351829) (lf 1351829)) (node (lf 991317) (lf 891820491177246788) (lf 991317) (lf 991317)) (node (lf 141304224719085) (lf 7231925407792333471780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312397) (lf 1135024766928781398) (lf 10537312397) (lf 10537312397)) (node (lf 138551351525532) (lf 7822347334334842257472) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876163) (lf 7453223270889304653832) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 882806686598234160) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 8707854103567829532742) (lf 2483101701)) (node (lf 31339370061863) (lf 92364077334552) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173196812426) (lf 765688908842614796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 7231889365801174908940) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 1116982327450206224) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 8855220867485170778140) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 105014769352746) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 990873288056373268) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 864791194952532022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 7084369475098456277038) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 945866985240674378) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 8707800041680603316260) (lf 909407) (lf 909407))) (node (node (lf 1319055) (lf 1080943082922508304) (lf 1319055) (lf 1319055)) (node (lf 17248559289) (lf 963883575726948428) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 7674611221371986198536) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 990900775847247920) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678582280) (lf 954863182198259736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59929625468997) (lf 860278798225293332) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279994892218925104) (lf 76972793659404) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731956871) (lf 117658683621400) (lf 9731956871) (lf 9731956871)) (node (lf 4362477585) (lf 9150539909450900865052) (lf 4362477585) (lf 4362477585)) (node (lf 51132995510293) (lf 111057050353712) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283577) (lf 8707773011286746021908) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 963870385950048390) (lf 927847087293972544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023593) (lf 1116988373153185838) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 1062970465587028060) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 828753597881057318) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329821) (lf 9150341744470226436112) (lf 12953329821) (lf 12953329821)) (node (lf 116561454579844) (lf 1117024657037197388) (lf 116561454579844) (lf 116561454579844)) (node (lf 6912794663) (lf 8117396129536604045320) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 1098999263142838320) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1140924421) (lf 3359103) (lf 1140924421) (lf 1140924421)) (node (lf 90068884532267569981440010) (lf 119852807847960) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071971074416656526) (lf 1062930883168428052) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16443662515) (lf 7674728317161321299980) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059469) (lf 927848736091652124) (lf 114908697059469) (lf 114908697059469)) (node (lf 12550824083) (lf 864783492532666408) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653250196) (lf 936846585403932722) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846315707) (lf 7305676355290286866468) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 136352529055820) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 954863182198439990) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 6051198663690790535176) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 7305793452179133595690) (lf 3285391) (lf 3285391))) (node (node (lf 6778331173) (lf 7822284257551779889168) (lf 6778331173) (lf 6778331173)) (node (lf 5436399685) (lf 8855419057754612645974) (lf 5436399685) (lf 5436399685)) (node (lf 16040960235) (lf 936823496263729160) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 7453367412465659838520) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 8707800059272789360708) (lf 1204359)) (node (lf 100617059360903) (lf 9150666003643397701648) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 909801897895477256) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 7305649320498383061004) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476787339) (lf 837759150552727568) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 1135043453861691416) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 1062954526426628132) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028053) (lf 738671705970737172) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 878307492130979886) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476094877844) (lf 9150539916047970631720) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1549304248285167640) (lf 990899676537126980) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980549869) (lf 7674674287159932289060) (lf 16980549869) (lf 16980549869))) (node (node (lf 8117288054694580748428) (lf 1117024662070427760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 7896161332227578953792) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 8707601867903835865096) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 990893079265738800) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 8707809069770579001418) (lf 4630618117)) (node (lf 57728185999399) (lf 981877083783626776) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688581) (lf 860288693293219852) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 8117333081340843999244) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174300680324) (lf 107212852920344) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362477615) (lf 837755297698627612) (lf 4362477615) (lf 4362477615)) (node (lf 5704933397) (lf 828755796300333098) (lf 5704933397) (lf 5704933397)) (node (lf 16577880247) (lf 7231925398996240449556) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295474325) (lf 1116999922186387510) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 7822257252446690033710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241050) (lf 945870283775557712) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105583) (lf 1098968476817358884) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 963886874261880908) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 801715503818473480) (lf 7852564549) (lf 7852564549)) (node (lf 3375405) (lf 990902974870536240) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 101716168319113) (lf 102259682131992) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114897932) (lf 860285395295158292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507124990160) (lf 7305712370893166362636) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13892706443) (lf 131954482479128) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446953) (lf 7822203205952626606120) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206611) (lf 115461539381296) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905708437688) (lf 9003001981259928535060) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1677893641) (lf 981891934036115520) (lf 1677893641) (lf 1677893641)) (node (lf 11511308769138242289688) (lf 8855392014166615818286) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12839492372788973043740) (lf 5460866824533992112136) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105597) (lf 801734195516145706) (lf 2105597) (lf 2105597))) (node (node (lf 1581217) (lf 783705505100316688) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 9150539936938691559502) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 7453367386077380771848) (lf 16577781927) (lf 16577781927)) (node (lf 3211577) (lf 7231952437086679138354) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2751668233) (lf 89619861889040) (lf 2751668233) (lf 2751668233)) (node (lf 837765199679471754) (lf 954876376337989656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465229) (lf 105014366699556) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 9002893890470824935436) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817677) (lf 1080971123422527516) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 8043645199630836695080) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 1062954527366152242) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 9002776810074652622884) (lf 2072701) (lf 2072701))) (node (node (lf 10477894764999764770828) (lf 981897979403911246) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12550758555) (lf 9150539923744552026166) (lf 12550758555) (lf 12550758555)) (node (lf 14765654176) (lf 7231790284410349322248) (lf 14765654176) (lf 14765654176)) (node (lf 3211529) (lf 891806191687614506) (lf 3211529) (lf 3211529))) (node (node (lf 1026913085091496068) (lf 9150449830861283524624) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 663623) (lf 9150666044325327929434) (lf 663623) (lf 663623)) (node (lf 16040943819) (lf 1062924286098735112) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 8707746009480191049784) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 8707854102468317904964) (lf 1335435)) (node (lf 8486285992611741450374) (lf 864776894657298456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99739700883462732043010058) (lf 990866691188293640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 8707601870102859120652) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 927831143100301328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 7895963154052764991516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 133605092925651) (lf 765703202493775910) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 8707601874500905631764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161240211) (lf 954858784151855150) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 9150548923247225389096) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961242) (lf 1062957271447494724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 7305793448880598712356) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 756683904919994384) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 8855401031261475225664) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 6789149491433807593480) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 891820483057057840) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9003074071839315427408) (lf 9463472261)) (node (lf 57727649128485) (lf 819750793317302296) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132458688525) (lf 945860934504169484) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722695729) (lf 801717702841729036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154255887) (lf 107214597963800) (lf 3154255887) (lf 3154255887)) (node (lf 26941189333009) (lf 927827290380402716) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135158293) (lf 105014769811498) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 7305793440084505690132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 102265520750650) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 7822284274044454305838) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 1062963868517261392) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023663) (lf 6789167522324991524902) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 6420223621556246741008) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 1135023662652096588) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 936823494652854280) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 990906273405468720) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 954868679756480536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 909832138022010900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986913395) (lf 7305739392490930634764) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398537) (lf 756694358065217564) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 129755190755376) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615707) (lf 6272640672762163413028) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 1135012670153392192) (lf 3959660571) (lf 3959660571)) (node (lf 106115288719529) (lf 9150666020136072118318) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103053766869) (lf 6789032397843495747592) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105585) (lf 93465468076074) (lf 2105585) (lf 2105585))) (node (node (lf 352291) (lf 8855220860888101011472) (lf 352291) (lf 352291)) (node (lf 56630687883271) (lf 9298140911126400680014) (lf 56630687883271) (lf 56630687883271)) (node (lf 8121098345) (lf 7453376393276635529224) (lf 8121098345) (lf 8121098345)) (node (lf 3440955) (lf 7748515314347014651954) (lf 3440955) (lf 3440955)))) (node (node (node (lf 756683911430455428) (lf 105564055560256) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 963886874261880856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 882795693293994020) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 9002902897670079692812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 936836693155233932) (lf 1135014318951071772) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1466533) (lf 927833887450169384) (lf 1466533) (lf 1466533)) (node (lf 118211594469526) (lf 909828286174543928) (lf 118211594469526) (lf 118211594469526)) (node (lf 14020102025499227619420) (lf 891802890870849572) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10478164982626875768844) (lf 1135020366734786638) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953542813) (lf 8855392020763685584954) (lf 12953542813) (lf 12953542813)) (node (lf 843877) (lf 9002677715489687502856) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 8707800044979138199594) (lf 3457297) (lf 3457297))) (node (node (lf 30239321546759) (lf 1080943082922934288) (lf 30239321546759) (lf 30239321546759)) (node (lf 581641) (lf 666607518017028104) (lf 581641) (lf 581641)) (node (lf 15772246187) (lf 6272559594774731063308) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 936849884542795832) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 7674737355146901635140) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 8043735258429244735504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 860229) (lf 105012487651336) (lf 860229) (lf 860229)) (node (lf 8389533805) (lf 666609717644263436) (lf 8389533805) (lf 8389533805))) (node (node (lf 92368641532036) (lf 734172510832263184) (lf 92368641532036) (lf 92368641532036)) (node (lf 7315218469) (lf 981902372551442456) (lf 7315218469) (lf 7315218469)) (node (lf 7583965201) (lf 936838888822538276) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250566740) (lf 8117504218126684389388) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1812111379) (lf 927833893154439208) (lf 1812111379) (lf 1812111379)) (node (lf 1515669) (lf 1134999473396219944) (lf 1515669) (lf 1515669)) (node (lf 991319) (lf 105015709335608) (lf 991319) (lf 991319)) (node (lf 139105067245789) (lf 90166933192740) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88521223348365) (lf 981902379597906006) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581213) (lf 1080969471202000960) (lf 1581213) (lf 1581213)) (node (lf 1892581) (lf 6789140484234552836104) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 936846584397054000) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3244381) (lf 8707773038774536716358) (lf 1089541)) (node (lf 31338833174565) (lf 783718697226534936) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 860268902083624972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 765688905688498188) (lf 16175194343) (lf 16175194343))) (node (node (lf 5167521805) (lf 981874338628845584) (lf 5167521805) (lf 5167521805)) (node (lf 131403384971407) (lf 7084333436405832597532) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 105014501376038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 882786895388868628) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 1116988376039227438) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730988573316399126) (lf 9150666016837537234984) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439131) (lf 108858631249990) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 891802893152731172) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 927820693310210064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705503264) (lf 9298239982621621616704) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315726437) (lf 6789167505832317108232) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 1062957271447273520) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3506545) (lf 1099008059235991656) (lf 11074117765)) (node (lf 57728186064937) (lf 1116988373152940056) (lf 57728186064937) (lf 57728186064937)) (node (lf 59929625501773) (lf 1098983321835044876) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225344864161882050265136) (lf 936825693676109836) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5301723143) (lf 13086851096) (lf 5301723143) (lf 5301723143)) (node (lf 4362477609) (lf 1116978477548535836) (lf 4362477609) (lf 4362477609)) (node (lf 5704818709) (lf 107764957872176) (lf 5704818709) (lf 5704818709)) (node (lf 8121032761) (lf 8707745989688981749780) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 954858784151928878) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 1062964968028889170) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 936839987327270950) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346521) (lf 7822176171160722800656) (lf 4362346521) (lf 4362346521)) (node (lf 97926681115943859833552900) (lf 1080983764853276748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1099008066820014244) (lf 7305712368694143107080) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162419) (lf 1062964968028782640) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 7181033515) (lf 113254932774936) (lf 7181033515) (lf 7181033515)) (node (lf 131405666967695) (lf 105013293416468) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 9002839847275296391180) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072136) (lf 878307490923020316) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12550856883) (lf 8855256902879259574312) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 882810542271004722) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980599003) (lf 765702099828031524) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 117653516156963) (lf 12550643867) (lf 12550643867)) (node (lf 16711622825) (lf 7822284278442500816950) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 630578721601978376) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195139) (lf 7305739408983605051434) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 7084387473004291375120) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 9150666041026793046100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 8117477194329896861704) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 9002956961756329164850) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 8117477227315245695044) (lf 1335429)) (node (lf 127005338443943) (lf 9150548910053085855760) (lf 127005338443943) (lf 127005338443943)) (node (lf 663561) (lf 882780300131205128) (lf 663561) (lf 663561)) (node (lf 139104396091621) (lf 738667307924226060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 878297594512916496) (lf 10403029131) (lf 10403029131)) (node (lf 7315267597) (lf 1117012562409111576) (lf 7315267597) (lf 7315267597)) (node (lf 16174948497) (lf 990882084351082532) (lf 16174948497) (lf 16174948497)) (node (lf 16980549875) (lf 1062926485121990668) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 10134659219) (lf 10134659219)) (node (lf 2007205) (lf 9150512894450206359592) (lf 2007205) (lf 2007205)) (node (lf 696345) (lf 891820484734795844) (lf 696345) (lf 696345)) (node (lf 141304224653533) (lf 7305712384087305895972) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 1080983770423492698) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 8043708263219759530048) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 7674584199774221926408) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 891813885987192880) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 1062958370959196230) (lf 4630585349)) (node (lf 26940786663433) (lf 927833887449874456) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 105012756086796) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 7305676342096147333132) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 1116999919636250640) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 7084369465202851627036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820755) (lf 860285396771553322) (lf 6241820755) (lf 6241820755)) (node (lf 16712130775) (lf 81370840170516) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046451145187332) (lf 878307492667850806) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135801968418983) (lf 7822239238048180518958) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 990902975072010314) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 945846088681275428) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564833) (lf 1116971880478343184) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 981897974504865868) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 765686710423339016) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 108858631045168) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3309941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 1080963973643681816) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458639373) (lf 860280997248581652) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192107217) (lf 1062926485121531916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745239183) (lf 117660831105048) (lf 11745239183) (lf 11745239183)) (node (lf 7583834161) (lf 9150548916650155622428) (lf 7583834161) (lf 7583834161)) (node (lf 64327672045589) (lf 114354578513968) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200477940) (lf 8117513229723985657876) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13745439023113) (lf 927848738507571264) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023577) (lf 7822347324439237607470) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718491165) (lf 129749620686943) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969217) (lf 9002839861568947552294) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319069) (lf 9297915697060171284496) (lf 1319069) (lf 1319069)) (node (lf 125357547602052) (lf 1135043453861691468) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 828737105206640648) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 129749620686896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649227) (lf 131948912148504) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071971074416623758) (lf 1098983322371915796) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577880275) (lf 8117450174931155845132) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059465) (lf 954870333855924252) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308986035) (lf 7600923341861002149928) (lf 16308986035) (lf 16308986035)) (node (lf 1761367) (lf 990896933328093234) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 7674611236765148987428) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 138549404860492) (lf 14698373275) (lf 14698373275)) (node (lf 11585104751532957909018) (lf 981884780365316150) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248788689) (lf 6272559592575707807752) (lf 17248788689) (lf 17248788689)) (node (lf 3293443) (lf 7674728333653995716650) (lf 3293443) (lf 3293443))) (node (node (lf 10773348921001831055364) (lf 7896071233846752313360) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581701) (lf 9150566962934502342742) (lf 581701) (lf 581701)) (node (lf 16846266603) (lf 945830695518486536) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 7674728341350577111096) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 8707809066472044118084) (lf 1335431)) (node (lf 127005875364007) (lf 9298239956233342550032) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 936823495659749384) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168874) (lf 7453223273088327909388) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476885643) (lf 864780748316999696) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349415) (lf 7084306414808068325404) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438002440724053245970) (lf 1062939679261450276) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582645) (lf 6567779561946705330196) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 95668450983982) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 9298113868637915480104) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 107764958167108) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 828752498369429540) (lf 16980549853) (lf 16980549853))) (node (node (lf 270363) (lf 1135039058432458864) (lf 270363) (lf 270363)) (node (lf 1581247) (lf 8855392024062220468288) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 9002749773083725561864) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 101162049536048) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 8707854105766852788298) (lf 2483200005)) (node (lf 57727112241161) (lf 1080956277062172696) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 882810539720867852) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855513644349823500462) (lf 765688909446594572) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771571798154) (lf 92369915805720) (lf 85771571798154) (lf 85771571798154)) (node (lf 3288719377) (lf 864776895462899740) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045651) (lf 882810541734133802) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 7305712375291212873748) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408773) (lf 1135007172595253302) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 8855274920576303972398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820175514) (lf 945870277333106768) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105535) (lf 9003074047650059616292) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 702640711807500304) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 981901273039798348) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 828737101985349640) (lf 7852564517) (lf 7852564517)) (node (lf 3391789) (lf 111057654333488) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 828755251310133384) (lf 954865381221548056) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 860288693830090772) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 801717706465624076) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745222791) (lf 136352529055768) (lf 11745222791) (lf 11745222791)) (node (lf 62125695639569) (lf 8855220874082240544808) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785941) (lf 115455096930352) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200477880) (lf 1062930883168501780) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3825410069) (lf 1080969474624847936) (lf 3825410069) (lf 3825410069)) (node (lf 12953526455) (lf 9150539919346505515054) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 6051162634893771505672) (lf 14832853205) (lf 14832853205)) (node (lf 17249018097) (lf 828755793683021866) (lf 17249018097) (lf 17249018097))) (node (node (lf 1335331) (lf 7600842263873569800208) (lf 1335331) (lf 1335331)) (node (lf 5839118407) (lf 9298113889528636407886) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 7674728314962298044424) (lf 15503777959) (lf 15503777959)) (node (lf 3277113) (lf 7305739413381651562546) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79790579942186610048679940) (lf 89620667195420) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944579064422562) (lf 981897974504865816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434573) (lf 860285396368900132) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 7453376395475658784780) (lf 16309182643) (lf 16309182643))) (node (node (lf 114909770817673) (lf 1116982328255512604) (lf 114909770817673) (lf 114909770817673)) (node (lf 1515699) (lf 8855301938875533361192) (lf 1515699) (lf 1515699)) (node (lf 135804116164759) (lf 882810542673657912) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 801730896981262372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875818004) (lf 1080977171206242382) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16845856939) (lf 9150666024534118629430) (lf 16845856939) (lf 16845856939)) (node (lf 17181671584) (lf 7305577260705321746440) (lf 17181671584) (lf 17181671584)) (node (lf 3293449) (lf 8707755008982864412714) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 9298023783451228373008) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 9298276037806919712880) (lf 7047094343) (lf 7047094343)) (node (lf 16040943787) (lf 1098953083654569992) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 7674737348549831868472) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597579) (lf 3473755) (lf 9003002007648207601732) (lf 1597579)) (node (lf 8486322021408760414342) (lf 85767007469592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 105012488110088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 9002749775282748817420) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 954852740864573456) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 8043537106642709839900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211795902611) (lf 105014500917286) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549861) (lf 9002749779680795328532) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 963877534318641198) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 9298122875837170237480) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 1098986074036666436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 7453367401470543560740) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 783705503086870544) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 9150548936441364922432) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 747672311913824264) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 909834881834975280) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 1098993765584797778) (lf 10000343173)) (node (lf 31338833158153) (lf 864786790262095896) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710733) (lf 105012756545548) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722499121) (lf 828739301008605196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301739535) (lf 102265520603160) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688745) (lf 954848888547278876) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820741) (lf 1062954526829281322) (lf 6241820741) (lf 6241820741)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558569) (lf 7896071250339426730030) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 990907379560972370) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 8707628905994274553894) (lf 2023615) (lf 2023615))) (node (node (lf 2214830105) (lf 6715371526736136437776) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 981902372551442508) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 990866690986606600) (lf 15906676901) (lf 15906676901)) (node (lf 3440943) (lf 114356189265968) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 101166412513416) (lf 963875879145439256) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 936853735786283028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255348851) (lf 7453313345080875483148) (lf 8255348851) (lf 8255348851))) (node (node (lf 82208726765350394861289480) (lf 878294296783290396) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 32439284424723) (lf 819747496258879528) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330671253) (lf 129749620613168) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 747687701318516772) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 1135014321366990912) (lf 6107144219) (lf 6107144219)) (node (lf 136902151184567) (lf 9298239972726016966702) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 7231754255613330292744) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 1062942977795948586) (lf 17248952513) (lf 17248952513))) (node (node (lf 417827) (lf 9150368766067990708240) (lf 417827) (lf 417827)) (node (lf 98531217821735768159698950) (lf 9150666037728258162766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 7674737322161552801800) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 9002893911361545863218) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79174032212100) (lf 119857706909763) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288686629) (lf 981901273039798296) (lf 3288686629) (lf 3288686629)) (node (lf 62127843434513) (lf 891817740586237988) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389332) (lf 7674755338759085572108) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936836693155233928) (lf 783718705078321192) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1466517) (lf 954855485617045544) (lf 1466517) (lf 1466517)) (node (lf 135254360342678) (lf 936853738202202168) (lf 135254360342678) (lf 135254360342678)) (node (lf 14020102025499227553884) (lf 909817289648767012) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 86322065875085) (lf 963886881576763476) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123835) (lf 927847081589702720) (lf 16980123835) (lf 16980123835)) (node (lf 942181) (lf 6125057697579801018376) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 1062942977796407338) (lf 3490065) (lf 3490065))) (node (node (lf 56628540153895) (lf 1116971880478769168) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047012361) (lf 860277697908342792) (lf 7047012361) (lf 7047012361)) (node (lf 1941613) (lf 666609713886167052) (lf 1941613) (lf 1941613)) (node (lf 3260747) (lf 8707800052675719594040) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p26843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x206e437881a900b21bc40247d990de1f623e7c86f0f9d20de41d884c905320ec41447d790761f5a413c853104d1f1642987c48fab21743ea483190b620c23b1c85b0ec5203e42d880e8e5f21cc397483590e21cba419c86d0e5d16164198584906320c42c2479d906e16123cdc8350b09069e3cd81a68f331e740d347738f32069a003c773000d1dbe3b780068ed71dac00347678ece001a3b1c763000d442602584df07a50dbe1c8836e86e30e441b845218ad2148228ec5690a39116e2b6845a88bf15b422f441d876e1072210c3b70841106e1db841a89330ee424c4ecf898e3b3a87bc3bb21ed2b761288adc87a30eec1e850e784a2439a1d7c1d5075d437e0f190dea0930eec82450e38782438a883c1d1217942961df90a4a0fb0ecc83e509d839e4272879c05f2115427e1c8909ea02b0efc80a43cf87760f3a839c3bb20e520e61ce8838a0df171483742ad873a0ab213ac1e504e909e60f2827884ef079413b43cd87760f321e9c3bb07a50f2e1dd83ca88530efc2144427877e109a19ac39b06690ce61cd833886770e6c19d437987320de210fc1e3043d086e0f1821a8443078c110427b83ca09ea828c09520a112ae1e084aa8433078c10c43e9877a0fa2199c39b06650cde1cd833685eb079c17a427d83ca09f21f5c3bd07d50f9e1de83e687c70ef41f143e5877a0f92215c3bf085510b61df842c89530f0425450d9877a43ca858c5bf2161215e0f290d88ffb0e6c3fe44e1809613823c6c8570f1944161328ee6855f086410f85d1055d440e067807c8f63215c3d847d390ae1f4a880c061037543fe83682e2a1f743ec34150fd8c56194a87dc7f7109d43e63c3884ea1ef16f41e950f58c1a183c2d142a98e860aa40dd50f380d2175c1f550f181ae034c01250ef8022163405d50ed8ac215da875c2c9059627ca872c4b3099213147604add83c2010486f8587017529260ae81768f2f1fbc3cb43d180860f42514c6270c4a168a42ac85710a90d1e1a38a4914560d0c5144a49869e0d2456e434786a20d1c1a68a48a193171486450199d9212d480c4b6b96d64392874c3c1077613a2873c04100ba01f25b5cb6b06960d045744b6b95f20d145b550e594a228e419f8a62a1c7045425450e1a1ba437e02e821ea1bb17542e8874285c7077c17144a78782045425348138782129a3bbc82d0eed1eee40987baa1b702f415050d98bfa026c13d42b1873a0ac286bc6330c5e168a869ca251d03028c4d74e0182b2055470043af8ec20eba737ce8121a639bc21b8e8ca1a73a0486984351ce543560f0824f066e0882869c43b1d033a14740844d1cd5434675281551b6d433e39c87310dad433621e8439203916c62d883c68fef20b43fb4787905a1e1a84bc3b3089e05cc83e909721971fe43c4c7e10f11432602680baa01b175c80650c789164316068846ca18718841ca82c5017a0a7a860c7470dba18142a186ff0c9242fe4308863107d42f606780fca17718843038648a1731d241d250b78cc61324084812b05c604043c141f583a607d285ac76121691f1e0aa84c90255040642d87c681f704040d680faa16b07542bd432387260c8a859c3bd00c603641f550b1808e02ea857c61b004a058c0dd50ad8fc6417e43787ba8f23218c3c846e58dca1b8c2d1503383a207d606780fe817707840fa40b7816e002c05d421d83c6087280ac093085540360f1905e9cff0e5c3ad835f075d39b673f90151cda403273fce7f087210dc7454e7fa066114473f50ab872e0eba854c19f01c9429e0af851e9cdb10fc21b8e6ca0d3036483450a5812610b2851c6eb094214d2850c045021e009284fc6e102c20dba84ec5630aed0f3e02583cea13707541d75099819e074407c509789a20424096509586960d145b241ef8b5a07ba3bac7a110ba1dd2849c0f301651b660b885668dab1b6439986d4a123064c05c508f83b207ba846c7190c2d422e2c6858707cd422637b84cf0d09421e02d80590012420c842c3750375420e0c480f101611ff635d814b066d1fc63fe885b0fe1420600f800b079d41fe079807ea0fb16d401c84d1078d41ee25e810b025941e635d814b09fd41de09690758f461e1641d8784a0e701241e75071835a06ac158873d067120e631582b08cb31964146828b1ad119666ab828f1b29021e04880b0810b021c004808482230efc08846558caa1cd432c41118bfa026c21540038006000441c410f8222043c0dd506f8b7a3cca836c7c710b6212a835c3bb0b7a0f3a834c63508d9419e1ce82ae9073198c171481390de20f23fdc85b0ff91d963b287fa89c30eec27047b390b61eca3b6c76d10251da63b48838a0cb0eec2e283ce8f931b0472847ab8f5621743e4506390ba1eaa270c5c109c20f4a155c39d055520061dd83ce8ee31dc440047a990b61ea23bec8450ef9186e0a281490049185e30d85890c2d41860a381430049417e034821ea0bb1f64437885e874f0e3c1d3505b80f201ec01250598146037a82bd0551c4e0a447af5055851a0a2c13f8e38a0a7383c78482891dcd41460f182a304e9413e79b8f0b051e387a826c291051a39427fdc6410c7e400a7f6d04d1ff611447f6504d887e10e47fa4925924a256444c82c5122924968268925058222aa826c2c305b2223a825c06100ca06ea824c04907a53b3e25884bf1d9d) (q (ReplayFast.packedGroup 6 0x48961bd827aa42f024490b5223847e3c1a910c365243f1d6c855521da43a487c78b823b1f2d487e12482431df148766db8dcf047a361a90dd061004a0ba419b521986f6459a90bc591043e002405c50a1812207948505215812202e275dcdd102aa3aea909c363217147f61cb91fd06c60eba908c349027a1a9c19251fd8ec247f2907d20f05220a3c783520f9c9a0a3470d520da41a38fc1468e10a41b0a441478ef8a41739941458f18a4133ccc7e7828b1d1d481e90390030d8a411a903c6c10d8e4012902c5dd1655480e0a58502a01f39bc429900f08a240da08cc11d023206ea900c04301052a4e900860915254806305860714dd47f60e880cf213247f4855837b06ae4804158805d21be164413d800b0105480606782a522ce47fe0058013010547f683382ab0e6a18cc855836306ae437a8fdc357055e47e60048013017147de0e785630ae947d63a486dd0a8645d20b3c39902ce06ea8f9c7310cad1aa61428c7482830504354514d84ca45328f8c7db0fc947be04891ed8be609e23dcd0ad053d1ed613282930f6a1ee482f87e9053e1c7c1d351eba0be1f8c1d451e98592028c707518783821d1c0529186a15307043bf87952151479e1f48470a3cb035c10a82b0a3c700f405851e1893613fa8efc491236f18d48db51dd8ec215da2fdc5fb04f506760ce8370a3b71b7437f51d9858a19228ebc0b723ab185c72751d3807e01fa8e8c1430665473e155826f20c1473684d807e85e30bc487851cb829614028e4d0f1056114ce1e083bf0a6546de06c82b0a187099486191b706e11aa63548322a38f41a442b90eaa38b04ec352849309fd470e3a381c10c0e028c84b51c18f3220328dfc7610af146f639887350a6e06cc23651b386ba42ac3998735236546ee4358178a3731e543ef51b78fb61ef28a8c15d0dbe45440bc51b5808a021a8d8c20b055a0aac39e91b0a367082c15891b1836e0ce2875c0d921d545fe0e7917ea35f00fc84d8024a35b06cc07f51ab80860f328d4c5d307d1469e3c88178a34b032c07e51a383a646863aa857aa33f0e9c0bc87950fd5461e3029186a28f1d548a3519d8eba15ea897c755225d42be05790ae82cb058c0b28024a11317840398647211203a2403c81d100d466e2f0807321b546663a49170a32f392c72084351c89465621c8fa6a3271acc3a15191882e463e311845c8ce319c43a1518d8c460a7a8c5c05f00fd46268c4844f087a3e7a8c4cfa308723ed28c3c0bd0c42425a8c2c749074d460e05e82c101c946060ae86df06e145fe3ae8578a2fb17cc13b517b8b820f4a719c28b1c6545e63a49174a2ef1d7c32b5175874e1bfc8b9c83b0fc945c60e482cd014e1bb28b7c26506e145b603880e6a2d7105422e516980920f328aac74f22a9459e15582b10c5e09ea8b2c19f0dd9458e2ac85768a3f1b8420b851e88bf032422f516188e615ca8afc6f30a71457605f845f07fe192a8adce191c6609fc7235159808a02ca376c3a722660392179c6ed02d60bcc1bc51578c420b0c8aad13922a7445c32448638c0a1d1c2a7815f0dba105c37f88630a3d454637f886b8f2e21aa8a7c2911c6545360b086e106e142a68548178a29716f41e55149a2660e9a8a3c1cf0aca15e28a2c1cf0af5450e0b48536a28301cc073513f8bae0fa289ec15f0a8e443e36e851e90c71f84434483d8dbe218c3108265107a417c3ec910f053d44ee0b786f30a6d05de09281768c9b1cf428046478c9a1c7c3235139838644de3a783a6a26b1c9432451338efe1faa898c0cf20cd44be2b29110a25b033c885512b9086192a894c15d02f1449e7d184451c95449601e9123812602e2890c4431c81447e3ca8178a23b1b9c29b511b8c3e0f5c22f51198e3a0e9a88bc7ed109144560e985768f171e443c5511383a615ea888c1cf0aed443e0cf8370a21b4224073510b8c56419a875c63520cd0a8631182a0a1c3201422f50db81ce422432550d58eda1fd2866c8370ed5147636e851ca17708dc78350b9872e0eba85bc06f014603a2853c1cd2155426e02c805b03751e6e3b7879aa12f039432490898f022122843c01300f9420e36e882ca0e302fc07350598146393a80cc62b05590aa61ce82a896d7435410e48738026421a157c1e3055d21c60f190e090df077c85b486da1ca40623e3c02b0f8d218e3a390ba90c316bc844485d8382416242dc2c721d5214e21f90cc909b0e5486d4347868e2daa422c38f217116c61d985b0905f00e484b482d8ad2429a410c1af20e11fbe3ae909a83df07640f74497807a420a1d4c38f07510a7e1ca829e84db0774136432587260c92104c1db041108160ed8204840f076c10342a1872a0a8214dc3950535107e1db841e864f0e4c193429d872a0a72172c1df05c90e961c783a487470e3c1d143a1871e0e821e3c3b3078d0f7e1dc8496876b0ed41ef44958772125228dc5690a35147e2b4851e88bb15b422e47998fde1e623f6c7ef0fd91f0e3f787c28f031fbc3c041a7905e069a3cac82f0f29200e4178802901720bc40547e1905e20823bfc82f0efd001e3f080068f4f1f843d347cd8fc21f323b7c82d0edd20ae416882a903320b440c4815905a2052421c8451085202642288088f7321143dc483b90c6218240ec86310391f6e43187da8f6f218c3db483390de20ca3b9c86f0ee5) (ReplayFast.packedGroup 6 0xbf464c43038b560c0c648427d98f60c0c68f415182a216e42db92a282a712d48244151a54e0bfc13e815102a50bee1128c2e82a731340018c671a82054c17d822519b10bee01d8c5e82a731346a084bb021600ec00183990736354433682fb05ea341c0068015044e423c3d287870256054c03f8c1e984b00ec275908e9833006c00680b497f7004c05a4777807a49e232fc00d003602ca275cd250005054617f8151184e3144654827f189d05460018bfb044e036c953803b05fe423c3d287a30f0e1ddc3fb8837212e30940a884c709d6000c01d865b844e49b484744eb820635220a8cc4d09a241f432d8c190216198483d812b0d060544275465b89a203cc32f865b0d061afc696465f89a20e641cd82f5020631c432f812a9a5b03cc01e84d1189a079c1cc839b072e0d1c03c8c710cbe04ac081810b05ea34d42cf842f004a024c696465f89a2054432f4c7189a231341cc839b20f604b469a81030886110417a8d451a7e30f62cc858b16c31c6430c465f87320e5c0b884eb18e21a1a275c67b189a0b741cc839b072e0d241a78b6116ce0574275853b02f21e3c3ec836f243e197c3424c25800600ec113908f0f4a1e1c6268c3d021612ec8244bfba54e00ec17f827d189a4aa45fd8c3d184e30d462f82fb188d2fee01d8c4d17f64a749558c2518be102460c4c2585f6102461252ab8812302a94ecbfb01e64a742008cfea53b00ec62682fb1a82354462fd29d211d2fee2048bfb01e6100462f52a98006089417b8cc4a54f09f468b52a5844a331a94ec661097a042c3cf87a50f46203c3c3883707be04ac2858682a12f014c0a980769a4b08941138cc48ed3181484b45e58d861a0a13ec407000608ac13e81ef006e0bfc62c427d986e1e843b4827d1a36349400185cb0456179494e92a38602347a13ec27d196e09fc66352a1996e4a7e14b8cc684fb0e641ce85f304f94a7636182f719ed4a6e28c8420a5330a341438caca52f0adc1668b429a93042c1cc839b189a0bd43368d4898ef04240858c77189a322294ac5910c3149fe1cc839b073a343613b927f04e92fe62c886108007000c5fc8d0ca527161c2c8861482270e641cd811305e94a1e2dd87130d45349631e8cc69a1b34346928d1684fb024413e4d25a50e0fbc6924d0da50e101c1fd8d0c982317f404d827c97f3000c5fc839d0736161c110805d250e30441fe84131a49304660883fb183d4a46538928da51a2dc25ffc15517fd4a3e2c8842aa51b0d041a48b8897f3000c5fc8800a517042461d90f90f8d30ee2d48c3aa51300b40f750758b6e423a63fc73707361cfc1cb8c7e997315b406481a6934326841a189a298ff0dac34d86ce97ff042483a4bf9a50e0e641cd839d0012002c021804d009208842c8827d17f22ffc65c828518fd30fe3d2878702aa04aa5ffc399073a09f41fe8bff050a301261dc66319492fe661f8c3b07fe2fe2943c39b073a4a162eb806904414a0e01b815320e94a06213842924ff16440098220a4fb17c4852527b8b7a0f3a93cc07f24ef004c05952758096137c1e6527380960f32938c05f07d149be2e083caa4db1e943c39048a4cf1c6492bc193071941fe2e09254a093055c0954cab83260e641cb87170719329e02f907e994b1b042648682994305c4638c6f50719300e2e08ca08007000c6388c03000631c4654926924ad328e26e83ca994313748244c9f8d06326e28583de989b0e641cd8c2b823e19dc17a4c03993609fc64f4a53974a0d245b44a47891a03fa001c003061a3132001c30f14a6329c1828ca30e6e1cfc65586d10b521b0c1828ca3073a132464f82fd1942198c9338683109604040018341056a291a529ca53194e30ac1828ca30e821cdc39f8397193e300c079830f194a195c65586d10c821b0c5d24c03994e0c1465187370e7e0e741cb830f19561b4436189f5056e2d12529cc2b1952326c1828ca307320e741cb8c0302a6294c1328a3e99530e641ce926298570c1465183990e6e1cfc1ce839718560c3c655926d194e1b443618b7b168a099464d926919520a3c64f526d98560c346268031061e32ac17e8ca1060a328c93692670b5e32a49348c9b0502327a936c30f19560c342648c4ca4d701342e283d2a4d30e641ce917ca4cf198c084926705c61f2c0808787109604ac1a78682a4cf0d0c1a09265825643e43415263812209d283ac12b20ea07ba930c0370256497e83a908ea4bb1cdc39f86d6a4b7199408683dea4b31cdc39f86d2a4af32a41488c2aa4ab010c40052538b820f42928c6630d05493e1cd839d0433017410c51d98c4247628cec489233949363e787e2a4971d3c0e482d90dd949260f281e3055919d63ab86528ce319d433852478dbe1bfa922c0a5038205e2921c5c120e549063ae81d3091e15e291fc68d0d3a435a91ec7330a0148ee39a857aa473074c247919ca46f17cc308518f8192463a91ac7330e7a194a3bac775211d48ce0b786f30a6948c63a886950da548be3ac86d2a45b032c0668024a457158c914c7592221489e89983a8a43f057436f836ea37f07548df52198d720cea90bc4910af547f61b4921ea3f709948c043af83a20e5c06791fd075e419c155873521560e1c1b191fa8fbb1f4c3ee48358fb620d21d7c397242e0d5c1d75217819e47f4048921924260dec13d8387242d))) (q (q (ReplayFast.packedGroup 6 0x160c24c4665808601343324a3d85220a146fc8db30be624724b1c3e51b1524761b9827a8fef1c643d447c787920f2a3e2c6e70a611ea62f986188f370e0c13d47858be618522edc28516c217cc6d9457d8be210aa1edc2790b2208721e4c0490086013402585c10b7a0f241ed84b50af90c0e18182e48afb176c2be46d982d214e22edc5db09663b6a300c2432511176e14884b31d3d15f62598e0a87b715f41ed84130bb5107e04585e9083d176e6bd8d6d052235521edc5890b4a161c013800b0012042c3d486610f8a176c6ca8d5707b6203c42587c687b70ee41ef849909de145c1f4842d1b1636342e4808b0bd210fc4b183db0f35176e330810b077207643fb8d690bb60f7c24c84ef0a2e0fa42168d611ac617242f485190b0a359441b87850d0a41ec37a86d88bb7076440b876d101e1e9c42581ef0d0a1a0c2ed86010b091fde33087f7102e203c3d3884b03de178c34147f78522198408583df09de0fa42788de48f8b169433087c5109e32923e2c10b0f891f1e3308ca48f8b1e1c3e343298652087a3d6c7890f8d1ea62d280270f5235ac0858e1f048630fc84747ab89160f9a3d4c10b0f523cdc6fc8243250640143d582f71fd11d9e83187668f57090c0138bfe8f53104c332c2911b2d107e21f841e8afb161c01380090afa3b5c74d82911c0d15f62be83e909de1eac3d48df50cca411a3d5ce911ace19960aa86648f531ea40aa82911b251ea633282911e691996085866107be196e40b8789025515f62be8e791e4e0a44817457d87fa37d46c982911acd10d635d9202876716242c3846107ce0bee009842a84d700cc0168d5e840b1f143d641ff803602e20fec509025505460ff81fd0bd6044c13583150b7200ec17d85b9007612b42be87a50fee0f1c0a88cab18c6081421a8c5f18b9054601d857d0f4a1e1c1cc83970766339432d817102a1196e2568157025d15f62dc8c248767042401d84ad00061e7c3d281010f0e04b4095857d06320ecc171457d82e210242008c0b192a33fa1d9c6650e6e06bc63984d50aed0bee25680031866309c61a81090cb509ae2f581fd095a044c1358c33184e311c331810900060bec624426b8bd607f4135830909da0e641cb926684d709ac6548c8d197d09ae6549298840b318c2268c6a83ff07f425685eb0226000c6738c3718b207fc18c8cf70212000c1848d1f0cc64a9462441ff80064a9401b8109000609ac10241fd8bd607fc0fe430382021e7a102c3030f3e423c2bf857d05c61eac10243038f520404181426b99524a820fecc37195232dc0898ce718b204246278a3d0766315463783091a3e16dc1ce891d07322cd401b8003189209ac13481fc98df32a465b929f0005312601b85b71892423a62acca9196e000c1cd839d253e2cba51ecca9196e3164001839b073a132451e4c4f995232dc62c800307360e743318a3d9a3e0c2467b8cc70632055c14b8a3c87673164001839b19ee0c6462741ff8bd6044c001839b076630cc61381ff186a0c642638c4f82ae29320ffc4c703fe311e1848c4683ff044c61981090b7200ec001866318920bec84741fd83b607f40ff879a87670ecc25f83b3098e318c65584c518dd2d8e0e1919e876732a41d98c4f195232bc08485b90076000c5b18cb3061233043318c49211e08946564c4987320e5c3d287a30f0e20dc0968ca10d092d8e001839b073a0e5c18c8b2f16ce0ad465643b38766101c67943b398aa0ecc624827f19c10ece08485b900760ecc00181db07320e743318c83211e2d8c0fe81ff03f22cd4134826b0f35320e33181090f4a1e8c3c3883718af04ac289868298ab09fc6284c499906312462a800316c60c641848c56989316e401d800307320e5c1438c4902122d8c18c83091a161c541c68171032604b46818785086a1fd41e34b6387320e6c1ce8b6304ca2cba624c5b90076000c1cc839719ea1c541c68309032633946778227086a31248474c83991233ac62e810919060a1c6994c9581e61dda641c5b90076000c1cc83970e2a0e341848171190633ea644c28718be322467a4c8d84fe3372644c00307360e7466e8297165e0c2418c8d0a990704b4113925e98bf1c5462f4c71821a31c2639c1571a0131c6332849898cf32a465b4c5f8b7617c430c4c498f4a1fdc1e348598fda2162614c03d194d19b63a683a88bd731ec2038c908607081413ec58105c50546350838c8227054417e811306023262089c15105fa30a40898ca918e5044e0a88c4d05fa3224330827d185231ec25c8303022631241cc839b05ea0034081801b007217ac3368c9524fa145c24c88170f12319a336c151189a0bf4644866104fa30a463d84b90606044c624839907360bd40068103003631c434286f5072e218462f45eb991212e43308c710d06320c2f5866d00721e143b68c77993604aa336c3b30006076c336858498e300e425c884f0f0e319e096817101710c0e6268c89097219842cc858b060632546338c710d0a212c40784990a2e4294641851916c23232638c5990b161bd430c43038606319e63b8c6686070c0c633c2ff18910c0e2cc8c4d191212e43308303109e1a1437a8c66860719841814c6787320e5c37b8c5fa4ae3232336c5cb19210c0e25d88150fee126483e8517086e4294641427d82a209f42da82fd18f509f60a8827d0606) (ReplayFast.packedGroup 6 0x429288dc375012e459a87fc37504f543e61ff8f28a1e702441554087835a062404382aa839b073405b5077a0ee42de0db80f8a06740cc852c0ff212f034431b50938ac21c6a844c1d1215541f60c980b6a0f71cd439e86cea0ef16242c387411c0e03e446780cf0c6d363e2048d8ea0cb0b341648af6a0c7033c155504995ee2c9c1a78a369ba33fd42058dd09fd32e9415a8b5c9db70b3c15c8b449daf2c9c1678af89d3f033c0e580fe9c17004c03f4e07835206cc07c4df981e637ce01e80b49bd72c0c3058b289bc7017c1f34ddf88ca43ca6e6c5890b0e37326eec1cb01f1374e0848c9e9b9b0a9410e801304f1372e152827699cb121c67247b5856a1ed26e4c73b23e536ce16b90888ddb07243764da5838242da2f2c5a90bc919fe2d7867e897700e425d4d99a41e48226cbc485230d36463a7915690e3493c4384d45856e35126c6c037211d2ffe01a8bfe92c700d44b14cb9872a32e26c2c0c92321147e0b0851e9afb07248c14d7388f6446a6b7c75f215509ae01d826a9adb070c8c24d658eaa43b23f7c3970fdd35561b1838c9a9306a40d980fc92070ad415989029a8b0acc4454d3f8092448a3fcd21d0472091c6c9442d807612b41e3807d0ff2088c21648738122016402e88731a6b459c13a4d338d76472a696c55b22fd3496048808d20cd342e0e785749a0f1cf439d86791451340e03383e49a0306c40d5819499ff173c1f34cf58e821cf40a4850119e7018c0dd4cef848a092c9114ceb839603340dd43f999e633ac67783ff07f133ae6798ceb1bae0fdc6ec4cf399e633d267dc255010933ce6778cf307f133d66758dd299e733bc208900687f30fe48094cef880a102c1f9902887f310441fc900899d733ac6f683f11bbd33ae20183ed1bc5233e06881ba919b233446785a29337070c0e481c713352046413881099cb187c05f87eb0fd21dfc405884322ba039a660c62d0b4532fe30387470c9132be1679138995707548ee4ca9812209ea653c7510d9d329634d86d49943070c8944c9f8cc60b8a64dc18d2369326602e807e992b00dc83b908e991b09540414c898b8213741e94c838212198c87f8c3a98ef06348ac4c73871602da638c251008202ea637c03d0122424a0a9c10b02a531ae25e8682897712ec5ff4c63a0ce088262fc4d31505317612990de98b316642c5861898ab024413c404d809a200233fc6f70cfd313e3308682989317cc13d4c47a382117261fc05d010530ce2c49254984f161c94a4c258b7a41ca605c5bd22112ffe21c83c696c301348324b3590761bea4b3d1730df5258e22783c6825704ac40ad0f90d091fde10985a28f8f03248c647b9887a05cc56047718192188c3dc45db8752161689587e8885b1e9c847442180be0f921eec54f090a02940e0874705b245948cf43d98e921b748ba43c9a312465a1dcc1e303c209620fec069227d07763ab86d68143077421087c701420134021804b1ada042c33084ad001600240fe8d95077220543b8849907be145c277842d1b1a107c278845712c507f60fe83b9909e0134021804b1ada19846c982018b5232920fec04d0086012c6b6810b0cc212b41e4802700121e1c40a907b07be05cc2778d910e3218442ed84f10eba189c6c583e50912195a0eec3b9004e077421087c7095a080405086610792010c00581fd0b6e213c34286f50c32247459a41fd8cc212b43c3881503f90ee601381dd084216dc3e384ad0402028433083c90086012c0058291050a0ee4341884b109e203c3c381fd83fa0f7a1dcc5b7095a198424984e706521f2c42786850dea0ee430c82e5166a0db413d43b99b921fdc6d243298f0e205463b42018086012c1458d7083bb0284005804b0086042c0868d73050a24746b740a18086013402580a102160772050c043009a012c05081dd9ada0a446bd82850be635ba050c7c7084216443308043009a02840ee85db101e212c61d8d9283bb0a4402182850516370c02185f31b45028605089670b6e013402183dd03ba179c33084ad0772205c3ce83df07b200242c884ef07d2010c6f285f3050a36aa050c02712ce16dc256804d00860f740ee85e70cc20ee43c487a720f604ac8478173050a0a2c05080070402161441b876d193d080611185910792010c004820102ae2d8419485f317fe37c2194cda5065236625ffc7f71b852d866e68da70fee37424b3c04d0086164433084ad004e36142ed88170f122d82332c08b087a4a6a2edc4ad0086013400485db07bd07760ec81dd1b2a17cc6c043dd8cca16642c88043009a0034004849305120f740ec8d8d1b02361421f837305ea41e42ed896687bb16bc2f3866107722ffc1ee883097ff009c2568043009a1e0c1488d8516c30bdc09581571b0d0f7601386650b2219842568043009a00241dc880f07be13bc1f48b610ec60f741488d8a96c3022c1ec8ddc8ccb199402185f10bfa2cd61488a3d850a36c2332c04d008617f42f88d95051236022edc4ef09e20fa46c54421808601346cb8421052237e2210c043084237ac0268d970f8e12b400585f1085a145c2ed880f18e228f46e545db8f8e010c0268d97009635f408583c9004e1e0c256812d02e6176a210c043009635f40268d970f8e12b41e480270cca37e421085db8bb637ca210c08b021605cc21e8519025a1e0c3fd880f0842)) (q (ReplayFast.packedGroup 6 0x3ffe85c8ffea00b27341688b269fff3ffc8834e679cce0a3c802510790b6074c83b50b3a41a3c6216dc0dd0e6a0b6c0e6d0ab21120732043c1ab008e02c404382fd00260cdc10f42db81ba0b6c7ffc1f304c13fee85982cf05a20ae44e9463d9ff63ffc31e8ffc9e27373c1638f1186a229826e7ca37069e2bda6d3c065043d36766d38dcf046236726d3c249045e3d326c3ca3715ee0d0457342db81ba369c6c3885b06fe47742c685891e2201241a3910701ea4a7416d4d8786fe216c2c38d871e2e4a6c20883ff1e2a3c4c07a918c9e231cf42e38f11068e441c94e83010669441e42d837f019e03fc94d8820a0073ccc9538d949e233c446c3840b1e2d369e39e87350b861b446e882fd008e216c2c6873b1b4e0d1c19b814b20c206c4056809106f20e34849851314fb141c2868a7c9b4f171402385891b4e3b5e6548091070202e26e8ced7058e0b2c5d24da79ba20a0c7b48da708163d926e8cdd120053bce9368ef285b7446c83182f11951081610282daa12f16242c39107212e03f21bec3fb2311037606e830506fa467c6ef9294a33f0c1493c837d81ba0df407980f124753c96206908486fb03748cf837c9e433c8479252af9dda0a0c794519f9bbe0c149519294a0cb023c8cf437d81ba0df483252ad812602d2952ca15059a2e921bec30504a616242c392a506fa4a8c6cc83f70806462402f807f00864aae9048f24a553010c03f52a39c1600f48cf92a2a54b0c148ae90b30c6a4a946cc91cb07ee378c8c452a5a2364a8e7058741239b00f424b91cca5430ae416585dd15b146d68c48d9907e246d4904c28f1c25419606e83052412377c83280f3252b46241fd8d98a31338541478f28a0cb48248c489dc963728dc593850b163527764ee82d105720b2c4de485ba0ca216c16782d1138548262c480dd24124a541d783ab0b0e18dc06880fd254200f4041805f070e34fc23552a1860a4a8294ad20901ba0dfc0678635060a162493c80f1007a45d402e926719fe10341fa8f26a4f3366420691caa4130c148ae90b520c90df65c89295239602441be91e2a3973cb41478e18a2cb0b3c15c92089e430a0c7754d8f9772181c5de4ad795ae103c2008d8895af363c790437f95ae0b3c15c82cb15a1037606e830506fe096c2c48587239646148b2929918aa4a5a8b2c58704b645948e5525f87fe38528e5c25b0b1203ec933925f18aa103c93c5165a30a0a9494c503382de0de2233c04923050dfe06e83050b12161c233837f0c6e2b5c1d59077254640ca1bfc46701ba0c142c4858723960eac84c837f22ca37346548091231a0df494f8d8aa397162406e80cf060a4a6c83191cb223616343a087350e7a4a842e086cf254a41dc0dd8091009241841b552a581ea4a5e6cc84130cb1472e39a873d01f603fc65481ab06e60cec8e5836aa2cb49e41249085a52e3cca1bfd03320ee16242c3929d20c64634654916506fe37aa56bd08515ee0ad456b421d80d208726bfcd7f0462364a94dc5871b9a4a6c852446781ba0c148ae85890b0e119c1d59077254a0ebc233518780ca461a953c40b1e49119e8ae82cb05720b3c2c38ad1253a119a952c637254731542329298a53f012405c4e1d8c0e1824583446783a64634576860922c9037618280dd1c3a0d8c18280dd1c3a096c23390b30c6a08341528cff253138762339065139632ac83e929e81bb0c1470e8363060a387412d84670b0e42cc152927901ba4a6c5c852a18612171a70ec2c908ce1cf48328cab160641f40538d991c3a37ac38b8ca7209e1b04593446788ce457294fcd990492196294ec5871b9a4a6e8c29299a4f245941418ef107fe3bb2233c2b905a216242c3874125360eac94c836906ba096c8c291890c6e08844ef846722ca002400980650bba483c8cf81ba9de73bcc1408e1ca533161c94d82cb05720b442c489bd253246348b2863d0506181c9078ef1139e0dfc65452998b0e37348c29298a5370b2c15c82d1059e270c4e9825b230a0a9494cd1650c7a4a5e1418ef0a52b3cb45c8828f19523862944c2831de94a0e05a90f381a643ca93ec387016d49e66ca927785063602936c28f05063832933cf2d17220a3c1528c551c31455e3a681c722ad2e4679682831ddd280e5c88a0308ea27f25c8c2cd08fa2e4292fc63504b608341528cff22ca0a0c7788eef08223602849c73b0e6a424a88dc1b322360aaa4eed25f13960acc4ee525f856e0b2456b5257935a0adc52251cf87ae40b2178c2f1036e473a178c7410e7a06ec178833aa1674a5c4f982b513b9421616382b316854196832885b13950fae31a874107d642cc0099084a49b18d424890b4a31b18d48c6522389164292904c6091671480e24883f8a3e7422404251dd8e6a1cf436b51cb86121b3a8e0c00924ed46d67998f2907e23c928cfc1830161465e24590b4a06716242c39032a10b019c8b39085055546460049182a31b33fc1f1801301ae33d48b383750555462631a8490a2eb020c3a08013213645d483151878656087a8aed1870c7e45728c3cf330c823cb26c5d1871b120fbc6c5518787fa102478e518588ca01a41f35183811e060c05c517586ea459a8b2cf3321f236528aec63d1e55382e0058e0aa2af484492683a4a27f0fbc793506fa0de1b0c79b512b8e6a1cf434c86d2a14b074c2c4858703ea) (ReplayFast.packedGroup 6 0xb3c39a81d30b7641ec40184730e3215e2401c73503a616f42df880314c629642ee8dcf078a43b452e480383a61cd4289850f100537460a284a89b9f404c79180f3051639c2401d0ed17311156105835904b1065e02b85bb0bfe1cd439e8e251e4a216c7f6909703a6429483b84730c2e027c1638b03032e2a8481c82c70e6a28dc6e78454832f163c0cb4455838e1d341d287eb100611548768b129b9f1cd439e833d1b9e1b446e850979fda3c9442d80570b7a16fc2dd87350e7a2bdc0e98617170e40e42f190ed172e0f14791823b1bb13fb61678f2510b6015c2dd87350e7a0b2c30b8fed20731b3c6e84fed83a61cd4876850d15e111561e2854b08a93c9671280570b7e096c106863519fe16f490180571daf074c30b87350e3215da72fcf7104fe3c8a712ce5f1ff51dd60e6820586c642220e6c1cd05720b3c51f41cd94c20ad452240778eea01da043c03b078d015e2c38f250c6a163c0438057039a0a3413f828b1fda08146f18ed71c4a3a3a76bc25320c601ec2c48ed6840b07a412d82a50b0e36c47bf83ff040a3ddc8c28f7c9fdb163c043827f051a07a40e680570b0e3fb4792c7350b1e3c940e64fed8c6a09846f18259054a41547bf8f7701e60fdc7be4f258b12161c31b8f138916444a72fc5890b0e488c31b4e598a921c0a6f2cfed1cca396c21b8e5e9b9710dc2d84ae795ce104c6e54ae79bca0fec6fa41cd810e07342c48e590c6a41545738ffa9cb3021c02b81cd03d216242c38637051a415414582a50b0e366412d8de31c4b0fec73d4ddf82960ce26e6cd591c5e0ffc71b4dcb87fa40ba501c01500fd26fe7478e7307e239ea2e6ce8f1ad20ffc73d42a786c609820e6d27d039908162088f7e839b021c02b8205254609fc14681e91ff618d42488ffb0c6a280c0e642059ff6021c13f828d00ae07a416782d1254618d44f5847b092207367be82a504b5058e0d5857a80af021c0e68163054e26fc145828d20aa3734712822503a2425c83b8ddf1cf6015c2e6839f01b61624102829515cf0dec13b4205840a081a4dfc1e9137e36641d792a0937f1cd41b29088906b40e4747843920410a9e0b181cd010e1cec146905505160dfc6e682a70c6a446c7128111044a3a1441a8b03161a105c590853716060fac2ab8b1323560f14739483585160a3482a837f0c6a04447428225054e1cec1678aef15da11dc20b8e8b15ea14dc1f58ddf0aae39ec8d583ef1ce520760e1884487d7074c07c437d903a1f92154c1190951058e0b181cd0b12161c1be4215937e36c20b1c08704fe0a340e685890b0e1cd41bf81d302c608e4112823b106a00f407985791dae064c1548f6a82c707340e9837f0c6a021c13f828d0b12161c1f590151606058c16d80f315cd058e067858d0e7602b40578163042a065c0c18193165214dc5908d870a864002622c15f2376476a1f5c1cd010e0a3413f837f0c6a16241678aef202a2bb423b83eb188a00f407980b901223df2622c1d3019e161c07f8ae795ce418c8c6809101720124621cc431bca0fbc6ed4c4388120ff48054ae78b0e07dc6e69185106a26fe7bb83ff1efd0fae31a8aef03a6033c2c685870e821cec05680af02c6065c0c1819315f606ec29b8da70c362bd41f58af30a86473a41acdb11b9a3682181c66306050df68cb83af0c6d0aa605c918301220aa48314197819e16342c38741039602b40578183070a06ec0b1819685b7074c91d42158b0e08520cbcda722cd05ee0bd819702f9085606781cb015a060c1c082a922cd059e239857a82c71d0483081670376459c0b182150049073604382db039a089414690550516373471243218a7632aa0e6c85b21720df44ee863510b618741b2835706f60e2417b81cd161a2a845948b2715ce2bac13f856d0e8a46041c986a71069073630e81cd051a09fc82a828b05a240146228c431b9a39644e789c1137e1d2c7128321230220d636f883486fb0e1c42d42a98e761cd439e918705510b6e93e885a839b0b2c16889b081bb0874034863519fd021e2c4873501ba0b6c043837d211207cc0e68ef31c1648920e6c73503990df604382db01ba3c940f98f1300f23bcc2c4858704b236641528dcb04420dcc3fe83e906f942161b983149e4b0b6c78980f3010e01e406e81f30b12161c12c9267210a3154792508584b218d415283e7210a0fdc9574f1381ba021c0f98f12a10f0b3c16889ec9e273fec39a873d04b20a948428f130dae1b1c837d2a51e430b3c16889f49e273c64733c2831dd121ce0b5905a810f0b6c06e8735010e47cc1bf885b0e6a1cf44398ef31b3242cc6e682471cce377c8da85c10da2413c3618dd09ccf033c8ae80fd1042361a439c7350e7a170c36882fd10e6399c19a83469ccf1cf439a86d11ba21cec43887fd1e260b3c1658a2b0a162bca439c73d0e6a170c3688dd105e3399c90386c1051e398a043c2db01ba1cd4043803d215642248438496810f037416d8087007a16342c4885b06fe03cc078915d10e63c84831911b19520bc46c38fff848e08b47714f218b12373493390851ffe17042018f209fff421439a873d0da2171c6e8906f0d864a22439c03d0e823c641418ee910e6020a043c5870e6a1cf47ff90ab21120e1c04389dc9fff216c07880eb06fe00f48ba803d187d0b6e06e82db1ffd441e5ae82b71429)))) (q (q (q (ReplayFast.packedGroup 6 0x223c514862913ae1cec39a868f070627444ea83a50fd61f8c3f087d90926276c2ac8d070e3526d624e83891ff60adc15a838313ce19e413289df071626d24efc9b3112e226451489e90e6a05c405b80ab137227b42b090931c6a193c2a2857913e206a485149b9815604942a58dfd1c6a0c3438c8ef291a7234c4ef82cd1689234e15b82b513e9230624e90b9118218944d9838706f60c1433c8619016e3bca460c36313b922a61c38fed040a2a82250c2831c6d0b2e24e84a105720b2c39a851315b2081476d46798bee09da250c63913ba484c7fd449d93661274250862b11a6235486b8635152218cc39e86792366141c54446798c562a442868a8089431274926862b0c6618d44d982cf1186230453190d71152499c33c84a09153296c2ee873d2512299430384a1236640bc52f44a18a1a297224ec62b1366128424e88a91fee499c4dc86790a2626524dcc62b09422dda454c62b0942493495288a9093922ae00980d722cd22a631588a9115626cc5d1862b13720b342888a08937318ac485c511172d1276250924d0c5618cc31a89b30e7a12747fb85131216435c4dc91b30a122fc24dcc62b16ed12764d9862b251212849268735254a12741668a17038e21143f587950a22282484e80b7137227f42a780ab02f2182c0af8e8d0aae284224ec62b249a128495289b3115222ac86b89ef13e607145d387450e6a427455c8b870a9e02ac305915116f2142c177849d173927be31584a1249a2e5c28892a489431cd42508b7b03a643b44f74b7b8942493431589b3115622a45bd8ba3a4ce19e25bdd24d16f63c825c9c62b24cd2dee16782d122e9128625089ef10d71cd484e44a1859e49343158635136621ac7fb89ef0a26242c5c98ba915762e2486b86070e8e06fc055854f10c645445d184a116f540be1f1902e93df0b3c92685130a1e2e62435c9b30c560b44167924d1e4222ac45489f7136a435c4359087071a0bbc24e850b13dd21ae3a5867d10d627a2546c507151926fe8da828b137d49361d7862b249948ce146828b1c1112862ab84a124654af62b08caaa57719f443552b9816a3bca95bc35721714ad61678a62a4174834905503985ee0bf4130492f91860d24497490b92b60b3c4ca489391260d2444248a9921622a4166895692170b3c16888969157242c4ac82cd1155242e16782d1113124164828959058e242a482c2cb059e2412802d00520714ace1b290b8a5630d944de51858b9e4612957c01707cd4a9e07d8637a0e60fe212bc1e303c2095a2ccc5930b3218da683c64f0ae514860d584fe8927105c0b086e1213e124c2904cb982ba32e2249c49305ba341a951c55d21454a860db80fea53b06dc07e522f86ce1a6c917529b86ce4a5634b86d2a51317b430950938d42424a93cc1e303ce0cd2936c5f718a9499e2f68614998318c46604ed19da212c4763523f8022007c05c523b83aa47f233cd23f21250bae1ac820b05d5127639d873d093a1a4433c5223808a04e2175c2eb0669480e39a873d06ce1a2c36851b3893a13fc27d814907cd20861e083bd09f50d761ae91b3041620828f9c2eb066d473e01e8082a33f1cd439e868b06b61b4a7fbc1e503c6418a3fcc7f9048a48725c8cff7172140be1eb902e994302ac6505197a32e0b2415989dea32f2b6415b89cca1e7123c32a4dd18a02374427d4807812a09e228fc51f100e361282ac5390362140a7fbc28d1fed26ce4d9923900ad3fde7be827f1e593fbe0048013039602e2422c34f108933d667a82c705662d1267acad9056a2be24e0cde307c60f9c0048063138233d2771c23d044a367a4e0d18301f109267fe8ff707e23fba117c249045e08ec77149b3a32e015c31590551366270415a90f313bd27068cb90551366270487989f4a32f015c31589c120aa144c895518d9bf23bca6d8c27f1b6146262e285c3204539663a2867d1cb145d628889ec90d702ac092886aa0ab015c4d989c10c560b3415b8a3f21e6144c5a24ef3a0aa3bca895c99f056a268a0bdc12502f543ce1b3912a8abf157c8a14adb88e642d2568c3630fdd1e2e3c5815a9383484c4d9486b8c16153c0bd886b0e0526ce02b862b136626f64e089bd058e0acc4e949bd938226f415a89c293830b2416682b715a126ce02b862b010a0e1c879917513820acc4cf89b313be01d42f189d5016e02ac6b349c180ae18ac8ba90f3070e26c44e6899d037e2714055838915b6182c2a787451381461e17387fca2eb015c879862b056e0b24513851315b13dbe7bd840b1edd446e0a5833aa1e71a6484b49c1a2a20dec4e04adb95b60adc4e74a45948a0acc51b50b385960ae451350a5a1e6459a84bc7350e7a0d943684ef58416096270fcef50502387a802c2cb200940e659382c9142938ae81c8e1104fe38aa81cc28b05023ba27f6c9b9056e2ab20cbc2811c25015e02b81971e4b0e2430b4e2585720b444ef4dcf835214d20cbc0570b761cd439e86cf1c4a065c6e78e8994c20b344d64dcf80ae065c7128735152214346e78a809c4b015c2dd87350e7a1b3c0cb80570e6a2ddc6e785132549373e0e985770ac2185a5bbc5130a1e2f9a4f5c34f06822dda401c56109d9065e16780570b761cd439e86cf032e3fec31a80570c2e12448a380b705a23c844f589e9136a177423d80ab1d11065e0cb80570c2e) (ReplayFast.packedGroup 6 0x15c84981d3071210141c8907701f20f2c067837f0d1d384677482891c21414e8298287229d414e70c82891ddd2b7e5168aed06822b7a7a9cf191cca0a147b54ee5a0a60a1c82b4dd19c9e3c241428f5e9b43374414482911b0136566ca8f531e6608a46fa4d959dca36541158da09dcb090c7724b3ba22e2cea820c649226d40be6af8d6107e2359a7a7c5e30bc22f9a771c5e30bc22a42324d1170c9108fe11f82291e9d35fe2de9266845f08bc7718d7ea02b2b5457882c31625403e5168b05069e2bb2772cee5046e3cca7f7c5b71fa53fb67e984d11d613eae7d484c91d4d3c867d58dc11e42360a7d5cfab21763b7a7d5c24304523d227b7cdc10482360a0ffc00d03fd3c86121822b1b353b6e33086849d8f370c6c182871b453a1e7e082871eb51016202873d1c6a05f2202c4051d0e1a3a751cfcf0826370a743d09322d110163a080570c4e18a4327860f254e233c7f78cfe80af499c02b85bd0d1d100e2018dbd1f7e102c7d04403880a100c2088db8880b37042028fa4919f23042fa80ff119e211257ec47b15f939be2b085789c6b1a5c6534dad8bc617845e64b43968636a46d784031b592d0e7b78411168537466ac82871aad36c61428f7e947b35a451e8d948cef19dc81184b3202d19de25884c52081047e33b811e974316cc8474391a4721cd439e929b07212d768e5828d1d160a2c8e549d59e02256e1488e468723296c849895b00f60f340be83910c6a18cc6f189c193823ebc1f78fa493830fec2038f9c92b71cd439e929b0722296c84980cf07d645a40be868f8d1e37042048fa48b331664783468f8826101c6dc45999eba0a1c7e743918e6a1cf494d839100f2296c39a873d21261664347911522261564245895a8b330e4452d909300f21cec39a873d0e361564889848b0b32256e67f895a915322a45ae8fa507da3eba454cfa11f560fc47df43918e6a1cf494d838b072121ae187826087230b6c39a8a5b03a6424c24591150ab221ac1c889c1174121ae1ac83051152096c43589d523f2381a2c2c74f0b0a44e2683c1e103e200925a0c74f0c122d02559c24908060fdc7f54a1b95660d3c50d4ba9801e007405c4ba38bba192a5d0c73d0b32256e6e889d0925f24bc4ad4b9d860a097a5bdc1f30c292de63a783a894cb0d0c1a78a4a925f29941a7892e94b71cd452d46498e9e19225afcf97080e3e325aec3f708063e725adcd671ce20fcc73c4b43880a3dc25a0c64910921fb41d34b3f9086191259dc74f0c892cde39a873d25292cce3a78645222e44da3fbc35924f2052c6ef91f30fed2ace559834114492bae0e381c31449256e4ad88d68abb157438d48539cde403c4298453089e404255cc55b222105de2a68176955b181492349b5936a4602553c1ab0aed2a2e2ad914293ab1d044ea91010441047e08f84a89513156438d49e5807a01fa4d0c9e513420d3c1a489e093cb27d44d7834113c929f639d873d20a9286e50e83431435299649783431179256e4ad83411269296e38c911494a716ec308487382da21ca527c1d301a2122c07e43a58e9e0e92522c33704a60cea51fc1e70236416a508c74d074927ce08a813893e310e4763446b81a211aa4f5ca4f068629824f3c9eb14a52756032886a93a3274428485130a1e2f8a4e8ca7d1506141454549b98b9e0f8a485c1ab216d23060d592a09153174412d486b8e821cec39a849c811f023c04681ba908b018c1f347759b6236522fbc5f704f1085694c827f051a0852370c0970375127686e82208723174412f417d893a05f44608391216629121c8c49d02fa230439a877507210b2e2d084a882fb127439a82cb108a0acc460817d06fe2c9c454837b071206fc5758b290e8a27442a78b0282fb0e440be88c1108a0ad4165886b0e6a08144858ba482fb230442282b505961cd41c88205174a12740be45f5835246b20bec2b50e6a081455c81bf13661cec0e9817d24ce2e1c84980ab174e1d142a7860b188a27445d08b790aae05bc2bc8e8d0a6e122c2fa901482fb0ad439a820515722e5c4ea8ba7056a2ae45cb8b870a9602ac09281bf070605f433c8b790f1e09940ae87d913720dc44f386e11d4615645d049d593aa2e1a4f7c6250c31279e02280b913b7006c09c49d7900213b24e8d1fb02ba27443ef828f223d2116165849d1182275c556838b093a23041658b4b13ae2ab45ae873516be0e1c3058b43038e21143f2883b1cb242745aa49d785961274460839113ae2d7c4ed873513bf074c87649db91820b2c24e8b5d0a222d524ebc1bf059612744608b5d07221cd43a281d31696182c2a780ab22a22cdc4ea8b5513ae0dec5a149d78e8a06fc42287e51076476c2bb855716b527563a292ba93a706ac94e48c1a4720e464608391056e0acc4ce849d2426124a460c49d0722124c4cf82c92426289a249d12b056e0b3451f4391893a0e44460849293a347ec4dad05d248d124e28988d2872312744d983891ff626d44e882cd0c522cec05f81c5167211e4053839107162a9a1c8c913122a28a41c18b3307221a3c59c8629167615b439d861d02e2057405b89d3167a04940ba878f0fb2201440d87730926117409f8b41082a2cfc2ac84a30a61274e59c87350ac2424c32785791d0e06a42a290a3168127464da849d0712234c7fd89b313a60d3c3a681c7111a)) (q (ReplayFast.packedGroup 6 0x330406d85510ad211cc26a85570a424b6428991f287c345842a8856908e60f8426a85570a42444c509851313550f8696e85510ad211cc2bd9113035606b40d78a0709460f825cdc5690ad62e6c1a78a86a5bb12b496dc551198349bc4084859875221643644443998234542218d4c998311042238d1c979312045e44c8d877e16ec646489f9a3a12c425f8d470a463532359c5510947170440843e19142227c1f086b30e7a330425184fe8d671bac3a1846d0d66108c2d145978aae4784237c1ab0ae90f862c9859707c211ba66fc4ad07a52fb62608cde88df3304234846f084606dc95785a28aa310342a8881124aa103c6104a0d8ad615a4506875d17da12045df4a0d8ad215ac2399113141914866ef86af0a414b665368483135547ce5e48483142528365068483177d457e3aa91f28ddf05bc8af46eb8dd61bbc2d152d781a211ba1e9c04b07a54b562418a049aa7003c010813893b7002c4ed4ce9898234522a9c41d02e61ffc4148552879f0f3c2734cdf89923192646c5f10b450be667482f919f1315e0208c8c8aa3354c40885bd0aa210346a747898516337a2a8c5c50b4a161c2068c93081e0fd46108d2724e2103c610856908e646ac2a88d4309a6126c6a584470dee2f2c3aa85728aa312b43308551092a352c40b880f09be1e244258c69006e042c62b47fb88361fec9674551888e15428e5c75723954b4e3ac91caa5a3156c685441d8ada15a420e50e389ae438a967c569259512562b4856b0cc21252408c401081a34622a8c5690ad6198425b8551102212522a8c5690dee12dc2a852cd8126009286ac091004912e62b4856b0972198486a85b0a5971bdc2a850d5a1aa1252046c08d012611b220dc56d0ad217a420d52c98482363220ec08b0839354e2068d52a58f12b41e652c582e6154a961c41d0ff71fec4124c118eba15ca33cc679182211b2960c39b0d621d0a95fc62b02514aee3ae848f0cad3f36169874f1f99175e03485d6a5431abc368504b9366195a70fce1f051609fc71d4f71801e007405a4f6da09608826d4cf6d1ee20ffc6d445d78bae0f9a94ec75f0c5643f485c835706c60e241bd8c27253a312495052af8d6e14022fdc3770bf54a9e1458f84a53318ac41c929905594a961f78dbaa5430ab483380d7043d4a7600980d3043e20e27dacfcb1f6a10fc72546738ce619bc3a145038d661d0c3398502a537134c8a5529981a609ea334c1bf03822692333c6690cce1d0a374c6e906f1450616981c908fa4502099c131026643c294ac1c9059a0e9a93cc7510dad0a8606482a0a49b188c0fc884ca4971ab435585a2a3f714ec2bc50a78eb60d9485351b5839246d28f9c5610ae5472e35786cea36b489c07351b385b22de28d6c4890c52466e3ae8656994f1a546534da5859236928c4c7510e3545d63a98656a0a71a246534fcd8c4202f41c84fa99f9a12fc7d4500fa01e414c12082351dbd26e61f189b922a7174c3a1515183fa0ac431a89b8a29f1d642bb5149a4920094878805d0561450e57c89cd05b22c9a7a6c22504723d32895c00f002e020288fc1c920812e8e0e483a68e971d2c5d15117a44e0392843d117059a421a88bc9ed059e2822843d087172d415e2cb92ae9d5b452407444d1a0ae3e8c7e684d11d592fe62c38bf8a203020402c805f08dd43b623f924aa01f3e5c8078ef8a1272c542ee8b128bf307040518c44884f17e42134f5d8bde184a325c2d50c3e11ec3254f218e62194a737c7310e721b3a383c7390e0e329a6efc7590af504be3a79153074504a63ab8656800304bc00081289b2f042c0848fdc9567178432343ed9c9a0a147ae424984922acc7f983ed1ff10b161628d96907b0ae441e4dd19de637426bfc64f1afd311e3aa8e6e85d71ad41754b378b7e462222fc62308bd157e373855e885b1aec6ef421d8bae087209bc1370859296e2b68c468653042c1944391890e466a02bca5b00ae0e4484991aa87230e4459b817d00ae1cd47898f20a0a73d241138f0681bb174406e446588ca33fa814c7150629403e1158f429d0b0d2c1a68a8295a70b541618ad29cdb39b47428443089610c47354f7da01e40a47be8b88a0530d341a88a58a023074c2bc4fab8d8a1b1c7e84f7d869629c2799c17d13813cb6006801501050e4691c83908d3f010482e43918e6a3c4c02b83910d3e1a8434b817d07a23c8685d89c087233cb41c8805700860e2439e808300ba016c6538f209e5b0e2402b90bb07223ccc1bf89c09d17414c7be8e8b050a3cb2799c39100ae1cec39a8a5b0706033c799862f05ee0c1c18291ff04f6459c7798871062e3b943d84f33807a30fc8524c839f5613142638eb28f633ac47e78f8b19063f4a126c24d0f621f9a6d8cf331b623a3a742ce85086611148084e859ce610bc7425007a052401c1fd9012a053101c1f79028a1cb003c00b8082a177017c67f4ed387de101c20090288c93071c324486d90da439426384b11da542de15d8b4aa16716f492a5077836214d2413c5510fe7209c3f9505d8b7e02ea224c449089e3e8282bd0571d66132c7535057899e13347d4505585760b545aa4057a472015a708ce111ea53c86790836a9ba33b946e84f7da0a63df2790c73d1dd30bdc19d4b3b819e03e2324cb3b16f108be1178f20880b19245bc42379b6e3e5c11b8f4280af) (ReplayFast.packedGroup 6 0x282461b8b12988b46dc0884c3785a62e5a5fbc2d705b22bc25facec909823b0a5f8c30f04aa1b525f1c30f0da92f760f2805f077a00f486a42bfa0aa2cf415f8b9697b726cc94440958be602525eccd25016908c65e28ee104623c5a5e4c65502fa45d430c4bc5847a3d3252ecd25017106760ce8a5c88db1ccc39e8656865312d41944095989209dc04a82b0884b10942364b638eb21abc36b4b39819e0ac2576c07f0082096256dc6af09fd2b4e2f98ca8955b1d647894a91890a4762545c6f9217e191253dc6bb2235170e2e180ba941f11842eb452989e23f62213c529084d196e2598fde87670ecc23088010012002c94783e68933196c24c49af8392028c7564405a266038a161c341058610124b1c547188919e613a80d50cf120c641889cf05b22bea418c2d505ae27da101c4cb12c5040608081db0cc6042441887630406327a3b4c4df13b5117622e89af05a20b34548929d14c5177e33882f488bb117495d8a91075e4ad222ec45d14c60ebc22e8a63070e18d453d89af017e18ac548847f08ba298c30e8a25038205f45388e810bbe0e2454a45df8e8e1da222ec62b152218d453d861d0e9e283c4d782d908fe072405f85df1746295c3f5880b08ba10fc5384a0f941e015c54a4a0f8c562a4431a8a0f14f5295e16c847f2081283e39d861d02fa181c5078a2514e211dc8608cbf20822a3c42381991516202c8b54a0f8c0e455423b8a70940b02ac5b14a01836e13f242fc661021649923eecd5521711eee04982db218d03a64f38a9081c7038c0cc80e88dbf1d240af854716c5177e05f90ec86df1c8c1b7419d8bbe2a040ce89a915b60e1c51080a3038229a490986091b6628c22efc5df15a228c22efc19d13520e1c51080a3253a290c15b80b7044626a404280731ab50dc615b80bd01c906761d7819d148609941bd8a56864b074491042b38e8e2ab20cec1d1033a39fc1c48a85056606741c38a2115061d141ab837b14ae46043ec885f248e181c540829d8ebe42220cec19d07122a120cec19d15020a7415c83af14850ace1c3832514410a76526819d15020acc51886070e8e074491083af1506290c2ef81f90c420a743dd8644864b153c53442b38ec208120cec75f040a0acc3af9089067a29340e88a3124420dec1d78a8314ae290c35381f903390ace3af83af040a290c1598a30833b1b7c132819d033e068c1b887dd06491efe06c82a98ce60aa2370c27505370254370419d84ca1b7c14d87bf0f7a1f4c3ed819d0649252634b86d486bf0d7c463c6b10dad23164a5894900490b2e46388c5004906062ce858f0c31047608e8aed16720afc5c3411d95a642dc58140cb9a16032c0c781cf25a215ec3998737140a060450040cba5a2342c2b181cf0af61ccc5028a010e6e48e48a382cb0196064c4e940cb904213fc280805f023a06ec06580eb019e185c6e8838104e916860f28dd08597451c0e78ddf2472342c2b18a0125a215ec39991ab0e6e20840f082cb061e185c85a830501fa033c5078e6d0b42320c28781cc8b43185c6c7920717750b2e07580ad030a426c857411d823a0b2c0b241818302274c27f8bc50b42438a5e2c82109fe06ec08a922c869b0d347884b8f95220d2c5d24b318c12182c5f44a778c12182c5fb4a538b3616343084a138b0e0fa2507ca4f234a10a2506ca0d0a0a14345e14a0d976a141c5dd4a05815e293c0e792d11a16158c2bd8733015e2804506800d1bc6164c2548a04941b274c2804a01839e377c685856313a126ae699821d0859259e3ab83610dad1d9e1748332852f28a432942078ece081a089c1131a36331c147828318ce30da089c967198e49a414b8cb70502000c0fb811302a20c1c12c41138226339c68b80030e6e0e6c39f839d060a0c3c67b86d11a3e0c643618b3092cf331c9348cb712ce30dc858827f18f5259e6639269050232da14bc003052e32da42cced1098e12d480b48118b124202395c10b097a126633084988d6700ec01c8e968c771d7c32945978df61c943224551835642aa237ca290cad0f862a8847310220f842cb85210b8215d42b981a90eb211bc33584d90d45165e408855107c2155c93743e1902215441f0853589ba49ba1f0c56d07c215a423990b5171e154433d872703361c842ba857303a629dc3ac875d0eaa28045ed8bd917ba0b641a783a90c76259a290c7550ab215ca237c5350e6215ca221c03d2599108e8dd86fc87c30f843b087550eba15ac2cb852108462f045c18bc50aa219ec393819b0e4215ac535834f0c76259c508442388de0f843aa875d0e62154423986b30aae46f42ba84230352294c29a84d908851ace1f087550eb21caa290c59708de0f843aa875d0eb226ac39a85510ad611cc5f88bf3178612143028a0f03a6431c2ba85230aae4a1c2908be28b2f11bc1f087550eb226ac399855108e6165c359446f87c21ccc2a8847310b211bc506485987c21d5450986bf0e5726ac2a886b38d661a8a237c81109b2137423784fe8c77154433d872b03361c8431d863f10b1284e1f085690eb21d745e48bf4940f074c2ba4a0593a613fa4d5c5510d224b6a44fd173074d148644f8d4709c212d463644a38dd6168c211853687c345841f084a30aae2832251c3e125ba15ac23984a322262812251c56b25ba0f845da80db25a90f861f091610aa2))) (q (q (ReplayFast.packedGroup 6 0xefc7f08fd91e1e3adc72a8fd70d6616e425d90cb02a5190e1dd83bd07823f741f78fe289630f0432184b1098e196c18883011d71196e32184c509620eec1e0886d05fe3f9a321c3bb0782190c43682ff07760f0432d8fdc8c870eec1e0831106023ad425a8fdc8af31ac419a456580ae44c2298c6b112cd11a616689ae88b317fc77243918462403a159c2b312be230c159895f0722007c008912f01650e4644c82b312be11a41c8856508b10e461ae8391124a0eec1df853088d30acc4af855f12aa0d741c88925077e0f042348e450a323922298c3c9129511a6234835d0722249472544698566257c2af895506ba0e444928959122a226405e853b0aca252c47384850382057c07291a70ef511664a580a511cd0e460118019003e004446283910566257c1c290bf129d0e46840835d07760efc78b83c885670acc47383910ac61f121c8c94b0566239c37a83911b1e256452986050db2027c23982b311ce41544aa854306ba24541df9037082e253c1c2848b12b222644928747152240747ff43918566239c82a89551296150c0e786f5077a0efc2bc917f0e6a256452984690c0a40b44a7903b08b240da159c6f5205e252c0b8801f077600441df82b312b20e44736923901650e461ae8915070a253c064894b0a9e05c400f83bb00220ef41df83c108e6123c44c80b3038202944298e6b082e255437785571276254485b83c50f2639a43be83fd01c10e161de83bf0c52122423442b386ba24541de83bf058a2264159894f091611aa159c35d122a181431087470a9e0efc1e0886308ee2554377893b056621a4433880b1086117c1fd864286bb0eec1de83bf07823f7c1ae838511be0ebc4a788e712be0e444ac874711da24ec4a58a530a9e181443189b512aa098c29891310aae29f44a88953078a0f5c80548ed91be0d741c283af12be0e444ac8fdf129e239c0118019003e00441df83c10dde255443188c491bf0d741d7835d11871d540e985770ac21f164a8850f1185157e2ac87c4872322cc1ae438586ba22cc1ae8391019e007c1c2820b11110e161ae83af070a257c4ac86071fbe253c2c6859b0c260efc1e089050abe1bbc4aa894b082e3ee22afc90512be25643a3861f1276252c23b8cbf218220fc4aa883b1e3e14ec87643858b1a166c1c2861506ba007c2cd855e870b0d7400f859b070a157e42c912c870b3f7c1ae83af129e0efc2af89551296105c1c880cf003e25643048fb9070a24141059166916718ac95d439186ba033c00c801f0b2a0e4410f88898702459a1c8c01f0b360e4442cc38104f51b661dd83bf10a6252a1c8c35d019e44b41558391039616342cd819301f209446e887190c250e461ae83af077e0f04898873b0db2255439a873d225a25642c6859b00ae257c3098607072205f486a439186ce1b441dd83c10d360c4442c895086bb3a0c1ae929d071222247ef88b3070e23b447e88f50e8e484c1c888de91670e1c45a4391838a0b5e16b80bf0c3e0e423eec32d043d1e3e30c8dd086bb3a0c87188b3253a22240518171003e0044058853b1fbe16342cd861321de0d743c782d11c9e181c4b8478f8b1a166c30980a302e20efc1e0897912661e3c4c786ef0fb91e3e1c980bf0ada07040af81790f1e1dcc09e88d4a1df05c400f8011016243bc2c6859b0c26007c9128dd091670e247414889a53a22cc1c38888916744cc1c488b2a267007c0088171016216342cd86f50c260dec3eec01f0b361f7413d90ef1ba1446e1828dd0a1db181c92350e399563a0a4b8c60912e143567dc8fc70a323f2a863c3bb078204d4272453387760f0434d84e28a630efc1e085330a6206cc39d90668f8b0efc1e087c4a05f16342cd86189d0722647ef894f129640bc473905512aa105c84080a71cd70eec1de83bf1cee39ac1f88e82a05f252c44c8019003e0eec00883bd02e2029405988c300fe01c481750bf9132252c00f83bb00220efc2b285590ac2239c059895512a2029420b83c51cd542de0529128a103007c00880b4a03b0eec1de902d07e6407282ac55b1e3d3ffe423877f01c53f7e31a83bd077e03642384f4d8d5e208278fc1690a653c5e44c82b71229164e1de83c1027a04fc2c94f11904225fa2c9c931086a25fa14bc5870b260a5a770d16924e60652768c4890ca93b263ae90fc9d5b07f48db8420978b017c5e28085019e3a5c8e785d7149e021274bd1b719fe0ac2296c7430a5a12a2387c70f0e121d0a740c5bb18f5385e34c86d49b6711842be4bc5978a0212254c6730951363e3ae911086770b9c19d4d47891a195268fc5d30d7649c25e2c05f239e293c5e24d1b8e16309a5e2d1ff00be0f9c2c882790b26161c5e28083008243948e7821d077a346c66083890c26374268dc48f0eba11ba68bcd171c2e00d478f4d17806600ec7354d0b8ba61abc9384bc59a2e342c07b922106fd08c65e28fff0461345e2478d0b9a160c941bf4d0b8eae195c67bc6292175339e0e98dde998f17b42f7874299830dfc42d817d167132de3159174942f285c1698ba6993f0b544f64c7ba1ae168c2f9906682cb05940e581bb01fa02b48304c6d8d6248c2349c5ed0be644c2139c2730c5e44c2212c0d508491a2634486930b45319e69291e286bf1d6c1af4a1583a603f24fad143142a0b5c16a89f4942b28541698ba4986f) (ReplayFast.packedGroup 6 0x2ea47b8819324810eee23983bb1752064c8bf43bb86de060438c875322c10dbe0f085a0847f08fc90988fe847f22e41dd890f027a0dbc1bd891103c60d1432d8551214e238435986d90d4608fc09183210c851b661dd890f11720d1435990a711c20e24494813d06f624440f183110d36246c092854d1d4208a432146b3a14e238445c836f03c23c6c188869b1d32049448d455186ca196a1ddc35703ce078c19a83330e6615421b7c36f070e23821b7c3bb071224a2191c36f06450eee0b8837b1222079c00b81e1003a078c007865b117206fc359812306ca15e4487832114921e54434867712460eec14e88ff111a02c403e8345014601bc6ae46b38cf60d94351c1e703c20c5233bc74721d9196e45c8513124d190e0df878b149112ee0c08dd082df05bc25d45db83a635922dcc74d2369167e0e7856303290b1e3a482c70745166e381871d0e0116561b480848b270344523458d812645622afc64f0ca2199a299c6ad0bb114a602180808a3718a409444bb83ce079437983788963070c0e08896895f39147cf84511f7110d661b8bf7193e271a211c74f0bb50f062428477134d0efe67291b2877b01c48da43bb86d209621d8c7e907410e163ab86d086bb028c165c2651c4d0b166d08a3c844b1f543d0420588163dd20c8c15f0a8a2812061c33d21710046715801080473d5c77c82871f3100467ab8ef9050a38fa003c3bd0782001c0088821003f13f43998aa68033187c52b4011800e167c2c6859b0b2a006446680112452431c4c5851112fd004600383bb07820044271831109c9004600c88f10b3616542c6859f119a001c01183bb00220f044bf8139024a3b3c76184af1d81006600380190a6614a200cc5090a0e235a003c0192472001c00f8011032602ca00cc0190186064200cc01902e2164a0c8c643003348fc003c019000e0eec1e0830f061a13a200cc0190b3e16342cd859503223d342af897e8323064428682051315077e3a491b4826f1034804410d87ae117a063c2791ba1001e0038019877a0efc0618385247214a42b185570032142445a88d1119222141eb8417014a39da061c50701861d6429485630ac2155c52980190a12235445a88db11a2181425d841711923f7c78988bb058a221200cc0230032007c00885090595030e28488d6800f108c00380230032007c00882cb1e9a144c4b64007800e108c7a6859f0b1a0eec1e080c3018e294c08688b511aa236c2b1860511961a8c33b410d9e9a043428984b0821b294c2cf858d07760f0425685110d4626642dc8994818f44bc2b088b50a1e23ba061c423000e3d3409b850f021a108c00381371e9a030c06385131332218c4ca413782e20ef4410873d077e0f0427e81b708e206c439c853900460eec00888d11192235443188db0ac21c5c465813910d9001e1de842310421cf41df83c109fa06dc23881b10e7214e41ae8393035604ec3998f4d086a04dc29d85930af648e4239820503be234446488850382001a0efc423077a0f0427e81ab040a2084399857b08e648e409b859306ba0e4c09d8f4d086a14ec0df80c3000e031a086c5610a262612063c3bd078213f40d883bf10421ce429c8f4d0a262642003c3bb077e105c68b800681870ef4410873d077e0f0427e81b708e23d34289897a800f057c2b483b1000e207c41188090fda1e648c780bf111e22bc4498224800f057c0ef882d0a361c94086925b14b6205c06180c7000d164e7a682050962144c45a8563119512c64c2856311f108162878f4d0409108e2c985610962262c4c687450a760eec1df83c10ac6155c4788969130e1b740af865b114a07040528963084617fc33d86c509d20c1c6f2465b92d226341dd83bf2472262452988631cda122c4b944b18ac2263429d85630eb2155c4788969130e12c40af8973082e218c8418989104648e43cb92451149190e2b185928b73181433b459392fe167c2c6859b0b2a157e28788cc8a53142428288ca89770ef41df83c1206a13c481344b19fbe3c4c1c2891f114a0b144c443a5882e420a1aec3bd07823d3421a88bd0a2624d2112ca1106b9081628688d68323261428988ca82a708a41128db482831b743a486fc826f054c0a084b1074a04dc17f83bb03223c349538e5283230ef429483ef1caa10e44b441378282064425d830705fe0ef41e084fd035620843998f4d086a0eec09b83ef1faa42ac49741378a5220843998f4d077a0f0421a8019077600447ec8f0f1caa3f5c20485b9087224bc6e38137040a020a294c3bb077a0efc7ed83ef1fc10e9617f83a48977008c0088138874b0e941de83bf0782141c1f78fe11e1e3f8c72a8fe50b72198487d8bfe874b0eec1de83c10a523f720a0c15321d212ec0a08314856747c490f4141867a12c42c6801f0b36232c2c9855f126205043e787e3074a0d74159827907121e3a1d2c1c7074a0e844c182cd247222822afc3bd078210d41ad897f0a1626120a0c32302821a9478844bba1d212c446584b10a7612ec1c4912f0706157c15988ef128226044b2909f2372328225dc59f00460ef41df83c109762614285897f086a0bd437783810acd12ee7a6850912fd054e258831106120c041dd83c10c8612ec278865b1e1a394c75a8fd50066365c0a981570f06203c1ef857f24c208e47c2465b8c860fbc25dc3bb077a)) (q (ReplayFast.packedGroup 6 0x69a0b0c053072a078c0f28161034e0c7c18d8f3c82c3078c0f28c9d063232d209dc14f085622c41c58887070622540ae83890f16167444b81c300a60e540f381e314f60ccc451813b0ad6069a0a7c053017a0eec00e800f02c20e241c1838b01620dc40a7826911d2120c8b8426987161d3447b83671291053e1dd816107120e0c1c5801d001e02c41b882691276014c05182cb09761fac3bf814f1afa057c2398521128512ee5d183a10e9a1e0c1a088be829f028c02980bd072a1e543bf817510ba35f41f081a7029e22fa165c0a302c20e2c00e800f016224ec02981e505950dc6134893b00a602f41ca81e703c607943c788e51272028c132859d185a38a471081a7063e04ec359892c84d307240e088e482c310ac0b081c9038225741c388fa82c310ac49d83bb02c2251c0b7838106f6264c47d815f0146257402980bd06e2217403584bb0fd61e5413444bb83c2078c1d0833d04b90dc64c988fb02be028c3bd879104d31c040bc4161885624ec02980bd077609a413284bb02ba058447d8993070e25742a883710ef21df482f87e9053e1c7c94a43719a5a014c239890706e112ee0298265017a07942ce84bb0e4e20b48618489132d12ee029839503ce078c0d3813b09761acc49b459d80a609943e087df053e1c948b744bb827a2362215c6f512690eee00b800f085601f41dd8642885722944458053003a0794007838307162404058835d11b90eee2d0888b00e222da15bc4531f4d09a615b8269097622744bb847912d50ade4998053113a02f425d801d001e0eec1c1838b01620adc475894d127e070405182650f6a00742ce81e5085625842188e30856f0074007889d0976008400b8479127a2314029889d056e12ec23981c900a61dc4132871d0f8e1ef43ed916f229a057429088f2877724cc44e84bb07760e043818053113a12ec2398945129a24fc16088c90fc61f648a68d2d12e9251644e84bb0042005c00e800f08f2231449e81c90e921dc2381c70312f90eee499889d097611f444e8053129a0b041dd49418382153c85b43bb871a05bc475897d129a0eec4ba4933871200741c38932913b227425d847511351dc6029878b04ca1dc41d34269897609a444d847f12c124ee15b8052920f029c4b746d98fd6202c08644bb897624d436c801703c2078c007807f04b51b664528053127602f489586d911ba241c0e080a301ca1de482f87c704ca0e0c480493ba25607840f1822f111524d625d801d1267003c058836f83020dba498d07b0cad24be1f78e78897707840f28f71225e12ea495c06719e517e62a385f892530b3c82046ed81460b343764927813617f413c49258d6249e2491c61f059e2d0240ec37d1039248610e90690bad247e3a3860523b5135e39e87350da1129e26b84a69237155c2bb81ab23c124660e28071221a1d2a48bc5cf22a5001e0038c7a82cb001c0b24915800e3a02344c0070d110a5e00382969227001c8e44443800e110a251c00709451bae00386ea88df001c2374911800e4522487c007215d2416003924a8267001c09947f7800e1fda481c0071a0d21ce003887291ff001c51f48fd800e48b247cc007243523d600390a091e3001c86b48ef800e46ba476c00721e9239e0038a288dcb001c37248e1800e418230dc0070c35237e003905a804b001c01245a3800e168a46dc55b19550c8e3f387e30fa61f6419148d79c4a441a46ac8d504fe38ca46aceef0502386243ec87d209d21fe145828d1ce521f6145828d1d2515e60f381e306b615e243bc87710fa1b7c43f48d183c2079470848cd8006324411a8c78919706d43a143bf85b20efa464c74917450e962a183a48f77122c3dd455d8dce1572461c1c91f9922f605f914091770af492642038b6a080a45cc5ad259122d60e491b28ecf050c3b348af8d56414a452cd4500a522864818052913302442fd44258c5a1092449c3e118c1223e1f08cd2911b0f84689488587c2305a43cc3e11a75218e1f08d3890a70f84676482d87c232ea411c3e1190d20861f08d3c903f0f84695480987c234da3eac007052a014c87847cf873e286a0bbc1bf02ed1f161a091568f4307840f287999d0e3c023cbc1e103ca3b9a3c9c6af194d1e3e49c815d11c91e2e02982b5056e225a3c1c92b128a079c0f183610af11c0e23c896e8e0315144b742bb8576070c8bc46fd91c6028c44a46439ee2060432146ef9016117a36cc1e103c608ba359c35906651a8e3a492948cb7071c1a58422877f07243a783be8c8707840f282c48b4301cc03a88828777028c36f401983920062134c477090a2272029c053047f3fdc92481e3236e079480c82ab035a1cd490b405383ce07842c7801d0b3a075c0f181e510f208fc48989170776248c30a82cf0c12190c5d4818d032616840b889291f963c247af8f4b1f163ac42a18549006e0424490891b025a05bc3c1891104d21d8c0298dc31bf247da321c3bb0b3a163c30a836e8b430e2c5d445518b3a163c30a81e103ca3dc46e843bb922e190c44680a70b4215441dd865b0d461c64723801d0b3a003c244906b08560f22351c55106dd196e321888d0aa20eec48b823f122607840f289290302466474580bf09122462321c551077607840f2848f24823a2c38c81808b43154411f891303c207941668ef3111a060438c92408aa3) (ReplayFast.packedGroup 6 0x1dbe39b87410ca51d9e70580b48d23004c3b3462d8d220732249c8d30a26124a096c81502590ba630d8d02811b093c0f9928503fa175c03487fd0d761fdc316808d05d2240a102cda90ede08146d5476f87e20fcc6d7476783ee000c0f98331198e1d0c371c6190dc6168a198c1f70006240c1108331011d1b463ab80c1120a1b423b1ccc70e1e1862321c643059a0b445c345ed8c6617b2382c4d70ce91c0e2df923685930b3416480a3152d1c062ea87dc8dfb1bf41678e888dfb268c1688a608da703a416889a08d2303a4167852705721a42359c1f7000606ec4708f6c8d3326cc344463d8caa073407482cf057218f45a2869186922cb2344c17d240623c20c5c015122106160c581850375199e34981788c8727f416789e88bdb1cf439a89b302fa17b494486890da118d66928df28c27015c15845e580be175c74b459d873a16ec48a859d0c25040e0818c948b871f144f1455f8b761864290c60f0ea6157c38285208b4316f430c459d8e1a199a2bcc049016915461ac92848a63030426b452f8eae433c298849c8a4f2d1415c8ba48a4343742d144f987f6390a275cf0b209a3f4a26ccb5d13aa3f0207ec1af037203f21b7c15706dd12ee04b88fe8963045c0a640e993ce27ac0744455a416115222cc5b71b1911569068f988867045c0dd442b97221e621ddd15b013e235478082851eb50d761ae83bb1cf60a147bb43bb850e0a4471743718a5e232a1b7c31910dd0d7670a8f2905123bb2191c4f923510c7e2ba8573035648f218ec4d924dd0c6e1a0834f16e10bae67591f885cb39047d084331f3d0b8e45490bb08050b860f9861885bf1d5c87e42cb8eb2231a15ed2d7220108ee2de8006844f07a4113823b047a37da15dc75522c50a7e27985250a4e09f63a1892b08c909a602085c284cf1a4448a42658d36090e1b386d4844f3c2c7e882431b89082639e85d3218a0f9a0fdc33d19de1fe47b741ed92560f9a0f5c37305ce318a0f3c6630632374c83685e483af137492940878b6a43ec04341a386c635ba0bcc5bd0c2905be0048bfa82c30f341e580092115057605f862305820a7a0a9c635073a1efa0a7c559202104ee06086d2824f13ac46640c588aa082c17581f103e61d9c478891281831a6434585a2815304a490188e680fb0874699401d95da021200bc14f02ba031400b837b117d005e0608017013e0dba00bc01700a6099c0ae814f015204ec15e80c102c205bc093801c802f02a4029813b057a088c0f3801703c2078c0078f411dee01f40a9401d82ba053c054805302760af40f0801d03c60794007817901620e0445f41799c1e388c6ff8227060e00420b7c15d029e02a4029813b057a078400e81e303ca003c45f83810162383c7118e51044e0c240084127821202a4029813b057a078400e81d703c6003c33182e50f961f343c3816f0162064c0b88127000207ac2678f0482df383c71181ed03f61e720b0c87b110205bc1c0887682bb02a409d80c10446005c007806f00fa190a0a7c0a90276053c02982bd03c207940ae82292209057602981e303ca099479c414f8152014c09d82bd0446005c0f2800f00fa09946d1413b818a030445880a90446229402981e1003a07940078265112a05bc1c0837b114e221c05888970dba151c22c82ba818b02a411188a5002e07840f181e5001e04ea060c0a90446229406080a90446014c00b81e103c6079400783830716053c47140c18152088c0f0801d03c6003c0b883890706229405884b1018205743c788950dfa03148f48e230efa089c1d840c18152088c029801703c2078c0f2800f070622940608895029f099409dcf391dce08a403e8da281830e241c180c10efe00740b8800f016202a411188a500a607941ae80c580a602f400e8171001e02c40548223114a07840f186fd23d221741148e22818300740b8800f016202a411188a500a607840f187eb018202f48f480a30b3a388c49c8227074103063f587df0152088c4528053112e030444a40a980a610ac0a788b107120e0c1c58897112a221c0e1815d0f1602a43ef87eb018344648b740a9829e10ac4588383112a079c0f18795018202a416f889114f615e445188830a1622b2060c14f085622c41c4878b00a60e0c44a826503ce07947aa40a983ae053c21588b10716221c0f281e103ce21d400e800f01620e2444b81c300a60e0c44a826502ba04ec06280c102c205e4054876f0f961ebc3b1879f03c6068c1049075211e15fc17182691ea60c6479f4269829e10ac45883890f16014c1c1889504ca079438a8f608413053c21588b107121e2c0298383112a09943cb41a383c2078c0f285ff05223b74468831904fa08220bcce0d1c5205d40918037021240a43b18e390f3e2e820b0c0530276030406281a3029e10ac45883890f160e2c4438383112a057413288970386007400780b110ea0eec0f081d703ca0cf41848359074222443f283230f6e0b7c17081611c1a05e40ba8e3b052600dc866886082c3053c21588b10716221c055889a8277053c21588b107121e2c1c58887070622540ae805304ca225c0e183bb072a167409d833d06b20e8444188910fc604f482f81a70e5a0a7a09dc14f085622c41c58887070622540ae83890f1616740298265112e070c1ca81e703c6079409d889102c23cec6588f63063a))))) (q (q (q (ReplayFast.packedGroup 6 0x96410685de804f309c1c080b10c56319c1118253060e46dc41c8de301ae01fc01385790516423c3d188370b3e380c7298e71187639d22cfc407125d15e62bc8f1d07f63c8a2bcc407227d1176287845c87e738541f88e1a875b02c41d683f30ea643f42df85f3052a014c315839d0e161d0c48287150e320c34182838304be414410780070ce6464c27389d087e702c41f98ec888bb143422e43f3875a07cc3d443ad81623b241d6838115a60984183879704b60a8c1b1836706123124005801b0b3e0fca254c5bd0f510fce6ee80b10c560e7487b875d039e06542ad84a910da0fcc1668b9909ef144c0ce43f39352144c50543ad84c20c241b3830703d60fcc05b83ac87e70984184830704b60a8c10780b10c560a54029839d07e608ec8a584f70eba195c339857109cd13de107829500a60a8c11d85bd0d1217cc106820b016218ac1ce84f706ce2f2405844f78ca216848c983830f5d0fce13083070af20c241b3825b016218ac3ae86570912175c6c585c305160fcc5ad840709ee357a344c70b06ee35522bcc1eb016d0eb66cc83ad0cb213dc43e41eb916602c60f5857905e202c414a8053061a07cc0f883870d120c14187913120ce06cc06986d50d310a0e102828318851a6637e906f0a22421c05a859e85e30a5402982510d320ab213dd1310e6a4222058c57904f607ac14a8053061a07cc0f88689060a0c3c062913120ce06b406980b10da647f41788875051e0a0c6fe8e3b1ab213dc71b46d3a2621b4a179c2f306f21bc42d143f39cfa39d41f98d6a8af3484c2bc48758daa481c22e815902ae35ea42ec8af11e10466339811910251b4e36a86d305e11f3618684ec85e30bc422e87cd051e3aea3e6ce011ab90c6e18d87cc902b27c476647d19c06382421b8e048f9b0d245b2457983d60c1414a805303e61a240f8857904a2244c59c8015003915e60f5829500a607cc344830504be0a8c3e687d1061e15e23e8c3eb03e2349484847cd83d60c14187857903d60c1412f82a307d607ac182825f041a0a5402981f30d1207c43e6830517c51ed61ba87b48f9b0c3c18689d71a4a0a8c14a8053073a074c05c890f13a11ed60c1838c8f332e5c540834116e51ae608c819309cd09ee792827a8c87396c1408f648c6b3da41408e628987131c26484c3203d17b648b83e68b87170c7628d7907e63b2a2e1c5c308160fc46bb45c39aea0ffc75e427b83d616fc14a80530d120c14187827b226215e636a87cc88670de41c18f5c84f707ac2df878484e71ae435a85a283d707ac85c836303d707ac13d843304e636642bc86d5080e21ec2e083d18d360f422bcc367086509ce139827b086615e401e91dd17b115e6139827b007a094c941443384e607ac83784331b3215e4363920a8af309cc0f584331b3241bc360830910f910ce0be827b04e618d213dc27303d609ec32c8261060e0eb40aa86fc84f709cc13d80b7032648a213dc25b04c209cc0be8d2520de082c0fb830706121bf42e18799016e064c1c5857904f607dc90887d11076190c3058e5909da421a13dc9f705a22e9a139c3af102a07ac2f6887f11020964107820b1b323bcc152885d10ea0a54029827307021ed4619827a84e70964152820b041e01e403d80cf052a014c1ce8433122209cc137809701820e340dd875125420532219c0cf073a043c2198877062a1a5c1c648759b3203dc2068b5c90bb482c779807b019e0e7407482cf0c8217745318b5d01ee21d4488826f1106217409a927291070b3c531920b071a21746b2813890eb21d4905488184a62ce44d992548f6b09cc3da487f83d6205443d84bb880e3662219c4bb086521ee43f92aa902b17b443d80f3102a064c503487b852a014c34c9130902b024440a4877852a014c1b9827101820c5243ac10f10bb055c1d6481580f602e22f6c25b03d621bc10682610bda205494b82a5019e0a54029839d0092024444c8025075621740e5818d03260f3408c84e690df43ac2eb821490bb012490a48158bda07ac0be929722623494366c04920e602e42c483811951199e6cc8659081621fc90490028bdb096c0f5859d0bae122c0fa459d9b160a3462144f78d82055422e43ada46637ec1478e9c87571b2c366874283d707ac1d690b883d713dc0f583ad04b20834107829500a617b41d5859d052a014c2f69067035a1d6440a459d852a014c2f982a30b3a177e705807f189200fc84244f7875a096414a80530bda083c06786930b3a1b540f5c7cd0cce0eb412c820f075601ec106820b0c2e0a5402985ed0e220e7438587430e3244c43cb80cf0d2616740f583830716312400d85df062a04e43e280f703761ebc27b84e28f8b033c50a43ad86ce0eac129817d0f1e1f021d5c7c504c20eac1d688148f8b09841b387c4902b42342bb47f7a1d6175c6c5827f04091f7e3a186af03fa1f766c5828b0fb72d6c3ecc41307f635823e2c7c50f9b41bc28986fc8f8b05f489887c50f97033c1f547c58f1e2b4a3e0c09505591efe35c86b50f7b17cc2d147b581821b520f5c0f115a623d40f583148f5f0e741518797189206ec00d814c8f3b3bc41408e1a8f3327841688b688b870b3416785c28f2f0dd404b8c488f1f0e0c30b478b808202ec4d98913056200548814783808230fa191c06706451dc60d888730dc1027646f88fd0139) (q (ReplayFast.packedGroup 6 0x1ed404080f505e7164435942f180160dfc130835900160dfc12d8617250a08542ce82ab98aa012413dc589100109c638587110265062e86e8f6c826707dc001832d06c205f43a140dd8eea0a3493b4081a4fe06b404040c181ea03b40dd40b186b20982040c8070b223db2013cb9d04b5002e01380c101ba002c80c912d21ce18ac0588081007a14a417840dd804e0304005813301ba0212099c0270182002c14a805310b644c4831873d0e6a1cec0be86330c5e04cc43840dda262418c0e8827b02fa18cc73f8c5c818303041c480dd0016009c42d913120c626cc31786150315030606080dd801643ac80c85d7004e062c06e90c92162068e10282810fb503760059019031643ac2eb87f7184a0186179828b05021e7403083ff1b01030600580dd0c2e062c15680c102f9062e00590eb004e175c0c540dd8016009c42d913120c62f6c06e818b90de4324141413b84e61d0a099c35b0275030614a8053244206b415590670ba218bc06090968163004c0c5400b804e04cc00583af0109002e00592b70265002e09982712132002c01380b1065e43240d1900d06f622ac91081ad1d2d0cbe0059296816305f431d90050562366432c85e30bba02c4166c07113950ac618290b884e304cc93e83af0265013e4df828f051a013a10fcee90671068e0d187da826704cc0058ec88267009c42d80cf052a014c1388133056233044d9919f11e104ce013885b019e04cc10f8ddd00ba48045e282cc84e3009c42d80cf0266087c6ee800b052a014c1bb8271056218cc31782a5818241ea138c027043e216c06781331bba2f1402e8add08b9087e0488133043e009c42d80cf1111087e048802710b604cc057829500a6072c1ce80cf030606ec4708da70b222162099c02710b6033c138821f02661d448ff85fb065e0a949608870865f0a5402983f3056104ce10f8027001604cc5e2817d19820ddc8f29201059b1e0c0f5421f804e0b34099c271052a014c44c91f9043e0cbc09983f393662172197c02710b60cbc13891f9012202e40238049007a087c660821700161eac2ce432f84e20e0c0138091017200f402483f91982215c490421f91320244013885b019e0e7410f8751032e184a10fc0271982087c2c8879a84e3009c42d80cf052a014c1ce838d04de0dd4138832f178a0fcc07b81bb2136480429b88e1008207aa29bc32f04e2009c42d80cf00160ddc29b8305061e2b7426b82b08a6f009c138832f178a0fcc1c68375073a216c07b909b08bb48040f543f38f8a216a1bbccc106d60d1c56e920a865f09c401382cd8f96216a164cd990cb2068c1ff85cd051a3852138c38d06ea09bc1388373004e216c067800b073a02e40238049007a011416482cd01ea06ec19786b106b60cd410b8876865f052c0138cc103fa1672166c02703ea216a164c02710b6033c14a805305920ac4660873d0e6a18cc06086ce8593009c806859c849f1ac41ad927883470a2c1478c432192366487c865882671d4496040b1933a0b4451b400b8be6009c09983830e221c2c1c48c49002602c4005885a81630a54029839d0c56183c058929880170e0c624800b20ba006c00988570f2e1c2c38c853707161c5438885f3052a014c1ce8057012a1d0c86e821f065e1c0435d82730d6a0c542de84ab09c6276a099c617253a17cc30c85bf0952185c099838115a64a641f984890bae07aa099c1a3004e02141c683770c2e18ac1ce845d0ca21d0c0d180b70be618642df84a9004e04cc11787f9065a093a099c61708ba0e340d180b70be618642df84a9184e1e5c2ff8027073a04cc244811105920b344cd8749136227140558963139244ec2b881ed03d50b2605b89c314560b240388d5f080e359a22ec61707e718ac8cd42f1978a07aa127c7df06d5068e4598616832f437410f413395f60b344e740b18e864374139821e809f0fcc70940278162009c88581ad0346013a069c1971dd5018670a82811dd9013e0588ec90162009c80c804f05e2442c030912d21d6034a090d0b303d5034e03f85d713ca167a027c0b1004e4064107910b00c2034c0db81b3225a18ac14a8053073a40e409987530e321c54476838b016e19cc12781210faa240c02784e722950bce6e6827f0f3a497c6ab424f861a0c1c13041338162009c88582f32032082c0d6912d21d60a54029838d0266177c127830f0bae1b543ae909d0b4a2d8433889a1059a170c22e8157033919c631a84070c85177e058802705e60e3480c862b2336194484e914b0fed16960c9857685e702c40139019041e442c0d9862b052a014c1ce82f30ea61ba487e867111d90bce05880272216034c17986550b4a0bc48c645a58162009c88581b305e643f4398903906f10bce058802720320bcc178910b00c244b4875862b0702319c03f85d70b3f010c0f542f38162009c80c820f2216018406981b3052a014c17980270162406488581b304c20bdc1bc85ef0b421fda179c5bf05fa0bcc48143ad85ee0de2013c29500a602c4013875321fa183c2f9862b073a1c2c3a18273196e0eb42cf929920a2083c106800723263124005807f01ee1eba2cfc383004d062e004818a8af3464c35b85a2804f009c05881f30f523b22013c0b1004e3b220f5c5790516167c73483fb1ce1009e1d681eb1c1631241b985f30c3212a42d285bb004e) (ReplayFast.packedGroup 6 0x9c079808d031605ac078817d90e60de40b6c7310af505ae02982b512ad051e37990328173002c01381e5012209d446f809d870207fa046c00b011a235c2898204811b009c859800b011a185c38890890e160ee405c802700f601e40a3825105fa0e0c8be816b0e7e293c2f68b7b019a17c431691d1066606c404e416b82fa1d0c19a862d186a0a046594147804e01e412c81f7000605f43a180270016096486e82211a3e07aa099c133028e0fc474882811f01051e7b982811ce904ce73e82811ef10336321863507e239741408f66811b002c30b802700f2315c05c838322fa42cc030c08d00c102e630b8719004e03cc3889010816302c47b5827f1e3102c61468e6681530bf41bc816d02d6240a04ac08f0171009e0588027019a005c04a81330eae0a5c32989b3060a189436840958162009c32a80cd001604cc3ab86530c4a02a40a38215012a11920a3c00b0162009c32a926d0bee0b240098464815302c401387570ca6189439d80cd002e0a5c32a800b04b602a48c2801304f20852099c0b1004e03760be80d38eba194a054c25b04c204cc11040958012004c13c92b8804f025400580cd004e0e244de4095815216ec04a80b10016033401389bd072e0a9c30c864f0bde0eac85c408d880e0232054c00b019a009c04a92b10da9025600580cd004e26f404a83092171025601380cd001626f485c802702fa002c06689bd060a309c8cb838706f60d5c05b821b012a01843608e1e811b034c13f828b1c5901a6339881280c31e7413f828b1c6d009e04680cd002e02c401381f70006018418285bf00d21d4c385860d21ba1b440be874304e62d840a3406980c207c42df802703ee000c04680b1001601a4328906b05c21ea466381a30646078494240698016033403081f10b7e0c140139039011a005c05880a902fa195c39982e10f522d840d18069250a23e43fe842521b10186046826106b201841c1827080c3002c130802706b24a14030808d819a31cc06e830f060a023426b817c811b02c40668c7301ba011c0138017001630940c0808d07f1060632880b71832309c05a81890d21037600580cd016e309c0c481830555033605890f301ba0e041c580b10396164c00580cd121606e46ee86e1184e21140308b610345033606e838b039602c400580ad015e060c613818105620bf4182905d04be07dc3598003036e03340768b6b0e660a3a158c0dd0716309c0c68183013e02c40e58593184a05440f6832c851f0a3c32b42ab804e09840fb835900063db2153c75f22ee0a3e82589ee81bb037487980b0850717b468d83e6837306bc0dc80f881bb02c406e828e80c3018425487dc81bb02c406e81d1244205f4247917681bb002c8f780dd216202c48fc82830ea6015c38586570562309408985eb04fe30142058cbc850747e400591ef01ba02c41c68c2707320a0c153837905de0aac158d0b1016212343288c250bda0cb2155c8a101621d74825846e854f42c405881a90b2630941f3832c8507123c6e440dd801602c401381f703c60a0c00180dd0ea6015c329870b0c1e183486e874304e6088400491f920d6051a141c0b105060a3e24780fa8507009c81c800b016247e40ff828f1a8e175c141835904c2011c187890323061c14048837902fa3c82141c00b23f20a3c01382210b0e16448398c5505050a3e1c18027207247bc613822106b2098402382e1230617bc1bc40dd871a355414e40b18162002c06e921313b9037605883890c2e0dec06e83970016074448586e105623bca138c00b04b64a146868060840b495c16882b9133d050e0a184a11d1d050e140828f1efd03760a180dd16c202c41c380dd184a0744024839720e6460c5d481ff0172161c47e809101fe085424581ec831710ac8ae863f0c8209fc7bf4143a4fa02c206ec0dd056202c206ec0b10016037415389dc81bb02c41c4800b0c2e08140a180ad04ea03720a1c32d01620e5c0e881430c2e47e43b0848b0bda226406ec18b01b908161bd80b08317104c2048e5e82870cb40058ad7119e09fc2c88c55168502c60a18b6100160dfc058818a8287062c0058ffb0286242c1bf827103c3078481c835903e6097c19b87fd0422084c13983e90fb60aac14085f3040909c60c5800b02860dfc12d82610cce09c430b418b83162d840058ffb0286381c1bf825b250a018404083ea8317002c0a1837f0316051e0a3800b07060c1412f92850fb60aac140917d0409062e005837f0286051c7fd818b05564a145ce42ab98860a3c3ed418b9c0e42342df8703061a062c1c690390865062e0e58194828f002c12d92850fb9050e1558b610556011c8c1818b07360aac02381e105e2002c7fd837f065e03d406081470296050c470809106620a0c0fe8b9c86630e6c38885bf0c2a0d642c88cc70662097a197c18b0556002c1bf83f906b2023412f418b85562d8417882ab00160dfc7fd8047173a002c0fb928500060fe407a818b0506024462a82750b220dd47b6418b83ee000c38587112306062a155c00b06fe096c130835900164a141968c2505560852196c00b1b16167413f91ef04090bc60058ffb06fe0bc40f0804720720c1412f81f70c2e000c19687fd03fa2d8414183f901221ed447080c0865b002c1bf82f11ff60c1412f8617008e07845b0800b250a0a0c1fc809118aa))) (q (q (ReplayFast.packedGroup 6 0x21e3c5837e810702148728f2d010e010c47e8c3f010643248ff811d00b637441478d3506ea0ccc26c840d1b31021e04e86bf023a0c1418482f7060e320c043840707e5086e1f584c908ed0276005809d008602148728f2d11fa087c182811d142a03dc13a8397043509d6042804321ca3cb447e8a1501ee0dac1cd821b84ea374204ec08523fe087c17b8305023a374404e807d149e086a04ec09d06d5087e17b8085075e0dac10f804300160de210fcf2d23fe08fc488873d043d0de60428a4f051a3ab44e04377945e2b841a08aee868b2bcc2848a2a85df0bbc1bb8b67068a0672161c37915bd085e7d484c509823e8a08ec00b023a42cc10b89c11a1638d2157cb4717722e045b682c314d1021e7838fa51fa23e243318086823b04741c4821684cf3eac7cb86c11f3508c62f085dd15f1085e1728616823b42cc34f808509260b9408e821704330e4458285131459085e927805d0432437c06785870f0a0aba08ec4931efa2d7c08e8231092d047602e81e31efa021424982e516be2f1408e8d330d26033c10b8a0d04ce123c79680830c2200fc2c5848c892f10b4164449386d60b940428617091f074c1cd87551aca015c88a8a0d0d761c3a246ca0d09da13a42ab84aa854b48e400b82a4847708fc11d447790fa13aa22ec477124503161ac80c4800f08fc00342c3838e0b0a151c00b0b310206151808085d3415c17444458a86247a219c00b0f410646005819087eb1d3c1fa442f801632fa149c00b0525053e3aa814e8853183c3069239002e168a185c1f70615081e3a38a8a83b7076c10342d185a2470a212c4bd10bd0b0e31082c287f30b6488f43f58bc2192a172d2390109068e0d182e51f6610e472343f39df63e9c1488e4087d7002c74a8eb1052237fa046c4bf01190eb62618bf4811b13140464379a12a0de21d1c3a31c9e448472343a387463e842288fc08747112c2228fa687332c54578834f146108f611e8ffc8237046c0dd42ef85de28c21bcca59067e292a1bbc34b067e293211bcd9d046d0d5e30d84fe86770cec6b184371ad10cee22884391bd10a963ab82a50ca50cde307875311da1b948c9433591ce1d0a140c28108590cce07b80ef03750cc62bc874285eb0c541c182f481330264214432f815a02bc012432d8d2a472a191c74d07450a96312862705490c6e31286270a610c2e00190dc8607340c10e921907c501f603e8a7a85e7426c04142e385c63f22178c4131b750bbe578834115c50a86087813883f307e415042e7984a1a3a0fdc1fb24390b8e6df83ff1f5904de8038ed307ea04da170c503255e168a167c6b70bb10b265828a2d0a162c0215cc62905c501de0058e411df60a147ac402d805a01da15ac38d05ce0de2143c287052238da158cf7b050e3caa10fcc3f043d0aae1c682f7028d087e8ff88e1043d0a9e232919103d90a7670d82891de109ee13d8278852f1a6c937428f801630bc66e829118e909d604191ff21360dd413a428d94f60a062eb8d3284ff09dc408827484e74324347427180163b1a134c14b0d760cea10dc421138108565b08402840b171483941f1881a3c1a0dbd269036d07ae00589c083c31c2c2f78618839b161c0dcd0730d1d008e0058022836f002c65686a9185d068e1728445085e39120c5cb6102d906060058f571f320a2471f417d984a05b6005868e82d710347d241518b663fba0a1d2910286299452c414386364a3205cc0f1017104ce0ab81591ae104861c187a8812f025c87f40cd80e2273205dc3ad071902e6075810f11bd02362618ed480c30b9c1c6402782120c0a005c02700c2002c042404f81e200f404691ce80170184013804f001603cc01e91ff212202e48df837e8173013c013803d00c247fc8489240811b460c84d404f804e0184042802700c247fc005808d01723bcc13c8589178a495402740b9804e01848ff800b060a09a402090c9017616244d98279017242e41bf40b9811a050c0138061178a002c14e86530eae033467a408d80c2009c34f8bc502410186013808d01720184099876f02d504ce05c802700c23094099809f1c1605ac63b815082d700f48328e0b2399037648286ce80c302e404680270016018406e867520f647741858ef31c1617da06ec0dd0119018605c8027001604cc70590b323da0182099c08d004e09543f7802717e202e40058492819b03343618132817348e404640a983ba1cfc297408d811a009c00580a91ff616541cb875b0daa0d7c867830f04b2017424e40a981720234013807b01521d6436a91150dae3224685830f03d5059684691148153023401380a901e203cc6ef40b986ce0232058c0ad121d02761bd8274811b059485c8165011a002c0e6809d061e02e400582cf22ca481c293409d8016073404e808d016236620b2c09d011a002c18283631b320734058c0b10173144c7f440b1859e1774293409d8152027401380f301e24682054c027007a002c7fd90651c1627941cb84972135027601380b104aa42e404e80b1004e03cc06580f301e201e41c6816d0151027601380b100f2002c0488275013a240a058c0b92172023405c800b004e0ee412c816b016207dc00180eb01e603c403c803d0c7a05941c682e702f905ae0fb800301d603c401e877118aa024417940b986c6009c07982f7017205ac0658d5482d7) (ReplayFast.packedGroup 6 0x6c1768c48810302040b2d2390c2e1c440b241e3a4722b9c0a6c0c10a2603d653b8bcf0c0e2f32060d239152648e424b408186c6002c1ac808101ea062c12d80c108ce06e2060c00b06b202040c5825b041a18cc34780f501da078c0249169230603046b285c7029a1ae40ff45c78162186c04880ba88cf161c2e384671ed90bc61fd82f087ff370c1ff8fb08c671cec44c913081030d640c5825b03a603e40408dd08c630a4472543d1867605541e8462f9662365224fc7230d910cee19d849e8c5b3d3c849452b8016169204cc52b013114ce2e29254858b0a1c16283ff06b914862d685a90b4e3cda0a8c1511e12169c78344af9b820ff47d7429d8b7a1854933929320d617c400491e6850f36c4143829c863f0c7c1fe84131f5d0a1e1438db08107423c5d0808281430fec2098de10142358224fcddb1baa10fc6af43ed87da3c1a1abc01b093e0d5a120c64f0a6610a211cc173077503f6120823901f909067df8f0104823e4a070c1c501c1037e0e4922701bd110e53a8a8108fe26a21f9cbd5141611fc5f3439180160fca175c60d0a410a3e175816e847f470422140c5847e03120dbc749095d05160a28390836706dc147408183660202314c359009d07960f287bc8c4b005c91c8908854f1d04153455f83c6157a290c1e30a41184e0f186b28bf7121c48c44fd988a249a1e0c20b0859008e1e08022863f36ec1fd8dc082c7058c269831e82c713ec27e873302c5178e4188a171651177e3e48e4c8bb3003450141db8116076a2e9c367009d119602f84648ba3101c72041138226101c66c4443802e197c22145cd8eaa40422e1c755222916962d28409254916966dc83fd1f390c0e53d830281af454406b80d907c9168e8db8b390921154623991a28893154410e44418882449c7de4441889239042208e468b3f1f54833459d8a122f0a200c4010b3a101c2098dd68b3b100480984091bd9166628985071445165688a84908b27044c2048407183d10062078401081a37622bfd205165115f62be854d0a962c1a2becaa50a922a6229cc7330a7115e624086468a731ce439e83308a6f029407145318dd614e2297c25d001d137e0058e3e81ab182c3424025925606ec0f680d500490bee1f183e50b220bea254c50f0a1a29c2242cb7506822e621a4c349069e2d9a22fc25f001d0eee3e78aaf143a0d2455d435186a20eec227845120010eee732844d1cc10e66533845f14810d56346869d0b450d467fa8ff108a6396a160c2c113390b961cc8e85033a0d445cc42c194560b0451342b589c2099a112d2750aed003e007822502da16f436a869b079509ce2de8ca2844b003c36a816d2486432410fc00b04e504ee2e08ca3195504ce1aa8225211d01865378023934a11fc533400f8016008c85c82e5043e05b486485bd20d635fc0fd81e1001e012c1e582e7068e018409d86170e2a04cc1338a3882771d7488885770e8604ec0d4860d05690b9e7cb84131b6d087e005802305ce42e434790c9095207ec00890c901f60eec00b852f043e3df430b848522be137a297c5bd0eba304461e846e856b1efc15a450384e2104c15140238016008c0b690c904e7366420984d88047002c28182730045140e04886cd0d1d008e0fd82a304e2140c01144a9895214a63aa85278e3215ca26fc9cd138e14444ce40618ac6158426f84dd00c10ce62eb83388a071b1c0ac8a38867310b41f18d030ba60ce2280c0ab014e26c2275c13321a113a61bd83af24c513666e18d830522356a24bc49714dd043e087922289871a1c2bf8680895f002c1d344a58fd2210c1bb44a1838e2de224bc60714e50eb63928b3486ef002c3038646857b033c40341279c3a37aa046c08d0759021e3a691eb0f8d020e2db9046809f020c01e808521ca30fc91c804f072e049c043804f0106473c02f808501e6334466583f719b1049e0058083239e017c04280f3007a013c3a082bd07360e5c91c8cd1092e049c6628d8708f60dda24bc04f01060214079839b072e339c1b54493801603cc454404f810a013c041448f831a354a08dc189030606ea08bc117023512361c48421a472185a10cd2390432185a172c39b068e3312118c23105c90f463e88815087e114475f437186e20aa21d1cdad1606177458242b78746390415b8fa287470e8c226844f1c9d0e8e7e584511c950dce1b98dd0823b04742574391894a2b6a1bfcafd160508e612382391e550cce21092710c624312170c33d0da9065e960819682d70b840b58fa085c3100411ec4071f7d03f611e8f14812f19341704083810a0dfc04180fd240249542c4805b16c23744147809706650bce27e850109a61ccc88a40fd810a352407e80830086074c179437fa166020a1bcc3791fe60fbc7fc437987f6101c7f54375890211d458642318bc608c45d242e584622bda041c00b0105068e3929178810727040d191ff01060b9408e84af069b11849478de285cb068c8ff8db301060b9415fd08d0791068e04291ff0106068c1d18a4f0af904ee1cd813a823b04748ca8e4e823b10dc08e421980ae1c3a08ec43f1c81020e08e8083043209d670b83d10da9087e824834d171d086610c8b610239086608e8043010630fc10c411d810642e400580831382047468587590dad04767be8b5e80c3018418a40838016020a04ec2bf2029)) (q (ReplayFast.packedGroup 6 0x1e9401b8661065206f21abc00b1f6d06d60da8370817306bc05c42bf838e0afa006c00d06ad0c6e3aa831a84ef48e413b42a78b9e0a9a1b8c1a906e102c60e580b08727074c2ab914e86b30d64140431b8dce2a22164c36706350a6e1c987450d4e1cba13cc29b04f109de24e929308e21e3c85985f304ee215c83482c8893b11c43c285bd080111c600d8784881f0d8c0274405881e10346e0401d803a097a1ffc315210a30aa1e7d0a309450e7607983558086462a19ac223009d0cc60058eb2861700f49564129a0f604a202dc9e50eee016402d8184847708ec5b0860f24aa48e4130871903661d4c2b9423b8e3208ec10ed239043908ee38586a10f9a08ec327860f0c1a1d4c91c801704b207dc185800308520d54339839c8477183430783310ea608ea198d239002e241434a8384844b411474881731db106be0d78225061a17aa112c1e9035e000c0fb8307072e164a0d7c737035e0892195c00b03d901764f2805d072d0abe06782ae849b12c418a41bf837e32e20dec66118d5044e2838b8281bb01d40e3874f0bc2093415f40979382378c34740698016044a00ac75d2472005c04b80150c1e1c4c30680dc802b1d7404b832b002a13544984015812e0cac3ae857b035e451491c85670a4a06f416591dd16c64afc03480150bb2127422f41bd926216ec36581bc86571d748a2857b035e06a44988c2718b248e400b85bb191a0cac4738531075632942b341bda472005c33585250669025e3ae809718b2002c0de42c9859204da0ded239002e11bc2de816a812f06f43ae857b035e06ac91c80170c1e1834384915f012e2f24198914b19ee1a3a0dec75d0af606f485a853b0bfe27448af855700160ffc2898509079e2f0a1ffc3ff080a0f645468a94880b297c2838a6287ff2a1c2838a8e879f144c2848bef173e47d45f9439d879e138a1a3c53909f50cae2f786e284a7094c02743038e32108216cc2d9080a22d217ac0711389085e2b58569177d00fe3f983c680370d1c0d9803f211a16fc16d839d04b201741a391d321720e741a3832b007e16f42df85bb0b1611cc2ff84ed062a085c77a830305ea124400d90ea873b0d1c12a42178daa3fec10b826716ae2e645f38d9115990d1e01f908d06061c4488a432b807e0e2c30b43038c2e00fe91c85bf06060b6c195803f066f013c64c8258865716f42dd8337060619441958346872f09640274347a47213b483e86d52472002c171834713fe028c84e8ac6868f48e405380ab213a26ea19bc5bf06060b6c03585bb0daa183c91c85bd08e60cdc0058c8314162fac5dd80a701c61df43f486a321722e6219bc3030b760cae0058266860748e40d942f18ae213b2171c5d11c990b6e130800e816b3e547528e3f1f1a3e0c4178f9a808f011c16d838315a5011e02385bf05c6349430b923901690b8e315928885b7011c2df856518322e4c2cf42cf8a6a4b4a164cde3080104b6331810902590afe16a834b07510ae61b282548567013c00742af809e03fa156c39707360d1a155c2b31ad90a762848bb4850b1d2437f428385b62ce2137c07b11fa237c0488a1484ab021400742418aae126c48d85770e72373a11dc65717920ae210ec1b303c7002c0b541b3836605bc0f18c2513ca164a0d9c1e3000607dc0d990b30b7a2d841e5825b18fd06ce0f181b3072e0e744de81128367078c0d982550b25078e00381e303cb00f43b341e3800e18a40f1808506c60c24859929318ba12448db8ffb0c2e11cc2ff89c100be11848e9880319060afc15741e38912001c859864f0ca20c240f1808504a6174c00b821d03ca27441838802843b017c14141e5859e0cda0f1cc271bc607aa0f0ca590a262e22003c309000d05f62848ace800f05f400341798016320a090c513143102861428da2800f05e43288489000e32ac0b685bd20d64a6c0f080090bda002c050400782f2193c244865103c60c1417b816d0b7a41ac0f080090e8617b4003870103ca26f415681210f81079683580090e0208bc328914b213a00342de8489043a472c35686ab0482079415584ab01430284257421d86d60a3416482f10a023932003c5bd03c21d0c8a5830506b20d9c12d849d0616001c2bb84e7035a19bc11d40078e3231642de929b0ec61ce42ea849d0d7a2804003417983c612440b686170eaa35fc0bc914b0be2331c2b08d6509ce06b414e84f308e1078e93d816c81f3242c07c80cf0dc1025604a808103960e1c182838b07020dac0f18ddd1216033c370911a83c711cc05780ed015a046c19588e1045e014c480890d107a18920a5cfed1f4d02560b6808103c60e0c02b81d3012a09fc067863701f10256245838906d6015c17b83052262002c10e911b03a60dac0248d3f012a45a40a5832b0ac208bc16482e30c660ffc304830283c702040f141ed9e0a18c47e541e385ee074c24581e30c6a0dac1c6863b019e09bc94f80f883c7446c24581d30092460c839858703da078a31dc21d03c518de0248a5c8c6b0ebc1bd827e860748e458d421d843a0c0a319cfcf08763eda30dc513164d171e73791888a17074c6234081860e020224bc3fd08264092233cb4d0a162902176cbbb0a2629a2147c1d301a2122c07f418b94262002040c2ed0316020446085f501f60a3c07d825b06b2088422485870c6d0bb604081f48037) (ReplayFast.packedGroup 6 0x2c4c239848b085e187c58440d79462071c91c8b130e9e44bc57f8a9b03222c4422e814f09162c22068c1b7195e2c5c8978a9a8183034407f4075a4720674058800b00ea290c5aa81c70696013c5bc828f0fd22d3c42183f480eb48e400580751d0a0d2c54080c101ae1fa44218aad021d035e0db8caf150a44bc51040c1a4720d2c5408e850eb2070c510912f150a03045348481156620fc41d8445157229fa03ac0d700ea045c0e381c3021e2884424912f0fda0b1c542411780162de43f4884307ea17841928baa821f0fd453a4075a4722a0403a80cf8a122f8203ad23900162a0406b81d300ea2ddc8a782cf009e169203ad23900162a040e383a10fce1e3406785d724722a0403a81d316ee453c3ac8ce70d5e0b3c5dc804f001e0d6c5b98305043204f40ad8123021e06c413e87070c5d043e0dd84ff013206d415383d081af122c0e982ae816306741b880b10016035c937868e81af035c067825300f23a5c92989c081af494c5af80d7067a21aa06bc33d073e494c06281bd16c6035c4e040b186e2067402981b90162033c50a81f503e60a0c1298251021e1eec2f291690491043e0e9810f022e237a0f9c0b103720e7c19e81f500f6033c50a81ff14ba09bc26b91b1037906e6058848b0372002c91c86d504ce0bb45f38aeb08ba2f520dcc0cf010246ac2f281ea81630e0406780b1001642944558e971bba46ac4e040b18396033c105820d03723a7c85e825304a2046c0c680b1049906e6106820b019e0dfc6ee80810236063405884b1062a07cc00581b886ff082c129825101e60dfa08bc11706290dfe067923906fe09dc76b906686ff0e7c22a86d503790dd65bb8a8086e30d5c5a3819d1486071c91c8b550eb211747898b4e86af2d5c2898a42864b18242bc419d89ee0d5c1929239172e06740e9914f170214245ca86af059e1824005821906c33e9c2038fce86af2e641d78b56810707bc041417d82fa2892001c00309390a8600182a0868f000c1a340078006001a040c0030101043e001810e81f3000c07c409580060252012c0030049045e00181168163000c058411b8006046a10cc0030431065e00181968553000c1544349800617b21a1c00307550bae00182ea853f000c14f43318006157a13ec00304f90ca6001892a8633000c6634313800614b2047c003011d0bee00189b8857b000c47741bb800606ea08cc00302310ab68f0849b20ed092e0e2916c846f2ab411b4247869e2842122c1c314b108de1b08280846b143c5c042338d5e48ba117c46105f508b6111804f046608bc1168247046d08b611a8233045e367c1168236846b08cc1178245046d08ce1178235046e092c1198f48846b08bc6cd8dc1046a08de182823684f3000c13c42858a8e1b743f2883b0c0e0a12138c0a3154107660ec86fa84d334cc8c3844904d106f60de8349149a0d0c0ce41bd890a2a0a068c0d116c2002c07580ed080503460de82bd0b22002c07580d1108a0c7a115c22307b608ba0dec0eb01da10ac1388411054506be856913680d31e8c41b81bc8007002c1568cc5060a31d40018ce100d2170466c8413180e42cc8398cdd052230ba001ccd918ea06bc62885b7006e000c11581ef0f460ca441b8cd51876313466142ad99b20ab46618301055a330c0d78c51189a33540348ce10b521b0c0de88510f4e22e45b08c74855b0cf492e83190662000c19e81f70626096415643198662000c18c8235067a07dc1cd8ce124b21b0c574830d04b10cc6001831918a20cf439b839b0e7e1b5c363815714a10ac66f88413208508a603980751349089e91c8a36809b2cdc02690228217042c24c4185830a3aba0fec37506fd076638e849e830b06142038ea6830b06142de8eb10b8a3a541fd84131d5235c4148839d1bfd06162068eaa82570944027405b80b6112c016829116c23cac1d98f2680b7016c25740d58256395a033c3b50b022182031c3fd1acd016e0f4920e805b17fc1f181e91b320d5c21b84bd06ae10c4271802d00920f8c0f482b101224242016c4e307c616cc0168c0324ea45a419884d3207e300c02d8df702aa12d4085805b24c2300c113405b9806354424e402d89c60f8c280802d23564954269858700b60f7c03184ef24e1016e0798d4100b500b628084e3005a018c03383711bdd019e1fe916909a640aa031c3e307be13c40058fae805b140426483e3006e012427185b303b20d5c1db907322d2161c26984ab03fa0fa4028801300c6019c01680d5021610643b588370c163b6a016cd411bde3d440c28155045202cc06d802c8957138c8b484d30a020f8c27783df00163f121efc4c90b66042c33083df101e182c42584aa8a03138c93a800b1d5d138e1ab843b09c504d609a91aa89c7002c7e443e386ae10dc21d83e320362d84798412b8212198c09543e386ae10dc1f184bc89ab05c405b44bd80163e921f1c35708620f8c5b08f2a87c70d5c21f84af07c62d846c98c91093b03cc02d43e3a4ea0d5c1f18b611d350f8e21f84af097a161c2e283fd1e4e300c79a916909a63cbc330810b0992324403583e309de12721f1c04903160f8c0338063030a0a3c8e044bd887e41cc257cb611c3512ae2598eda826b03cc09a87768947144c261449d87be1eb440b40d58b5e198425e872b101e212c06a437189a645a2194c7a3106e)))) (q (q (q (ReplayFast.packedGroup 6 0xfc02483cd007e000c269802b0826068401f800309a600ac1fd86c100aa00fc00184d303c209240d083b300ce307460a809b1845019e01f839d03c101560f08249034215a46098d231a5203cc37b809b1a4208fc2618171041a213a015c1e1007e09240d08d4f1a96026c69883b31a4e0ff40d88c20800701540d085690006104c6348d4300560554085400380aa139c0f080670006306a033c1e103421254407884b000606843308055184208045fe405583c200fc09a808d09b6019c02a8c1a811b45a401f40678826093a02ac1a10cc200fc1248c21184612cc3608495101e212c93a867f183900fe0d081b500aa00fc674405580aa00fe204803e80ab02340da808b049206842b48c391a3a345437b8055104a019a02ac08b187206841248d1d036a345437b808d0ad20154033c4d50aa901560d082491a3a06d468a809b1a22022c61c808d1056213c02a818d0b1901560d0876503c2092468e81b51a2a026c68886f7007e15b42b48c5b00aa343c23084ed17a20c6c5eb40558ada15ac02a8066807f02340da808b0492068401f8c391a3a3454607809301360c2c688409b88761fea049c03f036a080a01fc1a1098a026c0468017036a092401f8d4d183a0564632830d191e00ec0968d2f012616340bf818702620af20acc249036a35340f08039025a34bc049834d043100fe12481a102b200e401f82ce82b3092416781a1007e101c01d8c69061a324a046c08d0512026c0f981e0811b02342048c5b054e092468e81a1036a345437b85af0592213c40c8159060e33e20acc56b0d8a056428a42c98d0a130c33186c505f10a9e0da8409040733a40d0403f8b6a00fa0f9c0f30016302201fc44d007e4b3a046c123036a07842b6808d09da080c0f9428983c2022c61c80f3181d080e0e9848b229e144c5ea41f38ada122c53a41b5836a07fa0dec409184106d60de81b5000607820dac08b054e30e2096c1b50fe2372a04dc2a7011707cc0d0824910420b2440482d110c61bdc101888d0116224c26d8291104617141e9408b899e022c40f86f7051220b404d85fd02e600c42d7812d123a214a168c1f30342092441082d104962232168c2c91012134c16842c9859222341488b6110450b46935829110450b2601a835683e7068416a835b006a114425c832503420b54170835b006a16bc22883c70fea20a4164837f03420b54170835b06e216bc228823503e60f843968569034a148c1638bb70ac612242458ac3178e0b444fd4371806a16bc22883c70fea20a4164856906e20dfc2918bb70ac22f2a1bfc4071a950dc601a85af08a20f1c1488235190a1fd441b84c30d8a0c1467e436589b649ca1adc1ff06b60b541b28b61052232121b2c1ff05aa0ecc5b0829119020fec649435b85c2068416a81ff0ada107c3ff876d092a0d6c1488b611916134c8d58c93082630021adc43f0ada107c3ff8829259e20dc2d78291191e0bf41828cf11a0a1b1492842e1834212b4170835b098a2fb49398d1486b70b540d084c506b649d4148830d18f90d6e25684c50992316c935829118950d5e22884b8864b002c66b42e189820682045c08b0ada15a421e92c304dd0b5612482d51a3a0b8461183250b8a325c1248788864b092416a92551a390b8612484131a9d0b5612482cf880e353a164c453259d0b1e2b685690ad62eb45d7849b17550a9e2038c4085070fec68c427d880e34c2137c569087a4b12128c00b1861093e0058cda849b15a460a8c1d087a154a125c40710f1080e2b48203089e132c41342498016336c2038413199242cc6044235887210743f88bfe84330fbc691420d90561552105c759254107fe0058cc883e7002c66641bd801606f20f0c00b111d06f6604840b19b506e6213856f069106d621b841a836303cc18541a18016338a0cec36b001d05de52c856b170615a45c2872d03422e1c0bb8b8b0eaa06720d0c56b170615a45c2875d033905de2b58b830ad22e141f081a1034a002c0d889e914b2092c2fd877b17121e443ac8ab904822adc0bb8b80836315b45bf848b19ce07820cec241046906461f1883482b72f4c6c28be4829f072488b411789760e4207fc32907c9027604e8435052a01d2029c00b00a5035e25286a280a7045c59e805316aa1d3c06b8a4306822cbc07f807513b207141ab824f16b21a8c303814f0fca410433d83ac829f0d5c17080d680a7045c59e83571486035c1a08b2f06962b541278b590e921d5c02982c925821b6c19e86b1070a19ec03a89d90d461f9441d86fb0c162d1a08bc0c301af035c59e811700ea42d422b81d509220d5c1b28d6e822f2d3c5a380d7167a290c0ea919d16aa0e245ac81170a122d4208bc0d7167a32ac29d807513b2120c521807106ae1d1c3028117155614dc3bf8847226a053a08bc60501ae2cf4655853b06ae236c5a986dd022e053e3a388690df219ec969411780ea27642418a4300e21dfc05380e281af01d44ec8a43038a0d5c1d087eb0fca1dfc41d875900e203fc83880e3169e2d1c0528aab039e44bc55c919d01ae2d6207fc07513b2120c5a340d796a611145aa40d185aa0372058c53b0b8501d60ce80b100ea28c40e3923916261d3c0e980d10fca1fa441d884301ae2c5c07f811709022bfa08bc60706ee10bc31687250eb247ec37f410f8c3e11ec8aa40ffa472) (ReplayFast.packedGroup 6 0x4a2c4258db7020231c47a140f9808a42e205cc749113e050204dc33b08260642022c305008901a6005831e808b01142748363009e01140e8837b01f10116207848d0a0500e60058004806f01a422c4005836200147e1907f0371001601c80b901fa011475580391e0200dc05c8f9302ae16dc36284251f7619ec18a82dd0992333c22c813324c21e7c3d287a3000a041c08287b30f0e20dc3eb800109861a0c1a982ab038635b42c1865d062e1f9c3f583ff0fa6026c7ad8327053209b205cc0391e0216dc0228eab0172088c01b84c91f7e1b040dd40b9836a013c6de4039842a00e40958f468073011475580b9007200c47d082051c8d02e60228eab060a3e4c1b782fd1f0d011605c80450a6605aa05cc215008b05ac93d80451e023efc2d68fc1031e3f0c36082ff1f0e494442887a7052218047238dbd086610ac02780910172326a0c7c4e102d501160b584ad009601147de84c122f63f0a022c1bd1f7612b47808c0b19be162c25381d9031e011405b41d992b63f020dec4b309c23f0a0ddc1ef0f4620dc92882f71f0d06e611e8fa0836b104c7df41b19f7e104c6de41ab8e6606ac522408b8aae022a0d3c22905ea28b20bec7510ab9054e2cc817c823f120423a8bdf0a2629e2030c00b1f7d00b60169042804701840118a7908f226b203ecd3320f20a7c08f807d02a60a320d2c4d323550176859805d16c211520d0cb610337010c19b405d8a6603cc02e403b98e6185a01ac00b1d4900be01a802f0076355a0c3c26116c214aa086c6f50c72185c30380dd001604344d280b720b1043630380dd048a2964005810d22f21c948aa847307b229b46b687e51076166c37a86390c2e074c0c3855714d219f46ef8a70830f002c7e5410d801635b43f488430a76151c2a68a6d14d20e4c5388a0708e617741bb40dd943e144c56380dd247226dc8d68abd08fa287c03881c5001641c43bc880520be02fc0c38ac903362adc94e835f15522ac408688bb15822a641b48b628337287c0058749236a0cf40cd4187943e143c2848abf0f262b0206ecac7143e2b140c381a1034a26dc5628ab70e9e0d2c0e3800b1186037416b8aa903ee46dc55e41a5830e2adc3a78a1f057e1fa442183f5155a2af20d0cac71532287c2878509157e08cc560419b86820b2c5584187830e0e2456441978c0e45e20cac747032a21540ec86c910ce1ca459f41958e8e21044328596830f48ec54c800b0c0e061c4338843216a11cc55941878c0e1d1c655853b248e0dec55a417f896e313a050c00b1b06042c6ad8277014105de0d98254805700ac152416f99fe194a0acc1590812101c6fa4159a042104c6ed414989f23932031c7d900c639e20a2c4290e3504ee72684131ab5011e2038390803b48e4023801c826304c4289859c826329c42838a6a825b12a41764129898a11da085c00b09b102a68e386788007000c14d409b8006069a049c0030ee50236001883280ab0e5c297404780be097a01fc5c91e8900ae015801f803e16ec3ab9239002e1a2c237402ba47206cc01f804f003e117c175803f2162193c2dd923902de18642f7802a807f48e40b7803f008e0c1405481e504bd00fe91c816f003e2794327825b04c20cc42f7834280571d5c130819708bd007e91c812903661b52001c24f080e015400f80030056490c687402b803e00ac446803f1852303a01fc02b007d011608a804513e6123c0bf8187065e23f40a481ba80ab0fbc141802b80061704839801f834204b4049801f011a101c0de80551a4d007e098808d003e101c634401f84a202340858451012600ac244848b003d00ae0ac8131011a0f0c2b68bab058e139200fc251011a042c2288159025a024c2b4849108c61184015801f02760bb45db87590d5e0514189402b84a202340858451195605dc00581310ad6085c5e0802b01362b0209dccab02ee002c1f08569034a1c84699808b14da2dbc4fd83410779042e046810b06fe000c049812d0be204ec8888159011a09442b4856b089e05cc55f8ac301162b020acc131032a0232096c131011a04b40ac8195898e12fc632415984a204b40ca819b083a1ffc414808d04a208d42d581311a9609bc634412d82b215642ab853b026202340cd800b080e04b42638c52825b094404684390016024c01a80030cf61cb4393856d025a2eac5de820709122ee20cdc27d01190566128808d02b2024c04683e10e5a15b42b4819b034a1c840058baf0912122c5e389fb080e102486d409b84a20f8439681731a46026c2c241a187de02320cac08d04a210e42278d2e82b310e413e408b84821ccc045401f803e13ea09dc5bb0e1a194430841318622000a04cc099084e15c42b783290691042e167808c81370fc404640938496023600181ff0b82495409881ff000604ec27085c124aa042c128808d07961374256831d0126026c83c8159082630745fe8239181905666a58c6904723422049c1ff000604ec27085c124aa042c128808d07961374256831d0ad215ac888802b1a021ccc27f809317de2e6c6844131910a104c43c410b8612000a04dc56b012630846a58c6907fa1ee4693822f1a61024e20983fb17fa304c117824c811b07fc14b800281171cc41564067a472170c30b405588c2017c0dc403f88263462015c55b02d2073c0ca40038116094401f8049258e)) (q (ReplayFast.packedGroup 6 0x2c9a039c073154644bc5958a39160a2be491c89cd0392002c30580a7036e47d43f58b230efe34b423980cd01c501ce91c8171001602dc4e680a3147202140668d5a80db2cac57c8aa3164e28e4036800b00e602362408b0480e735b43f488430c8e1814582406d95462be4595806d139a2c9c0e983a3090218146c88ad900e6122c1574073964e0e8c0e3845d161d01b659383dd074501ae2ee80db008a27d41188061038a44bc2bf850f0a1218b458e808b16460e8c30291f4808b011485c406180c228da022c305008a021485a8cab036641f410f40618bba28e2015c2cd146d007e06080fa80331a3c0b0831e8007000c096801f14de018451685e1005629cc303800314d2002c00c80dd0a9a01ac52c824516661c940cb406b805629cc0018a69003203742a68061003e29bc0ea806b107e20ec33b837b14a901ae00f8a6f145a17840158a730c0e1d1c00583770c8a11cc2438621134a0abc52040198032429c52c406180c207548fe801f14de29c42ee802b14e6000c534867d00c2181c00580c3032901860158a73003e29bc0018a59021a04b400cc1cf0eb2059c00c89a5155a299c0158a73003e29bc303800b0c3e10bc494812f108e066419e880b1ae62d8c53540198eb2073c0158a73003e29bc3038617000629a43a3800b03921a8c00c83f90fca299c392861d0c4220ec0cb86fb148214ec29f867b099612dc06c8a6d25a605a408c8ee1202d000e0158a73003e29bc0308003134a01ac52c80d70bba29c4915810c80d71d84035909d01b901ae00189a5003e29bc0158a73001605c430380a323ad000e00180f914b1000e00f8a6f00d6122c533861f00c2002c1cf806d01ba48ac53885070e9629ac42488430fda0c8c19e8f7d02860f04001406d871e0e7c00f8a6f00d6122c533861f00c200ac5398747001609146b685850fc61774538875907264454536853b0dba02e4046867b0d4a1b3a035c03900c3007c5378473090e269407c8a5900c247dc06e406188e6007c5378487134a074c0158a73001635b41428a6d0aae15d2015c38914b2007c537912f01ba32bc3f488430fd61e5412280610ac212b4015874f0dea002c6b2915f0b8611cc4d280b701461bb4234819f00da104c0ba86470246180c17880b305ee0354112406194d200ac1c48a59003e29bc005912f01ba018429d854114da0c6c2ff810f14ce01ac24585cc80d7007c537800b0712296406e810f14ce32bc3f488430fca1edc3a789a5090e04048ec826321d62902030c38914b2007c537912f01ba32bc3f5800b00c2269424380a3215101863aa8a690a0a444c535838914b2007c537912f01ba32bc3f488430056002c239848b14ce187c1fa874b145a29c41b3820a80571a5c350812c803f007c91c89a5001600ac0d3929d03aa42d465582b914824674239812d0a76158c2b0855714e204c41ca80bd14ce03745398a6d0c4619a43a286dd02be039c3bc881b011a024c8e2851c80572b4400fd239134a29640e4800b003e29c40158a2d1efa19b43f5877f117a299c2448ed100e60412015c02b235a299a015ca59003e29c43a6875d247226940e4800b08ae02fc015800701120cf433687eb0fc6202c82f847d16c216e40a7806b013e43f405a839904c60f54162402b80560f540f5402ba472269423e80bf08ae296400f8a710e9a0724005816d00d641c48da8779028620140628398803f1d7491c89a514b2002c083801f08e612240158a67023e1ce435786b105f629ac52583d700c228b4099836706f104ce91c800716c20b7c1ae839904c620343e180b4823f48e400f848914ce11cc0838a5903ba0d9c4d280bf0016069c0ef8e3514e5007e00f8654820f041c19e8b6314d609942828a68820f0cf416582c2820b48e404284008203028c1494003811629b400585db14e61b746b6800301ba292c8fb8d33135610b410982110f5503f631081c70942108c3f583fb0ddd02d64d28a4102ba299a059c00b00ba0012044cb61016602241aa805d0016001405a8f9707ee3e3a05ac05d016602241cb90b503ee013c00386550132002c0a18ef5016a099c5e68a7117122d3431089ff038a06bc42640b5808632242ba8573060206aa059c0b301132d8404440b3800e017432a800b000a026492a85c104ce2f3423d8bb32226032c5278735224a431202ec09916c202cc1b2808900ba42e40a19079026102ce5b080990016022492a805d0b82099c0c2815714e1022604c800b01120ad413081fb1609022600582610111026614b86d4800f16f41e58099000e329204ccb612166002c00390b904c23df417340078b7a200400483cb00e642cc0058007036648e45fc87ab063d001e2b085c3000d02260fd84eb145901ce005800521661012030c0bf00e60cfc45e91b50ef21c7c870403d88c20262017c03d224602dc04481e9007a03cc0308333016630941e690730b1e00bc1514061811203cc2359239007a124c1e6806119ce058c08f8130816703cc0f14089816e03cc2068038805f017c01e8c6f01222f740598209001900a6017826b1b1200a4709403587160372008c011061a00d4044800b1f2e0c3c7cd82fd1f0602d4945805d1b6d022626f818100161c647cb80111eae16fc18680890c3200d42f385f100623e441db85bf061a00d4005830f1f3616a417e8f831876) (ReplayFast.packedGroup 6 0x2824038838317d21d24049846880d701f4540837506ce01ac5f486970416033a03ed23b06e901ae0378a09172e1a8c3f5879500d601d654080cf00de0e1c5cb805300562ddc1b38b6280df2a0403a806f17d2025407c8b97038e1d2403e837500160ea43f587e31016417c3ac809d19ce2ab411b809b17a616545b98acb0f8e159c09e8263037e2df40a3830105ee1b5204ec0cf1501026e00c80750eb2339c5568ab908e6056a03eca8116ee01bc5f4809501f22e5c04e81d300562a040e38749075214245f087e320be01d43ac8ce7155a2f4c88a81f900fa2dca04ac33d012a42e45cb409595020e7c1a5834f0f3200ac5f38a81046e033a037ca8107122e5c0e3838b15962ddc3a88ce70aa2445403a848b17a603243118019072a0a54540853b0ab22f940af84170a3e296c5be813d027e2dcc1348be080a702545658a0900de0d2c16981c9225e2fa43a483a90fd61dfc3f0809b17a602840cf80bd00a6028c239809f01c5028e8978be9039e4b442ba906917ca14ec20a910e81430d2c50482d3012a2b2c8978be90e9201bc04f80de812b006450480a50129027e50480a70031026e16981c900de41c423c8018812b0d2c50482d3039202543be83b0812b282403782d301c6024e2418018811f029400c406b9596250400c4015802a01ac047823b22960872047c06b247206cc035821d00d611b43ae83190b4101ae30b87550e3215cc30b87190b8606ca00ac06b036614a430b875d011e00542b9408f836601ae047804f060a09dc050841300d5023e612804f02d901ce20984071ab64954720401985da000c0398367003101ce5b1829c803304b457f800b009e000c9598b81003227e491c828f00ea2ee45d586210bc211ec32d401980164acc5c0807317720064244851a80e70d2c4618073077e014c0fb91b7175501de035840700ed00ae51b8093012a026c047802b013d023e2b18561011d027e027809e811f023c550409f801636fa047c09f15ee026c4e581c10016185c093808f1f95027e0b8809b139609c404f804501464af45948745160602dc30b8127004217e474685571641028e589809f0a1a011204fc38902e2026c4e58271001607548a7907d211a049c727409b813603e457b409b844e026c30d408f8ac2155c5818b291642023c36f843f23e9026e159804f051e2c34581833d044e024c3ac922b13be026c550881d1651026e3ac922b13be0e4c5508b29074a2c8204ac0211605024e2878b12811f024c6b64085810a18e4221847f07e60d3c5c64085941626a41a789ec809b3f4c0268f37010a0a2c7494085a08e02144f2805f07f640c2042d04701e6103481e404da08e101c026408186120202036c467169100f6295803d01350086010838b004214ec047806d012a0c840518549010a363c2f140859476273c0b481cf1dc202141e2809e81470084036853b146248a405a409f80e236e204ac06d012a2c5c29e8b24812b15242a18b10811f48e4036808f012a027c2a4862c813f48e42bf40958a7600840e5914e811f14ec01081cb011e453c022408f80da03e491c86bf011e152403a8b1314622bc404e82e50c421814324408f80da2c5c2888a3a80db0084915804500da144c51d406d8042150c915804500da144c51a406da456011404585130a0e28ca010c095004201b45528543011e2a7a036c0950042153c2a2806d16490256010857d1536153c58b406d80da023e50c85170a12027a036c0210a9e145c04a850914750086058853b195614ec051854b0a8a023c01089c7014a120c03680450a2628c2036caf1162628c403882d9067a249417740218a76028c2a58545011e0084059915f011628cc00b849100da141c02240b3814614ec2a58545011e00848af8017092202d4036c06d1aca329c0d486ad00360f3a047c021011e2bc40458344811f008404789c7014a120c3aa82bb0ae628c40d481ad091201c488e8b09082a044405f80e10ef220148c7910b00a5023e0e180210eaa022c047899d1466120c05282bb0ae606a40d68489223a28bc20a8111017e0f5c22d880d0f02039488582c0811f00843738755057606a495180b50d2a023c65340219622272424180a522be27240108489164202cc95e8af4816728d4038851305b2011419e834118da2b92010c9c9146a01c45858491017e14240708b190efa4af43f48af500420cb402240a38a76028c54d853d153e02cc3aa8697063644540bb8572816b144c02240a3814602ce090804481471a5450c850925a62a7204fca9d01162a7a04acb2501162c7a049c37d2279023e3568144811b023c0469239001e024c07d408f811a013c007809522261cc404a91f9060a013c0e9800b247217d4460800503ea0a3c05d808f045607f204ac04f2472024e30b8309012902360e98755234635942e1804f13a201f40ce407386960342036c69502f900860e38246801b0084006406b80160fb2022c045001601cc0468af9164e01ac58a806d165628e40e38b050c0a15240d1904080db2be40398b27225e2a8c89c87eb0f2a2c142a58a39015605ea035c06b160a2be40398b27225e2a8c89c87eb0efe28e404685db139a033429b406b811a2be40398b270e9e2cac0368a39038e0e9c3f4884301262c1430290410c8e187c0358b0f09162732049c07323ee01b2046c073011a))) (q (q (ReplayFast.packedGroup 6 0x328c022404980b6012429983fd1b81012672682911e0d011600680451c96111c002843b1c8a0ecc0a440458bfe019a019c001060a00340008015241e0192000c001006607a40084033800207a436a8267006500065b0800103e20012000c00f00da2d8477c8f0b0d861b5401990b300ca000478291ab0ac203d2000c06d16c23be478586c30daa00cc0248f03008a000474a403383f600ca022c4b31df21b0c93d8065066a04d402283fb00a6383c77e8a0f08a601a477f404980da2d8436a8ef91e161b0c024804b24f6136c08a806524ea3c1426086f717d60e2c09c404980da2d8436a8ef91e161b0c74a84c902ae000462f8f0480033be40008e0f184a012403280890876013477f400182ae1324361817300021e1c42784c308261bdc6c190b300c901b65b08f0680d317a428c86650ffe20a4965406780ca114c2258fb51f9200141d983fb1f59015e0078057005501967518fcf06c2009403d405f8d2e171a01fc30700d500d60948390801f003402f800e8027172c01f400f806a189c8d6800b012e003c5b08dd1235a1d740058035001e17dc004804302de0c7a004c009002609ea02fc75d00bd0186771806080c7003c238405f801e43f2029c259003a097a00bc38b003d0036005800d00a61a3a006c01f03260634024818303123b84839924309ce161c0068053063d0036194818b09e613d40068016802300440cd40578022021202ac0112551014e00881e480470044011402580220d5200bc0170049013600892ac8087004470540278022434a00fc011016d005e00b80118022281c0e980270606007a020c609003100e60078614806b003c069401d803a009c67d804100fe017c0d089c0803b0104013807f00be00742998136803b009c67d801d0256477c0138cfb003a42e47fd402f824a00d2013c0390612009c01c830524aa162401781d30022274c00a90bd04f23742017c00b007200541828011000a009c8d581f124aa163c2568151009e01e41118307030a00bc0b88103065d00e601c8275004d00e601c80278016009a01cc1d30072004485e804d217214cc50380cb21660e340eb804322121da42c480c6808700448428287081a3a2a01cd0b9009e0ee42998397184a014c02192390072015c07482a31dea084c02a40578016004400284810111015607580f1009e024403a926280a7002c7cb8039881a00e2026c0110a1646aa01cc011007100ee0078011007500f618883ea803b007401e8b612472066a01ec75d001e48d432981dd08ca3cca01bc00f0c2d007632a800f801e42cc00e81ea801f007400a8187001d007601e8037003900f6027800e803b005400e4037a35a175a016c5b7006d009e008816a801f00540074011804e122c036807100e60044034803d009a05945b0800f00c614bc699825700a608842c3859107960d1c04584d3250200b2029c00900ca0bcc1e6403d82ca01cc0348b63002201b407c848b004e003c29585d7067209740f4803d00ce014c0ac404d96c201cc24585d700a90046039848b004e00443ac809900ad004607c801100e2122c239804d0022122c07c80730502050a008c00300e601c403680f9091611cc91c801104c601f40058513169a2ecc07e8b8880fb002c5c38b4b17622f340e3808680af2d8c02b852a805b00b421e8453092e37a2016c2b1005a10fc2098de680e7009c040807300d20c249694069804e01a403681d30916009c70380fe80e703e4013836b062e0054005808d225e023c183830905ee1ec2038c06d03a6009c59d406d8016009c18f848b01da01b405780ad05d2046a036c48b004e47e40e683e680af433c17d404d8006002c91c804d00da2f0c5c48bcd1766071c3a786d9074d01361a7811280670984022402780e2013c1218071001603cc013803304ce015c02780f72472122c026835913a204c46b280ab14ee4752026c0f901e6009c01980110016015c038923901d2050c30480ab009a393400d807280af009c02780f300ae01f40a980f909160d6401983bb002101f602b800b0716009c03880f3247200cc008826701ea185c026405780e2090c027404d809a3f3c6e8812b16c20c3417e8f4b1d62052c0f38f8a8067005488d4027809e01c41218057011e009c5b0827700160d82013c04f00e209dc11180f30126013403e8095004e14840058f091c9e101c0198fa7010649d41b287a303da3f1c41b817e804f009c03e807104ee024c026804f00f2088c07780950a42002c7588f09006e3f1c20383fb1f4e3ec413f80c51d2e094c1ff409584ee03cc6cc407d80e209dc049807d0099024e02780710486015c047d2390299009e02780710486015c91c814d009e01c407982770446009c026407d8d82002c7e7402786da002c7588f0906e611640138f8a80f70fec7d84057809e03dc07780f300f601c413b80570b86023c493838b0eaa0c6c2b083cd05420aa403e886d0031023e2e18057009e01e403d92390b46002c10785610f560f344e0407590e6184a038c30f00ea01c203ec00b023901d638a842080e341fc079811680cf019c1a8406f876e076a035c3eb02aa042a029d2390c1203a2015ca8100ea2b2c0378a09011e01d4565806b00de00ac0298b971412070485a8cab08e614ec6d2877b0f2244a41bd8b7c80d701ac5be807d172e2a0403a8acb00de) (ReplayFast.packedGroup 4 0xc3c26840158716007c00e80070032005400d86a1095a002c03286f5008a11dc0148391000616c43fa88370945007600c80150036003400e830705b500760038019002a006c350800b071611dc019805f027601ac360802680371a840058305061a0004276401580321a8400a830d0a6613b200ac0070716007c6cc80470716001c00c800b003e011406e86a10656022418383eb02e6005200cc561000e002c03287170032003e020800e80330e2c00d8123003e001c00c830d0069006e1c5801f000e05e4935821a80330e2c00f8007001649ac1f583070e2e0002003c38b0016001c00c801f00361c64220401b8e32006400580070716007c1e485f1003600e200cc7150eaa149c0058007003a320c00c82f11ac9007601d800b000e018c1868076800f00840034011803a0042022c021056d00ae2028004801f003c015402d801e03d2011c00f00450056726801500ca169c09d8e510bbe132417185331c1e0bdc71e925110a21e9c22c825304590086007802d00ca0054859927b16c200040fd826124de09cc01084eb1f921a6c030402d80960114006804d009200b45b08e0e805b00342ef8e510826356c19a81a500a600b4724404d85220132029d25524ea0612026c44b000a10fc0258001001a012418283fb1dfe0ecc77e404b8b82)) (q (ReplayFast.packedGroup 3 0x161878003800200dc08b8005060a001c0058021007e000a003c025000a0c146cc800b04a6004c02782231ba201940a4830700aa010c14883eb00a2016476f80311a6a0dcc77b810909fa3bfc037829500110016002800b0031001600580110055000600a801724d60e2c00f800f06121a5c1c183890002002c00b8021002a001c6e883eb08aa006c00280a9004600bc02b401b801e0c2400580170033008402e400f8002005400c800b000e0194006832b07d611dc267800e8003005c00583070622000200bc0150032002c0038065002e006c1958391001e132c266803d08ed006e18680070032002c00a8065001e) (ReplayFast.packedGroup 0 0x6800100060014182800b006e019436a82670059))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26843 : (runProg 6 (evenMask 217) (s26843,get4 s26843 0) p26843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26843 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,Z7683,(R u1 Z5 1)⟩,⟨Z927,Z4878,Z927,Z927⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5963,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u22 Z2762 22),Z6889,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R Z190 u100 100),Z3971,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1079 22),(R Z5039 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u36 Z2042 36),Z6199,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2988 u26 26),Z7012,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z405 u88 88),Z4206,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5279 u102 102),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6470,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R Z3202 u30 30),(R Z7208 u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z704,Z4656,Z704,Z704⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5718 u102 102),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2515 49),Z6749,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,(R Z7487 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7766 u116 116),(R u65 Z31 65)⟩,⟨Z969,(R Z4914 u76 76),Z969,Z969⟩,⟨Z1896,(R Z6019 u116 116),Z1896,Z1896⟩,⟨(R u63 Z2815 63),Z6917,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z255 22),Z4024,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1154,Z5070,Z1154,Z1154⟩,⟨Z2115,Z6242,Z2115,Z2115⟩,⟨(R u90 Z3010 90),Z7056,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z455,Z4350,Z455,Z455⟩,⟨Z1356,Z5304,Z1356,Z1356⟩,⟨Z2321,Z6571,Z2321,Z2321⟩,⟨(R u63 Z3235 63),Z7250,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4738 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1627 u30 30),Z5744,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2538 113),Z6777,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z7524 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,Z7842,(R u65 Z64 65)⟩,⟨Z985,(R (R Z4957 u76 76) u102 102),Z985,Z985⟩,⟨Z1935,(R Z6091 u116 116),Z1935,Z1935⟩,⟨Z2878,(R Z6949 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z314 15),(R Z4078 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1190,(R Z5159 u102 102),Z1190,Z1190⟩,⟨(R u44 Z2148 44),Z6346,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3085 44),Z7131,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4488,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5459,Z1400,Z1400⟩,⟨Z2355,(R Z6662 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z7307 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4772,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5804 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3542,(R Z7550 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5009 u76 76),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2004,Z6143,Z2004,Z2004⟩,⟨(R u49 Z2920 49),Z6978,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z375,Z4130,Z375,Z375⟩,⟨Z1248,Z5239,Z1248,Z1248⟩,⟨Z2182,(R Z6398 u88 88),Z2182,Z2182⟩,⟨(R u63 Z3140 63),Z7176,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4590 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1429,Z5587,Z1429,Z1429⟩,⟨(R u112 Z2386 112),Z6722,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7410 u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4827,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,Z5840,Z1808,Z1808⟩,⟨(R u36 Z2666 36),Z6850,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3613,Z7597,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7738 u116 116),(R u65 Z19 65)⟩,⟨Z941,Z4886,Z941,Z941⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5975 u88 88),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u22 Z2769 22),Z6899,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3980,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1086 22),(R Z5044 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u112 Z2064 112),Z6210,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2992,(R Z7019 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4242,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5285,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6483 u116 116),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3211,(R Z7213 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u94 Z711 94),Z4684,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5723 u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2526 113),Z6754,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R (R Z7498 u88 88) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R Z7779 u116 116),(R u1 Z36 1)⟩,⟨Z973,(R Z4924 u76 76),Z973,Z973⟩,⟨(R Z1919 u102 102),Z6034,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z6933,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u22 Z264 22),Z4038,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1174,(R Z5093 u102 102),Z1174,Z1174⟩,⟨Z2134,Z6286,Z2134,Z2134⟩,⟨(R u63 Z3037 63),(R Z7086 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4366,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1369,Z5311,Z1369,Z1369⟩,⟨Z2329,Z6595,Z2329,Z2329⟩,⟨(R u63 Z3241 63),Z7263,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4744 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1631,Z5752,Z1631,Z1631⟩,⟨(R u49 Z2543 49),Z6783,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R Z7530 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z4980 u76 76),Z989,Z989⟩,⟨Z1939,Z6102,Z1939,Z1939⟩,⟨Z2883,(R Z6953 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z320 15),(R Z4092 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1194 22),(R Z5164 u102 102),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u44 Z2152 44),(R Z6363 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3093,Z7136,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),(R Z4518 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1404,(R Z5475 u102 102),Z1404,Z1404⟩,⟨Z2365,Z6670,Z2365,Z2365⟩,⟨(R u63 Z3268 63),(R (R Z7317 u88 88) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4779,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1758,(R Z5809 u102 102),Z1758,Z1758⟩,⟨(R u49 Z2597 49),Z6816,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3555,(R (R Z7561 u88 88) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1031 22),(R (R Z5022 u76 76) u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z2024 u111 111),(R Z6159 u116 116),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2943 113),Z6992,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z379,(R Z4154 u102 102),Z379,Z379⟩,⟨(R u90 Z1264 90),Z5245,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2186 u108 108),Z6411,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3154 127),Z7190,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4600 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1438,Z5605,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6729,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z7431 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z864,(R Z4850 u102 102),Z864,Z864⟩,⟨(R Z1815 u100 100),Z5851,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6861,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,Z7632,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,Z7746,(R u65 Z23 65)⟩,⟨Z951,Z4895,Z951,Z951⟩,⟨(R u36 Z1837 36),Z5994,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2800 u102 102),Z6905,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1095 22),(R Z5054 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6222 u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z3001 90),(R Z7035 u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4322,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5293,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u44 Z2258 44),Z6539,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u94 Z3218 94),Z7228,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z716 94),Z4704,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5729,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6760,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7504 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z7796,(R u1 Z40 1)⟩,⟨Z977,(R Z4930 u76 76),Z977,Z977⟩,⟨Z1927,(R Z6047 u88 88),Z1927,Z1927⟩,⟨(R u127 Z2849 127),Z6938,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4046,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1180 u88 88),(R Z5118 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2138 44),Z6299,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3051 127),(R Z7093 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4444,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1387,Z5441,Z1387,Z1387⟩,⟨(R Z2342 u111 111),(R Z6619 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3248 127),(R Z7287 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4751,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,(R Z5793 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2547 49),Z6791,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3510,(R Z7537 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3849,Z88,Z88⟩,⟨Z999,(R Z4989 u76 76),Z999,Z999⟩,⟨Z1943,(R Z6114 u88 88),Z1943,Z1943⟩,⟨Z2899,(R Z6958 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z335 79),(R Z4104 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1198 22),Z5211,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2156,(R Z6374 u88 88),Z2156,Z2156⟩,⟨(R Z3119 u116 116),Z7161,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z577,Z4528,Z577,Z577⟩,⟨Z1414,Z5488,Z1414,Z1414⟩,⟨(R Z2369 u48 48),(R Z6706 u116 116),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3291 127),(R Z7385 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4801,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1762 u100 100),Z5818,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2633 113),Z6827,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3574,(R (R Z7565 u88 88) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3882,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1064,(R (R Z5027 u76 76) u102 102),Z1064,Z1064⟩,⟨(R Z2029 u111 111),Z6170,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2953 113),(R Z6998 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z390,Z4168,Z390,Z390⟩,⟨Z1273,Z5261,Z1273,Z1273⟩,⟨(R u44 Z2191 44),Z6435,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3165 127),(R Z7199 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R Z4620 u102 102),Z671,Z671⟩,⟨(R Z1471 u30 30),(R Z5623 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2495 112),(R Z6734 u88 88),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3326,(R Z7450 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z904 90),Z4854,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1821 36),Z5860,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2732 113),Z6879,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,Z7648,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3730,Z7758,(R u65 Z27 65)⟩,⟨Z964,(R Z4904 u76 76),Z964,Z964⟩,⟨Z1880,Z6006,Z1880,Z1880⟩,⟨(R (R Z2804 u86 86) u102 102),Z6910,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z4008,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1141,(R Z5064 u102 102),Z1141,Z1141⟩,⟨Z2108,Z6230,Z2108,Z2108⟩,⟨(R u90 Z3006 90),Z7041,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4338,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z5298,Z1343,Z1343⟩,⟨Z2300,(R Z6559 u116 116),Z2300,Z2300⟩,⟨(R u94 Z3223 94),Z7236,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4732,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5736,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6764,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z7510 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R Z7815 u116 116),(R u1 Z44 1)⟩,⟨Z981,(R Z4935 u76 76),Z981,Z981⟩,⟨Z1931,Z6063,Z1931,Z1931⟩,⟨Z2859,Z6944,Z2859,Z2859⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4062 u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1186 22),Z5145,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2144,Z6314,Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z7101,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4470,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1392,(R Z5455 u102 102),Z1392,Z1392⟩,⟨(R Z2347 u111 111),Z6639,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3253 127),(R Z7293 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4765,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5799 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6796 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3531,(R Z7544 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5003 u76 76) u102 102),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1978,Z6130,Z1978,Z1978⟩,⟨(R (R Z2911 u88 88) u116 116),Z6969,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4118 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1202,Z5220,Z1202,Z1202⟩,⟨Z2170,(R (R Z6390 u88 88) u116 116),Z2170,Z2170⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7171 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z585 44),Z4544,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1422 90),Z5493,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u112 Z2377 112),Z6716,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7401 u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4806,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1773 36),Z5829,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2645 u116 116),(R Z6845 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3589,Z7588,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z173,Z3915,Z173,Z173⟩,⟨(R Z1072 u86 86),(R Z5033 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2034,Z6186,Z2034,Z2034⟩,⟨Z2961,(R Z7006 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R Z400 u88 88),Z4184,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1317 90),Z5266,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2235,Z6455,Z2235,Z2235⟩,⟨Z3198,(R Z7203 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z695 u30 30),Z4640,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1499,Z5660,Z1499,Z1499⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6745 u116 116),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3392,Z7460,Z3392,Z3392⟩⟩,⟨⟨Z922,(R Z4869 u102 102),Z922,Z922⟩,⟨(R u36 Z1825 36),Z5954,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2743 113),Z6883,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R Z7657 u116 116),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R Z7685 u116 116),(R u1 Z6 1)⟩,⟨Z937,Z4880,Z937,Z937⟩,⟨(R u36 Z1830 36),Z5966,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u22 Z2766 22),Z6891,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z3974 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1080 22),(R Z5040 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u36 Z2043 36),Z6202,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z2989 u26 26),(R Z7013 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z406,Z4210,Z406,Z406⟩,⟨(R u90 Z1323 90),(R Z5282 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2241 u111 111),Z6478,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3203 u30 30),(R Z7209 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u94 Z705 94),Z4664,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5719 u102 102),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2518 49),(R Z6750 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R Z7489 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,Z7768,(R u65 Z32 65)⟩,⟨Z970,(R Z4915 u76 76),Z970,Z970⟩,⟨Z1911,Z6023,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6918 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4026,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1167,Z5071,Z1167,Z1167⟩,⟨Z2121,Z6246,Z2121,Z2121⟩,⟨Z3012,Z7078,Z3012,Z3012⟩⟩,⟨⟨Z459,Z4358,Z459,Z459⟩,⟨Z1364,Z5305,Z1364,Z1364⟩,⟨Z2326,Z6587,Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z7254 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4740 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1628 u30 30),Z5745,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2540 113),(R Z6779 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z7527 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z7849 u116 116),(R u65 Z65 65)⟩,⟨Z986,(R Z4959 u76 76),Z986,Z986⟩,⟨Z1936,Z6093,Z1936,Z1936⟩,⟨Z2880,(R Z6950 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z315 15),(R Z4080 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1191,(R Z5160 u102 102),Z1191,Z1191⟩,⟨(R u44 Z2149 44),(R Z6350 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3086,Z7133,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),Z4494,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨Z2356,(R Z6663 u116 116),Z2356,Z2356⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7308 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4773,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,(R Z5805 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2576 113),(R Z6804 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3543,(R Z7551 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R Z5010 u76 76),Z1023,Z1023⟩,⟨Z2006,Z6154,Z2006,Z2006⟩,⟨(R u49 Z2921 49),(R Z6979 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z376,Z4142,Z376,Z376⟩,⟨(R Z1259 u26 26),Z5240,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2183 u108 108),(R Z6399 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7185 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4593 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1431 90),Z5591,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 Z2387 112),Z6723,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3317,Z7411,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4835,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z5841,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2667 36),(R Z6853 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3614,Z7599,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,Z7739,(R u65 Z20 65)⟩,⟨Z948,Z4887,Z948,Z948⟩,⟨(R u36 Z1834 36),Z5982,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u22 Z2773 22),Z6900,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3982,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1088 22),(R Z5045 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u112 Z2065 112),Z6211,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u90 Z2995 90),Z7020,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4244,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1329 90),Z5287,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u44 Z2252 44),Z6486,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u94 Z3212 94),(R Z7214 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z712,Z4688,Z712,Z712⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5724 u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2527 113),Z6755,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,(R Z7499 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3747,(R Z7784 u116 116),(R u1 Z37 1)⟩,⟨Z974,(R Z4926 u76 76),Z974,Z974⟩,⟨(R Z1920 u102 102),Z6038,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),Z6934,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4040,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1176 u88 88),Z5095,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,Z6290,Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R Z7088 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4422,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1375,Z5312,Z1375,Z1375⟩,⟨Z2330,Z6603,Z2330,Z2330⟩,⟨(R u63 Z3242 63),(R Z7275 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4746 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u94 Z1644 94),(R Z5789 u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2544 49),Z6784,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z7532 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,(R (R Z4982 u76 76) u102 102),Z990,Z990⟩,⟨Z1940,Z6103,Z1940,Z1940⟩,⟨Z2884,(R Z6955 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z328 79),(R Z4096 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1195 22),Z5175,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2153,(R Z6366 u88 88),Z2153,Z2153⟩,⟨Z3101,(R Z7142 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),(R Z4520 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,(R Z5478 u102 102),Z1411,Z1411⟩,⟨Z2366,(R Z6691 u116 116),Z2366,Z2366⟩,⟨(R u63 Z3269 63),(R Z7318 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4781,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5810 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),Z6817,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3560,(R Z7562 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R u22 Z1032 22),(R (R Z5023 u76 76) u102 102),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2025 u111 111),Z6162,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2946 113),Z6993,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z380,Z4158,Z380,Z380⟩,⟨(R u90 Z1265 90),Z5255,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2187,Z6418,Z2187,Z2187⟩,⟨(R u127 Z3162 127),Z7192,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4610 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1445 u76 76),Z5606,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6730,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3323,Z7432,Z3323,Z3323⟩⟩,⟨⟨(R u22 Z876 22),Z4851,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1817,Z5852,Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6862,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7643,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R Z7751 u116 116),(R u65 Z24 65)⟩,⟨Z952,Z4896,Z952,Z952⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5995,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2801 u86 86),Z6907,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z4000,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z5055 u76 76),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2083,(R Z6223 u116 116),Z2083,Z2083⟩,⟨Z3002,Z7036,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),Z4326,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1334 90),Z5295,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6543,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3220,Z7229,Z3220,Z3220⟩⟩,⟨⟨(R u94 Z717 94),Z4706,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5730,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6761 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,(R Z7505 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,Z7801,(R u1 Z41 1)⟩,⟨Z978,(R Z4931 u76 76),Z978,Z978⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨(R u127 Z2850 127),Z6939,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4048,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1183 22),Z5125,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u44 Z2139 44),Z6302,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3056 127),(R Z7094 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4460,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1388,Z5443,Z1388,Z1388⟩,⟨(R Z2343 u111 111),Z6622,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3249 127),(R Z7290 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4753,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5794 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6792,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R Z7539 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R Z4991 u76 76),Z1004,Z1004⟩,⟨Z1944,(R Z6115 u88 88),Z1944,Z1944⟩,⟨(R (R Z2907 u88 88) u116 116),Z6961,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4110 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1199,(R Z5213 u102 102),Z1199,Z1199⟩,⟨Z2167,(R Z6375 u88 88),Z2167,Z2167⟩,⟨(R Z3120 u108 108),Z7162,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z579,Z4532,Z579,Z579⟩,⟨(R Z1418 u26 26),Z5489,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2370 u48 48),(R Z6707 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3292 127),(R Z7395 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4802,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1763 u102 102),Z5820,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),Z6839,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7566 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3884,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1065,(R (R Z5028 u76 76) u102 102),Z1065,Z1065⟩,⟨Z2030,Z6174,Z2030,Z2030⟩,⟨(R u113 Z2955 113),Z6999,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z392,Z4170,Z392,Z392⟩,⟨Z1280,Z5262,Z1280,Z1280⟩,⟨Z2229,(R Z6438 u116 116),Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z7200,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨(R u94 Z1478 94),Z5635,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z6735,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3327,Z7452,Z3327,Z3327⟩⟩,⟨⟨(R u90 Z905 90),Z4856,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1822 36),Z5862,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2733 113),Z6880,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3635,(R Z7649 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7763 u116 116),(R u65 Z28 65)⟩,⟨Z965,(R Z4908 u76 76),Z965,Z965⟩,⟨Z1892,Z6007,Z1892,Z1892⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6914 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4014 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1150,Z5066,Z1150,Z1150⟩,⟨Z2110,Z6234,Z2110,Z2110⟩,⟨(R u90 Z3007 90),(R Z7050 u116 116),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4342,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1344,Z5300,Z1344,Z1344⟩,⟨Z2317,Z6562,Z2317,Z2317⟩,⟨Z3224,Z7237,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z730 15),(R Z4733 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5738,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6765 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R Z7511 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7828,(R u1 Z45 1)⟩,⟨Z982,(R Z4936 u76 76),Z982,Z982⟩,⟨Z1932,Z6066,Z1932,Z1932⟩,⟨Z2871,Z6945,Z2871,Z2871⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4064 u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1187,Z5146,Z1187,Z1187⟩,⟨Z2145,Z6323,Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z7116,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨Z1393,Z5456,Z1393,Z1393⟩,⟨Z2348,(R Z6643 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3254 127),Z7294,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4766,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5800 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6797 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,(R Z7546 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5004 u76 76),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1999,Z6131,Z1999,Z1999⟩,⟨Z2912,Z6972,Z2912,Z2912⟩⟩,⟨⟨Z353,(R Z4120 u76 76),Z353,Z353⟩,⟨Z1207,Z5221,Z1207,Z1207⟩,⟨Z2171,(R (R Z6391 u88 88) u116 116),Z2171,Z2171⟩,⟨Z3124,Z7172,Z3124,Z3124⟩⟩,⟨⟨Z586,Z4548,Z586,Z586⟩,⟨(R u90 Z1424 90),Z5500,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 Z2378 112),(R Z6717 u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3297 127),(R Z7404 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4808,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1774 36),Z5830,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2656,Z6846,Z2656,Z2656⟩,⟨Z3591,Z7589,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z179,Z3927,Z179,Z179⟩,⟨(R Z1074 u86 86),(R Z5034 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2036 36),Z6194,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2965,Z7007,Z2965,Z2965⟩⟩,⟨⟨(R Z402 u88 88),Z4186,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1318 90),Z5267,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6462,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z3199 u30 30),(R Z7205 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z696 u30 30),Z4644,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5661,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z6746,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨Z3393,(R Z7471 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z924,(R Z4871 u102 102),Z924,Z924⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5958,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2744 113),Z6884,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,Z7665,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,Z7687,(R u1 Z12 1)⟩,⟨Z939,Z4883,Z939,Z939⟩,⟨(R u36 Z1831 36),Z5970,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2767,Z6893,Z2767,Z2767⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z3976 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1082 22),(R Z5041 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2046,Z6203,Z2046,Z2046⟩,⟨(R Z2990 u26 26),Z7014,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4212,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5283 u102 102),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6479,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3208,(R Z7211 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z706,Z4668,Z706,Z706⟩,⟨(R u94 Z1536 94),(R Z5720 u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2524 49),Z6751,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R Z7491 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R Z7773 u116 116),(R u65 Z34 65)⟩,⟨Z971,(R Z4919 u76 76),Z971,Z971⟩,⟨Z1913,Z6026,Z1913,Z1913⟩,⟨(R u127 Z2834 127),Z6930,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z4028,Z262,Z262⟩,⟨Z1168,Z5072,Z1168,Z1168⟩,⟨Z2122,Z6266,Z2122,Z2122⟩,⟨Z3018,(R Z7083 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z472,Z4360,Z472,Z472⟩,⟨Z1366,Z5306,Z1366,Z1366⟩,⟨Z2327,(R Z6590 u116 116),Z2327,Z2327⟩,⟨(R u63 Z3238 63),Z7255,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4742 u76 76) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1629 u30 30),Z5750,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2541,Z6780,Z2541,Z2541⟩,⟨Z3495,(R (R Z7528 u88 88) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R Z7850 u116 116),(R u65 Z66 65)⟩,⟨Z987,(R Z4963 u76 76),Z987,Z987⟩,⟨Z1937,Z6095,Z1937,Z1937⟩,⟨Z2881,(R Z6951 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4086 u76 76) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1192,(R Z5162 u102 102),Z1192,Z1192⟩,⟨(R u44 Z2150 44),(R Z6354 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3087 44),(R Z7134 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4506,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1402,Z5462,Z1402,Z1402⟩,⟨Z2357,Z6666,Z2357,Z2357⟩,⟨(R u63 Z3265 63),(R Z7311 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4775 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1723 36),(R Z5806 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2577 113),(R Z6805 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3547,(R (R Z7554 u88 88) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1025 22),(R Z5011 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2009,Z6155,Z2009,Z2009⟩,⟨(R u49 Z2932 49),Z6980,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z377,Z4146,Z377,Z377⟩,⟨(R Z1260 u26 26),Z5242,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2184 u108 108),Z6402,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3152 127),Z7186,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4596 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1433 90),(R Z5599 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2390 112),Z6727,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3318,Z7424,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4836,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),Z5844,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,Z6854,Z2669,Z2669⟩,⟨Z3615,Z7604,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,Z7741,(R u65 Z21 65)⟩,⟨Z949,Z4889,Z949,Z949⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5983,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2781,Z6902,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z221 65),Z3990,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1089 22),(R Z5046 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2066,Z6218,Z2066,Z2066⟩,⟨Z2997,Z7032,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z426 1),Z4250,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5289,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6534,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3214,Z7217,Z3214,Z3214⟩⟩,⟨⟨(R u94 Z714 94),Z4692,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5725,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2528 113),Z6756,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R Z7502 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7792,(R u1 Z38 1)⟩,⟨Z975,(R (R Z4928 u76 76) u102 102),Z975,Z975⟩,⟨(R Z1922 u102 102),Z6043,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),Z6936,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z4042,Z275,Z275⟩,⟨(R Z1177 u88 88),Z5099,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2136,(R Z6294 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3049 127),(R Z7091 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4426,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1376,Z5432,Z1376,Z1376⟩,⟨Z2338,Z6606,Z2338,Z2338⟩,⟨(R u63 Z3244 63),Z7276,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4748 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u94 Z1645 94),(R Z5790 u102 102),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2545 49),Z6786,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3501,(R Z7535 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,(R Z4984 u76 76),Z995,Z995⟩,⟨Z1941,Z6106,Z1941,Z1941⟩,⟨Z2885,(R (R Z6956 u88 88) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z331 79),(R Z4098 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1196 22),Z5176,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2154,(R Z6371 u88 88),Z2154,Z2154⟩,⟨Z3110,Z7150,Z3110,Z3110⟩⟩,⟨⟨(R Z562 u76 76),Z4522,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1412,(R Z5479 u102 102),Z1412,Z1412⟩,⟨Z2367,Z6695,Z2367,Z2367⟩,⟨(R u63 Z3271 63),(R Z7340 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4782,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5814 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2610 49),Z6825,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,(R Z7563 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3880,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1049,(R (R Z5024 u76 76) u102 102),Z1049,Z1049⟩,⟨(R Z2027 u111 111),Z6163,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2947 113),Z6994,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z383,Z4160,Z383,Z383⟩,⟨(R u90 Z1267 90),(R Z5259 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2188 u108 108),Z6423,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3163 127),Z7193,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4616 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,(R Z5618 u102 102),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6731,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z7444,Z3324,Z3324⟩⟩,⟨⟨(R u22 Z877 22),Z4852,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u36 Z1819 36),Z5854,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2727 113),(R Z6866 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,Z7644,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,Z7752,(R u65 Z25 65)⟩,⟨Z960,Z4901,Z960,Z960⟩,⟨Z1871,Z5999,Z1871,Z1871⟩,⟨(R (R Z2802 u86 86) u102 102),Z6908,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z4002,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R Z5056 u76 76),Z1129,Z1129⟩,⟨Z2104,Z6226,Z2104,Z2104⟩,⟨Z3003,(R Z7039 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z441 65),Z4328,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1338 90),Z5296,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R u44 Z2265 44) u48 48),Z6555,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨(R u94 Z3221 94),Z7231,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z719,Z4724,Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5732,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6762,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R Z7508 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,Z7806,(R u1 Z42 1)⟩,⟨Z979,(R Z4932 u76 76),Z979,Z979⟩,⟨Z1929,Z6054,Z1929,Z1929⟩,⟨(R u127 Z2852 127),Z6942,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4052 u76 76),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1184 22),(R Z5129 u102 102),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u44 Z2140 44),Z6303,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3057 127),Z7097,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4464,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1389,Z5447,Z1389,Z1389⟩,⟨(R Z2344 u111 111),Z6630,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3250 127),(R Z7291 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5796 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6793 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3527,(R Z7542 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1010,(R (R Z4993 u76 76) u102 102),Z1010,Z1010⟩,⟨Z1950,Z6118,Z1950,Z1950⟩,⟨(R (R Z2908 u88 88) u116 116),Z6962,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4112 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1200,Z5215,Z1200,Z1200⟩,⟨Z2168,(R Z6378 u88 88),Z2168,Z2168⟩,⟨(R (R Z3121 u108 108) u116 116),Z7169,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z580 44),Z4536,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1420 u26 26),Z5491,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2371 u48 48),Z6713,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7398 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4804 u102 102),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6840,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3582,Z7568,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3895,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1070 u86 86),(R Z5029 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z2031 36),(R Z6178 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2956 113),Z7000,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z394,Z4180,Z394,Z394⟩,⟨Z1287,Z5263,Z1287,Z1287⟩,⟨Z2230,Z6442,Z2230,Z2230⟩,⟨Z3177,Z7201,Z3177,Z3177⟩⟩,⟨⟨(R Z692 u30 30),Z4630,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1481 94),Z5636,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z6738,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨Z3352,(R Z7458 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z913 u86 86),Z4857,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5866,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2738 113),(R Z6881 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,Z7650,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,Z7764,(R u65 Z29 65)⟩,⟨Z966,(R Z4910 u76 76),Z966,Z966⟩,⟨Z1893,Z6015,Z1893,Z1893⟩,⟨Z2806,Z6915,Z2806,Z2806⟩⟩,⟨⟨Z244,Z4018,Z244,Z244⟩,⟨Z1151,Z5067,Z1151,Z1151⟩,⟨Z2112,Z6235,Z2112,Z2112⟩,⟨Z3008,Z7051,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z450 65),Z4343,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1349,Z5301,Z1349,Z1349⟩,⟨Z2318,Z6563,Z2318,Z2318⟩,⟨(R u63 Z3232 63),Z7248,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4734 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5740,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6767,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z7522 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,Z7832,(R u65 Z62 65)⟩,⟨Z983,(R Z4953 u76 76),Z983,Z983⟩,⟨Z1933,Z6078,Z1933,Z1933⟩,⟨Z2872,(R Z6946 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z308 15),(R Z4072 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1188,(R Z5157 u102 102),Z1188,Z1188⟩,⟨Z2146,(R Z6338 u116 116),Z2146,Z2146⟩,⟨Z3068,Z7128,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),(R Z4478 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,Z5457,Z1394,Z1394⟩,⟨Z2353,Z6647,Z2353,Z2353⟩,⟨(R u127 Z3257 127),Z7295,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4769,Z758,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5801 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6799 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3538,(R Z7548 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1020 u116 116),(R Z5005 u76 76),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2001,Z6138,Z2001,Z2001⟩,⟨(R u49 Z2914 49),Z6973,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z372,Z4122,Z372,Z372⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨Z2179,(R Z6394 u88 88),Z2179,Z2179⟩,⟨(R u63 Z3127 63),Z7173,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4550,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1425,Z5506,Z1425,Z1425⟩,⟨Z2380,Z6719,Z2380,Z2380⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7408 u88 88) u116 116),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4810,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1785,Z5831,Z1785,Z1785⟩,⟨(R u36 Z2664 36),Z6848,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3593,Z7591,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3931,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1075,(R Z5036 u76 76),Z1075,Z1075⟩,⟨(R u36 Z2037 36),Z6195,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2977,Z7008,Z2977,Z2977⟩⟩,⟨⟨(R Z403 u88 88),Z4188,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5277 u102 102),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6463,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R Z3200 u30 30),(R Z7206 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z697 u30 30),Z4646,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 Z1529 94),Z5690,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2509 49),Z6747,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,Z7472,Z3395,Z3395⟩⟩,⟨⟨Z925,(R Z4873 u102 102),Z925,Z925⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5959,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2745 113),Z6886,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,(R Z7670 u116 116),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3682,Z7734,(R u1 Z18 1)⟩,⟨Z940,Z4884,Z940,Z940⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5974 u88 88),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u22 Z2768 22),(R Z6898 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3978,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1083 22),(R Z5042 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u36 Z2049 36),Z6207,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2991 u26 26),Z7018,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z4222,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5284 u102 102),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6482 u116 116),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3209,(R (R Z7212 u88 88) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z708,Z4676,Z708,Z708⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5722 u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2525 113),Z6752,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R Z7494 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3745,Z7774,Z35⟩,⟨Z972,(R Z4922 u76 76),Z972,Z972⟩,⟨(R Z1918 u102 102),Z6030,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6932 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4030,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1171,Z5091,Z1171,Z1171⟩,⟨Z2133,(R Z6282 u116 116),Z2133,Z2133⟩,⟨(R u63 Z3025 63),(R Z7085 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4362,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1367,Z5310,Z1367,Z1367⟩,⟨Z2328,(R Z6591 u116 116),Z2328,Z2328⟩,⟨(R u63 Z3239 63),(R Z7262 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4743 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1630 u30 30),Z5751,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2542 49),Z6781,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R Z7529 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R Z7852 u116 116),(R u65 Z67 65)⟩,⟨Z988,(R Z4964 u76 76),Z988,Z988⟩,⟨Z1938,Z6098,Z1938,Z1938⟩,⟨Z2882,(R Z6952 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4088 u76 76) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1193 22),(R Z5163 u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u44 Z2151 44),(R Z6362 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3091 44),Z7135,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4510,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,(R Z5474 u102 102),Z1403,Z1403⟩,⟨Z2358,Z6667,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z7313 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4777,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1737,(R Z5808 u102 102),Z1737,Z1737⟩,⟨(R Z2593 u116 116),Z6809,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3553,(R Z7555 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1027 22),(R (R Z5021 u76 76) u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2013,(R Z6158 u116 116),Z2013,Z2013⟩,⟨(R u113 Z2940 113),Z6981,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z378,Z4148,Z378,Z378⟩,⟨(R u90 Z1262 90),Z5244,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2185 u108 108),Z6410,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7188 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4597 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1435 90),Z5601,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2399 u102 102),(R Z6728 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3319,Z7425,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4838,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z5850,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z6859,Z2700,Z2700⟩,⟨Z3616,Z7622,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,Z7744,(R u65 Z22 65)⟩,⟨Z950,Z4892,Z950,Z950⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5991,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2790,(R Z6903 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z225 65),Z3992,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1092 22),(R Z5049 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u112 Z2076 112),Z6219,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u90 Z2998 90),(R Z7034 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5290,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6535,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3217,Z7218,Z3217,Z3217⟩⟩,⟨⟨Z715,Z4700,Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5727,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z6757,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R Z7503 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7794 u116 116),(R u1 Z39 1)⟩,⟨Z976,(R Z4929 u76 76),Z976,Z976⟩,⟨Z1925,(R Z6046 u88 88),Z1925,Z1925⟩,⟨(R u127 Z2847 127),Z6937,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z4044,Z284,Z284⟩,⟨(R Z1179 u88 88),Z5116,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2137 44),Z6298,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3050 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4428,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1382,Z5436,Z1382,Z1382⟩,⟨Z2340,Z6615,Z2340,Z2340⟩,⟨(R u63 Z3247 63),(R Z7280 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4749 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),(R Z5791 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),(R Z6790 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,(R (R Z7536 u88 88) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3848,Z87,Z87⟩,⟨Z998,(R Z4988 u76 76),Z998,Z998⟩,⟨Z1942,Z6110,Z1942,Z1942⟩,⟨Z2888,(R Z6957 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z334 79),(R Z4100 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1197 22),Z5181,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2155,(R Z6373 u88 88),Z2155,Z2155⟩,⟨(R (R Z3118 u108 108) u116 116),Z7159,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z567,Z4524,Z567,Z567⟩,⟨Z1413,Z5481,Z1413,Z1413⟩,⟨Z2368,(R Z6703 u116 116),Z2368,Z2368⟩,⟨(R u63 Z3273 63),Z7342,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4783,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5816 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R Z6826 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R (R Z7564 u88 88) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨Z1063,(R (R Z5026 u76 76) u102 102),Z1063,Z1063⟩,⟨(R Z2028 u111 111),Z6166,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2952 113),Z6997,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z386,Z4164,Z386,Z386⟩,⟨(R u90 Z1268 90),Z5260,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2189,Z6434,Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7195,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4618 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1470 u30 30),(R Z5620 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2494 112),Z6733,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3325,Z7446,Z3325,Z3325⟩⟩,⟨⟨(R Z888 u26 26),Z4853,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5855,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2731 113),(R Z6871 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,Z7645,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,Z7757,(R u65 Z26 65)⟩,⟨Z961,Z4902,Z961,Z961⟩,⟨Z1873,Z6003,Z1873,Z1873⟩,⟨(R (R Z2803 u86 86) u102 102),Z6909,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z4006,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1130,Z5062,Z1130,Z1130⟩,⟨Z2107,Z6227,Z2107,Z2107⟩,⟨(R u90 Z3004 90),Z7040,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4334 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5297,Z1341,Z1341⟩,⟨Z2295,(R Z6558 u116 116),Z2295,Z2295⟩,⟨(R u94 Z3222 94),(R Z7235 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4726,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5735,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6763,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R (R Z7509 u88 88) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,Z7813,(R u1 Z43 1)⟩,⟨Z980,(R Z4934 u76 76),Z980,Z980⟩,⟨Z1930,Z6062,Z1930,Z1930⟩,⟨Z2855,(R Z6943 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4054 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1185 22),(R Z5139 u102 102),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2142,Z6310,Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z7098,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4466,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1390,Z5451,Z1390,Z1390⟩,⟨(R Z2345 u111 111),Z6631,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3252 127),Z7292,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4759 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5797 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6794 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3528,(R (R Z7543 u88 88) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1017 u88 88),(R Z4995 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6968 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4116 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1201,Z5219,Z1201,Z1201⟩,⟨Z2169,(R Z6379 u88 88),Z2169,Z2169⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7170 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u44 Z581 44),Z4542,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1421 90),Z5492,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2375 112),Z6714,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3295 127),(R Z7399 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z811,Z4805,Z811,Z811⟩,⟨(R u36 Z1770 36),Z5822,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),Z6841,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3585,Z7569,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z162,Z3903,Z162,Z162⟩,⟨(R Z1071 u86 86),(R Z5031 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2033,Z6182,Z2033,Z2033⟩,⟨(R u113 Z2958 113),Z7001,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z397,Z4182,Z397,Z397⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5265,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2231,Z6454,Z2231,Z2231⟩,⟨Z3194,(R Z7202 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z694 u30 30),Z4638,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1482 94),Z5650,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6739,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3357,Z7459,Z3357,Z3357⟩⟩,⟨⟨Z917,Z4858,Z917,Z917⟩,⟨(R u36 Z1824 36),Z5872,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2739 113),(R Z6882 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7653,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3738,Z7765,(R u65 Z30 65)⟩,⟨Z967,(R (R Z4912 u76 76) u102 102),Z967,Z967⟩,⟨Z1894,(R Z6018 u116 116),Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z6916,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z4022,Z247,Z247⟩,⟨Z1153,Z5068,Z1153,Z1153⟩,⟨Z2113,(R Z6238 u88 88),Z2113,Z2113⟩,⟨(R u90 Z3009 90),Z7052,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4348,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨Z2319,Z6566,Z2319,Z2319⟩,⟨(R u63 Z3234 63),Z7249,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4736 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R Z6776 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z7523 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R Z7841 u116 116),(R u65 Z63 65)⟩,⟨Z984,(R Z4955 u76 76),Z984,Z984⟩,⟨Z1934,(R Z6090 u116 116),Z1934,Z1934⟩,⟨Z2875,(R Z6947 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z309 15),(R Z4074 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1189,(R Z5158 u102 102),Z1189,Z1189⟩,⟨(R u44 Z2147 44),Z6342,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3071,Z7129,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1399,Z5458,Z1399,Z1399⟩,⟨Z2354,Z6658,Z2354,Z2354⟩,⟨(R u127 Z3259 127),Z7305,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4771,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5802 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2574 113),(R Z6802 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3539,(R (R Z7549 u88 88) u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5006 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2002,Z6142,Z2002,Z2002⟩,⟨(R u49 Z2917 49),Z6974,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z374,Z4124,Z374,Z374⟩,⟨Z1247,(R Z5238 u102 102),Z1247,Z1247⟩,⟨Z2180,(R Z6395 u88 88),Z2180,Z2180⟩,⟨(R u63 Z3128 63),(R Z7174 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4552,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1427,Z5507,Z1427,Z1427⟩,⟨Z2384,Z6721,Z2384,Z2384⟩,⟨(R u127 Z3299 127),(R Z7409 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4811,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1791,Z5835,Z1791,Z1791⟩,⟨Z2665,Z6849,Z2665,Z2665⟩,⟨Z3595,Z7596,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3955,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1077 22),(R Z5037 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2040,Z6198,Z2040,Z2040⟩,⟨Z2986,Z7009,Z2986,Z2986⟩⟩,⟨⟨(R Z404 u88 88),Z4194,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5278 u102 102),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6466,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R Z3201 u30 30),(R Z7207 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z702,Z4652,Z702,Z702⟩,⟨(R u94 Z1530 94),(R Z5717 u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2511 49),Z6748,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,(R Z7486 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z926,(R Z4874 u102 102),Z926,Z926⟩,⟨(R u36 Z1828 36),Z5962,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2753,(R Z6887 u88 88),Z2753,Z2753⟩,⟨Z3666,Z7671,Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26843 ok26843)
