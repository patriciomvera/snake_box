import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s37900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 111057922768904) (lf 57349)) (node (lf 188431) (lf 12885426211) (lf 8560199070791429079082) (lf 188431)) (node (lf 581699) (lf 9150449837458353291292) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 860278797688422412) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885787659) (lf 3359031) (lf 882782500026875916) (lf 2885787659)) (node (lf 127005338443943) (lf 981902379597906006) (lf 8560199075189475590194) (lf 127005338443943)) (node (lf 61028331806791) (lf 9150666016837537234984) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194319) (lf 91265840840742) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662170764) (lf 3440993) (lf 882786898073387028) (lf 87970662170764)) (node (lf 91277957943850287122137102) (lf 9150404794865009737744) (lf 909835983628353606) (lf 91277957943850287122137102)) (node (lf 135804116164807) (lf 14630469716) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 107759388057668) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 1008895936393117712) (lf 8117477209723059650596) (lf 18143619751945)) (node (lf 66524279136297) (lf 138548666662936) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 8855446074954330406990) (lf 794719) (lf 794719)) (node (lf 16980599005) (lf 81367081844744) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1597575) (lf 3326229) (lf 666609716033650700) (lf 1597575)) (node (lf 2214830097) (lf 16107724912) (lf 101160438923312) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 8855446047466539712540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 1004423672578670604) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 76973062357004) (lf 7453250302387237781643)) (node (lf 57727649128487) (lf 83572547584016) (lf 882806689282687032) (lf 57727649128487)) (node (lf 62128917192783) (lf 7600923345159537033262) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 105015306240048) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 3211631) (lf 1098959680724140052) (lf 14161191059)) (node (lf 35737416572945) (lf 1134986279256752144) (lf 8560235117180634153034) (lf 35737416572945)) (node (lf 104576584825608357357961290) (lf 136355548954736) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926621122665) (lf 1004423676739420234) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1269787) (lf 981891931351760920) (lf 882796790993518630) (lf 1269787)) (node (lf 136902151184537) (lf 9150512885654113337368) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564941984) (lf 8855419057754612645974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 990882084149297160) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 747674509326467084) (lf 4630683653)) (node (lf 12953329809) (lf 878307492936286266) (lf 108858899480624) (lf 12953329809)) (node (lf 120410416439435) (lf 123156577386536) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150666052579048063144) (lf 909832138022010900) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1140973579) (lf 3457357) (lf 7748371182666264117268) (lf 1140973579)) (node (lf 128104447402149) (lf 6715371526736136437776) (lf 8560280143281303289912) (lf 128104447402149)) (node (lf 102158438020455122562727954) (lf 9150666020136072118318) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 134153237332016) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187346) (lf 3506553) (lf 765702099828031524) (lf 10182981046451145187346)) (node (lf 133602945163411) (lf 6715317487938654404632) (lf 134148204101712) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 9150666024534118629430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114361) (lf 990907379560972370) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618171440365453450) (lf 1008895937198424092) (lf 7453367402570055188518) (lf 8043618171440365453450)) (node (lf 12550824091) (lf 6715371533333206204444) (lf 12550824091) (lf 12550824091)) (node (lf 1892547) (lf 111063492976714) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 909820588183601160) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 801717704855011340) (lf 13355835527)) (node (lf 10773348921001831055364) (lf 1135014321366990912) (lf 1044956066809086000) (lf 10773348921001831055364)) (node (lf 6241787973) (lf 7896134297435675148328) (lf 6241787973) (lf 6241787973)) (node (lf 68727060930661) (lf 860288694903832612) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7600842263877932630150) (lf 3391829) (lf 81371108605972) (lf 7600842263877932630150)) (node (lf 11745452171) (lf 8855220860888101011472) (lf 990899676335702084) (lf 11745452171)) (node (lf 64327135158293) (lf 136351925076026) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 990896933730746424) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838675991) (lf 3539327) (lf 9002812838871671652388) (lf 5838675991)) (node (lf 135802102669491) (lf 9150341748868272947224) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321693) (lf 9150566950839874437184) (lf 6510321693) (lf 6510321693)) (node (lf 16980599003) (lf 134148204101727) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805813397) (lf 878304193596047406) (lf 990883184735125542) (lf 10805813397)) (node (lf 516151) (lf 100066027552796) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 108864469516296) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 101160438923272) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548869) (lf 3244301) (lf 7248412680) (lf 548869)) (node (lf 1319063) (lf 13825761358) (lf 93465736773674) (lf 1319063)) (node (lf 1630403) (lf 8855364982673246896156) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 860288693293219852) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885902347) (lf 3211577) (lf 8560181039900245147660) (lf 2885902347)) (node (lf 6715398561535624495238) (lf 1008926176385433690) (lf 97863783284786) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 102266258800686) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 882796792805621798) (lf 16040911055) (lf 16040911055))) (node (node (lf 10738606220) (lf 3539297) (lf 891794097328144404) (lf 10738606220)) (node (lf 131403384938639) (lf 8265006115321614434320) (lf 108858899562566) (lf 131403384938639)) (node (lf 15101255833) (lf 16912449620) (lf 15101255833) (lf 15101255833)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330320810210796666888) (lf 1135014318145765392) (lf 990882084149657636) (lf 10330320810210796666888)) (node (lf 66524816023577) (lf 8855256894083166552088) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 981902372551442516) (lf 1843423) (lf 1843423)) (node (lf 16980549853) (lf 81369229328392) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1335443) (lf 3490073) (lf 666609717912698892) (lf 1335443)) (node (lf 4362346521) (lf 16913031292) (lf 101162317971504) (lf 4362346521)) (node (lf 15503843527) (lf 6715398561528040243240) (lf 15503843527) (lf 15503843527)) (node (lf 16175145191) (lf 76973062479884) (lf 16175145191) (lf 16175145191))) (node (node (lf 15944059559941) (lf 3195205) (lf 8560280119092047478796) (lf 15944059559941)) (node (lf 31339370061861) (lf 8264825971336519286800) (lf 909828285167910968) (lf 31339370061861)) (node (lf 6510223377) (lf 8855301942174068244526) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991730552880) (lf 107758515421232) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 3457393) (lf 8560280123490093989908) (lf 14161240211)) (node (lf 11215908654132681310224) (lf 9150548910053085855760) (lf 9003002010946742485066) (lf 11215908654132681310224)) (node (lf 138003542139091) (lf 864791189650931766) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 111057922941002) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644179) (lf 1116999920173121560) (lf 1044926379994775590) (lf 3959644179)) (node (lf 1116998273120780440) (lf 8043744270026546003992) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876647) (lf 9298167937122211463254) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 91262686642184) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 765688907835981836) (lf 13221601413)) (node (lf 1335331) (lf 981891933633462330) (lf 990902974870536240) (lf 1335331)) (node (lf 1053962173196812426) (lf 7084369471799921393704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 945860935041040404) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3457359) (lf 747678905225494548) (lf 5301723147)) (node (lf 1044936279962468516) (lf 756683907872915472) (lf 9003056044246666379320) (lf 1044936279962468516)) (node (lf 133605092909203) (lf 113261912113206) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 909832140035276850) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 3375485) (lf 882795691481890852) (lf 86321931657363)) (node (lf 1089971177395601554) (lf 8264843990133075312664) (lf 1044956067077619804) (lf 1089971177395601554)) (node (lf 68725987057755) (lf 7896134310629814681664) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712016057) (lf 1098993770618060882) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129237020685) (lf 13087604776) (lf 882796793678037030) (lf 51129237020685)) (node (lf 1581243) (lf 7895963154052764991516) (lf 1581243) (lf 1581243)) (node (lf 1925283) (lf 105013292728328) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 107756703318024) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 891803995751956615) (lf 3359023) (lf 7231952416195958210572) (lf 891803995751956615)) (node (lf 15369314469) (lf 1008919577168183374) (lf 1099005860212703280) (lf 15369314469)) (node (lf 6241787917) (lf 963862685006069800) (lf 6241787917) (lf 6241787917)) (node (lf 13429788193594314408036) (lf 891802892548751396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 26939175854089) (lf 3473751) (lf 7305739396888977145876) (lf 26939175854089)) (node (lf 8633913991695749628042) (lf 102264245534736) (lf 8117513256112264724548) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 117660629778496) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 891820491177246788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268893319) (lf 878294295977984016) (lf 8117396144929766834212) (lf 10268893319)) (node (lf 135801968418983) (lf 7084333434206809341976) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 9150666030031676768320) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 76969035268104) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 963877534318641198) (lf 93463857463338) (lf 121506572181645)) (node (lf 1564855) (lf 117658213859356) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 6375997448) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 1098979471933243400) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 120953527566344) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 1597524) (lf 828760191729549360) (lf 1269903)) (node (lf 6778691653) (lf 1080949679992766492) (lf 6778691653) (lf 6778691653)) (node (lf 16577781959) (lf 891789698409218060) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3440955) (lf 7748542315054057996300) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 9003056040948131495986) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 117659421818926) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 1098983323579875366) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3342691) (lf 8117477200926966628372) (lf 3422724115)) (node (lf 1071961176664227982) (lf 927820693713305616) (lf 9003056051943247773766) (lf 1071961176664227982)) (node (lf 2040033) (lf 136353804124246) (lf 2040033) (lf 2040033)) (node (lf 16577880247) (lf 108864469827654) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462613) (lf 10201096216) (lf 9002956954059747770404) (lf 101715094462613)) (node (lf 106115288719529) (lf 7896071238244798824472) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843297) (lf 1135024762163740756) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 81371108376584) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3473693) (lf 7305649320498383061004) (lf 872488965)) (node (lf 6510092321) (lf 107214598209590) (lf 107757508788272) (lf 6510092321)) (node (lf 1630405) (lf 8855220874082240544808) (lf 1630405) (lf 1630405)) (node (lf 136905372803301) (lf 860277698713649172) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731940491) (lf 3162439) (lf 9003056020057410568204) (lf 9731940491)) (node (lf 57728185999397) (lf 6420169578360718196752) (lf 990893079265935416) (lf 57728185999397)) (node (lf 1728595) (lf 9150512897748741242926) (lf 1728595) (lf 1728595)) (node (lf 16175186152) (lf 115461539381296) (lf 16175186152) (lf 16175186152))) (node (node (lf 15944596496403) (lf 3195253) (lf 9003056024455457079316) (lf 15944596496403)) (node (lf 1466419) (lf 8855446040869469945872) (lf 1044950569250865232) (lf 1466419)) (node (lf 138003542139035) (lf 8265069186607118663734) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130805) (lf 115455096930384) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 13087506460) (lf 7453286337776762372134) (lf 10537361547)) (node (lf 1531963) (lf 8855419023669752184856) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 9298167939321234718810) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 909818389160312840) (lf 2023663) (lf 2023663)))) (node (node (node (lf 882795696851353733) (lf 3211559) (lf 882782497342357516) (lf 882795696851353733)) (node (lf 417827) (lf 927848738507571264) (lf 115454224498736) (lf 417827)) (node (lf 7315529803) (lf 8264979106917989695528) (lf 7315529803) (lf 7315529803)) (node (lf 16040943787) (lf 1044916484390510612) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3293521) (lf 9002758786880050085908) (lf 9731956871)) (node (lf 127555698237604) (lf 9297915697060171284496) (lf 9002902928456405270596) (lf 127555698237604)) (node (lf 1089988771729391762) (lf 131953610063926) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315731) (lf 990896933328093234) (lf 16846315731) (lf 16846315731))) (node (node (lf 85772108734610) (lf 3506557) (lf 945846087204601892) (lf 85772108734610)) (node (lf 31339772796967) (lf 6420223625954293252120) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 963875879145603136) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 120953527591004) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164982626875817996) (lf 1080956280485314600) (lf 909818389563260966) (lf 10478164982626875817996)) (node (lf 1581213) (lf 9297915703657241051164) (lf 1581213) (lf 1581213)) (node (lf 1876069) (lf 105014500835336) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 7248150536) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79790579942186610048679940) (lf 3244337) (lf 8560117989505461846028) (lf 79790579942186610048679940)) (node (lf 30239724199943) (lf 1135020368882270286) (lf 882803388868755506) (lf 30239724199943)) (node (lf 7315431437) (lf 8265105207707556298792) (lf 7315431437) (lf 7315431437)) (node (lf 7584210991) (lf 945860936114782244) (lf 7584210991) (lf 7584210991))) (node (node (lf 26940249612297) (lf 3391835) (lf 8560117993903508357140) (lf 26940249612297)) (node (lf 1351821) (lf 117657408552976) (lf 8560280149878373056580) (lf 1351821)) (node (lf 65426781003847) (lf 136352327729216) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863588) (lf 107757508788287) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 13087408144) (lf 882795692287361060) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 100065759117336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 1008919572671791182) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732084845) (lf 891789696731021320) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270363) (lf 1080971124630487086) (lf 9002839863767970807850) (lf 270363)) (node (lf 11806492703664705568800) (lf 136349911810076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15369543845) (lf 12818677768) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 990899676335603720) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 134148204101640) (lf 1335429)) (node (lf 1564815) (lf 14631329882) (lf 1098976173398310960) (lf 1564815)) (node (lf 1630279) (lf 9150548916650155622428) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 122604942393356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3375425) (lf 9002920912068589207564) (lf 13624270987)) (node (lf 22542605918217) (lf 1117024662070427760) (lf 882806687403638840) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 138550143057966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 909832139498405930) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570453523) (lf 3342697) (lf 945837291111841812) (lf 5570453523)) (node (lf 62125695688745) (lf 963849490866536464) (lf 1044946171204337738) (lf 62125695688745)) (node (lf 136354475983000) (lf 136354072559706) (lf 136354475983000) (lf 136354475983000)) (node (lf 9150697582724241866934) (lf 111057050402890) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805780629) (lf 878307490654584856) (lf 1098968476817391652) (lf 10805780629)) (node (lf 136901614297257) (lf 9150449835259330035736) (lf 136901614297257) (lf 136901614297257)) (node (lf 106390194929471084095471648) (lf 1117015860944044116) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007711) (lf 828752495148040200) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 738667311950757900) (lf 1409392645)) (node (lf 15100813469) (lf 1008913531129298998) (lf 107759387836464) (lf 15100813469)) (node (lf 15570878660) (lf 113260972589096) (lf 15570878660) (lf 15570878660)) (node (lf 15638241449) (lf 860285395295158292) (lf 15638241449) (lf 15638241449))) (node (node (lf 10537279629) (lf 3293511) (lf 6789140490831622602772) (lf 10537279629)) (node (lf 57727649128457) (lf 8264843985735028801552) (lf 8117513249515194957880) (lf 57727649128457)) (node (lf 63227757748243) (lf 1116988373153251374) (lf 63227757748243) (lf 63227757748243)) (node (lf 1990771) (lf 127556167467056) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 3375481) (lf 7231871364596804927524) (lf 46731190542357)) (node (lf 11289920813158002606098) (lf 9298239956233342550032) (lf 120953527566416) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 8265105215404137693238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 127550328922192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 828753596270444582) (lf 14698111123)) (node (lf 11585104751532957909034) (lf 9298167903037351002136) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876163) (lf 9298276037806919712880) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 91266713174024) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 945832893065068556) (lf 2617319431)) (node (lf 1466531) (lf 981891934036115520) (lf 134148203872304) (lf 1466531)) (node (lf 5033730061) (lf 8855301938875533361192) (lf 5033730061) (lf 5033730061)) (node (lf 1126030764498567338) (lf 860278799299035172) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892706443) (lf 3277139) (lf 81369229557780) (lf 13892706443)) (node (lf 10994736881380318601250) (lf 7600842263873569800208) (lf 8560199085085080240196) (lf 10994736881380318601250)) (node (lf 64327672045651) (lf 12482936890) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 882810542673657912) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 3408255) (lf 1098968476816900132) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7600815246673852039192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 1135012667535818816) (lf 6510321749) (lf 6510321749)) (node (lf 8255266875) (lf 127550597431391) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361557) (lf 11678277678) (lf 1044926379995037734) (lf 10537361557)) (node (lf 138551351525532) (lf 7895990175650529263644) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047258149) (lf 105015306240008) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 97863783038984) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740061028098951421958) (lf 3227955) (lf 882782498147827724) (lf 9740061028098951421958)) (node (lf 88859811084653856798556166) (lf 123156241842260) (lf 891810588123512882) (lf 88859811084653856798556166)) (node (lf 12249124504285802479628) (lf 9298140890235679752232) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449731119) (lf 90167202013220) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849072140) (lf 3539291) (lf 882786896194338836) (lf 82209907429036952849072140)) (node (lf 61026184060971) (lf 136349106503696) (lf 9003056050843736145988) (lf 61026184060971)) (node (lf 16577650899) (lf 131955220676686) (lf 16577650899) (lf 16577650899)) (node (lf 138555110105316) (lf 990899682979577924) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1253401) (lf 927831143100301328) (lf 882795694166409252) (lf 1253401)) (node (lf 35737953558569) (lf 10201235480) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520860) (lf 8855401038958056620110) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227619420) (lf 1044912086343319560) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 221207) (lf 12214362166) (lf 7453376411968333201450) (lf 221207)) (node (lf 17248559289) (lf 864776895999770652) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 860268902083624972) (lf 7047274567) (lf 7047274567)) (node (lf 3383707) (lf 108857020432392) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 115454224498696) (lf 90117)) (node (lf 778263) (lf 12886237248) (lf 909820590465564714) (lf 778263)) (node (lf 614467) (lf 9298023790048298139676) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 860280996711710732) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3424567) (lf 9002893890470824935436) (lf 5033271307)) (node (lf 100616656707719) (lf 1008923977362178134) (lf 945853783786258482) (lf 100616656707719)) (node (lf 61028197556295) (lf 9298239969427482083368) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 860285396503117862) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731948684) (lf 3473761) (lf 9002893894868871446548) (lf 9731948684)) (node (lf 96218744414351) (lf 7600923328666862616592) (lf 945864778902536262) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 15033172052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 1098986074036666436) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 1008913528579162128) (lf 8560199067492894195748) (lf 31337759285257)) (node (lf 66524279136281) (lf 7084369463003828371480) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 9150593980134220103758) (lf 778331) (lf 778331)) (node (lf 141304224719069) (lf 828743699054886920) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1204363) (lf 3375385) (lf 7748299120674179547148) (lf 1204363)) (node (lf 4362346525) (lf 16644333688) (lf 945857082320945200) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 9298167905236374257692) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 1044940126306500620) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1155085) (lf 3522881) (lf 1098955282677628940) (lf 1155085)) (node (lf 31338833174537) (lf 6715299469142098378768) (lf 9002893914660080746552) (lf 31338833174537)) (node (lf 53331750412305) (lf 864786791604420654) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991999184976) (lf 105015708942384) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 3285391) (lf 8117513229723985657876) (lf 12013723795)) (node (lf 62126769446953) (lf 8043744265628499492880) (lf 9002956974950468698186) (lf 62126769446953)) (node (lf 104576584825608357357961242) (lf 138554572243056) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 1044946177043005514) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946378251) (lf 1008895936929988632) (lf 891803990382477350) (lf 1946378251)) (node (lf 136901614182553) (lf 963853888913047576) (lf 136901614182553) (lf 136901614182553)) (node (lf 843877) (lf 9150566962934502342742) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 1044925280483049480) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 8560036924712169029644) (lf 4630814725)) (node (lf 15100813457) (lf 927848738104918074) (lf 1098987168514752560) (lf 15100813457)) (node (lf 1053962173398212802) (lf 131952670539816) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 909808494965243924) (lf 1925227) (lf 1925227))) (node (node (lf 1140973575) (lf 3490125) (lf 8560027921910960783380) (lf 1140973575)) (node (lf 128105521160359) (lf 6862945479326081286160) (lf 990893080339775544) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 9298239972726016966702) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 882810542271004722) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981044251920580612) (lf 3539321) (lf 7453250307880231714852) (lf 10182981044251920580612)) (node (lf 133603213598867) (lf 7084252369413516525592) (lf 990907373990936658) (lf 133603213598867)) (node (lf 1810525) (lf 7896071256936496496698) (lf 1810525) (lf 1810525)) (node (lf 17249018089) (lf 1044950575089516626) (lf 17249018089) (lf 17249018089))) (node (node (lf 1286173) (lf 1080971123422527516) (lf 882796791798988838) (lf 1286173)) (node (lf 16845856947) (lf 6862945485923151052828) (lf 16845856947) (lf 16845856947)) (node (lf 1892515) (lf 12818677855) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 93465736462344) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3260715) (lf 8560090967907697573900) (lf 11208417415)) (node (lf 10773348921001831055364) (lf 113262784577614) (lf 120953527566384) (lf 10773348921001831055364)) (node (lf 7315529797) (lf 8265069178910537269288) (lf 7315529797) (lf 7315529797)) (node (lf 7584194661) (lf 882810541331480612) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 3359063) (lf 1098959680723877908) (lf 1187857)) (node (lf 15772016811) (lf 9150368766067990708240) (lf 1044942872669454404) (lf 15772016811)) (node (lf 64327672045637) (lf 138550948364346) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306045013) (lf 1044940129259290680) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3691175943) (lf 1335363) (lf 7231952429390097743908) (lf 3691175943)) (node (lf 101717107859607) (lf 9297915701458217795608) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 8855446067257749012544) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 666609712007053320) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805813389) (lf 878307492130979886) (lf 9003001991155533185062) (lf 10805813389)) (node (lf 516143) (lf 102265050841116) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 108858027065352) (lf 7852564517) (lf 7852564517)) (node (lf 17248821441) (lf 990893079265738760) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 90119) (lf 3260685) (lf 134148203872264) (lf 90119)) (node (lf 1319055) (lf 13826023502) (lf 1098971775352045610) (lf 1319055)) (node (lf 1663171) (lf 963856087936303132) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 882810539720867852) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033385995) (lf 3277113) (lf 891789699281633292) (lf 5033385995)) (node (lf 8486322024707362447522) (lf 1080983770423492698) (lf 1098976173398556722) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 105564793733166) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 945860936248999974) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3162467) (lf 9002902902068126203924) (lf 1204243)) (node (lf 855780147877691534) (lf 8855301925681393827856) (lf 1098987168514834502) (lf 855780147877691534)) (node (lf 2040023) (lf 119861129461846) (lf 2040023) (lf 2040023)) (node (lf 16712130775) (lf 108864469598278) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345598996) (lf 878297595049787416) (lf 1044925280483409956) (lf 10330428900450345598996)) (node (lf 66524279021593) (lf 9150404799263056248856) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 1008923970718318676) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975708) (lf 945837291111350280) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1597587) (lf 3375389) (lf 9002677717688710758412) (lf 1597587)) (node (lf 6509830169) (lf 878304194132918326) (lf 1098979471933243440) (lf 6509830169)) (node (lf 14430036103) (lf 7084333443002902364200) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404841) (lf 122604942622732) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1946296333) (lf 3260741) (lf 990868891083964428) (lf 1946296333)) (node (lf 26940786647049) (lf 8855121781696298680336) (lf 8560199078488010473528) (lf 26940786647049)) (node (lf 7583965201) (lf 9150449847353957941294) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 111063492804656) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161436819) (lf 3482023) (lf 990873289130475540) (lf 14161436819)) (node (lf 11216124835161333678120) (lf 9298122862643030704144) (lf 9003056054142271029322) (lf 11216124835161333678120)) (node (lf 121510733439131) (lf 8265006136212335362102) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259417144) (lf 122609103372362) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107127819) (lf 1135014318682636312) (lf 91266713255974) (lf 6107127819)) (node (lf 1116994424628641944) (lf 9150548914451132366872) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 942183) (lf 9298276023513268551766) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 801731996492808200) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 765688909715030028) (lf 11074183301)) (node (lf 303139) (lf 1008908582051905594) (lf 1044946171204288560) (lf 303139)) (node (lf 8634058124478159274122) (lf 8264961092519480180776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 990896931314827284) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723143) (lf 3178833) (lf 6789149498030877360148) (lf 5301723143)) (node (lf 127554691580068) (lf 8264898028930557345808) (lf 7453376426261984362564) (lf 127554691580068)) (node (lf 133605361344659) (lf 12214501430) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662515) (lf 105015306485810) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657349) (lf 3391869) (lf 891802890870849572) (lf 86321931657349)) (node (lf 1089973376418857106) (lf 8855139800492854706200) (lf 9003056064037875679324) (lf 1089973376418857106)) (node (lf 53332555816989) (lf 8265069192104676802624) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 1044956072647655516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10477894764999764770828) (lf 107213658685480) (lf 9002893904764476096550) (lf 10477894764999764770828)) (node (lf 16980123835) (lf 8043537106642709839900) (lf 16980123835) (lf 16980123835)) (node (lf 1990851) (lf 81370235961352) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 5369102344) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13745036271623) (lf 3506479) (lf 7453313345080875483148) (lf 13745036271623)) (node (lf 1026913085091496068) (lf 1008919579315667022) (lf 134148204101680) (lf 1026913085091496068)) (node (lf 7315529741) (lf 1008898681950863400) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 909832139095752740) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 3490135) (lf 828743700665794580) (lf 26939175837705)) (node (lf 1400997) (lf 105562780467216) (lf 8560235113882099269700) (lf 1400997)) (node (lf 12544308438262509879364) (lf 119859653066816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104933028083) (lf 891820484734795844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282175639) (lf 878297594512916496) (lf 8560118002699601379364) (lf 12282175639)) (node (lf 135801968320663) (lf 783709903683698712) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369885) (lf 9298239982621621616704) (lf 8389369885) (lf 8389369885)) (node (lf 16846119099) (lf 801717702841434120) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345237) (lf 981891932828155950) (lf 7231952432688632627242) (lf 14832345237)) (node (lf 1564847) (lf 119857237147676) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 120959097602056) (lf 15638241445) (lf 15638241445)) (node (lf 3195139) (lf 909834881834975240) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1098999263142838280) (lf 1106053)) (node (lf 1564827) (lf 14362632278) (lf 882803388063301680) (lf 1564827)) (node (lf 5704818693) (lf 1134992876326518812) (lf 5704818693) (lf 5704818693)) (node (lf 16577781927) (lf 909832137485139980) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3506491) (lf 8117477196528920117260) (lf 11476770955)) (node (lf 1384489) (lf 1117015863829921888) (lf 1098976173398786098) (lf 1384489)) (node (lf 999912930287337614) (lf 123156980039726) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946281) (lf 860285396771553322) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3178857) (lf 8560199058696801173524) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 7896134284241535614992) (lf 1098987168515063878) (lf 8781505959233624260750)) (node (lf 1843353) (lf 138552827412566) (lf 1843353) (lf 1843353)) (node (lf 16577781975) (lf 108858899685446) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 13087473688) (lf 8560280132286187012132) (lf 10268893333)) (node (lf 106115288719513) (lf 8043645190834743672856) (lf 106115288719513) (lf 106115288719513)) (node (lf 12987084341976450695248) (lf 1008926169741606996) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056863) (lf 1098959680723648520) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 738667310071709708) (lf 1409359877)) (node (lf 10805813401) (lf 963877534855512118) (lf 945863679390810160) (lf 10805813401)) (node (lf 15637995717) (lf 100066832859176) (lf 15637995717) (lf 15637995717)) (node (lf 16175145189) (lf 860278798225293332) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537246859) (lf 3211591) (lf 1098955282677858316) (lf 10537246859)) (node (lf 57727112224777) (lf 85771570872336) (lf 1044936275599687736) (lf 57727112224777)) (node (lf 50033618231379) (lf 963865983540953134) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181843694) (lf 115455096930352) (lf 17181843694) (lf 17181843694))) (node (node (lf 46730922074131) (lf 3277173) (lf 1098959680724369428) (lf 46730922074131)) (node (lf 32439284424723) (lf 9150593946049359642640) (lf 115455969345616) (lf 32439284424723)) (node (lf 138003407855819) (lf 9150512902146787754038) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130793) (lf 120952655151184) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550643867) (lf 878301993364799516) (lf 801731998506172454) (lf 12550643867)) (node (lf 32439015923739) (lf 9298140881439586730008) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 9298239996915272777818) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 91264834125832) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3227943) (lf 891789696731316236) (lf 1105927)) (node (lf 1351843) (lf 107215269298240) (lf 120952453726256) (lf 1351843)) (node (lf 5436432397) (lf 7600923341861002149928) (lf 5436432397) (lf 5436432397)) (node (lf 16846250187) (lf 105013293449236) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3342673) (lf 828743699055116308) (lf 11745239183)) (node (lf 1400875) (lf 95667175669776) (lf 909834882237677636) (lf 1400875)) (node (lf 1089990970752647314) (lf 136351656640566) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315699) (lf 1044940128856637490) (lf 16846315699) (lf 16846315699))) (node (node (lf 83572884127876) (lf 3539325) (lf 990882084149395492) (lf 83572884127876)) (node (lf 30239992635415) (lf 92369177608216) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369947) (lf 1008911876090396736) (lf 8389369947) (lf 8389369947)) (node (lf 8389615707) (lf 122610311331932) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164980977407000588) (lf 1080971124227833896) (lf 909818391442309158) (lf 10478164980977407000588)) (node (lf 2072769) (lf 95667980976156) (lf 2072769) (lf 2072769)) (node (lf 7315726437) (lf 105014769303560) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 134148203610120) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9739988966106397196292) (lf 3309873) (lf 828739304498331660) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 117658683621460) (lf 882803390747803698) (lf 56628540203047)) (node (lf 7315628045) (lf 9150548923247225389096) (lf 7315628045) (lf 7315628045)) (node (lf 7449960527) (lf 990896932388569124) (lf 7449960527) (lf 7449960527))) (node (node (lf 44533509398537) (lf 3440987) (lf 828743702544842772) (lf 44533509398537)) (node (lf 11409850508) (lf 119856431841296) (lf 990899677409542212) (lf 11409850508)) (node (lf 12618104422856248672278) (lf 138551351017536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 138555110105330) (lf 107758515519556) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14429642887) (lf 878301992559493136) (lf 7748515306650433257508) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 102264782405656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218653) (lf 1080977167783460942) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558125) (lf 909804095508938760) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270359) (lf 1135014320159031342) (lf 7453367404769078444074) (lf 270359)) (node (lf 11806492703664705503264) (lf 138548935098396) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1099005867796758692) (lf 7248535560) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293443) (lf 1044942872669356040) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 6051198665889813790732) (lf 1597573)) (node (lf 8191210140627507527822) (lf 15033720928) (lf 882806686598234160) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 8265123215508996046876) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 945860934504169484) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3408193) (lf 945832893065330700) (lf 11476885643)) (node (lf 57727112241189) (lf 5756068777307456864272) (lf 7748515317645549535288) (lf 57727112241189)) (node (lf 6510223439) (lf 7084369475098456277038) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695729) (lf 990896932791222314) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 3178861) (lf 990873288056635412) (lf 10134659219)) (node (lf 35737416622097) (lf 981863889644453904) (lf 111057922818122) (lf 35737416622097)) (node (lf 1794139) (lf 131956428636256) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 122609103142986) (lf 2039929) (lf 2039929))) (node (node (lf 12416393365) (lf 927848735823216664) (lf 765703199339659302) (lf 12416393365)) (node (lf 136901614297241) (lf 7896134288639582126104) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450596896) (lf 1135030259721961556) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974959) (lf 882795691481792520) (lf 974959) (lf 974959)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 747674507178983436) (lf 2483134469)) (node (lf 10805780625) (lf 1080971125167358006) (lf 1098986069003108400) (lf 10805780625)) (node (lf 1663051) (lf 11274977320) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 882810540257738772) (lf 16712081641) (lf 16712081641))) (node (node (lf 10537246853) (lf 3342663) (lf 7231862348601457147924) (lf 10537246853)) (node (lf 57728185999369) (lf 8855139796094808195088) (lf 8560235107285029503032) (lf 57728185999369)) (node (lf 102158438020456222141603906) (lf 8855401021365870575662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986913395) (lf 127550328922160) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509573) (lf 3408249) (lf 747687703466000420) (lf 46731190509573)) (node (lf 11289920815357025861650) (lf 6198808653873847435288) (lf 1098999263142838352) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 8855401025763917086774) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018101) (lf 7248535632) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627467) (lf 107212853379100) (lf 8560118003799113007142) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 9150666008041444212760) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876131) (lf 105012756471820) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 1098969576328445960) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3506473) (lf 990868890009862156) (lf 4764803079)) (node (lf 1351717) (lf 1008913531800387648) (lf 990907372917112880) (lf 1351717)) (node (lf 7315628107) (lf 9150449844055423057960) (lf 7315628107) (lf 7315628107)) (node (lf 68727060930667) (lf 105014366699556) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222791) (lf 3293523) (lf 945837291111579668) (lf 11745222791)) (node (lf 10994736874783047434250) (lf 783705505637187600) (lf 909834884116725828) (lf 10994736874783047434250)) (node (lf 51132995624981) (lf 117660227125306) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306159701) (lf 882806688410271800) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1677910035) (lf 3441023) (lf 7453286336677250744356) (lf 1677910035)) (node (lf 93696104730988573316399126) (lf 756688305919426584) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057749) (lf 8043744292016778559552) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 1099005865245966440) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361549) (lf 11677491246) (lf 91266713518118) (lf 10537361549)) (node (lf 1564735) (lf 8264925057125391384604) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 105015708942344) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 1098976173398310920) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740061028098951421956) (lf 3277107) (lf 7748515293456293724172) (lf 9740061028098951421956)) (node (lf 88859811120682653817520134) (lf 123158389325908) (lf 8117459203021131530290) (lf 88859811120682653817520134)) (node (lf 12249124504285399777292) (lf 8855446054063609479208) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 110620845065368920025317422) (lf 1098983323445657636) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 82209907429036952849072136) (lf 3318163) (lf 7748515297854340235284) (lf 82209907429036952849072136)) (node (lf 61026049810471) (lf 138548129792016) (lf 1098986069003436100) (lf 61026049810471)) (node (lf 14430134423) (lf 136353267253326) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 990899676537126980) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 107212048072720) (lf 9002893903664964468772) (lf 13745439023113)) (node (lf 35737953558553) (lf 123155503644696) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 9150548944137946316878) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227553884) (lf 76973061799944) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 221199) (lf 13087719478) (lf 8560181056392919564330) (lf 221199)) (node (lf 1153027620231119008) (lf 7896071240443822080028) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 666609717040283660) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 1098987168514752520) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 120952453726216) (lf 155653)) (node (lf 86441664369572614215221262) (lf 12885450816) (lf 990885382684540970) (lf 86441664369572614215221262)) (node (lf 680003) (lf 7896134290838605381660) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 105012756086796) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3506487) (lf 891789697402585100) (lf 2885804043)) (node (lf 127005875314855) (lf 1080981571400237142) (lf 990889780731052082) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 9298275998224501112872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 860288695038050342) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662170764) (lf 3490145) (lf 891794095449096212) (lf 87970662170764)) (node (lf 131403384971431) (lf 864770298930003984) (lf 990900775847329862) (lf 131403384971431)) (node (lf 1843415) (lf 16107044948) (lf 1843415) (lf 1843415)) (node (lf 7986896983) (lf 1098986069003329604) (lf 7986896983) (lf 7986896983))) (node (node (lf 31338296188937) (lf 1080953530431176720) (lf 909817291930681380) (lf 31338296188937)) (node (lf 35737953443865) (lf 7600878297068635340824) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 9298167932724164952142) (lf 778327) (lf 778327)) (node (lf 17249050869) (lf 882786895388639240) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1335435) (lf 3408153) (lf 8117234002149041668108) (lf 1335435)) (node (lf 6509830173) (lf 16644595832) (lf 990893079265738800) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 9150666010240467468316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028456) (lf 1044912086343999500) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 15944059559947) (lf 3547567) (lf 8560235083095773691916) (lf 15944059559947)) (node (lf 57728185999399) (lf 7084234350616960499728) (lf 891813886658396216) (lf 57728185999399)) (node (lf 62127843434513) (lf 7896071250339426730030) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225344864161882050265136) (lf 107756703440944) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161207443) (lf 3375473) (lf 8560235087493820203028) (lf 14161207443)) (node (lf 62125695639569) (lf 8265105194513416765456) (lf 8560280153176907939914) (lf 62125695639569)) (node (lf 104576584825608357357895706) (lf 138555109113976) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515496) (lf 1044946171204460618) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959660571) (lf 1008913529116033048) (lf 91264834207782) (lf 3959660571)) (node (lf 864792845495894168) (lf 1008889885857841176) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 876645) (lf 8855446079352376918102) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 90167201529864) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 747674511205515276) (lf 10000375941)) (node (lf 15101075617) (lf 107214866645050) (lf 111056043720752) (lf 15101075617)) (node (lf 981897982089117834) (lf 136350717116456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976939) (lf 105013293219860) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154255887) (lf 3359055) (lf 738671709997269012) (lf 3154255887)) (node (lf 128105521160357) (lf 7084306408210998558736) (lf 9003002001051137835064) (lf 128105521160357)) (node (lf 133605361377491) (lf 102266795671606) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 882803389875388466) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046450943836164) (lf 3187075) (lf 801730896981262372) (lf 10182981046450943836164)) (node (lf 837769598262853778) (lf 7895909108658213191704) (lf 9003002015344788996178) (lf 837769598262853778)) (node (lf 53332555817045) (lf 8043744288718243676218) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185273) (lf 1044950569250971730) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 7748515307749944885286) (lf 15944730714125)) (node (lf 16845856939) (lf 7084306414808068325404) (lf 16845856939) (lf 16845856939)) (node (lf 1990891) (lf 105012755791880) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 97859890708488) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 801717706734059532) (lf 13355901063)) (node (lf 1315106069256880132) (lf 963883583041880142) (lf 1098999263142838320) (lf 1315106069256880132)) (node (lf 5436383245) (lf 8855364989270316662824) (lf 5436383245) (lf 5436383245)) (node (lf 8389533805) (lf 882795693293994020) (lf 8389533805) (lf 8389533805))) (node (node (lf 9346855575561) (lf 3408215) (lf 801722102901522452) (lf 9346855575561)) (node (lf 12550758539) (lf 9297942718657935556624) (lf 107759387934788) (lf 12550758539)) (node (lf 51132995510293) (lf 113262583201856) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 105015709368376) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 123156241842243) (lf 7305739405685070168100) (lf 5838921751)) (node (lf 135802102669479) (lf 95667712540696) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 9150593972437638709312) (lf 8389369941) (lf 8389369941)) (node (lf 16846315707) (lf 738667307118723080) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 927848737299611694) (lf 1044926380263669798) (lf 121506840682637)) (node (lf 1581247) (lf 105563585773596) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 111063492804616) (lf 6778560549) (lf 6778560549)) (node (lf 9482761497348356702400) (lf 1044936275599491080) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 155655) (lf 3293453) (lf 1098993765584617480) (lf 155655)) (node (lf 1564833) (lf 1335380) (lf 990885383758381098) (lf 1564833)) (node (lf 1728707) (lf 981870486714220572) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 882782499154460684) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3359035) (lf 9002902897670079692812) (lf 5033517067)) (node (lf 8486285992611741450374) (lf 1135026965952036954) (lf 990889781804892210) (lf 8486285992611741450374)) (node (lf 131405532717199) (lf 113261375242286) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 1044940128051331110) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 3195235) (lf 909808493958610964) (lf 1543675923)) (node (lf 1071961176664260774) (lf 9150449830861283524624) (lf 990900776921169990) (lf 1071961176664260774)) (node (lf 1761433) (lf 123159664394326) (lf 1761433) (lf 1761433)) (node (lf 16712130743) (lf 108858027147334) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598984) (lf 10200834072) (lf 90167201890340) (lf 10330428900450345598984)) (node (lf 11511308765289750265880) (lf 7084387477402337886232) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827031) (lf 1080981565829988436) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 990873288056143880) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 738667307924226060) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 878307492667850806) (lf 891820483057057840) (lf 4362346513)) (node (lf 127008023109831) (lf 783718699776720936) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 1098983321835044876) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 9003001976861882023948) (lf 9887580933094851559428)) (node (lf 57727649128485) (lf 9150269686876188377104) (lf 909828287046959160) (lf 57727649128485)) (node (lf 62128917192721) (lf 9298023799943902789678) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 5369225264) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 3506545) (lf 9003001981259928535060) (lf 7748434236364146507923)) (node (lf 11216124826914795094032) (lf 8265123208911926280208) (lf 1098989367538319434) (lf 11216124826914795094032)) (node (lf 138003542139083) (lf 8855301946572114755638) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710125199416) (lf 1098989372571549770) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 878297595318222876) (lf 1098969576328527910) (lf 6107389979)) (node (lf 9150449853405433495704) (lf 9298122867041077215256) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 942147) (lf 8855446081551400173658) (lf 942147) (lf 942147)) (node (lf 2056431) (lf 828753594659684360) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 9002776796880513089548) (lf 13221666949)) (node (lf 319523) (lf 1008913531397734458) (lf 111057922768944) (lf 319523)) (node (lf 5436432453) (lf 9150404808059149271080) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 990873288258060308) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3211601) (lf 7231871355800711905300) (lf 5301985295)) (node (lf 1044936279962468516) (lf 8855193839290336739344) (lf 891820483728162884) (lf 1044936279962468516)) (node (lf 1089990970954113218) (lf 117659958689846) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 97862910869554) (lf 16577880275) (lf 16577880275))) (node (node (lf 702645114753925252) (lf 3416479) (lf 909817289648767012) (lf 702645114753925252)) (node (lf 8929061901273685835922) (lf 9150287705672744402968) (lf 1098999263142969436) (lf 8929061901273685835922)) (node (lf 6241869909) (lf 8855365002464456196160) (lf 6241869909) (lf 6241869909)) (node (lf 2056315) (lf 1044956066809110620) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 981891932425502760) (lf 891803991053746214) (lf 85837127537679366701088780)) (node (lf 1532061) (lf 8264898035527627112476) (lf 1532061) (lf 1532061)) (node (lf 1990819) (lf 105014366601224) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 120952453464072) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 22541129293831) (lf 3522863) (lf 828739302619283468) (lf 22541129293831)) (node (lf 1368103) (lf 1080977171206242382) (lf 7305739413381651562546) (lf 1368103)) (node (lf 7315628101) (lf 1080956277062533160) (lf 7315628101) (lf 7315628101)) (node (lf 7584211047) (lf 105014366961700) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361882121) (lf 3539287) (lf 7748461254658811691028) (lf 44531361882121)) (node (lf 11476967565) (lf 113259361976336) (lf 945863681135755332) (lf 11476967565)) (node (lf 12544308438262509764628) (lf 123158187999296) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028069) (lf 909834889686761540) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 9663963152) (lf 9002839860469435924516) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 8264925054926368129048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 9298276011418640646208) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 828739301008310280) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832345229) (lf 1008901984982138926) (lf 7453313361573549899818) (lf 14832345229)) (node (lf 1581121) (lf 123155772080156) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 127556167467016) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 107757508788232) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 127550597431304) (lf 1138821)) (node (lf 1237135) (lf 14362894422) (lf 97861903990832) (lf 1237135)) (node (lf 11953940565910645915652) (lf 8043744272225569259548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 909804096918732812) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3522875) (lf 8560199054298754662412) (lf 13624254603)) (node (lf 26940786663461) (lf 1117015865977405536) (lf 7305793459875714990136) (lf 26940786663461)) (node (lf 1071978770998050958) (lf 131953073193006) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856913457) (lf 882810541734133802) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422740499) (lf 3211625) (lf 909808495837659156) (lf 3422740499)) (node (lf 35737416622121) (lf 8265069165716397735952) (lf 945866977925791818) (lf 35737416622121)) (node (lf 16711950489) (lf 123159932829786) (lf 16711950489) (lf 16711950489)) (node (lf 16577781943) (lf 1098987173548294214) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 878301993096364056) (lf 990882085223497764) (lf 12416393367)) (node (lf 136902151184567) (lf 8265006119719660945432) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600452128) (lf 1135026961187029076) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007735) (lf 747687700647411720) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 8117306059743079727116) (lf 2483101701)) (node (lf 10805813393) (lf 981891933365026870) (lf 990899676335603760) (lf 10805813393)) (node (lf 1908935) (lf 102265856147496) (lf 1908935) (lf 1908935)) (node (lf 132506789388457) (lf 860280997248581652) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321394720901) (lf 3227975) (lf 6125057704176870785044) (lf 86321394720901)) (node (lf 31339370061833) (lf 7084252365015470014480) (lf 101162318168120) (lf 31339370061833)) (node (lf 63227757764691) (lf 1008901980485746734) (lf 63227757764691) (lf 63227757764691)) (node (lf 140753663541480) (lf 120959097602096) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46731190509587) (lf 3309941) (lf 747687701318516772) (lf 46731190509587)) (node (lf 63225878470707) (lf 9298167898639304491024) (lf 1098993765584617552) (lf 63225878470707)) (node (lf 120410684874907) (lf 963870381587464246) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 122610311200848) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 878304192388087836) (lf 801732000385220646) (lf 14698127515)) (node (lf 67623924949035) (lf 8855446045267516456984) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 9150666047623862812768) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 990883183660941320) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 909804095509233676) (lf 1006706695)) (node (lf 1368227) (lf 963875884313002048) (lf 127550328799280) (lf 1368227)) (node (lf 6241738821) (lf 864783493069537320) (lf 6241738821) (lf 6241738821)) (node (lf 16846250155) (lf 81371108990996) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3162451) (lf 882786895388868628) (lf 13892722831)) (node (lf 32438747488267) (lf 6715398548333900709904) (lf 7748542345840383574084) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 138550679928886) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 105015306715186) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771907383428) (lf 3359103) (lf 1044925280483147812) (lf 85771907383428)) (node (lf 65424633258023) (lf 6715371531134182948888) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869853) (lf 1080969471202066496) (lf 6241869853) (lf 6241869853)) (node (lf 8389615675) (lf 1098999268176199772) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164982626875768844) (lf 1135014319756378152) (lf 9002920926362240368678) (lf 10478164982626875768844)) (node (lf 16980123805) (lf 6715398554930970476572) (lf 16980123805) (lf 16980123805)) (node (lf 7852597349) (lf 12818186248) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 828760191729549320) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740061023700435124228) (lf 3162419) (lf 9002839847275296391180) (lf 9740061023700435124228)) (node (lf 88858040197222780681601030) (lf 117660831105108) (lf 9002893911361545863218) (lf 88858040197222780681601030)) (node (lf 12249124504285802479684) (lf 9298122875837170237480) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7449927759) (lf 1044925280483532836) (lf 7449927759) (lf 7449927759))) (node (node (lf 82209907356971112272592904) (lf 3473755) (lf 9002839851673342902292) (lf 82209907356971112272592904)) (node (lf 1433647) (lf 123154966773776) (lf 9003002007648207601732) (lf 1433647)) (node (lf 12618104422856248573974) (lf 13825114190) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136355885498596) (lf 945863686705791044) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429905047) (lf 878304191582781456) (lf 8117450188125295378468) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 105563317338136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499295962) (lf 8043744299713359953998) (lf 138553499295962) (lf 138553499295962)) (node (lf 68727329366109) (lf 76971182751752) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 12214255651) (lf 882798990822244394) (lf 270351)) (node (lf 96718788228421268019740704) (lf 7084369465202851627036) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 134153237331976) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 107759387836424) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 7231790286609372577804) (lf 1138823)) (node (lf 1318945) (lf 15033983072) (lf 891813885987192880) (lf 1318945)) (node (lf 12027736550504854511682) (lf 8855419025868775440412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 990896930777956364) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624369291) (lf 3440961) (lf 990868890010124300) (lf 13624369291)) (node (lf 31339370061863) (lf 6198790635077291409424) (lf 8117450199120411656248) (lf 31339370061863)) (node (lf 7583965263) (lf 8264961095818015064110) (lf 7583965263) (lf 7583965263)) (node (lf 70926084186161) (lf 105014769844266) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10403094675) (lf 3244397) (lf 1044916484390387732) (lf 10403094675)) (node (lf 62126769446959) (lf 1008885487811330064) (lf 1098989367538090058) (lf 62126769446959)) (node (lf 51133398278219) (lf 136354475212896) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393833) (lf 945866978798223434) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416458905) (lf 963859940656201752) (lf 801731996492890150) (lf 12416458905)) (node (lf 106115288604825) (lf 8265069170114444247064) (lf 106115288604825) (lf 106115288604825)) (node (lf 17248821469) (lf 1135039055815114836) (lf 17248821469) (lf 17248821469)) (node (lf 974943) (lf 891802890870751240) (lf 974943) (lf 974943)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 7231871351402665394188) (lf 4630618117)) (node (lf 12953329817) (lf 1116999922186387510) (lf 108857020432432) (lf 12953329817)) (node (lf 6107553867) (lf 117659019165736) (lf 6107553867) (lf 6107553867)) (node (lf 16175145129) (lf 882786897200971796) (lf 16175145129) (lf 16175145129))) (node (node (lf 702640716170477700) (lf 3375437) (lf 7453223277486374420500) (lf 702640716170477700)) (node (lf 89464347826477860678582308) (lf 6420223621556246741008) (lf 945857084065988664) (lf 89464347826477860678582308)) (node (lf 102157552558725185994768402) (lf 8855446057362144362542) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255348851) (lf 12818677808) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182728842672787832836) (lf 3424633) (lf 8117315080136474017828) (lf 10182728842672787832836)) (node (lf 102816619585683) (lf 6420169582758764707864) (lf 127550597431376) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 8855446061760190873654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114409) (lf 14966161488) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 828753598149492774) (lf 14698111115)) (node (lf 11585104751532957843482) (lf 6420223628153316507676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 12818571312) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 93461709930504) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 1044912086343614476) (lf 4765048839)) (node (lf 1315073083908046852) (lf 1080971125838446656) (lf 115455969345584) (lf 1315073083908046852)) (node (lf 6241738765) (lf 9298023796645367906344) (lf 6241738765) (lf 6241738765)) (node (lf 7584194667) (lf 90166329212964) (lf 7584194667) (lf 7584194667))) (node (node (lf 13892706439) (lf 3342675) (lf 990873288056373268) (lf 13892706439)) (node (lf 10994736881380117200906) (lf 7895990169053459496976) (lf 9002920942854914785348) (lf 10994736881380117200906)) (node (lf 64327135158341) (lf 123157785346106) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415253) (lf 105015709139000) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677910023) (lf 3473791) (lf 801730898994544676) (lf 1677910023)) (node (lf 101717107957927) (lf 8264898033328603856920) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767837) (lf 8855401031261475225664) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599027) (lf 1099005860212703327) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 13087653934) (lf 1098969576328790054) (lf 121506572230797)) (node (lf 532543) (lf 8855220867485170778140) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 107764957872136) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 882806686598234120) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1138699) (lf 3309875) (lf 8117450174931155845132) (lf 1138699)) (node (lf 100617059377319) (lf 131954482479188) (lf 9002902918560800620594) (lf 100617059377319)) (node (lf 1695823) (lf 9150593959243499175976) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1098968476817285156) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907429036952849055752) (lf 3375457) (lf 8117450179329202356244) (lf 82209907429036952849055752)) (node (lf 61026049777679) (lf 7084369458605781860368) (lf 7748542346939895201862) (lf 61026049777679)) (node (lf 16577650887) (lf 138552290541646) (lf 16577650887) (lf 16577650887)) (node (lf 8121147507) (lf 1044942872669577284) (lf 8121147507) (lf 8121147507))) (node (node (lf 31337759301653) (lf 963877532305375248) (lf 891802893421166628) (lf 31337759301653)) (node (lf 66524816023607) (lf 131951596797976) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499295900) (lf 9298122896727891165262) (lf 138553499295900) (lf 138553499295900)) (node (lf 14020102025498824900700) (lf 1098955282677071880) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 516123) (lf 12483584058) (lf 891806191956049962) (lf 516123)) (node (lf 1597507) (lf 8265006121918684200988) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 860277698176778252) (lf 7449927719) (lf 7449927719)) (node (lf 3211529) (lf 111056043720712) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 127550328799240) (lf 286725)) (node (lf 1319067) (lf 13087801408) (lf 1044928579018293290) (lf 1319067)) (node (lf 1614019) (lf 8265069172313467502620) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 860285394758287372) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 3522871) (lf 8117459182130410602508) (lf 5033287691)) (node (lf 127005875364007) (lf 1135024766928781398) (lf 1044932977064804402) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 100067235512366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 882810541465698342) (lf 16040943791) (lf 16040943791))) (node (node (lf 10738606222) (lf 3514795) (lf 8560181044298291658772) (lf 10738606222)) (node (lf 131403384971407) (lf 7896071233846752313360) (lf 1044943972181082182) (lf 131403384971407)) (node (lf 16711950551) (lf 16643981396) (lf 16711950551) (lf 16711950551)) (node (lf 7986667575) (lf 909835989198389318) (lf 7986667575) (lf 7986667575))) (node (node (lf 84626873552489231146975240) (lf 1080971122617221136) (lf 945846087204864036) (lf 84626873552489231146975240)) (node (lf 66524816023593) (lf 8264961083723387158552) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 9150666037728258162766) (lf 778319) (lf 778319)) (node (lf 17249050845) (lf 891794094777597960) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1597579) (lf 3424537) (lf 8559955859918876213260) (lf 1597579)) (node (lf 2214797329) (lf 16912769148) (lf 1044936275599491120) (lf 2214797329)) (node (lf 14430101703) (lf 95668786282536) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803303) (lf 105012756578316) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140957195) (lf 3178821) (lf 9002956940865608237068) (lf 1140957195)) (node (lf 57727112241161) (lf 7600743184681767469072) (lf 9002902921859335503928) (lf 57727112241161)) (node (lf 7584096337) (lf 8265006131814288850990) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991998988336) (lf 107764957872176) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013756563) (lf 3408241) (lf 9002956945263654748180) (lf 12013756563)) (node (lf 62126769446929) (lf 8855401004873196158992) (lf 990902975944425546) (lf 62126769446929)) (node (lf 121510733439179) (lf 7600923349557583544374) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 111063493083210) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107144219) (lf 1080971123154092056) (lf 990883183661023270) (lf 6107144219)) (node (lf 1116998273120780456) (lf 1134990677303263256) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942181) (lf 9150593984532266614870) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 1098968476816801800) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 7453250294686092181516) (lf 11074117765)) (node (lf 8265006124671490523280) (lf 963877535123947578) (lf 945866977925742640) (lf 8265006124671490523280)) (node (lf 1053955576127045770) (lf 138549740404776) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 81370236452884) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3408207) (lf 9002749779680795328532) (lf 5301739535)) (node (lf 101166412513444) (lf 7600815242275805528080) (lf 1044936275868319800) (lf 101166412513444)) (node (lf 120410953375891) (lf 105565330604086) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 891817741525762098) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046451145187332) (lf 3219847) (lf 828752495148138532) (lf 10182981046451145187332)) (node (lf 1089973376620322978) (lf 8043483061248158040088) (lf 9003056058540317540434) (lf 1089973376620322978)) (node (lf 6510321755) (lf 927847081992372288) (lf 6510321755) (lf 6510321755)) (node (lf 17249018041) (lf 115455969452114) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143888187405) (lf 11275624488) (lf 8560172046994641551398) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 756690504942682140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 76972189384712) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 101158828245000) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 9002812825677532119052) (lf 13356032135)) (node (lf 11342749829) (lf 981897981551394894) (lf 127550597431344) (lf 11342749829)) (node (lf 7315628113) (lf 9150512894450206359592) (lf 7315628113) (lf 7315628113)) (node (lf 8389501029) (lf 891817740586237988) (lf 8389501029) (lf 8389501029))) (node (node (lf 26939175854093) (lf 3424599) (lf 7231952420594004721684) (lf 26939175854093)) (node (lf 15772115115) (lf 100065222246416) (lf 1098986069003206724) (lf 15772115115)) (node (lf 64327672045589) (lf 12885590080) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272316500) (lf 1098979471933300792) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893331) (lf 878287698908119056) (lf 828752496758816804) (lf 10268893331)) (node (lf 100617327796375) (lf 6715398552731947221016) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 9298167925027583557696) (lf 6241820701) (lf 6241820701)) (node (lf 16846250203) (lf 747674506507681800) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312397) (lf 107214061338670) (lf 882798990016774186) (lf 10537312397)) (node (lf 1564859) (lf 10469670940) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 12818448392) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 101162317971464) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 1044956066809085960) (lf 155659)) (node (lf 1269911) (lf 688195) (lf 9003001993354556440618) (lf 1269911)) (node (lf 1613893) (lf 1008892084881096732) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 891817738975625228) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3391803) (lf 909804095912099852) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 1080987066810892384) (lf 9003001997752602951730) (lf 8486322021408760414342)) (node (lf 131405532684431) (lf 11677630510) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 105014501408806) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3309923) (lf 7748542319452104507412) (lf 1812111379)) (node (lf 1071961176664260750) (lf 9298023783451228373008) (lf 9003002008747719229510) (lf 1071961176664260750)) (node (lf 16711868569) (lf 131955757547606) (lf 16711868569) (lf 16711868569)) (node (lf 16577880279) (lf 1044943972181205062) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345582600) (lf 10939990040) (lf 1098968476817162276) (lf 10330428900450345582600)) (node (lf 11511308769138242289688) (lf 7600923333064909127704) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1827023) (lf 1117010363385823316) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 1044916484389896200) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3440925) (lf 7231862344203410636812) (lf 1089541)) (node (lf 6509830161) (lf 927848737836482614) (lf 909834881834975280) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 8264925063722461151272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 1098955282677751820) (lf 15638257833) (lf 15638257833))) (node (node (lf 86321394720907) (lf 3342661) (lf 1044912086612508684) (lf 86321394720907)) (node (lf 31338833158153) (lf 6198808649475800924176) (lf 945857082321141816) (lf 31338833158153)) (node (lf 12396716473473078771728) (lf 8265069182209072152622) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663541480) (lf 12818448432) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220629) (lf 3539313) (lf 1044916484659019796) (lf 1220629)) (node (lf 11216124835161333628944) (lf 9298140877041540218896) (lf 990907372917112912) (lf 11216124835161333628944)) (node (lf 121510733373595) (lf 9150449851752004452406) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 115461539381328) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 10940022812) (lf 6789203551122010554406) (lf 10537361555)) (node (lf 1116998273120665752) (lf 8265123213309972791320) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 942115) (lf 9150593986731289870426) (lf 942115) (lf 942115)) (node (lf 2056383) (lf 882796790993436680) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 828739301008605196) (lf 13221798021)) (node (lf 352291) (lf 1135014320964337722) (lf 1098989367538040880) (lf 352291)) (node (lf 6241787979) (lf 8043618178033072422952) (lf 6241787979) (lf 6241787979)) (node (lf 16040943819) (lf 1044940126843371540) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3244369) (lf 7748380189865518874644) (lf 9731956875)) (node (lf 127555698237606) (lf 9150341744470226436112) (lf 891820485607211076) (lf 127555698237606)) (node (lf 981902380672499858) (lf 123157516910646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880243) (lf 945860937054306354) (lf 16577880243) (lf 16577880243))) (node (node (lf 702645114753925252) (lf 3441021) (lf 90165322580004) (lf 702645114753925252)) (node (lf 1499191) (lf 9297861658262689251352) (lf 1099005860212736104) (lf 1499191)) (node (lf 68725718605909) (lf 9150512907644345892928) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615731) (lf 120959097733212) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478164982626875818004) (lf 1008913530189774888) (lf 891803992932794406) (lf 10478164982626875818004)) (node (lf 2072763) (lf 8855193845887406506012) (lf 2072763) (lf 2072763)) (node (lf 8929278100447367282850) (lf 90166329114632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 127550328537096) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 22541666230281) (lf 3211569) (lf 8117396131735627300876) (lf 22541666230281)) (node (lf 30239724216359) (lf 1080977173353726030) (lf 828760193340211250) (lf 30239724216359)) (node (lf 6241689613) (lf 1134999473396285480) (lf 6241689613) (lf 6241689613)) (node (lf 7584211023) (lf 90166329475108) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398541) (lf 3359067) (lf 8117396136133673811988) (lf 44533509398541)) (node (lf 1400973) (lf 9664364560) (lf 9002956971651933814852) (lf 1400973)) (node (lf 1761367) (lf 131954281152576) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 909834883244310596) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642899) (lf 10939924496) (lf 7453367401470543560740) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 8855220865286147522584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 963883575726997582) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 882782497342062600) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 1008913530592428078) (lf 828755795293700138) (lf 8117288054694580748428)) (node (lf 11806208975238511067168) (lf 131951865233436) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443547813) (lf 127550328922120) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 945863679390810120) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1099005860212703240) (lf 1204357)) (node (lf 1564823) (lf 14631067738) (lf 97863783039024) (lf 1564823)) (node (lf 125357547602052) (lf 8855401011470265925660) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 76972189941772) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3350935) (lf 909804097791148044) (lf 11476787339)) (node (lf 31338833174565) (lf 1135030264486920288) (lf 7453367412465659838520) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 136351119769646) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186217) (lf 882798991828877354) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570256915) (lf 3309929) (lf 9002920916466635718676) (lf 5570256915)) (node (lf 26941189333009) (lf 9150512881256066826256) (lf 990902974870585418) (lf 26941189333009)) (node (lf 2039961) (lf 131956025983066) (lf 2039961) (lf 2039961)) (node (lf 16577650871) (lf 1098987168514957382) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349909) (lf 878304192119652376) (lf 1044925280752042020) (lf 101715631349909)) (node (lf 101717107875993) (lf 8855301930079440338968) (lf 101717107875993) (lf 101717107875993)) (node (lf 12987084341976450695200) (lf 1080987063388209236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 90163174998024) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 8560027917512914272268) (lf 4630585349)) (node (lf 12953329821) (lf 1008906383028650038) (lf 1044942872669356080) (lf 12953329821)) (node (lf 1908933) (lf 105564391079976) (lf 1908933) (lf 1908933)) (node (lf 16712016101) (lf 105013292957716) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731940485) (lf 3260743) (lf 738671705970737172) (lf 9731940485)) (node (lf 57728186064937) (lf 7895909104260166680592) (lf 1098979471933440056) (lf 57728186064937)) (node (lf 47834460741651) (lf 1080959575597416494) (lf 47834460741651) (lf 47834460741651)) (node (lf 17181843688) (lf 120952655151152) (lf 17181843688) (lf 17181843688))) (node (node (lf 15944596496389) (lf 3252619) (lf 6789149506826970382372) (lf 15944596496389)) (node (lf 11289668611578869858322) (lf 9150666003643397701648) (lf 1044956066809086032) (lf 11289668611578869858322)) (node (lf 138003407790235) (lf 1008906378532257846) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130745) (lf 127556167467088) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627475) (lf 878307490923020316) (lf 7231952430489609371686) (lf 12550627475)) (node (lf 11584834533905444192282) (lf 9150593950447406153752) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 1044926379994693640) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 76971183046668) (lf 1543577607)) (node (lf 1400995) (lf 963877535526600768) (lf 7248412720) (lf 1400995)) (node (lf 7315480645) (lf 8265006128515753967656) (lf 7315480645) (lf 7315480645)) (node (lf 15772246187) (lf 1098983322371915796) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3195219) (lf 909808493555744788) (lf 11745222795)) (node (lf 58827831894059) (lf 7084333429808762830864) (lf 8117477227315245695044) (lf 58827831894059)) (node (lf 51132995625029) (lf 105565599039546) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 1098983324385181746) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85772108734596) (lf 3383707) (lf 90167201628196) (lf 85772108734596)) (node (lf 93696104730989123407855638) (lf 7084306412609045069848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1116998268757901376) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332411) (lf 127556167499880) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 11677319203) (lf 990883183661285414) (lf 86322065875085)) (node (lf 2072733) (lf 7084333436405832597532) (lf 2072733) (lf 2072733)) (node (lf 7047258181) (lf 6375735304) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 97861903990792) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061028098481635332) (lf 3195187) (lf 7453367388276404027404) (lf 9740061028098481635332)) (node (lf 88859811120685952419553314) (lf 119859854393428) (lf 7453376416366379712562) (lf 88859811120685952419553314)) (node (lf 12249052440094292082700) (lf 8265123222106065813544) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7449927727) (lf 105014367191076) (lf 7449927727) (lf 7449927727))) (node (node (lf 82209907429028706310520840) (lf 3490139) (lf 7453367392674450538516) (lf 82209907429028706310520840)) (node (lf 26941189349415) (lf 131951059927056) (lf 1044942872938086468) (lf 26941189349415)) (node (lf 14430134471) (lf 123159127523406) (lf 14430134471) (lf 14430134471)) (node (lf 138554908754148) (lf 945863680263340100) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7896026202252887867526) (lf 878307490117713936) (lf 8560172045895129923620) (lf 7896026202252887867526)) (node (lf 1515577) (lf 113259898847256) (lf 1515577) (lf 1515577)) (node (lf 123160135155868) (lf 8265105228598277226574) (lf 123160135155868) (lf 123160135155868)) (node (lf 114852675792889672658419804) (lf 990868890009567240) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778273) (lf 12215148598) (lf 882798992701292586) (lf 778273)) (node (lf 12953526433) (lf 9150404801462079504412) (lf 12953526433) (lf 12953526433)) (node (lf 7449944167) (lf 134148203995144) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 1098986069003108360) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 7453151215494289850380) (lf 1204359)) (node (lf 2214830105) (lf 16107462768) (lf 909828284765110320) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 9298140883638609985564) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 990868890211549196) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624500363) (lf 3473729) (lf 1044912086343876620) (lf 13624500363)) (node (lf 26940786663433) (lf 6420151563962208682000) (lf 8560172056890246201400) (lf 26940786663433)) (node (lf 5436465169) (lf 8855256906177794457646) (lf 5436465169) (lf 5436465169)) (node (lf 62129722499121) (lf 1098983323848310826) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 3342701) (lf 81371108868116) (lf 12013707411)) (node (lf 62125695688721) (lf 1080943082922999824) (lf 8117513259410799607882) (lf 62125695688721)) (node (lf 51133398278171) (lf 138553498501216) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440295481) (lf 990902975072010314) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 828750302635278484) (lf 963877532842246168) (lf 828753594659766310) (lf 828750302635278484)) (node (lf 136902151184553) (lf 8855364980474223640600) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101304993) (lf 8265123247394833252438) (lf 15101304993) (lf 15101304993)) (node (lf 115457138689183988937637950) (lf 90165322481672) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 7305658327697637818380) (lf 2483200005)) (node (lf 15100813465) (lf 1135014320695902262) (lf 1044943972181000240) (lf 15100813465)) (node (lf 129207314800843) (lf 119858042454056) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016041) (lf 891817739512496148) (lf 16712016041) (lf 16712016041))) (node (node (lf 1171471) (lf 3391821) (lf 738671708118220820) (lf 1171471)) (node (lf 101716168335525) (lf 92368640737296) (lf 9002956965054864048184) (lf 101716168335525)) (node (lf 102158438002440724053245970) (lf 9150593962542034059310) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 7248535600) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 8560036937906308562980) (lf 83418980732527781374738436)) (node (lf 133603213631667) (lf 85772107743256) (lf 1099005860212703312) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 9150593966940080570422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 134148203995216) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 981891931620196380) (lf 9002839861568947552294) (lf 14698373275)) (node (lf 12550824107) (lf 92369446043676) (lf 12550824107) (lf 12550824107)) (node (lf 1990887) (lf 107764958093380) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 801734195516096520) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3195179) (lf 76973062094860) (lf 11208351879)) (node (lf 1315106069458231330) (lf 1116999922857476160) (lf 1098993765584617520) (lf 1315106069458231330)) (node (lf 7315480589) (lf 927833887852838952) (lf 7315480589) (lf 7315480589)) (node (lf 8389501035) (lf 860285396368900132) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892968591) (lf 3375445) (lf 1044916484390125588) (lf 13892968591)) (node (lf 12550791339) (lf 8264925050528321617936) (lf 945863679390908484) (lf 12550791339)) (node (lf 46734814781461) (lf 131953878499386) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867109) (lf 101161445752888) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691192343) (lf 3506559) (lf 8117369123332002562084) (lf 3691192343)) (node (lf 101717107957911) (lf 8855193843688383250456) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 9150548936441364922432) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 134153237332076) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 878301994572759086) (lf 9002956955159259398182) (lf 88521223348365)) (node (lf 516155) (lf 9150368772665060474908) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 107758515421192) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 909828284765110280) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1812045835) (lf 3326259) (lf 8560172032700990390284) (lf 1812045835)) (node (lf 96218610196615) (lf 138551552344148) (lf 909824986633027634) (lf 96218610196615)) (node (lf 44535523139655) (lf 9298167911833444024360) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 105014500917286) (lf 16175194343) (lf 16175194343))) (node (node (lf 87970662170764) (lf 3408225) (lf 8560172037099036901396) (lf 87970662170764)) (node (lf 91277957943850287122169870) (lf 8855256889685120040976) (lf 8560199086184591867974) (lf 91277957943850287122169870)) (node (lf 14430036119) (lf 14362001492) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 107764958199876) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759301641) (lf 981891930814890000) (lf 909817290051633188) (lf 31337759301641)) (node (lf 31339772715033) (lf 136349643374616) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826911) (lf 8265123242996786741326) (lf 1826911) (lf 1826911)) (node (lf 16980599029) (lf 738671705165299720) (lf 16980599029) (lf 16980599029))) (node (node (lf 778267) (lf 13087752250) (lf 909820588586516522) (lf 778267)) (node (lf 565315) (lf 8855301932278463594524) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 738667311078342668) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 1044946171204288520) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p37900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e0aa43c60b0c81521622b84712131520e08488a6a3bf44b497a84df2689472e3d187ab0f152e661ff80410286511420a44d18daa13425b0cb9916c1434686891df09be472aa40d23b21c6137c92f44d182561342a3fc7d327b2184c2e7547d8b021f3c2cb93e107e551ee20586570b9d51e6103820f033d313628684cc90cf192404085b105b6244444b886697332e641c2837b18992e6662d837f1a5d2e2e027841696c32e2c5b08379173151de09084d28c27184c30787b88673094419c54758466067aa39c31f195551c6206812109a14f663e993d8a8df1034268546d8bf2016c310946b80ee245e48b880391f6200a23fd2d125ba11fc973546984aa182c1455467818a0c02a32c23501720412188c3eb0621518e2eb86208d170c34343c68b0d0e173aa2ec7e307f5249e6908d19124e3492849d09328ba41f422b90aaa8bb424ca2e8455210151862eb8414a8bf094c15f83710521517622d9093a12e424c2369076a8b711a4232845325ad5166a2c8fc701da413aa2cc0ef01e63db2a2bd45728b2331c1c48cd2a8b30dec1c18cf0a8af2dfc5b8837d16e9515615c829f2085514e7dc8fd105424052a28c7bf0ef1513e8d082a7246d117622e845925e522b647d88aca89b17c4027826aa897044c01f84e1275251269d18142903f23ec40f54478f121bcaa22c8af1043225c410476d8b7a16fc3b653698c2a4da2a21c7af0f5a1eac1438375042a0c4aa20c67107c60c7c06282fe924f1efc3a986650aa61dec353894b129a249aa1fc0d3020950f63e183f0a87716043e584ad0b314d5e05c80b326ae017c0165439800e210aa1bc5eb22f150d60848818a8671d743e887b8a863090ca0747458e6a1d143dc4875811a0b6a084c94510e9040e084820b020550be129804b04d550b618c832315ad50ae06a8100a85350a42f185df25f550a68bc85db22f544e6155829f2271509e8a4829923415096a1292e50bc24d02a12c5db0bba4b9a1abc3e106ad508e3fe88a8a84300dc0189078a7bb0f749ee541f8812018406f842ea83b0d749b4541b805a4dbc1a08370a8330254222486992ae21a2864d0b705324322a0bc5810b320734a0ac8ff28272534416475d8ebe1d742e754118482503e0698106a81b453c8d282991f95502e327868e851b09541465409812a111a9b4c25526d1501e92b8457248950161f287dd072a0feaa01d40125ca4fc49695401a802116422b90a0a8034c6c238908ea7ff194c2238443004a1d8c2e753fd853246327fecfed2012115c7fe53fb87ca0fea9fcc5e70e7e19029fbc1fb01f14fd61208108a7e7069c29253f188be115c83c53ef8ce20c6435453ed8ce209bc18044958b1e037c24a53eb812a11229f4cfed201211c47ba53e7a7ce4b9423790a0a7cf11b42399078a7cb427499c847125c14f8e2c0823127ba16649f0c8a1120b241c48253df8482041a9eec23107e94f6e022937f00594f6633e87b8a7af1b540958348a7ab034c12080fe8e131b142e787090de94f4e27481110289098e2ec8262a7a3180c02e8422a79f0a649e6c261279701d49e4c8450ffb251c3fe53c78d061aca9e2c17900ed4f0e0e1857aa783070c28d93bf8ede15ea9dec24b1086098a9ddc7d30f154ee61568260a76f1dd427386e8a76b092c01d8264a767070c0a2491d926e24723f8c7f112661ba29d8c71702ea0dc29d7c5cb0b6e105a9d6c6d30ed60d2a9d5c4e1022605129d4c5e304c94e9e11282050b2e20dc4ab88fca74b05149d1c849103b248c40e53a18e5e1ce43dc539f82c21c049cec18d0e564e6e414890712814e6634086b2a72f082c10483110f620dca9cac68306214e4e1f0815f0e060d649c8c72b1102255c49c41578ec214f20a8c157002e0542399c7330e861ee29c6c40b27194e3e30582c306c6018c14746b78d6e065c0a646b7a6fe086c0c8814c8d631ac43d286b6a71b195c04f8446a6ff047408d821a909f4dfc42744958d1a12529c5c3eb061d4d8e2c7868d09314d5e0eb81df0166086c08d8255017a00b40eb81df26ad22e612c936290b3163c24a47f58fea2162458c8fb11711fa63f488b0a71322c49bfc9451225230649588c090bb101c9bf4007928a2172001c0070006192416d538788b648d246cc7f111b100260048001270b17e421049158c421fb63f68914a70718842d586e490f71fc443d48b38fda22ca428c851128e21da9c0c94710a14dfe2f6841686170fac185537d90a2251c42f537b928a213a430c93710c14de62fd8620a6ef04840aa537584561604254806f0b3203f49b9c903102724ac409537182de05cc016536f82e205b4016536d82d2059c016536b8ec206d429e536980ce0a3a3fcc88d12ae25221f9c3dd07e51fde33884a70f96160c062822f0b3223f448187f90fee23bc40989290a4a03e422f86a6a6cf047c1a446f98f521e94170830e8de71be42db86f2a58f1a8434f92c6a6cb11b48025363823e1b2c1a45361a6c24ab42389296a6c3117c22c92a0a6bf0d741d44261849609829adc2550b7e0cfc14849e3a6b629744bb831f13c54d6e9ad89f10636261a9aec11f005a172c1a5535b863a0c9c4b5535980be4d5e031821a95c70c741938ae2a6ab012420b5353808a055280dd35326aa00c401a901aa6ab4d4c7bf803b1ec54d4e0198039007e3d929a8c23107e1) (ReplayFast.packedGroup 6 0x4f9c9f2535184b24d725b0c583292d117622f845c92c300dca30495f8ebe4f6220bc40b082d25761f1946692b752245b04959864a50b24abc3dd28792536125944a90eb193443a494b8fc21aca4a3c58327e525161069396927f10049c24937807e4ea2131c24b04c524ae22893f0920f102c9ff48fb80824f4a47bc5d927710cde128833684bb092c12e43f587ba0fd217fc3e305fd0b6612782d885bb093c16e42db849e0b6a2ccc5810b311076200841c88471004211435987c20d6213dc24d04f509de126827684f3093413c4275849a09d2180c3e306010d6e1f0835a87730f7c1dc425f8496097a132c24b04c90cee128833a914b0f749a843f187ba0fc21f7c3dd07dd12fe20284be883f100420f442188021082212c401084912ee20284ba8987101426144bd880a12f2292c5830a4912162c384848a43160c290483b914a20ea451c8a5114522564528894910f2294443486d914a21b240bc8a5102d081648382049067241c41948c3920e230a44bc90711ed205648388149053241c414484d912e2132402c897100921fe44b887e802323ec00848d191f62342406c8fb1019236e47d88da925324ac49448c992562322473c93f11cd24ce4a6894a91e3253447848e1929a238245fc94d117d223e4a6888e921b255c48647f392ae1fca477c95711dd238e4ab88e2918b255c462488d92ae2232440c9571101248e49189329117248c44548cf926e233a438c93710e1202649b88088cf7251c33d48cd928e2332444c947111121be4a3886e9217251448547e7928a1f9a46ac94511a91e7e4ae879e92ab25843cf492192b21e7a488c95f0f3d243e4ad879e921b25543cf467b924219ea2d8c90d0b61242e48585b0908324442d8483f921e16c2102c83f040920f641e8204907721041024837907608123f9c837040900463f980108fdf1fbc00847eb8fd600423f3c7e7002153a602694e2876f0f7c1db43bb87be0eea1dec3df0779148e2c1852289e7161427944f58b0a13d2243c587090d130620284c0a9cf16042cb45938b02164a2cac5810b29471611891c482af162c0ab545d848a51729aac40726a92e2e2038b8aa8f7095ca3d5477881a51daa1bc5e9286d507630a941ca87708bca1d53dd8f9e4f72a0cc40b28314fae20593eaa76b177c9da53ad84b24eb2a04c40b28114f4620093d0a75f01249d7539587d64e529b5c57126d50c361f5830c86270fac189426b84a609aa24cc58f0931539620593548a73162c29c54e3880e105a225c40b0895111620584448887102c221536784b24d9a249c58f092512462c78490892f163c24b436f87d20dba1b9c3e906e50dd61f48374899b103426643c787ce0f1a147c255051d0a2e12a828a85230954148434584b20d121a4c2590691135620684d4899f1034267428984aa0a22281c58d0a050db61f4836c86e30fa41b846f981ae1be21a6c25906990d1e12c8346869709641a542e984ae0ba2217c409085d111e20584468893102c22444d3881a134a2a0c58b0a8114f62c5853c8a77162c29d453f8b1614fa2d0c5890b41528e20494a2a95317bca17544d84a651329ebc25927ad4ec61f493b0a71f09549c7504f809a2172416c17917e234943798d0702a204e436e90c687f7179c378430f861e20b41f2904f16fe534ca5490b929be2fc411b83faa9530c3c416904f29a62dfc1fb94a929be5342a70c111067250d40a254df8272341aa54cc45216a3dfca5490b71efe0ae4861860b28225376083805f0519536e1e48ce0a9a70f440a854cf8316532e4808827927e209a827c82d07ca08f41fd882d0726334ca698d24905b33c41878c45105a0ebca6c9146905b311467894b529963492187d4cf105a413c1f28b7f188a0bac1fd820b04822be40378fc7062e0c9464b8d210d060c3a827d4cf105a288ca268c4519e20bc4a6c9229243611c482754d986460c54a6bcd2129ab4f1c64b482d96fe311469283af031f0bc41e483d119c22fc40d28d07043e04e42b481cf105a2534412818f00de4fd457c483990720812a67cd25299e0f9411e83fb299e0e4c66994d387c2144c2868d071a3a34443e0870702ca0d64440895711fa522ca68c3d117e1533e6228cf1299b52d4a65c5131a0e3474a64c55b28f9531e0ec821aa98b010420a54c3a88a1052a60c5e70c8252fe2df86f0a97b2214475c90711d5220e49f8882a977017c10d54b98d061abaa5bc06f1f8d52be09b94aea96b0c8418a8af9192e034ca59c23b020d52c6144828b002616cc13554af89d252b637394ab882a24d64568934a1a304445cc50cda19a4342a54c06f15f1529e40f8934a94b017ca4f828c86131ee4184821aa947019c30a842ea93f036c06b802c882b0ffc20a51c58b021f3c2cb50cf8f9e157409c948b282a527a268c40d09a1433686690cf09d24712866c4e109ba4332a50c55d28f9527e111949d834a073a974c4e125d14bae27484e125d507ce3e38585292e12cc47788f112ae253447e88e50b2e07cc279549b8f8e1574a459499844a24240e78835914a20d2a3ec23128f9525e0d6875b0966148aa4ac23b033d166e2c0859aa92719fc33e85cea9230fa40b5836ca91f16043e385970e4a5236480893d927e24f2a45c581044a15742cb5489a912522c5ab837d16a9522e1c48383189152261c58381070e)) (q (ReplayFast.packedGroup 6 0xf2c3dd8d21188a1f543f18d2519e21994191852115f208b425587a787e6226c44f893312521a9c3cb94eb0ef514866228d2107961eec3d287a70f521f543f195432a9634846228cf106463494290851316fe0ebc68383850aca4ac2290cd211a4a19942b789270cde33ec06a8859092e10ec21385211a21552e6228d2107961eec3d287a70f521f543f1954304721274aa4ccfb2a8f035408345218a8615bc68c8d070ea612cc3bd85212a8b225c4a8554399e20c8c692866517e20f642b59535113a226c44f88e7126624a43bd87950f2e1d4c3538d19095612740df8af919f6090c06a849704361064213815909ea3442a88d5110d4d550609c90d8aa7f109c24954f98272073a355d4f90b311a9635587910d4954d6111953c879734840c78c45079634743e584a72a6a3494a8e951717e20f5467882312a775454a9bc8a1120a166aa8bc2250ac2545aa9ac4a70f9619942af859311fe240c49989290ef61e5c35382ad0d450f2e6908c452a6a54dc1e58bf1102315cc11c85a08797544c57c8221015612aca9d88111026504c44f953d19e20f2c67095212a5554f63e683f2aa77144c07e806f16fd544e28995212a262dfaa9bcc452a6e144c5bf94f72a730f44678553797e2144c5bf8d212a6a054468381391a42349433290e0aa6b3114192831915f254cea188c96a6eb2054450418f831e0f5c9ba551f81a64e2aa8ac7cf07e54dd65f895151a3a15845f895151a3a063c62293752a3e2be2a98d41503a1547ea8f82250952545ea979516aa47069c0e854d981a6540a9bad4d926ea08eca8a95231a3954be3e783f327c21662a92c0c709094dd65f895151a3a1584622818f17e2545468e8b7f2a4a2be4a8f806f044a12a4055937501fa1f3c4088cf128260f2c0e881a519c154b649486a8aa5706940e85525aa2a34745f885612a4a53648a99253289a0bc491a846520b553660c794d9188954965bf818f188a5364a92824119e20ebc1c2914724524884a2682f108d654a62319050aa4f0744a0a8598aa4b063c5f895151a3a2dfc62294d9044a150ca8c83d3079e33c41d78ce107de48a491081a5114211ac41981d0aa47041c08180d505e233ec24d914ea9b35364a8b55158a265452497c8a3125d54565f895152a43159c683551f8642545aa8ec3232a2d546ea098824aa330ddc1c293fb19e154560c78c451f1b2dfc5f8951315f201bc0a88d0702723e3457c8bf1043e15b468c80ab034e0744a09889b2a2a545e1e98cf0aa2b0e1419083eeaa27087c12185a10a0a15b46838d111a3204e40b081a70966073c417882b11ce23bc27987950a455446a84859aaa1f20a4450550d8326086aa85c1a70ea612cc2915509920a24b2a83c32306420c546908af9192e541606982df2a071a0c9c55501992e53fe346938aa9fb19e418054f991fe504c47e888d079233840d28755077a074416980a305e553d67e48fd309d23e02418c813106152d646c88aa861f1d4c291418f861e33c46928c45031e2dfc2898d1d0abe52d20c7c30f19e253e40c7430f87a2063e5f8818f1a3a349418782250ac61f043a794e711fe24cc3bc86dd1a0d53363bd9489926623faa2ec2a722a9063ea44851316fe063c416c3e528b9063e1bb830f1a4a31140bc83af031e20b2187cd25188a0c3c67894f5299952d669287c3046252d41f994fb914224148e254f5a9ea0c3c67894f9988a53dc68e8d250f8608a41c283f1114224142af91c4a9ef34943e18229070a0fc44508897113a209c11c94eb0a0a341c6888161031a01bc57c85a103da15bca158d1919f61d4c259843d0a4153d61879489a91233c2a79c8ad107d52265f88d25188a5224a66d4cd16fd53c602594ed8bd609aaa4bc4a915f1522611187c3188a0e141f8889d104e522468e85051a0e344409c8161031552263e18223188a0e141f888a1120a158c8e2430f861e3494a4b94ed291152be48688fca91351346228bf129124fec1228241047a347457c8b7f0ac601bc5bf8bf11f923f34a238fd30bc20544a578f80a9df1fcc47e54ed846e4feaa75c5651a0d537e008883ea92f0c3ca4b94db847a4feaa6bc2051221205e07c86a7102e24baa56c681092d525e5bf8c45061e5224a4b93faa94b1784a56549784822be40378f96a9134fec1208af9062e0c94a6b430f9a4a31141878cf1299a0ebaa3fc0c701f5519e34086b4861f0f44187545f82960524a4f544b8f82509e2b194e6861f2fc4187826d1a4a3114a25819b0a1a144c1c98d111a3a334c3798d0702ca1c1c3e082250ac6539c48088e709e612c4a2f944d284e5204270946189ba4352a2fd45f053e42dc2709158a8bf3dfc2708fa6a8972fc41bb8c4516fe05440c7944b29be42daa25c29f29be3dfaa1ec8930f82158c48294e6a85b040c57c542785e20bac9fa8af9064a0c5c6908c9728371a0c1865417877a4ffe44a8908a7e704ac36a834a861f0ddc18753f18eaa536a9f6c013003e05529f3c0a302054f963bc85db0ef54f8e12a947ea6af01149ab430987d60c22433c24f10cd31362068c4ca7b3517c14653d387d2506a9d3c581274d4e0e2ea93828fef151c3fb41f38e0207ca345c3eb0d154f3e1129416a77300d49e753b784aa529289cd139284d165e3e38596a753176c9db539786324fb29c9c3dd27c54e161c19392a6bb) (q (ReplayFast.packedGroup 6 0x2042461c8fd0b2920462b187c10b311be64818929102623f44348325018a19c49f7895d054e03ea355c1a50eaa0ef20c7c7df0b410416082818f0172040a0c7c6ab031e2be437c88111a3a1f7ca834811a92e1be23d3c7e10d691be657c86ab020a1be43ef82392a7233c42d088110a8615bc0f594471a4a346468387530f8608b43558105079a33840d687a7063653523d3d0d907e6496427088a1112e148a37ccaf90d5604140c78d1d045e1e9ca9c8cf10f9e0c6c64b83d71a4a1be41058233272a09f4a2b88a5114224142af85988df3230c0828af91a3a1e9ca9c8cf107ae34941e68ce10eaa1aac18d8c970d061f3c117818f144a288c2af859911fa242444688a3114a0ddc69086830df24e549c5827f05a60b8417783bd034207bc9f8c14b029200b237cd45f0df13486a2b827d1a420c343d187150e220b8cab094b89187041457c8d1d0f4e54e4678831b192e1f3c11786ab031e2894511854303d6166448488a3114a1be61bb86830c7a1abc3d186f91186515c690c27d06e608549ca48c3833e0b44133936c8f4f230c3d38d2491870f5c08247a7aa7233c4117855f2a5d1aae69093f10d5604149f882391a421e9c57c88c32a7233c418e8c97017250fa461c10527e2230c493c7d51021230e690953919e21f343d38af9020a4fc411c8d250cca545ca9089270d4e06d449688c30b421e8429f81031a0e10ec051856508f1548669087a715f204143379520aa2f1e9c57c810527e208e469081ed0ade249c338943f192d1e9e69081052a2e04141eb8d211a4a1efc332953919e208b43d3553987a20412a8bc3272a714fc669081051a3a129c1eb8d251a3a3484082855f27e233c4118953315f202e4a8b53f18cca157c3e593f0aa2f33c411887cb031e2894511952f0b320c744848c971146034c4ab95492a2d532e2cd94cb0319558631a85ceaabf0694aa8c1d1282623fc2ca5513909a22ba5f8d3730b35203e434880e96ff08540cf4105aaa204121adc75b087a1492082c10517e20d6c5bf8d1d0faa544aaa0c0b70205545e069837728ae545c13e8267058d54d6a87818caa2f0ddca2b827d06160c4417087b11a234dbc1b94b7f9a42129c1ad8d21020a0f3c67083d317e2158467887cd034a088c0c785992a5e23f447f8909063a2234a0988a3192e074445280d301460ddcaa4945704fa0c2c18882d30f620edc198836e86b734845f88105079e33840d283d319e2088c57c83272a6a227445088271066545c3ea835b2a82168411f850516fe341c688813902c2072c0768188aa830c9caa0435b8a860d6aaa0cbf10b4208fc5bf8d0702a25502a8bcd2117e204141e98cf115f20c9c68e84ad2a2d55763b58540988b08f41ce93fa820b063c0828c44aab702dc058802caab315f429f555785e24fd2aaac70702ca13d2aa9c1a50ac6089447f941306b702ac0e8410597e23494082835b1a39552611d80feaa6712b4193952e99a705ac1b8435b8ac61f04112818f094e19942cc890111fe240c4848883126624a4451877b0f2a1d343cb87530eaa1a9c68c8ce10b1606fc1f383c919e254cc4ab8327192e2be416f80d3078e0c2c198826d04fa334ca2b835b04765522a92c66f2a4904160829551904a063aa80c31b018a4dd2a75c04501794dd61f9937501f10d0e3b2834299f703440834343836e0d0c1e34105a9d634945f88d210f7e199408287a50fc633c41ec9533192e0b7ca80938b15f2037c1938cfb0cde5542a99c671063a5542a80c0d3285b0b7c9c541059a42349433294eb17e250b4678810515f20c9c92b4105a85a33c433282432a6633ec06a810505de495c18e9500aa6719943df866f2aa20c74a99542d8cca1efc2b5818f048a4fec1e4839d19c22dfc0d28755043e1dec4a8883303a2028c055942caaa354d449786a6aa8b19943df856b034e1d4c21e877b2a8a1492aa7c82f104e062aaa5c77b2a3720d44a95507893e33ec31e9466a9d7063c3558c459a42209631e86b08d5712ac24e8af919f60f2e1219546831f1aaca75950707961aac3e9818f104a347462282250ac2546c67887cf2a5e1664154890911462292a8dc3d30d55541e1e586ab0fa6209468e849b273233ea355d51b104a34743558cf104623494622855f2a5e541caa583d8aa9b06b4292554982b2086aa8dd51b104a552468e554b862a0c8464b8af928cb034ca3255498952126c57c952199f60354a32551b904a34743558d2517e20f642b188251a3a33c4622950728f953de0b583728d570f444128d1d1a4a53dc35555198852173aa7bc8251a3a525c4128d1d0482126caa454cda99a16629fbd3f703a11aae2af83cb0fc2063c12d87c117e208943554f8d8c160a32412c3cb0fbe2094408882507961f7c6228bf12a42144c7c6482587961f7c622882519e25464a7b851316fd54664128cf1188a0f64a838cf1188a144c1d78bf10a262dfc1c281511a0e04e4869482587a22fc41e587df048a16842a18c450a2614145bf8d071a22087c0b08139104a2be4055806f03aa4f9ea8d8188904b087ca8c818b104a504c9f381d4aa8706d429f551d89c24b7aa68c211020114863a9852487970f2c6908c450a42347425394d12a3a545ca75c3d717e153466908d1d094e1eec69287e50cca157c9f8d3f10b320894a6853f191fe24cc9f8877a8a43) (ReplayFast.packedGroup 6 0xfac24b8b8b29c6004c00a8017005e0134024828905220a4c2de85bf0c5e0ba4223834d1c1e114c6f2ce411e0e3a646f28e6b1d921004127808100b60444b2a96089c1f388c6fc8e0f1c0e384c6e28dfd1c061004128811100b6023413196558022212ab29c3e907d6594630a8067052158ee01f81832c75593e00e80bcac9b079c05e564b8bd253a2b24d39504c9591e2fc841cac8b149c9f556438d3619a2b1ec4e9082958c62f69354a94f2214414818a9d1f066c1d64e8d8d921bba743c3e707d204ac36a834c9d0b17a49aa4e83923a19a273fc5270af539666b483831a5921b643689549c030df41bd8dd18286529c3734c3d9d0e3a0c72c82f11c0239fc61e80eb1ba138ce677831b192930f661e8e851c66085c10c820d1ba2067c07f8183154130f67008e7f1d1e3a0c72c8c3d0f6e08643d4820d058a374407f8e8d0d5e03ac34d8af6ac3f1b2c1a34e879d1e3a0c72c8c3d04d20bc4700847129d23a1a748c3e907ca066c745c74107513a0eb1e961f2c6230f4b1e8dd1006a0a4c2f282611096207c1f483e50e920ea40bc819b1c663a0c0a184df09d23a2c74886c92c83179c37a563f83d24d4ab1ec25b059630f2b1dc1432746098ab1cc5f92c6f016c2115635807e050c9d18260ac6717e4a315631987a096c163562f89ee51c2b16c6c3023212fab15c12102a558a64918848ac470f9c1f48347068a16dcb0cc01704d530f661e83e907d60f946638c332c32321ab0fc4371d0d587636086e69d070f9c1f4810b02220d147414c3d87d20f94b1183a502f20ddcb0e8e592c3e1c6c0cd87490a1e38cc7468dd1007e1764159946d187a52f638381652bde52f427a562798760de467356258d9251dab11c3e51d0a588428b961eac4358841bc837f16e958865a9837b186d5876b0f8217041a0f94b0e94a91c6637443a096211d095876b0f83e907ca587428b83a4ac3b58747198217041a0f947428dd12c43067c0c18b5306f22dd2b0fc3e907ca04141d38e8506fa0e0461b561d9d220fa41f2804b04d617ac746961d020a0e9c3918e84ac3b1ea41f487b307ca1d2cb0dc19b0749586618a8e7eac2f17bc13555a38ce2568ab0ac3df0eaa2432b09c88111314dd63e6822d064e4dd2b08c25704aa0c32264c4c90a05583e118822f160558363f08c44ac1712cc21e854d263d1b3e36986ce8ef71d543bd5577805a527cabb5609807e09723fbc31f0fed581e055822103a158163ef960384861682b00d38b06220b8c14085ce90331f9c40c8142aa3310fca8c55ff8f461ec4357559f845e031cacf859aabfb00d415785e32bf701dcafcd3c904c157de30b8438abeb06fc3b5853cab271f04ac955f3819e03440165587834a0eee3aa83ba848b0914ac355f18a8e10f424d9316a8bf08bc251945eabdf1c1c0b28358abdb0904aedc39f2bb557ae2b181d0abd3058438084f2abcf15acaa555e585de4f52af1d267202a0aac8cb55e1855e4552aefc5e508295776a44877cabb71f749fd55d9abb2576c8b582ab244d576e15c82b3228d57667e38fe5055a3e62443c59b2ba6221c48453db8126095c9ed55d78aae15446cd55d5844a069c2a59531aa62539aa0bc1a5044a20443aa9416aba70e0c0af870306b15746370948eab9f05d428155cd8a922d3aae5c22b031957263808726ab8f424c22e92d708e24c9aae2c129024a086aae1c55f0ac2151c60f55c18abe15845a755bf8abe15842ac8c12ab7b1f1ca65c22b29952cceade8b3309362c5aadec4a9093e360a0d9c3e70366086aaddc56f0b4156d6ada8db4926b1a3406f84968dcb24d4372558b82ca562aadcc1e126fd54561189514ab6f1d6caa655b58936361aad9c6cb0de9205e11087bf0156205a68cc90d1a314fde110881510664fdaad8d37301f156be0b28707040a22141ab483d907a03e25f8c22f17e203eaa77c58102c253bc2cd4187834a0f7c11095af0396039c0758837104e061aad7c82f1056209c3f980e9030d56b602c827aab1b1a34ac655ab861656a610a8374ab4f08942538810ab4b1d4c3bd55a3863e1a9aaa7d54f03a94eb63d593ad06e156562ad9594ab4305b41b6559f890a56764648902ab37156c1159592ab33047c1a255978ab61d54acad451291250eaac9d4e729121de2a66c7c129995646a4f8310ab1f1034205853aab1b037c188558b8e0e0d5aac4c01f029955feabf818cab0f1f8c2d055858f421e9429f958384222162ac0c39127f61e8c3d2956eaa37546c0e8554b834a1d54aa581d0aaff209c41b557d83360542abdc0590bf6537aabcd51b0ef155de170938aaaeb0f7c44687f3077605641988370aae7084429f55718fda16c2ab6c27d061a0c2c3d8956caadf09f4188956d842a0dcaab5c2df29ff037ca7f556980222192ab3c26d0c2e0b3aab2c239031d558ea4494e6aac308440835539a8260742a97c2312a5d501ea039230aa4316d42e286f4aa2f239c480551382720732a83c8f111fd53561f9949783a220cc450545f818e03e29cad5130829205e33288168fdf1f4c9e3415d91c623f42cd415b82ba056c19c887b0fdd34960d781b1005934863649470907b204c41e4d1d91e2231a68cc9250d4d341e16094a899e31c3c3dc4ce1887a19e424246cf8d9e1ee264bc62115f31fb44224817818a19c440b4a258f860fca511c2212aa6)))) (q (q (ReplayFast.packedGroup 6 0xf9c1f4961e9b7b3ac46de8086ad0b108c14c82951ba923ceacc8e0b11e638eab41c2951d4d021e35f84e102261014211824d07b6210c425884911aa207c49184bf09824eac0a186e70dd21c040b087530aae069c10f87bd0e564e7c4a08059112e08143f380870a4923ce47982ef1d2923ce2118ea7052a00fc7438ef504c22124491884b103e210c46a8007022609343db821905ee21d4776967909c21afc4a693ab0dce1ba425f84c1034e1c040b0851b0ea6155c29288f311ce506427a8419092d59e61988ed2ab330f9c1f49598aca709cc16b890aac9b0a5414b8ea2ac7b11b47aa4f0b87ce0fa4acc964d1d0e0f9c1f48f0b1c9258f426e961f1cad58f60218415115e213447b8e36a72b0a6c9ca82629e17593402184230536098c42588ad2c7a010c211829b04c63a1c1f383e91e16587c7a4564d9d0e3bd420284230bf60a6c12683e707d20fac1a29599068e008c71d86b90b8a00fc17482631d2a210c48586491dfd582674a8e7b85ee3a9a739c843109621143f488030fda39c62fc805b0c3e01d425284209ccf17e434c861e9c8b245c30f4dfd9bfa00dc0188e0a9bfb377401e8dc49bd717e430f4de1863e0c9c5b44dd9a792582261ec6c928dd20360898142884730f41f483eb08463784a3482c1101a37646f58043006e37326f5c3e907d6182c148801f002651a41608deb02aa079c0f58dfd08de39ca6f5c5e507d20faca34829304c2212c40183e907d6182c148805328d20a4c722807707d20fac3058291003e004c0aa81e703d637142378dea9c8b0fa40bc83eb0c16596c1484dd9901a0fa41f5860b0522007c009946905260b04b298ee91cc6377401a825d1096200cb32817902a52036406967907d20fac305829100a651a414982c11bb2398c6ee8e3b006a060c03b87fd108a09726ecc3e907d651a4161860b0522014c1498dd90bca010c7338dc91c6e098442588031c89399e2f29661042e08340cf83e907ca37d439e94569cbf179c72f4e3181c602f26ecc3e907d651a414982c12ca6399c6e68e311cf600dc0c185e72cca200440e8dd90286139426f8e731ce2397e39e86c91d91376608881131cbe3a1c738480dacf20fa41f5860b05220074029801328d20a4c1609653101a37642f0964d1cce37347188037030613a4b329423082959362f0804304c2212c40196832c9a060c71b8e4580ea03cc72256838bc2010c130884b100601dcb26cdc909d25a0a6ecce631bba3a9c71d85e3006a060c130884b103e200c03880e301d6382c05e81c3129a04f477a81111d0e3b0a406d67907d20fac305829128d20a4c16096851cc6178c6ee803504c2212c401801f003a014c009880d1bb201c4071964c9bb3079c0bc814e901b178c6ee803504c2212c40688031d4e007c02980131c1603ac03881791bb202b40e1814e9bb302040418e951bb23bb2b42c3e907d6182c148801f003a014c009946905260b042f096852d0e138c7398deb1d6a010c13095fd109605e4401814f00ea03ac0f38e1cad0f1784b418037082a5a0445780e3109a59341308e5b01d637f2b41c5e12d055a161f483eb0c160a4400f80132cf55a0eb3e8dccad0300dc20a942300e959fe2f0967d80863d6ab3dc1eb02a959e61f483eb28d20b0c76c83e907d651a41618ea31bb60b0473080430526182c14880530bca0984425880300ea03cc76e5677916220faa31c2bb006e22bc45488050fda01dc1c19462aceb00c4b2f567383da4ddab38c8032cc937862118de1187959be46488e8acdb0584ae4939ba736062ab35c327063e328ab34c52709995886b108c32accf004c0a950d189d24342b32c05b00ed598e3918104acc300fc0c182af2bf5597e0758074acbb1714378565b8026007c0a94e6d88c639b27add39504c13c5632e890a9e23016c0c180769e17137c9ca4f07868e0d142df801f05213b4e1f383e91e06587c7614ecf83da02f2763d65704c93786b2984389bb30f9c1f58dd38cae027c174493f8d36187a2fac84d04c5108e61e965307ce0fa41f585f50b6617442da85b70be217a42f6828b05220a4c029801d003e0ba41a68dd3127e3c547ad8ed71cf63d7c74f84010bf2094401a864904c2210c3f4890b08461b0c277946f1e9124fe1f383e9069a0fac174893f1d8e397c7698e931daa10042fc824b006a192413088430fd2242c21186bf1d9d24fe3db82191bc224fc7ab84971e6e111c2288f22927f1004360825107ce0fac17485f91e0e1fa44858dd9127e3a7423e8647088e3a62783c8431226187c6f68e770d3239b26f6c03504c537662fc84011bb137863db82191e163c4424b844708a23c1a6ecc7e9121624fc326864908fa111c7934dd39bea37c46f08ded1b9a374c6ec8649080217e412586c11216210c12f5659aae21882b2bcaf90c3d595600b94e2a77b1f9c9de4ec98f121bba2fac5f5187939ae46c88b6992f176464b82628fef06b43ad87f69c1f4f2403b4de58b0e03341024aa395460df455245f59cd6594c1f387b704320fa41f58b8b29c6004c00a8017005e0134024828905220a4c2de85bf0bea18bc1748de5092e111a6f3c8db109537961f383e9069a383c6f28403010639146f38f0b1cda016c1f383e9069a092c76487e90fce108c08981111d9f13bca378ece9d93210cb044e6baca60f9c3db821907d2) (q (ReplayFast.packedGroup 6 0x178c0e39015276a210c425884911aa207c49184c127564ea4374851b03864efc80741c78bc6138435f8113038e38748088eb51086212c42488d5103e248c26093ab27821ba275ac24b126d3a7e2de828c9c3b092c0e493ab103a212449b48238cae11220e3c5e309c21afc08993b51c3a392c4258849097e130440f892302c24eac9d486e90dce071c0e287710e46063441188ef08be149208bc04f005e406480b8fa7201610c47fd81171d33174c7338af904c1045e1568fd280ff101408b807f0fcd3a4e0ce8195043539ee2ba81b50af9395e0da85408cbb197430f4e4f8ede4f0a725c24b11ba213449b4e498bf2016c2104e3f86ba0a3a71dc5fb2b5938d62fc86209c5b0d741a44e1da8924ed270dc7172b9d380e01d80351edd37e613c832d10e2214a6e4c29504c12146293947686ab1f241f88f5b0e4d0b5649c872a84ef3724043842305aa3b0c7058e3b05de00fc0888e9506aa214473d82769beb178c36082611b8b0ce4084884290a35a0c21142779b8a210c13085a70b460ce442882769b8b4dec0848e1a86ab37246e28e0b05de3a540438ec3007e36fc211824d07ce0f6c1f483eb07ca0d441aa8ed91bea37e4781874113b6322464583a7020a0ed419a82930f923bfc39385df0c9224e4130890d108617f44854df988460bbc74a824d09c2139c77a8ef9126e3bfc75388430c920a54003937b10ea0b6c776800b2c8a149c13c85c5099a180c27b8ee89beb108c70582ef2c1137167058dc507d6323a6e2c2ef1d2a39ec21142d59b92021c21180430bca37d47038df902220b546e28e0885ab0b5427284e91c3a38e471642d5810e381c16a8e030222179402183ff08460f9c1f483eb19963364647833504de0984421884d29e5389e22b8e2685ab044471a842307ce0fa41f58ccb19b20b546474e358222179402184e509d238747168e351c1238e63a094469c6b108c6e2c351052e0984421937b02120ce42d5827b00b237126face931bea38e427284e91da2593476b4df59d2638d474c8df509ca138c26b8e4f1cae39047244df59d2638d474c8e3f09be13a46fa8f551e963d04720c5e70d921cf437a4df589d2137c0888e350bca010c1ff8423049a1edc10c8e4104c2210cb268f491bea01643f3808d1e5a149cb2294190b8a133427b84969c83108c14a964d1d8138fe2118e4f1c96593472b8e3f052a38da71fc4231c82180c21a8e3e9d33108c14d85fb1d323a7c7258e412c9a395a720c5e500860ffc211824d0d8213741308e491086242c321864d2c8a390274fc46d1ca53a66211829b0bca010c1f483e50222139427482611086212c9bd881f1d32070c0f6813d1eaa05e474584230bf63b841a88f2f04ed3a66211829b0bca010c1308847123a210c9bd8007109a0ffc74c4e9b8446535274cc4230bf6093474c8f5f1d82192417b884105b20cd413b4e9987ce0f94b2683d91e9e3ad43b786492c8538d61778e3509ca13a474d964d1d3d3a4e17785e50086108c9de8e35272a0bbc74981110bca010c21182651d3a210c42588490212235440f8923028a115c23684631d323a6cb118ecb1d3d588e360833906761ba4373835106aa1aac3b9872b127a22429ded6231d42108c1f582f7191d0b5616a85e500860ffc126826f04e24ef2b24c5e500865922b11c5e500860ffcb11563d823258f2b11c2652c46210ab29c84d04c959361f383e503da1e241ec4f2f85ee3ad2765c1ed0f1215ec28d85271e5e044c765963d8d8613026f2cde51221588e211824d07ce0fa41f58ccb19b2323c19a9652a9e7108c12683e707d609cc13888410fce190c03e82e8a9570c7c13c54358e821bd29d9c7410de53d6e451894290ff21fc4204f438f920fd2785c1e72af93b4ea5586e89d9316d4b2e4e77822201040a19435067139b6a1180768feb1fd44574b5583062d5270dc27711e716ac19c4087810e23cc6e44e01915610526e4ce631cda39da479d68711e60bc471648f387ce0fa41a283470b8a0fac01182e90d72042cacc88f30846372470d82f11c16380c70282f709d201041f483eb07ca321c7008c8a9b9356646e48e1b85e237e26e4c3e707d20d141a385c507d6008c17486b92c4637244798e1b05e2382a70dc4e905e20ffc211824d1c12380c16286491b8a388c4b085fb29e537261788e269b7b4dec13c4d2983062e62479c8f30bc2176c77f48f3acf21774b438f5e810f0cc404385e50bc63b4a043cf0b2b3223cc6e48dbd010e5a1c716408791e656647858dc91b7a37e47438e1b09be044c6dd80430d7e3b2413080871096212440f8923028634a43734ec988460a547024dbd9d0e108cb448dbd1e863b2414a8eb89d93137cb3e4dbd9d921c6c6de83e707d20d14b43968d03da58f47af4dbd80863a1c1f383e909d236f4130884b1092207c49186e70d720d3408593b32d1936f60218423049a0a5414b8dbd126d3b267438f5b09be13942748f491e82179c3658ec89eb73d6cb26967cad1b005c01180bcac9b59342114f5b87d20f941d3804305263d6ab45c059053257eab44ce871c925a1c72b84dd1c6e010c21182951eb534a61f483e507060e246944dc991e65664b4280431b925a242748f5aad135a1c0718e8708463d246fa84df2d11021e04382609b9337247438e492d0e395c26e80e308465a2602c9680ad0f) (ReplayFast.packedGroup 6 0x5d862b6853eaebf528c21c575d8bf2325abadc05b122f245c6f557598e060e0c395477d8aca1df2babc0d529653d2601a8f48aeab109c3475361a6c241cc834845720d55d4e3b8890cad4316ec2dc96a0aea30bdc43a574f806a37b402d93caae9b4dec76b574b82ea0dcaba4c3d50de55d1e02182609b7b36f44215745806a00ec7bd491b9d06211a001c91b123e001c426800304c14dce9b980f49daf180c76b5391a72257bab8bc1272e2d5d0e4379741908a0982b78d6f10b315c1e3a4970683e323bc1ad41d383a607c40ea55cd8b025734af5573f83f2073aa0fd4a3283e0c2ab9eccf915ee128c68d573b820a2a841c18ae6ae730414668838316f95cde5668ac72e6b12845655733a58e4ad434d92b2ae63319424d8c7aae5f0e2c5cb572d80c60a3ab95c2b5053a3e52b94c5632de535366b1849b1a995c9e0df83c6a2eb45d48c2917908aa4652b92c06705195c8e7ca82a11f455c863a083aeae13018cb84484f8bf65354427861eac271f241149612ae3f08a45d9571d99de5bbc68d571b99de5bcc68d57198e06165ab8bc3c106955c5634d92e4ae230544b87d7112e1d5c4e87f912922615c46350869f225d5c3e88f869b2239535e381815f29ad5c363e3970b8456166a13cd37d04f122c642b88b127a15c261b1828eae0f1d042f95703ae0e1a7cb815707a32e1a848c657058a2614441d457038d36462ab80c05b2d01584eae9961307e15bd612185b50b6650c4b7a56ff81e65a02b7ec7bd2aa6509a5d9c3f117662272b7dc1eb02a15be6a67859aaddf08c4b7756f7842a03fab7ac10701aa1a3ab79d1c52de34f8445256ef8f9e54dc4524917922e01d2b76c24127f552be3ad94aeaa9f087caa754538572514ab75c27d06e53bd613e8ef4a3031c0c3955175a30245d422d916ea303115c2369180add352342cd56e781a60c2a351c90312521a8ab72d2fb265a116485956e38d82044419d56e182225a6a797c059114e22bc454937b100a1fb479756df863e187ab6ec5b70b660d7471f801f06994d5e12a9356abf300d4afc56db8bae34a2abbd6112aed58063439600ab5f1614ad754ef845653ba9e9c5cb27a5165e3de85969dd3174c774563b857658eaacfc4a32b3d57ae11295eaab371f04acd48178956205aa80c22d2a01267e112899eab6308bcad856d9807e0982733c5d31ccd575e2a595d699c30334670435b835a0d6aa99c22f2a65542e2a8950aa963094ca58539787c64e5ab6bc7c727095b563f093faad7705c4b5d4e3b854e38ea77ac16b1de9380e0218e0289931c3c26455bb847256ea512c22314492046112881092c30ffc4b04875849e21d2452c7cf11495b4e06a94aca6d7162c9b556d18bf217ec8e656cfabb20aa415b8fa2ad9b020432482daad97149c224567b809659eab64d37f02a95b1e2a291c4ad8b181430387b886af1c0c1ab56c3858e17ac16755dd8126023c9c544878b32567424355a78f961994aee95a6ad8306d429e56bf8f621eb436b9492ad7b083c10481ee80c3018410d56bb85060dcaaf0c2b505765782894c4e309d244a2b5cc111274957e614c95f900e15ade367834aad6b163c06a821aad6708a40c556b184aa102430a875c933f152ca73499d933a267c2e756af844608b41148a9a9b4f16042c28da6ad5b2f94673813916e95aae259855122455aa634285ceab630c7c06284ad2b6250ea9c9c7cf27255a9e06384a50cde121ab52c09d0a5e1122b51c7a50f5a1e2a77cc7dd1df15a869b6819e83a308940e8569f844654aab4ec37d06f62eda9cad395099d5a6e360833882bb1f1c115815d2bd15a6619280faad2f1b2c37853a5807e4e9413045f58bea2462781cf03181d57563e395d4ac4f07a40a85439ac4e332a49bc24b126e50e443a5695893a318ab49c5b704d550d62f79434ad2322c44254f1180663c42b47c11f02a94d9e1ae9366ad130afca26568380821054453810902220ce4ae98b98ac5358a41304ded856637b2b3cd37b0ff5597602281e70299595e0f39352acab079c0a8564d900a22eab21c35d068d588e0f5957cac13047cb3d55cf85d64e2aae6c83512a954b6018946c9bf30bdc6fc55098d7e1b9aa7dc02302994ee602c93b891ef00ec47b4b8b8be22e2aa79c119067553562fd8059054e09e2a68c2310f9e53ec1fa54c38946031c5f854abaa121a9aa24c6cb2787047c1a553c18b16163ca0c53bf80ba180c21053bd84561f1ca73948d0e554e7e1c5939ea76b07b42bb53958b6e59523f8c7f11155405e365834a9ff71e242bc4f878226530c09f4bb9894e2e7a065c7910b31032606480cb0fcd2ece49e872a913f0c9c44f4baf809a054a5a3cb4717722ebc2b18bb29773152c2ab8bb89f0316242c58f558aea0f5c2bb489f8f9a19bc11684a5113e0fd27a7c7cb095a50ec7a5d5090d51227ea96889e9e9357e403d4f4185ee09e2797c61f295601d2796c7c10ef93c0e609854918193be611e83a127f5165e2c0855b0dc2165ca468726968f2d1cae68b489deb0e5c1b94ee9857224fa770c20729a13b661ae935b06913b5e02e82789da3182c71f4ecb903a202a08bc04d022e3e4c02684311f0e10dc7c785f91f12013c7bf85e3005e3e0435088f7055a595a70ec43705a1071e3b08538822f10dc027802f022e071c7d2846b1f3d071e27086bf0226))) (q (ReplayFast.packedGroup 6 0xb2a5b3cb83063a2d9a69dd7f116f930966128c009a732e5c5a58bb10f921554a4b4d2f87122df418e8b6499a7443488f845721f12db65da8b95063a2db2658c7012f8132ae12c85cf0682556a648c2092fb12ff65ca821f17f92f6e13485f2910b095c12982f28a975d5c3d28513104a31142a5872d110a56d418e8cbf094232c2442d7570f4a144c62288250206152c396823b020e03443d880b701625f443db87b50f5a5f2cb62868f0b920854af98cd33012185c28680b9110a2f6c8c087c906ee5f9444e893d2ee21cac3808d38910b5d5c3d28513188a2094081854b0e5a08ec08380d10f6202dc05897d10f6e1ed43d697cb2d8a1a3c2e482152be6334cc04850d23021f2430b8377114a227449e97710e561c04648831d1a751cb66a684a7093a352a2a5c8252eae5f4408180b10f4a144c05b823b0f6e1eb43da87b12e325b1434781070b92085406895f319a6152cc04918106ee60622a5c7b1020602dc05888252eae5f443d287b70f6a1eb4b8c96c50d1e172411d8107042a0344af98cd3042202fcac5850d0a2602e462288851ad235946af8cab1aae300469787cb02ca0f8ca4587070a9624046b088e70e59334e1cb8cd3067a4d44a4a4885904a5d5c081823b2e32041c3d287b70f6a1eb4b62868f01a2084432886392fbe143428980b9301222148c0c2f1058d221630b87a5188a0ddc37a8cef0f8a331c8c08941120a33b43e287ad19d2164c44285432d455c6608188252e3208ec3d880b9304a5f4cc1183770a266062b8cd71902095f2ebab823b020e0344c0a8b8b2f96602ab8cc23b01721ec4c1297d330460ddc3d28513188a143466382f1059609b4b8c870319da33a4beb95eeb04b0e5c0b58cd3033e047c9a95823833e0b3cc04801f26a530965ef831d18492f6e5ed8c20b04316d43474bdb863a2f6aaeacced19d657545f24d45a92e069c0d28d44adef5bcc4528543113a5a8c49e96f6999b1c04666581fa56a4a64c0ec4572551525e11194972fc95c666768ce717ca33ccb8c8cc6afa705a40ca97d2afa31704be858158f6e1eb43da87a5302960263db87ad0f6a1e94c04581b878e0f62c0cd6ef302d562e3278446910b0f641e383312b1622144829767044a2f926dacdb51aca0c7465f58179a360c74649581585a20b2c1cb9808afa7601cbe958138122023c10d4ac78952126c563581180260054070580f824e0f041a2580d893630e2c05c4390a1a10bac04c6130521074638181d0afaf1f1cbeb58078c0a183c1675719844a5c62ab0c2072ac160163279408b00704840a6580194b6126c52857ff82c25fcabfec2351dc207babfdc6e117cd5fe61c197eeafef0e24bfac5612de55df63e483892fe95bde36c8728a95f0824b7b47f98ff21dea9d3c581295e267a2a5c54b034e4e9aaf5c5632efa57aaa4dd6ed06ee2f4c3e28c8f2936324abfac1390ace5cfabf9c1390ace553abcdd7b92f3624eabf8ccd117de348c68297ef8f7a087c09c86e127355fb609c8c3aafd715849e757d7910a220448289390b261c9c2a197d683a308940e857e98c2e4602a4dd4cf03f204e4a4d48878706221a4ccc999070628b2ad5c25704aa0964ad54f2d8f82156c79657e79f660aac89d57e584460fc2bf1c25504a60b1abf0c22f0946166abefc5bf0b8a1a3abe0c58706b61d6cbe0573f843e5cfc1f857dd827208a42b489572e7f2274450882710665cfa9cdc15f0e064e6abedc37106de05c414657d9842a041abebc6d92d45221e1159791291a221abeacded2d2258e2443c7c7110d5f4e14882ceafa3171c34757cf8456165abe6c13927355f2e3068438af8f04e4be357c984aa09641b757c7843e539c48088ff104e504cb9fd73f03155f16b0a97c38eaa25243bc57c191e22482bdfc6050c815ef601a93cb1bd95eee1c896ecad531a24b5457b98f7a1b8439357b784fe01a2bdac045029d5ece13e8399059d5ec612c840d0daa173aac0c3912b0209f44a24887910e559c8c054cf845604e4a67948aaf5f238c16a50bd84ae0954b734d1da17642f422b90c48f1f1b2437a472d9a3a13ca394c72d0f1e1ca2bd6c7010e555b3eb6782b52bb15e9e3e097a6af571d543708778af53047cb3d57a78abe164a68ec4b10a8133861ad8d1d19c15e962a0820f0a055e8e09c8bd2af1b08ac0af978caf431b845bc579f8dc230ea1dcc7550771558eab1877aaf3b0ab414a8fb6a74b044c9d2579b92661df26e2c6c302323712bccc6330d615e5e15c829f055644fa3bec7bd0dc21df2acdc22b0b2e1b843ca959aaf2b04e40e95571aae237aabc9c5712a852b6656c849b15bd4e6e9cd8726995f12a424f8caeaf231f1c2cd578f8046007c070578da99e1652bc5c17506e9430e15590c2af13482c17b91dc9e5b558c7965787a67e0ab48c757858ac202ac84e578382ca13cabc0cbef02723412a4cd4990b315dfe1ca874aaefb5054a73577b97c204e4665577980b658e4bbbd64d00e95dd684f872321455dce25984f29a830e241bd8d40aee30df48c0576fa2ee0aac7f9576baed60ae41568f9e86af057c1ab47eb80ea1ff43f5576d8a7e14e40dc946eaed7462c1559006ade31f3cb7857698f8e221e1158886aecf1f2c2cd57658f96164aa93c5612a4d0d66165976305a107462cc890111fe220ca09835903f20742bb1c27d0751) (q (ReplayFast.packedGroup 6 0x34ec0e88b07110307443d287b1110235141c893fb105a0f241e9821d04120dc41988d5f15aa2f4c18f8bee95ab041456a8d231a365bf466f4ad5863e32646a48ad51911357e559810515d22bec57a8ad5ab0e4ffc56a4c9b8ad253e256ac7bd284d22060e88d4507920f4c64d81051abe2204668831f190d2206b278bef192a337c69181a5110220ac56a564f863e2f4c18f838319325fbc18f8c8e9937326c5504cc18cca1dea64dc1052e763302440c881111a574c17b86aa8ff31fe43554aad99362ab25ecc7c917b136562b585550ace3652ab1c54d2f81555e16883630595553e350869f269d53cebef8d4d0de93d6e7ad95c8960f0f44583549bacd6526c6aa54bb8452087c55a4cc395fe0c6c661549b863632daa4bcb05163e0c7456d5473845e5e42572cae5161d327e49987769937326c1938c9ea6e71edc3da949729760a42418d3730b3103d641880f49c675a34bda4ab1863a2ac26f0c12b09a534b62b6878a995b041457583891541326e64d8d2c97672bac082837d15cd2c0618f8bd695ff35ac18f8cac95fb1c0c1be8bb295ab15acb034aad95fa2b5457f4aa3955a2a8c1c4838315f92ab65868aad06f62c0264dc31f193536d648297e09acf081c2d04d5f96fa357618f8b649a93324c18f8d1a9a8b07446a1cd3b160d34f62bd85a0993f0c6c64f4ad5863a2b52583cb0715a534ee7198327063e322a660cae715662bbcbf78afa997706741234ae595ca0c7459c4ca59066074a583caf7063a2baa56ecca5160e2b72598ccbb16613296652831f0636357265dccc1064e3512652cca5064e32ea598cd3d16612c1e583831d164d33066b1831b19792b8e69d8ae31ad20c6c6604ae395c651ca69dcd3b166d2a7e6a18de1154a0c7454f4d45863e329a6a1cb9715560c6c5b74d3d95be0c745844d3b95c62c3269cc019004a02f2697d3fb04120dca65fc3c9068932c6009964e993b5a341a54c258d8253ca5efc7ad0f625e9231ac6350d612d065a1837d168126564cc837d13292f663de8d66947b297c1bd8a3c97ab158cab14bb1848650aa04dc09b1ac12e463e483f0971b1bd43c54b83863a32d22a5c665269907460e88103172607443d28b83020620940e8854b05e2040cab083a901722e446489541059609549af828302a214645c697d11a9a556ca71812d09ee10e25c6c7b10d0a03542138b8d0926140caad84c727d52e4e17882d097075eec9ef955701a22e0a5c8d5611922040c3db82432dea141408396b526aa034421c8b6d8c1a10ba5b3c45922012cf69bd8e3a83e31994a6641d583aa1a8434d900883ab401c34f901483a320942a587b70f5a1ed43d287b10c2e5b1431c8437086a040c6489561014602e40ea82c32dda2e345d883d903a25aec1b88cab27e6193c281854116ce5c640828cef0f4a5bdc3e49817048616842a18b3d03e22d2a5b3c1030f4a5bb405c80a316ce34bc5b682430b425ab42a18be503a620ac4778ce919ae33ac5b08ce696db34bc6af4b67b03e1a7c950844d2559074613681030172028ca2b980901a2041c10e824303a22d9c6b18b971ad25b5c6964b6796ce5bdc69e8b6c96cf36d4bfa8c2483a3515c5c881050f8a2e4c5b68b671686129c2b081d097271f149c28cc697230c745c88b9317be15846da4bb18f62040c64881d504aa0b0c4128435171a2f542a58bb097ab5aec1b8833d2ab52ec6081956119226024068810704861eb43d882ef078e4f5c281851897270c745c896f3197d2e4618e8bb30e062d9c64e97f717a92e3620597d1168f035424941d582060bc421a8c912fa6040c05c80a32ac218e43d287b70f6a1eb4b6288250a961ec416383772f965f44347940b0b92556c5a397bb06ea04ac19e85030a820f640ea95b32d46150c0828b3d17622d2c0d38d38967b5e045f7954f02c2343a0eac7ad0f4a1edc3da96c5281604ac2a083770c72185c33595b32d46150c08287c503aa2e3418e81f116792e365b48b91171e2e345c983e3196107c61118bb30e0235120eac7c503aa2f9418e822917661c045ec41d5843e34ecb56954f03aa05844158d491a8607c46ad4d3b863a5cfc09c8c8e968f040c41297cb058e0ddc05c86390a960ea41e98b471a7604125a3d7df0f4a1edc3da87ad2d8a1a3c32883c9068e0f4c378824102061724be8843519225f4caad940b0172558421b861701c619ac0a8812d09622d1c2d085050a860414b8f949b093a2ddaa4dc7c529362dcc5c085850e025e84be2571f8f8a040c05c80a301c65ebca4d869f17d2087c66d954b1a25526eb8f86651a252d1eab0810301720f4c07187ad0f4a15f4aac97d7020a2d1ca4d93512f12129cbecc49d180d5e26bc497fb17e55ebe38097af2bd15f5ebeb869f25e647848ca90110bca4ee2bebd425200a46249dc91d697671f245d9571fae3e4022be9c0d100d15f2e1638103192210d431c87a50f6e1ed43d696c50a961ec434280d509264f7c034840b075232ac1ba571fa84a46349dc91daae3334bc6774ee98bf23ba2697cd2f0209575e02d8e59806a4f325c4cb8906fa2e5a6a0cd411cb157563e4971ea79700d49e5825ca92f018cc044c1d8ac2151c60e54958462525269ecd632c2634f2a4ac22504562d0a9a8d5d70ac234526b0c65105d1357eaea81049aaf03440b880689a9b16ccc104b83b012) (ReplayFast.packedGroup 6 0x52d42c18585022612f2c33c585086237dcb1c8f16b0cb1fa4b1c586380b6107ac30c5f129d1617ec2888d29ec3118c7b0585d895e233c42341a9800e022416e81a90fcd616e3618338b0b3007c14183449b9317946e45857806201d29e6c035017a038c9e65855908637b2c29c8bb30a321346f654638bf60164453946326f656b2a8bd7672a2e13d2c27c5632a6561363e58598b09712b42528cf6ade308c4b7858498ada0912c23c2412a8d611637586ed2d514e7e1f4870d0f71208e113806f273d027e04f8822b0871e9424b58418fbe1a042d0820b092d4d669ac8290b07f1b3c1a3583d945260e4508583ba256440422a9114b0731b840825837a71a5d0c2234beb8ad6154c5f558358da21b343dc574381ae4e2a195d743065560ce305828eb0631b1c36287b8b05f1cfca234f5b845a1f247ad83f4b05b17bc37b582b8ea6153c3bb58298fb24f1aa7ec0cd29f9609e3ef93c6b04b19c44ae582385de5362c10c2430fc64fea1cdc39b29ed3bd63868ef4b03f0c9c4cc550f82c21c043e483f5113a209c473893d2d6657a42708726a9371f74b765497aa1e2662566c7cb15994f763e8878a9863109c49a4acd845e12b42cd44cb87124f7203dc4cb0a8101e603d800100f12af655e8c31159a0c6c62c5225a936525a615c6110f711d7e2da85c50ebd2e3691292290eea48aa55ecb8d064e0c7455e4b8d98560c7c56241b1829605241f5949f043606c49f8475f8ebe2e32567cc5b159e0c9c640431384aa0c4a497c22d125d606611683f290db161c1f1867910da0c02c0bc16b033d4e8e01f8261274604f2c0ad23124a6139486c5191a3224be2bcbd797246a499427490dcafeb13949195375894a4dd2bf8d23524b6137c86e57ef886a125abf2c7ad0f421ababebc6290c661d72be8c927094e2cb2a9bc2312a6d5f2e3d687a10d6518c631886270eb95f160b583aeaf770ebc1b857938fb21ad20a3c5e509be044cb1a4141828e00140a0489f9a0a339c577889f19e9245e02d869b0ba60ae448b4bbd977a2f3c18e8bc4af131f2c3e08d6a997b32f4bc4576189d2592240bc31f102d07ce2a281f2a32f17948cb51a983d246a25ecc7c717b152ee11394baae971d84bb0435787060d5ab92c7612f25500e38b974aa12f1854b9244c982de13220adc15f02b541ae235845120d541dea01909708c611ac2289076af3b5e74834d7bb08c611ac83457bba0da11c494c579da56a4a842329072804b1a3420580252b154a5e2289296af231184227922eae632a1454584b314f94b6e3278442a12f425c229846525b5425e840844d212d00960128686a903453c9a3d649246114d62aa85611b25070604e8535038146ee25391baa0f7138483d5191a68e137c89850c1a182464486350c189ba13a48605461af225184a405695ae62129cb4a5797af2e438c27190d4af2f139c272923aa9570c541918cb6976f0e1c5db4c4f834e069462751bb8f9652acbb24d638c1e0a2a65ecd63062a0c8c65e45958f9616528bdd1bb22f55e26bc48c56ae7f2d7c5ab831d16a11a8e3e586a30b315c8e09c973eac9f17acbdf553d9fa20acc8ab53fda3b64ff480453cb893a360a497d53d125e593a8ddd7972f3a5c8a8b5cc2d18aa0c74636513f85564f2a876c7490871403687390f509ba43b27d4c2af1f512e6608984df17313f962f1926a9f6f17649a74f95a27e3edc7d18f95054a3e627dbcfe505620a5c7db4fe5a01a3f9289fd16b05760a8c157913ea2d746ec89b82a722d546ee159829923755ebe7fe844d08c640028cbc5dd0bae465abd2c44d08c64612a6fc5d90bbe179497b51d3889a474aa2ec0d329b94afe307828ca2ff463422b917ea53749ac27490e0a01b0a6c7d64ff78bf63fbe14d8c969f173e2c27484df257d3e2e95184e12535017602e824d011a537a7c2cfef1f0a3e2c26e8f929fdf3fbc27484df20193fbe7fb84e11fdd464626f9190a3530114c01517ba3523f3c8bd8f96a35346a4a2e9134a3530acc14c91a8af433f3c1588f96af23520427084e9246545ee159829b1f5145ce35f86e8a17745cc85d84e122f52da618c8b689ac7358c18c8ca6af1331ec18e8c2eabf30164afc57558d0a4fac5a34b8586fa2e12b8fc5df1cb15c66244940aa07f016c02c903ea39f016c02c91cea94b010427494a4adfb016c02c91a29bc31b546f056f7807e3e12b7ac5df04c15b5e2ee9428ad3b016c02c91cc97fb1144231922e97ef2fdc5fe555f844a557aa4ac22315f9349e1c18d26a73741cc22992ac969b0e0c9cd4b4196822d325fed49517f9330eae284ce96830e245a04b87ad3a330c1c48b86935326544d45123a246137487e49998f9a0fd24cac99507122662b35c1111be9593e3e686a6a8c3518486d5537aa6e4f72a88c7cb2a211656a558594ab8f087ca89553b846235163e7953a97ef5254114822316912d365fb837b169934fe09086d699875a7469f4a3d894e56d24d4ca3d13511ed6306975483a320940e846518f6e1ed432882e90136025c10d41d18f4a07446228d4495ff330c1938afeaa4f0cc41db54f9845e53e2849c6e10ab6564a22ed0932b8e1174239846f25b553e60559526a84f41b40758fe0a7ff33cc18d8c9883a320940e84d5f887a423a6a4c3c927e52c1e9f98e1a95ab017413d48819ba60bca0e8c88107a2))))) (q (q (q (ReplayFast.packedGroup 6 0x37dc23284631c52110427ec1ed0af91106293936b0bc23d842868037008205446e5418d8a0a0632139c0190052053a138c01529f50636293827309fe09cc6fb80ef095e149c0c686e309fa102c22082708dc753a421b8f4509c23942138c4270a1612bc0778df70b0e160c2c28efd1dee3bac35f84e11bbe38f402d841f117622dc40288d909860464762825904e2140c10a9371092e0114bdf8e0d0526615a27fc4fd081612bc07785870b02111ca048a691b0200542558417162a3bf421a8271295e140a139c18d09fa12bc0778df70a1a142c27f852f0a5a149c20587930b0a16042138e1b126a52b410a85030e1e1c4ca3d85cf0032092412c8a9312ca268c4f68a37082e0f1c37186db270a3a5c7758a4b04e64f4416b967689ff03bc2238015082e502427f8e0c831b149c282818c89ff11ac78042718c0e1c3c2e7418d8a16161c2c08d71095e03bc6fb81f704061e4c6cc850d084e2e9470d89351a6e32d49c29759070609bc13889411052063427f9355171610dc73a8e250bc603b472c44ff8b0a3bdc7758f051cd64f4227ec6530c9e13f4293843f09fe14142c385811ae113fe27f846b0a86141428584af1bee161c2bf81ff03ee080c3c985811b061b846c2936b180e14345ce81392a2620bc413893d03165d641c48d311a960fa438b87d70f71190e3e986b289ff12bc6fb8f591e8e10dc78085e111a113f627e84af1eb210dc7808df70a0a160c2c08d930aee11942748e2903d2395227ec4af01de13f427f9355086e11ac71244ff8a0a160c2ba857708c611ac25597d10172383227ec4fd0a0a118c2358437276a383227ec5050c9e160c2c08dad0d5a1f4c2ba44af9bee15fc30b88cb0d32118c32188cf1b8e36fc228846b1dde383404a88cd1dee12bc6d384fd09fe194c32787b90b3a109c2c3857f0b023604285895f1ae22ccc3708d8489ff13fc04a8dbf0afe50249f5848b0a5e086c0f280bd008e377c7328e7d1d51369e7778095119a3bdc6ff940927d612242c285811b82362c6d28da70d5a1b843e98da89b8316142cf859d0ade37043568e3d09c236326ffc5870b0a16042de864f1bfe10fc2178d770ade32c26ffc5830b0a16046cf98791b41233627b85272d96171426644af88c61a6407185870b0237fc46b88cd095d37fe35f85830b0a3c1426184e1021658fc71e4dc78862190a467c6430862232c2318efb08ce232a321c8cb08c6190cc3b88cb0c8603bc45ac46708d6538c0248e1e8c87232c23180ef0c863bac2358dc68c87232c34c84511bee118c2ea80ef0b0e160420085f92c8e22dc45a87e9116623644678913095e187423580e30c86371c77b8eef1c1a0254c3a46438baa371c7778e0d0a4e59146f098530c863b1436d82510b61371e9aa8b8b1b8d37ce02480950179375e2c185851b11371e6e38e111bfe5a446f648d388d238a2465c8cb01de2e2c9aa8e791c5e38a40768df291973c042328f011bee175446588d19ec200dc6f948cb9196113479448cb88c210ec7a38f511e2e149c2e2947730de3952406c505085d097e00780ac81df20342f885d111a639a412f88cb1cba17442f88e6904be375c6f68e690d32114407780490b0e1604421884b0fd22344b2384af01c63adc2188f089d6f02547674dd788ce3ada465c80d1196234a6d3c5870b0a16046bb8da71b9f1a04bc948cb8ba217c47348dd704bf1a642c3858104be373c07988cb095d097e34c82ad1cfa097c42187e92c8e10c46f14e7d8b0e1604c2f4e698be2161c2c08e791d7e1a84c2f8df29c63047c0a94e2f8b0a10c46f98f13006a0accbbc40ef8be203bc73c846b1bfd232e46587e92c8e10c473440ef81de38a46e3803505665bd442187e92c8e10c470840ef81de11ac75f48d3901a17a44698e250bd211ac7ac48d3901a17a47ac88d308ce07b47a648d3901a01242f885e91cea3d642da8df70b0e160c2c285811d761a7c71780bd01c612bc46588d311aa213475a8e5108ce11447a68f252c8a50247a297570d7e130c085814e9c5f02542288f24901b16d46fb85870b023d74c398f0108d611447068eef012a5914a0493eb1dee14bc73e88dd11ae208442688cd1c623bf42f58e65101a38bc2574e319bee3d74c398f0108d638342da84511dde591477b809528124fac2978e7d03da235c46685870b02185c34c85f3095e011c71840ef8b0e160435088f701de6172c3dc0f31d5161d60f68f05017a1384c3a480d81c616d42e880952c8a3bdc0f680bd005e2034130806f1bbd61e62ce86acb0ef119c77d5875808a38f2c39cf5d1df661c62338f00b0bf03ccc2f84aead235a44b23550d88c63d426e0c0450afe02f4b468095011e02440a78dc12a193d766fb8f5d08c637ca7aec4630ba200dc7b08f5cb0df13a4c2958678a4e113479258538b0616142c08d890a0a364a7aec4611eb93d8626e8f609ebb11942268f5c9ec31054a5a8f049ebb16d478bcf511c523ca4b228f469e0b160c2c286bf0975203601780451c7a13844064e7d8d7e36fc2dd85b90b061614261810b022638f402281e9005a02f40a7816903325ad2717c69f1d5137de6fb8f611e0937de21b8df71eba10c4c338f171176614c02d880529c62e2c0248e7d1c5e0accc2bc0ed30ad614e2f898531cf961b6047809510b1591e2c385852c8d61ae15896d8b0d3) (ReplayFast.packedGroup 6 0x1bbc2e286c70d92111c72b48b590521c3c9aa8829116a1c3e46780ef0bda16d410994090e1e03bc2f68a368e1f38a4308c4631c1915fea8d8778891f1f643e986ee842703bc109873b091e12be3c186f2831b063428c448f9052084c247958511a203ba247c5830b02345424782130faa234a247c213091e160c2c285811b3e1f6c6d1448f8a0a084c07785830b021cec6d7448b8fb61f54379444181563a6a0c6c427031a125a109c2130882160468142138a0a123c2a1844101de1b643ce87990b061e4c2c28d890ada36441098d8d0cca12ac3bb8b19129e144c288893d1746363c3938389308e3542109c505088216141098b192da610d4a33421381de1a042c284410a0a160c6c495bb1816123c2b6857f0156122c36386c90d8a60c41098dbb0a8258c453c448b8d02122c28886ee891f14142208dd72c06110424785851631123e2d082072b1e1104106820b01de15fc2c284ab14e636343409841091660c4a8c8858888303bc2c18585088212bc38789a3124e184460a856d30921684b018bfb047e2adc5a284ab0712305c340848b091d184622084af0e1e03bc36c8a550f5a2c542d08245040e08fc308958f0a7a1b24a378029164918463ce858303ee080c3c985850c225f345d44a55934603bc3c4870f0b42082c24b8431105118462c185851ab60e245d4448f93461c3c22080ef0b0615fc2c28add1ab6295c52a856d116e123c21f85a10d8a173c1058611092d2b763ce84af0f2603bc36c84410e1e1c9c4a188a30afe07dc2c283f5162a1684b01820b041a216424b8429086a1ad456e983128f653fa58ac9a30e1e11042c185850ada4e646d084ab07962c8a549c37d129e24f4bdc4a3788d6119478049c18d8e1b24b60470f8e1e268e25788d38e361bcc077470f8882160c2c085851b3e1d8407787890e1e20a4468c5ed29ca22d645a88d31ea11c3ebb686c911a11c2e1ec85018afa57d2257c441095e16142c08d0c895f110407785130b0616142888da3175656ec60c8567027212bc2b685a11c9a081c6908156895f161460c8bab0db21e640ff81f70f26292c6d5448f8ec215b43dc820d0b411106220870e8917179c35644418a0a11042478a3709f2123c2208a370916124421f840b0e261c2c10c857f01de60c406a85810a1a140437785cf26d626044d189c104e634e42574501952603ba245c7ab0a02122a51bc219042a15fc3dc84270a0614cc248448f8f62110410a848f0a0603bc364840d091a035428286810b02233c51b4a938bda179c21c44418a162a4c38780ef084e124c24b84410b76173437a4441881603bc58a84410d92149c592d6a90bda20a258ac76101de083c27d87890a792a4e077850b0de527b62dd85cd0ddd20a64f6882894f315fc4f68a790f7214b44144a799b7e118c6e14a4b8ad255e464d49ed88c261c2467c0ef0bda233c794844d1e01233e22884631ddd22ee0dc802c891708442458540905f08d4a1544af827202ac6fd40ef8b06160441780ef1a2910b624884930f62063610a850281df06342578df7117603bc467849109261eb4108854081df22ec0c6842d0922063445d842d168e103441780ef0b021a044f684c5146f5aa454784ab130127b62c2858113da3692216c42d095e37dc21a84311dfa138cc338f4c93db16142c08b4709562c924b2c7610a81250624884930f5a55ca468c5390a761eb4ac148cb837e557245dc82f0b02161c67b442d905e063407788bb0b0e160c2c08d7114f2364c53d8427085a2f7c26296a8917720bc2c285811b1520be28285830b0a20bc68548b78faa22ea417c18d105e22dc4658eef08c23c7a465c44d089e3bea45bc18d095e03bc468482f8a2614140c684af01de37dc45b882f119623469aa84371c4a114c79248cb831a3bbc2288f00916f37dc45b818d0b0a234421888ca91a312445a38681163212ac6c648cb895e37dc21a88cf30ce3bf245dc56d1ace5d2a417c46109ba119422684e91e3e385472191a91e3910b6248885909ee10b410885410ecf1d8c3b385ce8dc71a0442c418d831a12bc371882f08c2119c21b8f00905f10dc0c68829aa1a3bea371c0ef1e9a11842348efd29ca389227fc5850b02161c2888d76883b035424b418d831a12bc0778df7105e149c46786e3116e1074b69863b0c7a20a42c285811b162c646c78c690a2613fc5d148298a4e1b8c31e863b119e22dcb6985850b0234342a185850a2615b42b7882911761b8463a8bad09ff01bc1c584fe917707fc0fb82030b0a30645d58c73027202ac0e6806f27cd22de2c385850b0235dc288856d1ade35ec3708d7c883b37dc07784af105e149c3718437083a3bdc2318f46883b37dc257882f0a4e233c49a80ef0dc610dc296818d0b0615fc2c286bf1196107445d88b7100a236478284c309ba1384002800d021636fc6ef8e3d30f601cc03a817911a218b4b62859d0a3123461498ddf0c8223443a48e8905463b6a468c641051a145cb3348cb9dd6232c6f1441d8b0e161420e841f0b46000402d8f611bbd1b8e7a288cf1e1e161c2c284391bde1b8c02d8f051cd6107a467c431086a37bc77e8f45119700dc2f08f60905f06342c185851a1520a659586e1165106360c6870f8b0616042828d1489ff1e740fb82030f264e72220c7b10912140a0c6c505031a118c2938f47031a)) (q (ReplayFast.packedGroup 6 0x30da6f1c323064e2afa6b5d6f315952ce659c83211ad537863d193fa9bbf0c8c5824dddaf022df26e1cdc316bd375e3d086d69ba3372c8bc844d2309372e231845122dd31eeac6958b1b95319663284a318f52aee55d831b17b9372e9c6830c9b8f33445be837b19dd370e5558321172d370654e8b57064e2d7a6dfd4df232e45e42e991769b7b1bac37685ce9b77346c2548af69b5f36bc35097149b5f4b8c34f92f69ad30c846214acf959e35a41928323161935a659b83211ad1355658f8d5518d936aeac6938c9aab0c846aa4da9864a0c9c62a40d787d6035c04e821a9b4f31646419729177936963c4982c9b475d448fa4d4b88c6114496c4ca98e1a0dd2651d4ab19460c646aa4adb95b60c5c18a8b0495b7328c1908ada95c3127c6a544b98b8a12e24acc95915c20c5c18a8b0a95c32b841908ca8995f0354067844695b332bc56c4da1816609c26cfc68303a136462f2967c9b1f034c1884d8d8702331a6c4c70102c2129433780c7090a59bc2794d858956568a6c1c16b2e5909ee360827a9b031c5cbc54d7d8a4e3782173c2e71af71da41e344b985c61a2a202c05b080a1fa43f384b92c7112de02d85f9080a00c42e9824f010219242d8883f1166004425b96388cbb1974238846b24e121be42f886f065935d62248d5b1d3d22d601888b48a5b194c29684489ab7027ca7f844490a30a3ca34805f271519766ba84011ab611ac22f8473250a439493f94e9209e592c2e885b70be24a2c943885122ba17e4941824b0d7e3f5c1598ded30aa211448587ed0cb935d6235843124f1356e235845f08e6356c00b802329c616d46ba84b11af9356e6bd8d5b08d6117c2398d811aeb356c5c5803908d635d4218915d250649e41258ded080a044c02d8c9b1086029c3f34d81971651bc27b8d81250a34c421b92809b0351bc2778d831a6236048af4d83a2b65f5493b4d81afaa49ea6bfd671109535ee6ad8b8b0b8a16dca7180151af535f6942927f2d964a0a6bdc46b08be35d48ae927f1bda111c218884308fa49e46bbc7e91c9135d621b92869ab711ac7eb4d518d9234c629384d29a1709f4188439b8e1a0e6a678c5b50b8a1bda660c32715dd326e159974e961f2c3c568832718b92c3e1918325161d31d617b96cc98e7413c13c48f58a4e58922c6c5c509a514962c68cf083eb10f43ad81ad06b6149447a81f5119212121dbc1a5076d31a60ba871727620dd413e83ae98331afc0898dd097774dfc0a981550326531a5dccd41177503f602d829f0c0601d4b3c95ac81ef03dc0fa80fc976b0f840af883a973b2ee45da849d17392ee624d8bb8982f108c6e6829f1cb5238636f86610eed13b6a7384ed11c223fa60ac7c3034e155c74d4c0b818e4dd2603c547087a1492602c71115f114962cc95070a492fee22b938697bf128c4084bad895253e25d5c7bf19812ea63f096ec9747175cb404b9b8b6616fc37b4b45852e0a647e34b2b9f52467a594c31f0ce22c963e58acd095a3d2a294c52909992c8e87984df25412c667c5900c962b5e7c6234a5594aa42cc841846321452be61d7837295bb101c83b4ab788d2119c8404a798232616a539c1191be9295652a846508e24d0252ad2fb08d64b9a51bc2292a1d234618a88d091a7118c46949a3870e5cba48bcbbb070a35a240cc5bd0b6a19023c9c5c30b761902189c257062518061f587df0d061ee22fec70d06e10f6ea4986ae876b093402c8183103109e651b8e0b05e23a9c2118ddd053e016451b80871d86382c77f89a31d2a192448b8dbf07ce0f6c1f583e51cc609dc2ef8003006a079c13c82610f260f640448085108618042fe876f000e4dec33482d904ea1a741da835312aa2f4c6458223107528de7538423146e0a7c6ee4a3793463a5477f8ea7122e5b3443288030146108c6ee8dfd00b2597a4d1c2ef1c160fac1f38dd31dda117c77f42799d2a108c48b829504f1245e21182f71d29234e207935d08ca118485548d186f209bc8cf427b8bf60d44152862112264dec084827b001a0ce2467cf35119e4f04710846b1ea5233e7908f5308a23cd245dc24f01021f9a45ac0eb122d20a62f1962922e51e7608984e10d7e13022d2c049017909e63ce85a50b4609e416d479d84c21e4c42185a9000e0b6a3ccc5d9056637b457c8e348f2736f4130470f8ac60894ac944ff959a4f84c0f42138a8a5b1ca838b608407153c5b041ff91e223920fbc2252a6103be2c380ef0426160c10185850a0a35d2077c4ff040603bc0fb89270de507de3ce820301de07dc3ea87610b42081c29e88290d9217b4a7180170a0a51ba0fbc203042603bc36c87990b0e07fc0fb87930b0a1c3a27fc2030426141c27f479d8406084c07786d90f32161c0ff81f70f2616142b7856d0e1f14142898d7d180a35bc5258b9a8ae315b40ab42038426161c2c085851aee142c2c285810b0e084c6bb8571180e1c3c077879d03ee080c3c98d831ae222d436c86cb0a1a2e7446897cc837b06f445d48b58b0a16042c38d770c23142c37a4571919e161c2c082130b0635fc45a85711b0a150c38785851aee03bc36c879d0f321e4c285850d0dde360cb4b8b9d0b8a1b1c3648e57281218443bb894f127a1c9c468c37707064ec4698461188d61842467c2130b0e160c2c08d7f116a15c438785851aee03bca7180150a16) (q (ReplayFast.packedGroup 6 0x1c0451f4a958812103438087031529342e0698d0a92fb102420687010e0625f256ec40b15b93b163ef86b2945f10242068a2f1c3629924b9c409081a25ca51fc703147d277e204840d13be386c4f448c38812103438087031185379633c8de495032a0470d8a34993f327c47f4ec38f7e552a75fc0d509313aee17983c905d13a7e337867114d63a544f74ce1919615e256ac0ab2b612a564fd8e1b142929862f2974690ef1c341b744c386a229e443b93811481074e2c28583098503d60e9822101e929764b889651415296e3e095ea94b30b041474a518bc25a02520c60315a928fe51f8e1b150d05f62e585b90b8e1704204840d02b205f4281899c936f151c67049658812102c5a34655881610344b244858812102c73e40cb9d2a032c54a8d5f1d7629444db8a610b0e3afc52e866f0f7e296452087550ad619945d5849d12921954b0a8a5b090a3a7a52ccd5f01962a5475d8a611d7e297474a8a51136e102c20688cb2a8a296275fca950196357c75d89b7304e296ca6c82d314c23afca0b950514813afe54a80cb1abe3aecc138e9530013aee12080210b823aecaed94051d7d3aee0828ebb079226c451489ff13261d543de81a5043e28a4c1e8a4b14213aee2e5802b07920d2c01085c112aa3aec75fc28f2bca5b9a75dc0d3188a55243d28de185de547a6afc3d3140d2f7e2b688c0952b51940654675844e01bcb4c40cb8cea265c06549b3846e576a4cbc3d1136119d606589b312e22a541e48675132e27ec2e5802b06963a54204840d1c3656047328bdf00de27225efc221141627fc50a89c9020a161c06383df034a05841c5957e9533028ca9549978cea0f244b88e9513fe057c1f082210a8606945058587018e1fcc41596068ceb25c474a8675018e282a33ac3c912e2150c33a89930b9600ac1a589fb12ab08f41c9816b1bc20dc24a9c39302d64eb233ace9512a60f2433a81a513fd254e2c085850b0e29ac4cd850914c919d61e482211d2a265c48489931df219d40b28ebb1abe282c5ef8a1c8ceb0f843f982051056224c4ff8a2912a60f8474a82f507fa1d54a9586ab2b0e0cd450581050f7a1c0c3bd93e512aa19d4433499787c20d3c1e482210b9600842dc85c70b8210242068895107605640b28a99051e3aec75f8997133a1aac28182d30f620c3275fc50d14293aee4d5850d150d357e0b2850914292a664c98409081a31143d1850314292a561e980ca92fb28e470d8a8292e725cc70d897c9367032c1e889b294bf297c54a87cb1531297e3e287c71521295e2058a71151a57c454b4a53a6724b84516c457262d26ce013801b017a39aa4bbc5cb0b721bda461c9b31c3626f2460c40b081a071a45bc7550ca91eee33795108b3310f450c4483a15a404c075926488eb559405e40cb8196296cc1388b6819725dc74a8a51093e172c2dc84070812102c206822f1abe150c3dd8a5911962904065847514c21f043aa859911fe24cc46084831186297c52986ef0dc21ddc22b92d0928f02aca9548c3916e18ec3c888b69183357c2a189771d2a294424f822f08ea29843e0859911fa103420587bb14b2232c52088b70b0e5854242982914bd1e463ec94b8890b102420687030e0228b470d8a5688eb1fbc45b40cb9abe150c4bb822f1d2a294424f80c701961e4424288c51185032e4bb8e9514a2127c6af8543018e08bc06587bb14b222dc2cc88fd11fe2314a0984850f3611d43f78a6088eb103420588cb1482150ca9589b71cae294c3d094b90c2e18ecae88a5e81973a545288977018e127c1178d5f0a86032c3dd8a59080e102c20680ab136e5c9472b8a6114a61d343e0859911fe24cc23a8471245e03ac7f544758816103423a8777117b137498a40cb917a23044628903019612123ddce9514a2357c2a18977045e127c45b80c70f7616644a388fc8f771eec3e394b90c76297a4a3ce9514a210f446288ef090a0d6c3cb8a41128e0f344db4d5f9d2a357c5284eb785a6505a6afc977093e009c00d840b2be2296473c89b7017a5e1245bca5d12ee3a54528866f094a101c20488b714b608bc3e58ea91d6e2984332855f1abd3ade74a8a51081a4dac1e78a591482151c0fa4ea9804e101c00d840b1d3702f483b4d5fabee1a8a45bc97714a2297425288b712ee294452e84a514c2199401384070036102c83b931b25ca02f421e84551d36296245bc977004e006c2058927116e26dc05e8a590156357a753c56f1cf13a7e2888a5e9d3715bc99c4e979026240c5664e958d1a102420580df09313a2631d84389cfb1a042484e79836a563a73ac5650a9a2a32735c4070816117253ac0df26c528c65188e1b14e939a680b93f3024e055a732c3950e1a0dc410494048c4f16cc2df862707b5398e25386650b2939769b4958c9cab23f444683b89ca3354c1908b1c9c9b08f43f0839327f5390ea5a84c09c7b5bc467745338f7214cc7144e2fa1e24a7c26f92ba9c5360d42694e2587265242710c55d03ed387e9738e15a242137c99a4e119eae11c47114e0d8a8e15842ac8c0c9c1755642bc4dff88e2116479346558ac60894a6643c58caa0f141744dfd8abe15646374dfb986e310c18e8c269bef057c1c195ca9bc730dc55f831b184d35a66f18d689b8337041928323154935a66778d6915ed37be61d832515dd378e6f18aeb064a) (ReplayFast.packedGroup 6 0x1b842e585b902fa1bbc203840b112a4ca497a8457269922560be857b03da2b7241ac6e10f7a5f0a101c5650eaa101c205840d0966080c977932311de115c4a4877690670e0cbe744818eaa08c484944418a8639e473a435b8b0e37920fac35b0eaa05f40e184810af616542e585b90dde0414013801b088207d444a8add017a20d4b02883314fa25445d5489581462b720fac35b020a1ef40d28a7b044a57ac05181f488831ef4203840b081a1b84994934525ea1de422c84df194a25421adc17d038612042bd859507be041451f8a8d112a2a5c3e3899f274e23f433588ef06b629c475f8440912b29fc54681c30056006c2068513029e26ac09c96ab0f2f1414543448189021d543fb45958ad6159c53f448189021654205840d0f42167429c45958902102c20685952b1e15043d687970a86041408180a30d661fdc3de8835106625443bc8bab0dc229f241ac1050f7a05f4b4f8a07304260f41bb8779129e24f454a87268fef05f4514479783863aa22cac0270036070cab080bd15b912060e1817d081210342be8f0f2b1e1eac10782110a061104a5985188883009c00d81c3017a07d60be81c30afa39aa0bec44102fa23042a1865503422f7c08281f501460f4c50387c903ee28720fac1f502fa3b8432a444182fa10349b589b083eb05f4206936b136205f45ef810503ea1f1c50e41f582fa19540d08bdf143a2eb44b841f393ba27ec13789c8839f0e24114981e82fb28640f987d5004e006c204840b124e05f42d09603041608fc05e8493039e26ec4dc89670a9a10f424f9316839f09142aa81cf12f6298c055849f2139073e5038555020a172c2dc85c70b821fdc0e7899d1dee266a0e7c7c907125c8a0bec59503ea150c0f9892714321d6c2c183df020a1024205840d02fa3a5406583ed0f92073c4e18a6f0fee10f41ad8a852e62225c38092fd262a120448841cf82fa609c0f9417d83ea150c0f989271432101c205817d13e226b424289e506b623e441a83d3140e5a7c051907682fb07d42a181f3124e28641ef810502fa270c4618485137219e43cb97c082fb16540fa854303e628640d6858307be04141e98a070f92088c22084850fee2254532835b0cf2033447c97c1107620d445186fb039e2e44289817c912b1f240d6875b0b060f7c3808b6111f2225c451889512220fcc17c83bc8fef281c11181050f9206b4204840d1c3614244d483f1114220cc44b81cf06b604e44cd4441940e1f240d683df0812102c2208b4714de19e4be087010a0a2a12220ca07130e278c220459583ea150c50c875b0b060f7c0828a7d0b2a1214531835b112e1fbc4f3867912221e5e3e48d5e83eb150c0f9892714320414204840b0f8a07d42ca87970cd619bc2488a628b2b0414204840d0b291e5e3ad858307be009c203801b0812102c488890d2f82225c4928a632a9a3a545a389e712f602f44958d8483eb04143e2854303e6249c50c875b0b060f7c204840b081a07d4461875712225f0444b89b916c210b44de47578812102c335866f092226e20fac1f51abd0bfe83c8efb213507d60f98927004e101c00d840b1d3610242058b470446150c50c810515ba028cb4f882b282623bc44d835b16c22e441be8a2e83e70bfc0f9810515121f1c5338a7707a6281c2ac91c5120224f441286b1139a185c1c3872a83e70bfc0fa8d5f0a8e471447e88ef06b612140828a6303e628bc1be96f283eb0bfc6af81050f92121453581f50cf21fbc4f7469589665e0a2cac7010e0628c225bc407081210e217fc965020a102420687970d2a3a5417f8a7d15222a2c4f8898703e616040d680c5095208bc54294731c36242451d8bb50a1a269a17fc7970d2a3a5452f83df020a0bfc2c1875b096e25f453d89ef1d3e260c3cf89210a9a031418f84ab102624a447886a72a9a2d8422f8a8301f2143411389a4896f06b43ad85831d2a297c1ef81050812102c2a384a70b26242448284b7122219ac338849913ce25ac05f81f3045e277c4f48bb50a1a262a25bc7010e06277c3fb897285ff0f7c08284070812102c2068a77151227ac533897f0ab216042538593018a0c7c5948671045e56c447e89030b2a21a4486881308be11c417f875701f64b2c25b92d48f2f297c20387970196301c337849d03ea29dc54489eb12fe156418f822f2b3e56c42ca80a312551e5e52f879703ea29dc5448a8b12fe156424d859304620c9cacf89030b2a204c784496594be259434a8a811e2e032c069879703ea29dc54489bf0ab2126c11881a5219e55444d080a32a913c5e52f8c070cde07d453b8a8913d626fc1e98a07063a5282603ca91151627c44dbc49b136d2a064b2869528ca2a04337867913e12a0652f81f514ee2a2454589eb0ab20f54503831d28f9299e204840d0e021c0c54041f594ce151c24d81f494cf0f7c082897d2ac629ea3cbc7970cde2a445458231093606b4603469594be0f7c0828a6314d629bc533858103e6129c2a2875b145e164c3818901120a244449e867113ca032c1be97710d2a4e4a789cd9f12953c3e205840d0a8239ec29c4f0988be517a780d3891c693bfe89084dd21f13bf6274909103d2443a77dc4dd21453bde205840d2c153bbe9a192f309ba4d32776c22b2df13bae6cf86ae9d7f10242058ebe933f1f1c4cf4edb8fae5bb251fc409081a)))) (q (q (ReplayFast.packedGroup 6 0x6c50a8161299e265a205c229292e5aca204c407003625c427f8a1c83e7178420a40cb803600ae3e7953680431c1c34a401b8036264c28b80268037009c288801b08220ddc01385cb005617041a580210e1a07cc0658a072bda5f6a0f9c3770b961044015834b004e008443b801b04520e144e48a1d04fa27740f98407880e28820f9c40908160c746a284a1168e282a010c01b004e0084af681f2880f009c20384091d11084e285802683e711fc503402193920dfc4fd401b82f20ddc013802b0042101c2e0801b081a084c23f80cb140e0a441e883d3029e25dc24281f3219a2842242c63f059d084e0138511082205e41bb802b080e006c2068485140e0e14109873b0e861f443ec84b72f66054c4b88a111a76518225bc9691396273c4ea89d3064e5322109c485140e009c288850b004e1c342e5802b081a0d2c4e48a1d13fe285450885fd0c7e433c10995570e9626c450c936b3059121601385cb00560d2c732447f86f627ea23acb45165511064448844882310441c289c9004e18fc25b442d863653f2209ca1d0a22009a208c3c9140d0f563f9882b039507de3e094e6834f1d443a785b0834312cc0bec4f303f20c3a02ec7031065009e02e81050b9600ac2dc840700361024205840d034e06840be848508221bbc23a802711963a9c5278a430dc211fc226842d0a26137c0a79116804f069c0d0817d0b9616e420886ef03ee11d40138105081610342bd844107aa11942a59323082642622a5c40b081a137477e43d5880e102c20692d525ba1b8454684b30f2d009e01384070036102ca2d83d52c0a559422680bd20f911d60d3841103ee172c2dc86ef034205f4242805d020a101c205840d08ea232c2ba8a5707aa1b8422692f488eb293424d8a428827137c0f4911687ab101c205840d25ae4c7c26e932882fb05f40d385cb0b72104c37a83d48827101c205840d117a4b4a1eac40b263905f60d3805d020a172c01585b9080e006c205840d02fa0f544658bdf1d4e1bbc52786e125ce4cd426f875722410f560be81a1090a069c08285cb0b72152c37785730dc20f54013801b0826581423a4413880e10342bd81e91c3d0f56203841307a915ce546843d14e1152e02e81a1090a0f3c524843d148505f6208810500ba10342058441119629343e381a70b9616e420386ef1e1e293c3a686e102fa4b9a220c1a1090a1664505442d88161034991844d266906860d08a208827116497343d5880e103417f41f78b2a159422089c48343069c02e81f7106a0f540d088c1149215342a543d5906a07dc0d3805d020a172c2dc86ef085a293a0d0c543106a07dc0d3805d020a101c206878928c2068432a83d50ae6171c5038a4d08260df4a6846558056006c3fb41a1825e04143e2805d081a2f7c9b58655149a26d40d082070422129c9e780a3015603fc4ba483583ee0f3c41a840d0816232c0d385cb0b72101c377857b28c207a456e4835881a102c46581a70b9616e41e786ef1cea101c206926524b6137491a47f78aee1d5e289814e8b8f069c203840b081a07a450c84b32466491c22c90588a97101c2058521a4c62fec924442d8dc2199493541f7834e04142e585b9080e102c0fb85210dde10b451f4521820a07dc02e87010e060f3c209c409081a291c70d8a2a8823017420841f780ba07dc208c3cf13fd07de0fb81050f8a069c2e585b9081610343778411119639d42ba8413152e129c2c98901127a148434d983d0e491486203840d1ddd104e370854a8823172c2dc86ef020a1f140d3805d080e102c5268a4f0abe1b84332932d25f64d340be85750e9a3c3a0fbc1f70822281c193831d0b9616e437781a7020a101c2058413085b1b84332932d11364bea209c9f328622622208c1a700ba0414416837707fa0f2452743fd8cca5e6a0fbc3cf1abe0174193831d12ea50c44f041a780ba29140d383cf14fd069e02e8a4507fa017452281050f7a172c2dc876f0dde069c206840b119629dc2a981c30af660f49a641a7881a102c4658a770aa61dbc203841114f615d422e83fd0146069c0fb44118cca29f43b7840d0816232c0138407003641dc1fe81c30af6581405e43fd879a26ea02ec05d142107d63bd9489238905f62af844d08ae327cbd3405d8fee172c2dc817d0dde0ec4082802b0042009c2e383fd080e1704204840b081a1b842b28757069a07d420980cb05d20a44208805c882712044be87bd09025eac5498a38882307d40be857d0fee04141e88a0709022872101d6e5290a4b7422f908283eb04140be81f50fee1d5c4d88ea70b9616e4377842d04060f44503405da6524d1497a930f251e483c8f186c30232104420986030c9a0172216c5650dc21ef43aa84070812102c20687010e06299c51981ad0a4211fc2168a2e8407159437087bd07da5eac4a7893d2f720df44ca8a350a12080c519475791862254204840d1c361fdc2b281050f7a1d540fa83df11f23a9c4de8585106a24343358409081612443ab89b9138619e4c1389ac91f32254204840d1c361fdc2b281050dc21ef40be802b1e1e14640b58953140e1204bd58a83129e24f4ae483772759230e44a8409081a386c3fb810503ea00ac20588c31d4e395c4be8481140e254c28c4521881623e429088ef12924c74231877691f3115c44dc44d268122563fb8565020a) (q (ReplayFast.packedGroup 6 0x4562098a2712de205c12c825304aa04540b189f71b0222244428a13020a263c3de88c122f5058e4b7811507a226bc1e489fd0826289c0b1882b128d058e08a83c913fa096440b8255004a25bc18b826f233a0cd412b919b05ae3a041e889af034a08842098a2712c60314504847d07c6092443487f3272e25740af816502c6287c33b898f14261fdc77c91ad020a1b7c2d888b3084e10848d141158826289c40b802512de0c5c062829314120954501822d0f866064450889910d206fc4fe8115069e23449cb83a708fe287a08ac413144e205c012896f062e03141f1825904aa27dc6c08a130b0a04542e682fb2c2a1bec1ba815902d608144c783b300de3f122e6c817004a25bc18b825304ae450414c8fbc822b095412c89f71b02284c2c28869144e258c01280c507c617342dd824904ae466c8ce895d05ae0ecc33b87f302b204544d681050de246b4360969b0dbe21fa0dfc1bf079a285c41989ae902f205c513841387ae104a40bc96f138e205c12982551135205e40b84ab143d205e3b78a1f125e009440b89ae925f0f444974a47af8a0dd2522c4732471290e3df86651b0928fe6c083a8945718fc16547f794121fdc340863b145528ee11780f894731f2c3544a2b8b9a16ec32186f0941325bc5048a2a928f08842b58946906720cc60a4a09893e282251ac56115a928ce4828acc925f009418f8671144e280c332892e9463057c0b08624945f36d44354a2b882625bc1e88a0307ae289c01287c310665402032c5e70ded01860328060945318dc31685ce944302ac9fb4a1d81ba00b250dc22f212528662529734942b0b14a174001800200340a1486f90de5b32508c043055e383c53044c182261302505c9ff0d5d281e3df86652b4927fe3d887a50e9527ee2af8e6291630134b15462591622902311c6cb0bde405c1a3801704fa09aa2d1c6250b46188a4f9c60d18551e5e3cb80208037006c6de46278036189a4f8c01b2b2112e600d84b88ecf006c3b343db80360f6a0dec01b037927be00d8d248c63006c31841b1803606c24f5c01b1a2127a600d984493cf006cbeb49e5803632aa4f1c01b2d51278600d96be93bf006cabb49dd803657ca4ecc01b2c01275600d93f093a7006c9ed468780361a1a4e8c01b2ab5273e00d93b6939b006ca4949cb80364f8a345c01b0d15272600d9356938b006ca19470980361c223aec01b0eb9270e00d936e937f006c9b649bd80364dc2016c01b0059173e00d85ce93774e346ad92db2e8526e618282f2936b44d4b2491a09363117c23891c083eb1f0c0fa49ad84b209546544975844a25d24d5c22514b520c6233883093530a545a249538546518a368c0431b91036e06d97b68cab17344a941b7836e1952294c6d10a51269eb428c16934b1f849e346018bb261aa2c4c22d303d06e62c4860080f706e403d49a18f9e5e224cfc0ef1c8d26760778ef2933703bc6f4499781de3ce24cac0ef1e65264e0778ecc931703bc76f498981de39ba4c3c0ef1c2d26160778f3a930703bc78c498181de3cc24bfc0ef1e7d25f60778f0c92f7006c17a8025293d25e61f094d692ef0894a4c49758f822f520adc25102b525ce20797ae92e35d5420e496b87da2d024b4c3892ba9259e15997bc8007177c00149658abe569a4acc3e12b5d254e38893d28a6b159c29a49498c1e4dca495c37b2c251f263e49770924f53fca0f49258f560dd247cc475226a451c1518f969187035442c48c18c2e208a45ec7c12b990fbe45083ee913718f4165489588b63fc2444c25904aa0e5443b488584b2095471248358f82166a419c0a311091fde129825522f50c4e18587a504164fea012c9d9004a20cc85e87f70626128c41a89849067276441990bd12dd20ce41989c713b258443d895ab13ee276401288891406584412b82550616082c3d2941b04a64fec62295db06ee287c4c781050f965c3448082cb127a5fa2444c025045e20cc4ec8889106a274412982552dde0ddc16343138626095412b941b14d922261938d44804b009450d483584aa095ca0d483393b2095412b941b13b20c4c85e8833106a1fdc4c284a314d920d64ec8255217a094ca068a1f064a25ba419c9d9217a00941298255151e260419287f7281920c622d8473211d1fde01289d9062620c43fb8980906300944ec8313095a129453447f7894225e2189c0df0d1a0c4a3cbc1ff16c1009600c85bb29c6276485e825504ae5844185820b0b9a00943cb8d3920ed1e5e3d285bb00321684a7181ed20ed104e69c8884837f06fc209475787421bca3a8c01b020652cc068955a8e87087ca1e95868d2b36acb734655867a0f1a2e5c68d2b15171e398873b0f7117060f485b9812a53aa2ccc4e509be4ae214dc5fb0bb20a6c31045958bca175c8aa45739a0612b45774569a4a2496486c894d229d152e0208f8689ff13fcbc89249089a48d227fd24524a6115491844b78aa215a42ae8db088ff18ec6e7441384b2095c3b583c6882308942b084a9015620c2206c959157910262a0853b0ec215f2203cc6b178e3154b948c6e842735546d48ddf1591032e6e08dc2804f12ac24e8aa68037101c00d80270426144428b840d140e1f34209823109fe264c50a8a11081229740b084a1299e032c4d8831d28ca2772206c0270a22287450880270a2e264c20387cb0426) (ReplayFast.packedGroup 6 0x28da7c3c01d085d3e062b58bcc9ec330d461c8c41184e26dc61f4f599eb204127aed46f0a813d661c5838716e93d5e72c91489ea744e47e44f51a442487c226921a9e9b151460f4f4b8b7a10ba7a3c45121293cfe2ec80351e7d3d162d994be9e7f0accbad42498066092279ed1d323913cee4b98ff49e73470c22b91d09e6b0904a6e4f33888e41da5dbc6c1231d2e565db8b949b1b17143034c5da0d64e6a38ccc7f2a763172227c44f020a0e1c6c646078c0e1c62722ce4500f13cc602090b69e5f177c7f24ab9844e2ae2795c15f294e574a794c19b07513c9e30582ef28351da63b486f29e4b37241ba47698f0a1da211bc2372da9196632c85ce9e433bec16343438b9e0d0c4ee4f1f85560a7c89e4f1d943e4fe278dcf8d005a3a9c0db4f19b01a310278bc29f21993c3e62f849b18d51cae3e2872a9e1b1f1c3de8db69e13323cbd18b649e0317842f296d723311da652686f48ecb0f1c3b287689dfb025424c4efb8c1629220a3c183028d3bde0c1911e9de70c141634eef8eca0f1a76fc7ab0cb237223b5c76b2e4d3b4e3e986ae9b6b00746da4ed1949e51ba505c7d914153b36106821901fd29ae3ee8a6a9d8f0e441684ebf950e0a22754c51307553a9e3d583c306e93a7e3098a489d37012c9bb8caa9bd31e046f44e959b921ee2749c05f051d3a3e21c850b16d93a263e88a3c9d035bbc61b4c8597a231745b18c852fee31fa73cc613051d39d62728a6e9cdf29bc27491de8e2704b401645258a4a1c4c2e74e6b96f60e0c6674e6399aa0e0c5c0441183f610426a3caeb15420dee1bd8ae6943708bc50d87950b2d34ae6958d471ac92c860828b812ba6335233bc6770a8a15245904e478fbe1ad2715d51f0f4a5bb216bc72305ad38a61a183c70ed31da42e74e25a6821c8c99e4e1f8bf255c270cc4df09d2429a70bca4f142b2854a374e0fa03a40ac26e90229bd31e1c3dc4b6796ce44526f2d01d2052115c80f4ddf9bbe139427392a29bbf4a7427492c49b9f138c8774dc98e2a1c442e7453f837a14fa6e1c6530f71370627d86d68fb71f6c2d04dbd8b8a1c626dac02302ed36a6532812c9b0b129c57a4c2f942e07840ec8c2e9abf1cdc3a387b89aab0fac4df8a8a9a8f0e0c5ca4d45841a08640834d41812e038269cc1930332086a699d77520d934a68f691eb089a47ba13dc7230baa09ea692c43909ee1462690d38d20ed3446a4181f2998713ec655c4090aed32a63d587a10e9532960f281dd0435325e16194868ae715cc6824c6389ee528a617c1770435163e2c78dea980b30141d64c2b949a173a60cc5b30521305e285842e982b0d74b284c078c7e0b425fec61305212fee401807897bf27bc10d4bd5823e00b25ddcaef154204e45594bb9977240e42e99036977317642ef90ae97131f445bfc75d0f152af63b38abc96c30df408246798cf2567a5a2c1bd0a792d063d187b10d652cbe6a08b8917712cae6a7837b1a652c6e18b832119152b7e56f831516112b762f196d895ab1dd4414426f8e0609ba367c6cf06912af6329844a954f0f943f08a1e952f1ee43c583e707b12a56a038a9397fa49342269238952305b4096426f84de0e049c84a8f84162dfa546c3e902d6086a265d70d27c2132a545c23b01a6086a544c4e1201516260378227070a54d42c44a8780c6017c10d4a8582561b547164a8385663642540c6bf037d29fe15d8f1094fb17549bc4a7b8bc2531253bc2b90bf63cba47dc4e911f651140f94a718046054a308cd210d921842537ca6f14e2449c27190fa94e3135c26c910294df448c8964a6d81be52b2535c70d2efd1c3e3aa870e94d3111c22286530a79299e1828d60889f30cc082837d186d0186227806093e7113c4f945c7889e171a532c44f307d035e22780d68a67113c2994a63889e38a252fc44f17751cce227873294bb113c7494a5b889e330a52cc44f2d6d06c622781b094af113cc094a4f889e60d2526c44f306129262279358947b113c9cf4a27889e5b2250fc44f2d891b3e22786ce942f113cadc41b3889e06ca4e9c44f13a5285622795c48613113c184495f889e257a4e5c44f1395184e22786129393113c4e44745889e1d124e2c44f1389284e22793a08d6f113c35b4a09889e4dfa3dcc44f0f71086e227821a94070ddcaf096cf2f4115fe0d287550afd24562ea89150dcd071608781c50289108621093ca93fb12b463148cf8c06242a0b2c6bf02c9113e2278f81119d27de2db8640935f00d464b49ad806a5a2a498c5e11a51245648a8930931f16d4135496f8b8a112a4b1d48706e9253e2f090d0928f16fc37a48c1869e23020d5c1ab12b124be01a8059053201da468c2c31da123060bc871b075522e6167944c9113004cac448858bd60b04a17487f86a229e2419c60b14b1205e14f96fe8fef1d2474747c38946351a383c03f1fdd1bc60cd86df8e920eba33bcb1b0ab62cba2c7d8511231162e2ec8ec6889f162c227846708b63c6a227cf2b089e3cf22c5c58b0b1e506433b846708e6386233bce2b08d23cf22e6c34b06e916c62b696028343254444b894f11ce068225fc7072f0510862c88a3c88270ddc5d4895a87670c6c1908c2e873756cc08f88b90736054a17dc5eb14290b5eb1c82bb1e0109260c18c18837f044c26f84be82cb179402184dd1da5058e2f3873f2d2d))) (q (ReplayFast.packedGroup 6 0x6822a5c4df0a9506c611981b0940f15846cd48fb808223ea0e2c039038927c62a98a0693b358444f844b98b6a12e23a8ce7513b11a2e73a868a8da7012c3a843478da60d1a786c7c51e193ce6112944a95170fac54545b18faa16c279ac7c729151d8e02195de82d31294a9240db82d2036a03dc76300f539d685e81149497149c2da8449004616dc269461384da184a1dac033076916be10f8a4a86b70f8c1ad44058b5e10120d4c24f035123863e288e0909f0a9c4274d65a1a6486c8a39761245534a624a909698df0c8401547078bf61c1a563cac7188130b66cd85651845300eadf8d9b181d2b6eae08c030ac2157c1c28bd093cb2794231981c93cb4ab422692b48cb3049c08a865893571f84a6d49a9991e0c5c577460595b63154564831b1859148694c90eb09d24ada209cc6b18de26ac5e343438d9626a2093c1272c0a0d0c1e985110a262094c1382430d62190c30294dd075e040c05b94ed19222d041b9841321261f7c9cc856d25b610dc69443438d62049c1218cfb304e18f4314863329ba041c0819561192202e405b8ec52f96279433e8521105a0bbc1a183d893cb049c7628b410cfa27941ba4d2985de34a46134afd95fa33b2093c6b10c76049a57ecb7b070a3102093cd6504762bf40b58103024e209417786b1168253641ba90cf1f1935b623692529acb209408182ef29b21ac43148afd1682049c64883751e6a5eea6aad253200a0aac8c44bf797b21f046b64b9586e25f244e14b5d972a2d725d4c2f3077e0ba2093d0e5024d1d46b4993c286bf136c73a92ee824f2094358835f04b21d4400b8afd29da008c0938d55020605ac11d811f086e007c1f496b501722d047c6837306ee04ac1a097cb1c9a18ccb2089cd0c8615f429e8a6920b23592553caa71f623cf414f8f3a954f3ff49fe829f1e711826304905f2a52415a304c609136f48c423892568c1311ac232923886bf26dc41296d315fa1a043588b4112960d7c5539097222e019c304912302052a9e1b982092a8d0d7e1ae835f15f1272e5fb9220936f2bf40818aa70d622ea40588259016e270c05c882507d218ccbe58b4106e626dc19f89cb1fc544b67f082ab22cd3f8e7f18f59086e15f4642d137190a118423392a0936f2a9c57e88250d62040c0588259016e270c5a0837327e618ccab097cb01722ea41f482ef07b253643e986431396562c36585410f16150c7b084371eb22a5489696f3136d44b66498315136d3ec66e5845105560a547d84aa7904a0ebc358824102062bf4be5810712962a9c068867d224718cc4f24fbd888611142de8f81803a0a321dfc3bf05e535962bc84071d5239ba63ec387070a2e825cacb95070a0e2c6b24b5d98ae31f41c48b5c9c53459c6c892989a570afc79249ebaf9227aa4dbcc8b19ae33ac67689b719c9321695a929908da4ac25fbd22908c6486a57ec82515f92e1e175981a96772e1c69542e585ca0f1a57ec52117522cec08186b115fa1fbc21b9469016e02c405c87d3273214843149799086a190cbe58c910cfa562c13597d321262fdc2e7802d00f615dc7de913697ef095c5fb4c5b879e0ba257ecafd3046040a57ecafd0a422ea459dd0e5089d2bf608182f1225a0bbc358946921ca02dc05880b90c2e14845d4843722462bf45fb8751003e2ea4314979929662a3cab08b3a97ef172401294091a512cee016811f1c520f6257ecbf7190a2bf47c08b3b2de6316c62487032779448e89186b095fb312c62b8afd18f944de961929d08c64ac2896c6b128d214848495127824e086a891c4352da534a66948a9505ee46e48de8463236d445e17194d8a22b4b8488d84e92675443e75e8fa988e23812754d5c31f513a067408c409bf301642fd8df88a4320942904bfb99da333c082949517d914865fd88250a421ac43a48ea88a43209429086b11882040cc11946905e202e42be8bed1b363c7a82cd0591529366e2b3856b1b3540061cf83d89fe331fc5ae8c6b18ae5f745e64fad8c0e1ee27b9d6510595148641285208cb3273432c45218a422fee1e983a70e921ac2439c4591ee6115c7bd445988e211648004521a21e1ac43148fad020602c405c9757222a05e42c8869101c60bc41d383ed1296562c21b857d2b7e148478f832f10e62fec7f84f1f9e3e3f348d3829922a539be8ef8e6f25d229ba88ac517221f43941d550fb8556464a59dcb572e522cea601c55f0ac2300a872c63b0d613fc64b98ff0a1a340140c1911a8a4b14943dc46278fb2189a867c26d0846558454350a78e920eaa84acd8304762a1c545828ca1270f0c8a38f99053e44da7d6c23b28ba52ca1a1c34304b20f1a4d4c6c9025911d63418d62878711d44d482ab05523eb21a3c3c3068d424604e8444a0d72a1c14640b58c66173a057c0af016a00b282cc57d22ea408e1558fb59e763ff44b984511fd53c7e78f8fb5052a3e8280fc3c314b140765269640a027425c21c500d870e04126e6c7610f710a5e211900d05460a5c6e6500d8846376c14c8e609fdf57d4268876a9fcb09b414586138846184a050c20f0142270a436c0af016a21b27f1cbbf186e2d4c08297f718813e062af8f8090db0fa44e1802d0436049c1ba40cd819a21b27e2cfe325820acc8b44fbd9f5215842ac8bc693e710e44f9980a9f5331dc2aa8bcc9407280caec4a378712) (q (ReplayFast.packedGroup 6 0x386483d90828c3f01642fd861ea5834a6426e92ae978b2f140558ac4852f0a5c3584ccf820a33b41be8cce8e4b1f1cb7487c70e494a7e0828ce706fa332a04bc0971a713e1e8d08a41245908fe11f9816852f18f403089ab052e3e1c2274297af3a4b2c03089ab024e0f0c1638f87089e0a5c94f8abe9f0f2d04a7b4297852e049c9604f399b9253da14bc061058e049c08a8f3913ca321428986290c6610d414b4f39817602cc697c9bf28e90186697851125e60b3c03042498e46175412440619e724bcc69787df00c24d8435a867f0d02562c2828f87087101869798d2f0fbe049c35a87b70cfe1a042828439085e32c411c80612ac94bce31d863d25e63ce679c9122a5ef119499984df223d4bcebce863d25963ce416391231a5e1f7c35993990cfa3002299c4f90a654bc64e686b29e7320b4697cd2f0d61377e6ef8abe81c3007c0709126993f51bc58c41f78f82327c0fb4d2f8c7634ba6efcc47186a310479c8bbe9a5f377c69782cf22465b5410483812bfe0dca697c63d1a5e448c6ef4d2f9bbe18f43f08381168234ba77ec08f1df93f0e7dc82f71f854bbe7e5914f24aa2a0c9184ddf9bbe1ac2974c5d305ee213a7efc4571fbd43d60f494ea9bbf18f43148633086a5e744f28c8503da0a5a6b5cd6b15890a5e04a8b41024e02f42be80470fa60a5c9cc8bdc9b9f377c8738dcf21e93006a0489e497eb25ac5fa8b430706300296ec0990891028610a80a09dbb0414676838916f50a5e0938219052e3b74a568ac69553088455452bd845e089454d493992721c92591cb23257919e60828c39184e310455f87c70cf101a610880688c3f51ac30f52db94ae02f25a8c87706f12a765a88a9ca5b3293c26652d798fa2e3a96acc41188e2efca0b8c3496af2d5c14e82b51f5d2d5e7e482a323412d465ab831b16a14b4615482b51f3d4b2e02394eca58b1dac2bc52c1a5825e740f48c84a58327942dc979ca5533ff4223437986f25882950c44f02aa007c08f8f8d2b414a5e2518d029237246c13049e593ca4a8494b92988883117c954438f871e110413052bb8bd2538a95cd83307853ce6aa98f38a55b59247e45093892e03747c648f9a29e3f2c1579220878723e484983c32e554a7ea2c942724414a3e2f4948683bb1c8c4d7406183ba0182942cd911f2d214630588509cdf39bc90d5281a2a60abc7e6527f9b920dba93dd7db28d149e62f3864094132824bda4d299a52528a4ccc229133149de02d8a50886710cc49a51eda5663f84159916686f347b45ba837916e147b61c2837f198d43065438f8c938b1ce439789c520fb29340324f4d8ce254426c2c7b12b512c262558d84896f12dc2ad8f4c956f43e4a8e92e691a74d744698ab695c32b84254849b16052b865708b08956f2adc979846b20f942ee35694672b1534d686090ba962312742558b10960b16748f6857a8f872c143e18d52981f057c69a45358a6a303a926c4a7093a33da5dbcbb722b949262f1934ea48f461c26e918e8f7712843dd5245823200ec6fa4b6d8d1a2db2917c495294506f60de854090471f14411427383ce09ca911c7670a79487e34c90e0a41f078c0ed821a9dbf1ec476f4381820a0e040828c3307062d4a8f7c3d101792e5e1a597df14b12dbe2bd824496d35cfc5b48b6f062a2e5a893c123224d47b63b387b89cdf36448a34a6f85de0c2a1afce6f14de139c1af4b6986462da28f5cce718760c8c6825169986a45a46204de5863237ea1c0c38b07012d9e6f28b6708be11c487b5115a22a0bca8f4c2ad1b21478e6e18442a3bf435426b90daa3a75b2c82dc5c51a6141466e18448948b416c8288a452469416e82d846d08de417a82dd26308e2416a327c64f0ca61d1440c51d197760c946ee45f5aec24c2a18cc5f506460c6464551c58fa21d2a82cc2eb23d13f8eb8990591fc5470636586f69b9b1f5c6e651a7a33e1bda8d1c3c91ba5467ebef8a4c9b87193c6e1444b8b1a112a8cecabf188612b46205185a30a5e5a5eed58b17b9466e68194d119cd465e32786531abd46162939460a2f3149c267516f988645ae24e8c38a2d3311c4ba8bbe9bdf37bc682515fa2be12ac24e8aeca2bf2bdc24f8cf8a2b75cf4c258d848beb33bc18a8c94853717d414d513d9a36126c67c513799ea340c2508d04a25348c48a792592ec24362891cf5916a630dc88bc38902093a2674483a4a22b0b7c1ec50bda0aa310c55f831f184d415682a8317064a325282acaf706322b4a81ec493092224d410582150ca1366e3ee870d1b350efe1df834a87030e045b84ee5926a111a229cee5207a114c82f503d88d6114482a4ee5a0ae491422f925688a7114c9264e099c1211c477249b1936240f282cd713225213949a54e9588e2499a72ec3e91d292f7648387b897af397449a4bbd97ba2f5c1918bbc9afb156488a4c818a5a1ee24d1c519276235f470d4917922e2d7c6408c58922f268c48b4ca3994645aa632d0d909ce49625eecbdd17fd278e24b87b10f5a1b5c4f149f78b7e27da50cd21b21a6137c91149fdae6e3194b9b8a1913f93ff64f1849699030e246404bdd977a0c545ee4bd7977a0c645eb4fe3a5f2139c9784fb1a462485492c88fb21b13cf66e489ea9e77425c30a89269b370e5469749af856626ba40bc059102d092627082488b9b05ac2e641a18a9e) (ReplayFast.packedGroup 6 0x4f5475f524984c25bd49244dad8aaa36b2a36c9d101fd51ae3499752a42f48e4935921711f64382a33d7031b2236baa31d239155336448ab4541843e2aa2034c54100d206f2a2fc7d30f16279cbf2501f83ce38ca58dcb1b203d5176023826aa273118491c4f539ea644e47cd82951f5d516e8fb808121014d5e10895029fd74d5cbb748959fea22547f5511188da115c8884f6f9fea3fac22f8f6e8b2b16548a485d9246d516691d8d9122b1512e13e958ca88b5bf4b405389a62a48bc16546cfa7121b3a942d2851f9150f6534853aa867138c26b925ea52f33d494b8aee829b07640a643a587ca0e92a15d5031d260c32a13c4e31b214b46968923aa84742a47bb82b320694b4686a92132cd645225a1d6af16852e3e95792991c52137c8754b85970a2e3a571d22515ca1b8457152c5a58a0f627bfd3f91efe10e247cc8f9225b4b44896441188222eb287dca71088d403e87d900ea83f57045bd540787a20eba9e7d00b214603ac92c53b78c260a429a8c4310925499628b86f28eef1ef43bb525b91fa21a42164a778bae29da8f6d3cf19d9378e676832115e930b67a28e8d052d12de9a884b698530c6c6144c03980656fc6164b1b9636378a80fcabf15d60c545694fa1a76e04124e4c14913913dfe49393149e37496c26e92649c330ab415c8f7e9bf337e468185651a3d37e62ac855f1a1135061818d409b9b47b46e6900705623e7a6e6c2bb055e462a6d8ce19201e0ac47d0442988523ff25e5cc1d18411536401800d00ed15162a2855b179515262a685489a4f4c1480291890f324cda2a6c5590a9a15946d84bc3853e37e2595cd27165529de01b8a76943b1e845e145918b222872313c3e51b99170e2e18626897339d425c4bd584b22f52781c9c31e3521b611a886c9987083c6614df98d3637e25e1c7ad203d12de78184b717855016958900526764cdc982909d231200c439185e328d915262a48d02a7fb18bc2e753f98c5e10e430a82caa62b4c541654d278712349a9fbd4d116f54fc68ad8520a7df10d416840a181420dc29f3c0331e2213a4a1181f2a57b08ac95e53e3872e605a9f0c27d28054f6e2df87112fb54b0671492c1256d2726136842313914f4e13682c68a4b1e8c29253cf845e2baa5e8cbd118054f2ea4389f70d154f0e620952f186d2b3e3708acea78300ec41453bda10e42a481a87991eed4ede5f28389167d4ed6677838916f94eb6b2882cc9d3f449c1a24db980de532a08bcf75022e400a58fc49109261e9458f468988521a242484ce199c20f626c3c39905960c14c044b01864e2c026bcc33f0d1531969b48a751b712cde6329252964f0d1cc078e9e81bb125484b80dc962f2c5c255849f1b0d2c5e59b849d162d2c4e58984ab093e35e2589cb27093a2c4a9d3d15b1d5d4e86019966a967342fc8c384e1231d2c3e5878b3919054e7e98b9189240a4cec49b911aa73b2c249ce50dda4b643742709264963b400c8c393030f324cc24efc27f13bd19de33b8b1ca73b3f2c8a7923d2faa49529cdd25924a613649285329a6520e9a9cbc0171c7f38b42df8e3ea5f31a2c18582111ddd03d605580f4960f0ea497c8b070a314e4606c8496a7130f9c1a2538785c22cb29c0c7d52c0535761fc87e4863b0c746474ccd8e06333257fcb7d1aba2a82572caff15c946b6289934a9ae745648d682991fa52c7e10585a096232c4458f849f1ae525d657a8afb156625d4574537f853e0a547cf503d9ba640f29bcc01329d936ae6d58dd294a344fc8b88a51231d4dd65508ae715662becbfc8aeea6e70f941c8937194920b2a78bd4611e2e3e129b7c4e924612cd65f08b3f2ed22fb2596c97b06152c765968b1c8907156c2414b2d966a153c596536d85720ab47d05363998a2dccbb48cdc9ee70e447b9535d802a09aa9acc7c70e4d4d5e15c82ad1f354d3e7c280eb1c1d0e961f483a494ef29dc4b05233a46648ec26c923499031674640522fa45e10e29a5c511075d4d16bf884db2fe94d0e67683271a354cb68a4923705663f22660cd051982339a783c0b3017600b2706c35d1e0d306e8cf86f48a6b383460d8534a653372452340dd8926124406e92bea64713dc268531f99ce5bbc6815315aca210e2987c2bf28394bf60cd8e30a5f30e5c1cc8a3f947e1462979c3af25d709f416547f58fea38ea930c20f07820dd269fc30d0d160c2c3d887ad12f6047c69f5153aed6453c92a82b31f953f368a9926105663f3296bca7102a6270c08f83749e1b3e7cb248fec9b73425c1448d6300be126250ecf0d0f821f2c6dc40d981b228728c9c05f092d291e52383a6a24b30ec67f8c8f1a0a449466546e583e6178437251918a0e14241d74a71802a29c2892c7c504dd43fe4e183749acf1e846b35083803e38fa83dca4f28e12f462b3856517a1307e2b285670a9a307a4b1cdc912c5152668485491a0114d670685348d4b186c3524db38c364fba60dc54d0ace306a611d32f267613749704bcb895a36ca5e4c1b50a752f0e611854f1835070609481c097832f045e48bcb0f2e2f0a07bc0ab01ed36ee26697df25b1367601e90328a4b1eac3d887b30a49353e2568d9c96132c246dd46538ca6502263ecc7d1a9e0e2c96b4e19855e0aec8c94767a3224bac89284dd21fd0a5e3b3854080c3018428b8296962b2c540824e0f9c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c4e88a91068e10ac06784310a32131c4b88577050b14d41424347859609f46489561024e090c2d887d52d6a14146dd412d825a27cc165834706ba0904a088b26868f04b44f982cb06ba0d1c067935f0e8e357c309840905962a141ae80b105de049c3b28c153012007c71697df0e1625c23b2cc03024e0bd4a7f85cb227a33849cf4285824e038c89e8431178d04b64f9812701c604b41c883d92ac20bbc17382cb0ed60f1c9f58255050a1e843d688c30eca17cc218857b2c0612dc44a412d93e6558417780b1059604b438d95ed20021d1c39b876b078e41443d68b83118659445fe82431a792ff609392c5096e44f4693412d8596095464895612a82033c1d4824107f20f24a0893df26e62a1cb5a8bfd13ba16cc2de84470eda04b426394e32711314685f9105223a326c7c44c4dae064f340ea4c1da19a3e1402c8c1c8813090ca188408983b34d472c8f848c1b1834b8c4bfb8b8a4faa5e5d255229e3f2c64d923c97873f3c91f805b22a908ae115823116e92c9e1fc8b26926f396402d8bc323f64bfc883893726212f0e34d8c5122fa4c04884893723f92f068ab92671fa21e649204b838f5a3782546c69b06592a2e5e58c1d1b591c4e5f6813916f510ae21c85191a4a10ac38949bd937a10acbe940d181a203547a58cae93e70bc408144fb89f628523f5c1110802016c3f548739706365a3cbce3d1a351e4e39e8412819f033c08145519a0a1994684441393ee5902204d56126e1033e05c80ce87274dfcbf340cf9a8a033a11dc2f104ed05968bf9170820321cc7b740cfaeae0e4c0b2850d0a2608ec09380e3082610dc5c59561019e02c405b82ef29c6280c2d985b50b6e5a84b4a9095281251c420485770a6a4814929900526724cdc5e191d6819f2e2c2188437072605942868513047605e40938101019e2a3c82794e90b6616d42db9095088e51c47ca84092d2a15dc29a940488275d5c1c981650a1a145c289823b024e15441e983c92dda15f43d08797014602c405b82f105de38acab094b319f632445478a8d26a62f549bb8793086a4304ad08a6900d20f0c2094797aeae4fd42a8c39302ca143428b85130476049c2a880b1016e0bc41779561296633eca078a8f0f2e2a349508c848f2f15dc2be87870f0227cc4fb881928e21e5a2a8c551047650fc0b281271bca29122a8c5510a2615dc2be83cf0f0e08eca1f83930a1a144c1798ee101fe52bc9c68651151e41ec204455187260594289823b1dc203fc0678a8f285e16d42238e9b08b90e4e0ca823b0aa25584545843702ca144c0938b8b17820e4c1e983c91d7e45eca3d4bc1832a1544ab08a8b02ca08ec5e0906b020616cc05b94e297831544ab0819504765ad45c5843702ca144c8bd8377024e1a3a44ad13d178d1a3eb4a8e808aa31a3c0ca823b2ac2086c06880cf2d6a2a2c093819b02ca143428b851302f2040c05b82f105de2a3430b8819218232bc5e083931aa616442a89797024e038c553889497831e4c4fb9641074e3c0c1ec94830a6a313478f835f18752a360688179024e038c21c980b1b7e3cec2de917b195e2256b4a8d8d17811a3e71c95610a2615dc2be83d30ec21e1c28b8165074e049c0ca819b0a2608ec5458a8d2d6a03444f988190f26287c3478e5d0bd644f46f291288ecf1d9c15c8f848c0f3fac99641658c0e05943b4cb8b1c390596a5980cf047633ec30397e32a822a3cb4793772ac2503c08195470526143428b851323020bc417794a305a24fe4627863912aa19543b286f507b21dbc3b4859102f2049c071913d02c9108621095b482cb22548058f9f02ca400a44ac03700f220143fe88af108a105453092468ed3049c071913d1fda4b9c966917100b64932303c607112a103c1cb839d03360ddca5980cf0476503c08195470526145c289812705e24c5430b86391c42562c3b4913d263e35f45fd4e2182f2038c6c6c40f12e645d403c93c914c1181e44a840f072e08eca0794b32a8e143428b85130c0d1caea46872a8c0f15f4067956102060bc43c3931527f218e43038caf183336345ee46078afa15dc204860703a22a52303c7871bd2293c3034895983218e416182c5086e52cc067823b2a8e145c2898179024e038c44a958b0ed2388244acea9183218e416284370476503c28b817901c60a4c27f9175112a074403c80350ed21ff42c897409d53306416182c5086e08ecaa385170a2605e409380e3288e38862c8913d178130661cb823b281e33ecaa08e2117163064a714e21872e08eca07810305e24c5204ec7470e6e12646af809d2909354e1e9875698333064165431d99ce0c746824b839706354a627cf2105a125963708964978f4cdc8029305193646225e0d1711fda57e48e145919e0250a22a8c127224a0412209cea9082615445e08591189e3882209c413189e2f1a877cc3728fa3102638cf9105664312628d1992032326c9894c4ba61240248c68c9b26791e5e22384088aa331c45e68c4b18ee31442a887969f8b4a742cc90ee9b6336c47e249478b66251aa42c53720a1520e3b0976ca3cb33bca3e8d1a8a4b14942814ecb9d9604fa610d7d9184140569339015053e4792a3dcc43188e19948b44b6196c233429b6c52f21211fc62f087f0a49b178c72c500fa6da403a8aacfcf24ce5c7c8aa513da49a44f2a39c3e51dc2) (ReplayFast.packedGroup 6 0x88c5524fcfa5e60ea27e0c2cb075d3eb621a914a9f2b034c3a84f938216044ca3793309e5300d401f8f889b1313846c44c5b98b60bca775d12122663bac23191029dd710dc7c990e31dd603cc8904eeba2623ca48158f9519363baa7cac43122153ca6899846b22413bae17890c69dc70acc02d803504ae098472c87990b1e089c42187c52cda6192755c45f26313a463ef8eea9cc34ffc57d458b8bf6162a6edc26d084632c402f8063194935f61d290f5008a07a47548da09a8b084410581ee86e308541b88e9298e73e340304bff8e7a1bca55ac3a9075e0afc96b4a9797fe2c0455a47f78f461eac3d887088f67144c0a843a58f6631cc13c83a50fee033c2e08ebd08ae3aaa3fbd6fb07491ece1d287f705e207a4abe842304da086410683eb07ca0b1c083840c874b079c1d287af0f6e1ea43d983e5152d31ce6a280cf03ce144c6394d459afa35140f38c738fee0fac1f28c73081a1edca75986d274d35f63d4820d2c4e1682639cc7307ca0fa47948c7307465952639c42304da10dc16747f78f6e1ea4357863d084609b41f483e5086e1fdc03045b983ce16e21d2c2f107d60f947ca83c7074a31cc2068e911d4531ce7ca87af0f520fac8278d7c874b0e947ca83e907ca145c22743a59f2a0fa41f283791f2a0e947d68ee31cc2108c6ed8ea3052a31ca7d6cf950f5e1ea41f584370e7a35f42094f959d224f4c21149eb99e60f5c5f2430585c20c143d88ef304ce27aa1bad0ff06ea02dca574dfb9636049c6fd4553820a33541be8cf2860f0c1c17945478a8e154c63f4f7fa20a13849854f6fa5da4bec27091009eaf36447cc916524ee45b20a6c11d02993d2e067812d075d2d7699b900523122a0c970491796ba129c48b4f3b825a0b42539c35114e53c8601d8ff68883317495a844120d93c6ebf68bbe9e1b15945d54bc197825a52781c3d1177d1e5e3d587a30c261e5a1c3cb3315c20e1c563406b801a01ac9d14f019406182c1e14ea9819e06640c992da94f713a453d4ea78d92369271ece3d22863a9c8f982f1208e11c49014ea79c7a2e2c8a14e3d9f8238f48f980e3086e480464d843123f13a6e1558e58828f0abc0a34e3d9c7a47fa747c49d16b1375e15986010306375a71ec463240537862f18035055e09826ebd3c900f1362601982b310511b4671a8deb1c9258e46c49664852b17ec36888450fda210c9bd85e5052a5354b6f93b89b2f365c90c928b01e63f6a6cbcd9724ea4a4c231928a9b2f3f6c6eb91611bc24a4464d8d969c570bbc9c54de1a4323f6c6f08dd722c20aac2f28435251649f4713c0f32bad163e2ec82b30b1d38862ec82b31c27016c12b4dff8e1a47126f0c43724e9375e17892930cba419a6ddc2c11b5b4de47c64da9858a53b26cbc43124f930fe99f869b26811c263dc85c72a421c2261ccb79020a0e24673467981b254fa21ec679187e10f461c4d8d8176538a6bec3e91d223f940304d579fea0a7c8e448c3858a230a6a9c6eb07b534f631897e49237177c48d4c2b928e17bc6154ce1b076444487e845b21ed31be96c8da8989b13ec10d4c1da46650cc78d4c1b807600d47b44c198e8256ca60ad419212207ba5f8c5b70b66420c7164393872650321f8c8a107e128260f48a08921f10f40b448f184022fc2472c38518dd0fd6191838507e90c3e5c1947283fb1c043a984b32bd2239447388f1121e07f41874c0d87a210aa5fec3e52bda1bcc0964029803200a40a94bc3ae9205425e0c0cf024e2e741c2872c96a35f241b786cb0b9d2c9e32482dc960f2d448914a919bfe389c7094a658bc617949514a539092248c373961d0d7e4a0a528d2e525a6116c9704a2d88da28b2506cd4d183525263408642926f1ee41b08a6491870b040304257806a57ea04bc14b0292095c01689ef012d2036b28919305211e5e1b2828a8ecb40b47b482b320b91cde11080ab03991c2ea3185d1a53648e2294d453202910ae067815088131e8c6eb422b84562dec1148cec825b040c09683c7819e595218ed3b9219904b6081812d05860b1414980b101721c2c31f86390c5e0c741e383f907a6611c2c880cf024e10d4204857d0a320d7c27c8bdd180644f45294409824e038c2e8913d08110f1e1e383cf019e0c74096863f058610d458343c7825a18fc16180cf075210d4ab08c911aae0f1a18ec12d0c5e18e431f82c50e16164416182ef2dce02e4058829301c60f2cab0831d07220fe41e9824516de14142948a9503a210ac14b8c1d14190c76096824319f63244ab083cb0c7e0b14385859105860bbcb738293024e0f1c3ea85b10a0a506454a8dbb024e038c60e831c8e1710dc09643c785de02e406783a907b23a9c1e381b704b227422e8d2852dfa51147ab452998325022215ca4f0a523eb2204cf0d2d3a29421a3c5531b2a3032096c103017204b2142c80d087104b64f982cb025a0f4c06782ef079e0a149af98592c8638342db951f0d1a4d547474285825a0bbc4f982cb07a602c4aa08293068e0e64142850b1efd0a1639b83770862538c2e885b308121c6c09380e3050a150c6f4842b0522014cb8d8c4d17822f2c34c8bc28857049c07182f50d1a172c89e8bcb0f2e5c0c49b81d4850b5a8c9ee841d0ec20a12204d56104864e04a1889491bd10d1e4f982cb04aa3244ab0812d07a602c4aa080cf0752)) (q (ReplayFast.packedGroup 6 0x4240b181112dc204f41a78179214d04fe162944d259600348408ff5247203ac6d4802f05d6516c8fb80130e7e1bcc39f82791fea0f4c3c2877f075e3c740bc85a91f1a1a0c80e400d858a4b2c0068f7b027e60bc2379010827f0b14965800d1ef6058c80c84e908b20bac7e88da9002a04fc7e18c7b191d04fe0b1809b1b5200bc009883311a20d3c54c8fd8801b17ac3a4813f2b6636a40098017058a04fc71f81632596513452a85e109d2097c0b182c5289a4b2c52a84e90c120b149658da9005e1d240b1809b01d600340818179280e2eea12fd04520be205c850413f8e9236a400982c50bd604fc12f8f8d290e1a0c321894b0fd749941d7425f827e058c16292cb04be1906466905f01da495a12fc749058a4b2c3c981031682291c1e881c1177504fe21a816301360b14965944d05f617ac12f8a5509d219048e7921701d604fa320c749290e049c90b88cd15dd097e83288fb216504fe2f084e911f65a0414f91b4801b04fc039800b001a3b2c056413f90021ffc40e880904be04fa04dc09b02c70b1417d92cb205251348808465223d026e0e182c51b5200bc00b8013259651342f584350e92026c1758a55288e058c3208f8d290e1a0ca81894b0c860844be58b868c834b2c3208f7b20be412c822908b207e0a7c2fb88571006233403a464183924044986920d23c2498c946824f01020a7c07587ea81371d240e18da900260b142f5809b11a23e34a4386830c86252cbe582eb26ae2e1a04dc2eb058a4b2ca26809b2472417c232925681370b14965888f0db21d240e185eb02062244320941b119a2eec04d8b1a919b03ac07990a08c8319049e5840d07ca0fe450f48918f5a5f2c18690bc911f0b14965944d1fea3dec232900882c7405c1e781628b5347246ab805905ee01c43fd800726f60b6c2d48f408fe310d496742fd89ee0bf2201c2a714f903262ed86c100661fc453d94a50ee61dc445380c911510236201808d2af519ee02084e90fe119163a494868bef016c301829f1e810bf68bc80231199032647d894f043e0424b7181a52dc21b04088825109d201041ff80c9077a19244858055149617dc4bc405580aa02143f340c98e060f840af811104a201041ff88911126223c441893d040a2484b419759019217dc349864505fa19ea3fcc1a50ef6552c3fc8951117601541024a998d82538254ac161181d292e5da89432eb128b698e934108be428a3f8c7f103e5233e20088ce942b3ca485f80331f3d084e1098acf161d16ae2d58b8b206d16ae1d8909f08ce42a42d590a5123f292ca718015002e474a2d5c5ab204e427c23390a9123e42c47bc85df0862422402d96611c7241c248fc5ab204e00fc84f84672152177c48f84e10a363ad44258849103e248c9d58e4f22e516ae84f846721520ec4026904f29d242c42d985b5149642942d59063023207ac21890892c463de4838803500b60abcafe8df5098605e41a7904304e2222477282908d3f177cb2988dc8b57427c23396092151109642188490fd2248c21285ab27510ec61d88a2c88b70d3cb7043b18d3e115c1a6845125c50d3622d8a150d3e1144b1880491e6e4cfc9d78431069a44740f48ea902a10d36803930700b600d42ef824b080659849598eb51086001c3f482ef240e023459387e70762042c0888f93250e13bc1a693d106ba47622a6c03f15ba58d42a6884a88b71a7c228845b266d285634f8457142a45dc34f845708be0bc483f4275a6fa09d250ac69f08a22e2c8c5469fa632352c5168467264a58c499585db00923c8c0f6869f22262e2c8c184311d52588c7ff92ff04e24aac02d82af27991a7e6a58a2d08ce4c94b18932b0bb61a7c0248f2308622e2c9d7857d0af63ffc97f91830a0a167c28d805b123e4c8450a808f279a0aac925491f9c961e7234fc45108ce4c946a5891f019e1dbcb18932b05e207b48c181512226176c1778eb5249638f4423869f0c923a0a48fc76f08a2352c23393252c624cac2ed81ed05e20bbcb46924b2306480434f86490cd2247c4268eb526a6444a516ca2d08d63d1a516ceab213d2876a0794dc87eb08a41fa49e188c628b24e9c3a513a514263ea850885cb1f7c9cc41bb83760b922a0c2250a81271602f8d408f5f1ebc50e49ab881e2a5245ecb050af91d5e6c382d08cd7179c4e240a1af920282328cf7305a114ce2998ed08c6b11c497b462b8a0a330a291c3831e5507fe29181ff2bd114263b08d2c85ab158c408941711fe0b4ca098a9905e509be35886350c56173a0e0c6b107a226ac72683d307921d5c04d81c10a125834177865128d24b2c0938c030afa3c7c6ef41c19c9a1f84b0689ab1df20f4c1e483d10eae026c17786510146185c1bb8513020a0704137866b0d6509be0828ccd05aa161413746518d063c9ca1542d599b62fa468683df0eaa069445e426f820a1ef413781050f7a3334b0a82d484df30d4662826f1911070668f8c4719aa344c3e3826f278e326204dc3d107920f4cb0687e11c9a1acc9e393992f9611d428981c1289a0bcc04d91a3289a15f460195591e3e3d820e0c127135618cc3f086b327324f1c1e883c92c1a39341f281150ca209ac00b9811068a29744f081c120ed194611e82f3032a194224dc1eb0af9118661084a709363022226c46308c211349934aa58c724ff2111c21f0442) (q (ReplayFast.packedGroup 6 0x34c13487510d961b1c7708b86854b0dd431f82a486eb033c6a583ed1872323ca18837504da09f45c280cf024e146461891372ddd2e165c28ba486eb00946a58c8f07da033c6c7888f0f6234dc1d48ccb25d60dd409686392b6534de64780d306160bac0698d8f1de60c2a665c26904ce04b4ad990fe92572de4082892b19952e1669b892b1b3128363dc876117091f5e0938edb0fae04b460798471419352e6a58c8e9aaf1efcaf34d4ba822339a6a0ce4900b65dda209c4130fa6303a69cd21d245248847e39227228e1a642c74cc3a1ba330c86d84d91dd534b61319248827b3e4409e8f7a99b737b401a8d7e9987437426d84e724bd302e5778d0519ce302c67a4ca598be31b462a8c0b15910f560bf818307a91196652846508e2476a652d04508c6410204dc21126da5a942e28ffc810f021c04d47f7810e1fda640c0871e7531ce0438f4a98df021c7544a09810e2822627c08718dd30ae0438c2a8e13021c384412d810e04b249bc087126d28360438a0c812f021c04b409d810e027227dc08709f531360438c4e9893021c74f4c2f810e41aa614c08725b530860438c808a67021c2994c0f810e4072604c08720f92fc60438ca497d3021c860466b810e19aa5efc0871da122f604388bc97bb021c8284bc3810e449a327c0870c9d2f060439196976b021c9074ba1810e2f725cbc0871b852e1604391e296ab021c8cf4b43810e37a2595c0871df52c9e0438c2e960b021c69c4acf810e39e2560c0871d7d2a1e0438a868b8f021c2e34a63810e298a52fc08714bd29760438a5c94b7021c52d4a59810e296252bc08714ad293e0438a4e949b021c5264a49810e292255ac0872d69289e0438a26943f021c50f4a17810e285a4afc08712bd2ab604393d88e8b021c3a24a13810e284a3dcc0870f71086e043821a9533021c70b4a91864e12b4a9d4a7d810e3132525d4ed289a004c63949e197fe2e4a4efc563044a2044a0a952a81c3021c5cb802301c127660938bc0934f1a1ca8f49799fce0a7c8de49518f5a5b049f54921a5624cec6938723266d1cce0438732922b0054011880e911f005444748fb810e357a466c6ed0dd63e52182d56d04fa0c146c74891810e08cc5ef488f80464e1a440c2eb29fd205e175830a901f277c4ec480b85e223e2404c7492935200628881048fe30bac501433d802e0cf45ca47b7810e469a152c2cf0e820a92367d0c31f1d14a6358915a854f033c58d81c121790a8615386cf054211c429442a1854e45ec14982a105720a7ca2691c685430a9c8bd82930f6e0a84a268fae8f6f45ec149944d1fe51b3e36782a722f61edc15082f11ecd1ede8bd82f11ef11b3e153917b05e25152153d17b054e1b3c178905c8d9f0a9c367829322f6513474a944e854f1b3c8bd82a70f6e0bc481d47b78d9e0a4c8bd944d289e0a9c23891aa8f531b24a1a46cfa2f61b3c1788f688d9f45ec1498fd1289a11c47e446b7833658aa32ec087023e011435b464d857e2fc413543b5810e0ed22f0c11f2c7d11564f0931b08aa4ce2211c681126a424a1f5c80f01f10fa6160948687cf172ca8f43e5891616821dac5ef01350e9692a92212cc64962164d2550bf248f2152c087025a0b3a13cc5df0bb2499a13bc431248108ee18f80c514750236326808c8433178c2a6421796562e145d0420d8bbe26b2043c087084609b4106823b0595083610b87b704321ea410683eb07ca041c359840c8447088ca5d8b42810f2e2c0434217810e2e2c72d827704763ae42ec871b042e3a8c211826d07d20f946ea82cb075a05e44d64277810e10dc2118eb91cb609dc3838e3684ef396c13b823b042e3a8c211826d07d20f940cd82cb075909de211823b1d720e94702871b1e41085e10b8eb9047710dc0434217842e3a84b4382171d42566471b8e871d62108c15285fb1d821c8c35f84e11229085e11d821708460d44152861706ee09b41f48277059230ca13bc377084609b416794a8847708ec211421788460d4410b423b84f63b0210bce3708460a9430b837704da085c10683e9059e37540cf8b54810f08ec043910f04f1021e043823b81461fc2043c7b70f52021c30b86af1011021e405808704ee028c13c83e707d6220454840878476202c400827907fe108c3db87a907d20bc476685e1102e0bac32e80872d0e11c43678e531ebe37c474e810b09d202041da465d9c0e197476a45e18bc2382413c481788460fa41f583e5053a0d4455688c3189230a4560423b901608ec13c84651d5d178616285e0847708ec702480b9002202c75e82791002202c1d28fa884eb09d4b66480b874a3b341f583e5101617aca1788c31a85202e4d383eb07ca202c31e8dfa90170e94404cecd07d60f946a148079a86033ca2b480184f220040518e109003388c3f8c3a50475190ea2b80cf176517861f483e50e920e9a2d4c6c92c5d11d6305927a88df09544e6868327b611d222cc4f71879097e36a936682c71c8c15d8e34827f463c9a0900b267e4c2c34d858e827b072480840adac2e005c80b409b8096094c0cd874117861fdc55a400d858a36a4a2692cb0026005c017809b001a3fd484082eb247247dca2d80eb015a201c9bd813d24e638fc8e485f70fe104f6162944d001a04fc97d92cb21023fd491c80eb1b5200bc04d82eb28b602b4405881d100e) (ReplayFast.packedGroup 6 0x1dfc65a83d701c20bc4b1880cf02a2049c365971704b216d42f386ed0872349428c87b502ae0bd4a0892eb054a0ebc89185351f89096636582590d0e306464887b1024e0dcc30982850e7a49e40e88980850b0b4480940e18206027e65a87890f0a1b2c6188cb3079e0d2c7348023013e0d844a2409f879e1e247348cb318620384179809f08b9038636583cf0696005c0918cb504b217bc175826b2ada24dc12c86cb0f0a32cc2f783cf0696005c13588c3060e007c1e983d7196a1dfc30983690582173c4c5868501c20a1412343078d960f3c1a5812300461e247348cb3186232d4b8b87850efe096418387090bde24dc1b4894597ba117249bc7f706e51c2665a8c310efe1e143659717079e0c1c1a5893717862514011825905e6316c6b085b50e11251636583cf0696008c4a2862306d20bcc533898a926f1dfc3c286cb2e2e32d461883cf060e512454743078d960d2c011893714ba0e5c05682f3060e3582461c8c307b532d61e7961e99671b2c1e7834b002e21720e4c1c921b1327631f964098630f3c6184c5787320b1a618c6cb07ae32725d2c61305192736999918d256a447c97281472011267e09381151399267642e801718790f5617a80250d0d001600283d48193001406447f9800a1fe20fec00503f9266e002946a932f001468c4995800a585241ec0051079061e002818693270014aba4837800a20da41cc0051071081600282048fe700143f9483b800a20ea3cfc0050f3d24460028910921b0014486498b8f0a1dfc3dc4989a1c213949314987a44243641648fcb247a58dcb268f10930b26147989148930b010c01f90d49307066c16849819302495c89c9262930326049188467246926062318d6c92ff2f545ca41ef846651e40f7497da29e485486c8b371e5e5ae246ec50d099d235e0a58890916708cc0a58a5e916346747404873950e0a3a352c4ad0d4917861bb844f302e3d622c3c16b112112f69a291df2fe112ee08285171161109634193db1ac601821b8c69b2255074e84f869b2141065e3ec86ed024e04546a940ef86e24e2c23a400581de10d4002897c81df00144be899b196603bc25e8989132e37344c58431133a065c0e9898109ae36420e9c431133a10942d48459133e042c272963a832f265c4cd8431133a32cc4c485d9097a262c0778dcd0b0e10940e989810b5211644cf810b0306375c9d180e3032d074e2f0899f097629846f381d2897b12f4218899c897b266c6598989132e0acc25e899f0bc226046c884e5132a0bf44c18457130912f64cd8997196626242c38425033616a425e96271302135c4ca45e189be61a44b045858d364ba22c1c5d3109d02be0908045019e600c13981d703be02bc4ee8173043512f62eb8037082a229c46a85870b0616148f48eb3097a042cb2e45a7a352033c87a419783865a32002cc31000a161c4ce8981032e16d44c28457130611b4b228994832f109400289810d9230c44ce84190b0e10e439e8e8d130a115c4c1846d012a265429381972cd10016618899d000a135c26f85a71166074a2d3c99f0977161c4c985e11329001600288a70fd221ca002c5830b0a22cc25e84bb000a169c20a48b391ae22cc439cba513351a7ea2486cb079e60b22c3cc57130d074e361811903a5065e27c878317b9064605e8191032e295a2c0c1e73005133609382a505ea21ca212cc5712fe26144c385db084a13342c0898118622674274899f008a59ca2c0c4dd09c226744cf8049086e2e2c21881e9132e26244cd897d18de0acc02d82712799133662b898712fe1a7c4ce84cd13023c1446e884d26aa2e2c2f48989132e37b44cd44cd884a315c4c3869f133a01242c385830b0a160448f94e30b7613346b88d931b16131c33c44cd8d3e26742128c57130e161c2c284cd0a0a35ba266d3af0a0a26fca3784cd0a5604941218ab48d3f10944bf898518ae261c65989890d3e260465a81ed08ae260cb2285c52d1a34c265ac4571306149ca0c82fd12e11a7e021869f1e0932ce62b82f1130d10964c28995084a11b44ce4425932a26144bf8c57130e161c2c280491966267c5c594e3131217a44cb8431133625f46f6805b084932ce4ca8cb312fe10dc4cb8cb5194e260265ac5851e0a235c459899b086258e44be4cb392fe136427184e7130226744cf8ca7a9d216dca38850d1161315e62b898499470484b3d4c5788e22674618c4371716265c4cd8989086237b4b48897c87670ecc62b8317194d2a0e2748a82927f174c150893e974b161c2c29862970f0aac13048d991b23802266c4cd28de15bcb464b85886e5e725b5cfe71fc211ac7b6441388261bca4dfd39509990ec61d8933c9333007404b44cb819e04544bd82e1137e086a1c2c8a330310dd621a843708460182152c8cd170a32e415288cd1a960fb40938ca306ea033c5b58385196e266444e893d0f9a186cbd68cb30a0a32d425384ca970b352c1f682a5024e23346518375019e2dac1c28cb71332228448287cd0452144465a859b119a144465a8127094e32da466c8cd29fe0bbc08148cd824e50c489b9431024e340c68283751a96033c5bc8385064600aa1bac2a5187500b601684c716890a96647946506ea18fc1ba8c8f054a320446693b305a10a961ba8c8f054a0afc5c289ff05d6547a5c2c375191e352c1f688cd05e2)))) (q (q (ReplayFast.packedGroup 6 0x3b1c52b8679976a091a049c09501260244011801d086e0b2c08a804910ba4d5433c85b30a520a4417a95dd0f5a5a8c0598da12ab214d49cf462b809213bc21b84fb112a10c4285850d0d6218ac76392eb1a864e72315c0bd07a20ea22b4c89509f6012421b8b8b275e23347678095016618ac2b448cd9d9e008c0488095011e51bc6558bf114ba23aa44ac4fb009210dc5c58511112a141428988cc91e7295c475d5571b6923362b481ed2aae36d405e48958092225405e8091011e297480f968d1be62e2c27d885d086e028c9aa8505104a4d442db824528de3f3c6a18cc31815225621b84fb17160b2c149804910ba10c40e183d703ce144c9aa85050b660914ab2889525d60d746a1897d020a22c447588cd1fa523ae255893715dd2336775924322b249ac93480331d3122c66828cef16fa28dc687489583c6076c1658a4907a20d622a3c547156231e227dc4fb009222541fb83d11851225621b86b126aa16cc02484fb0ad20ddc42e80a3086222540f381db03c646b445882a1185e24d42948c0b1ad22cda44ac04909f630a40ce934b048d15a60f68c290b3e0fdc65d44fba89a012442e84370862083c1048215032a407c9aa85b30b6e1ac4b8484fb054222540f682ef1be65a345968493217a15a478d916f21b122569aa85b5119a0f4444a849312a2125a44ac0a314de2252466c04901460bbc6f9968d165a14ec2498895048a0f247b04895881a330c6524799a56a4c248c6933d201238943cc4249a2364ac49979005266e092499d488181c6049c4b888949013012463781508fe32b1c73e919c8edb37f463f856518d51d9e6fc8b091a4d1d167fe943c8e7f23ac48847359d120eba397cde51ac91b3e7478b5e8ad315a4013c027173e127c55546b59606127458546a1926a40f2316d37b021223ccad6462384b64d04851803b267e1ac4bc382630d36211c4388a2d279e040c546832f05ea0bcc1f682591ba50ef60d2820511260ef2309cb7d0cca2e022e1cb630cca2d7a29bc50f28dd0c3e81090f908e2447a101d0eb061e439c21b90d3061e080c873430f88c643ca14ec88f18f5080e7c190f121d61a8421890e90b1e2e2c85c4101834a2eb2056c50b164d02761018293013a29ac1ca8e652d9e0f24056409d84060a8408082930fba319404e861307a60f243b685370b863c041fb8ac1061e0a722e1c88129610a7677c809d1e020f4414e82030b850276149820302020a8414594ff0fe21a341478e9326d20fdc04e8a86853b040434087dd0d6a080e31d810104061a34404905484071d2408087dd27f6082cbf7410184061d243ee810104820a4c1018395054251cc8678ace82031f741018395053a040477c874907a2170eabe86ce853b0a4c31d85c329720a2c150403d807a00dc0218f64840704043ee96ed105a5b3c896863b22b5040614987dd0ece53b400b86231b5a366c65f8101001a25e414e82b51f7104061498dad29da0054965862d0c6e5134101872f16ae3f7439a8ba102011cbe14994f125961cbc2388f628e5f0a4c6d692cb04a61c6c3a2872f0e7a3eea397c29d0e5e11c47be472f8c762d54397873f14522e5c7ef474594f6205c4538f6b1f56001c63a82eb1f7d080e1498dad29da0054a78863b0c5a18dca2682530e360a7c15a820328162af43a28a13219646bc8df91b7102f1b04a524203856a0a4c6d694f12596513438d88cd26c21cfc5b3829f0406177453d84e91156248c22b8816919b0a7c4d846238ece1f7431187490f6d205e8d8961d23a91ede9fd820b102d188e149876707924b2c9ea94ed002653c431d944d10660e5473293f30c461edc7c282b516311ede1498dee8ecf0a4ca268ef905422e0c3db82f51a4a29ac1e8850b02a234c42d985b7051e007ca378767119a37ba698c2a1052629ac1e88ef902a25134a2e826b27aa004c00b828f0b7e51bc3b38dee9a4b17bc13583c90026188c732828f07a62e6a3dbc7dd296229ac73285ef013e1eda5c1c7dd0b861abca5c828d1ac6004cb0b8a6a8d9f474470c86ce959f2b3c5c182889a3313a491b4ccb8946085a65cc6b1046f0ddc31e82370c76448a65bc1ed03d6383a65ac1612ee520e6a9c88388cc31a044a5465b8cc2196cb2c4cb3a7ee2dd256fcc3729a231021d9c3b315be2b2a2a6c5d505661532633c4d92a11318692a82bb1f952d6662f8c5318ce2d6451b8c6098ef528c033802c9787012cc1683d702a90fee1fd85e70fa64bc20a3d2211f964364918814724a12c068d58fd10532455a558c55f18ed05de08a8f0702ee091c6144aa99e362d4a533c4b91e79294617983cd03d628f66e9845c925724ac6734191808a0644719494588da118c8c44937b0722bea478c0352ded230e2318aa8906f02ec02847b5a0161dd48044709927a20da343c45514a11a1608293631cd62cd4a0b8e62871731bc304436996022ac21b0c325095a1f1c037838b11e256f2183cc4106c20f5c623855f060d0d866208c43094e2efc2b0836906c2311a1b4cc431882309c3388bbf044a1dbc33289fb22d20f246f2436187a637ec9e143079886309c338866523760f446f2428585560a7c85a425985be350a0abd35f1f8103861b08369058d027e3bf87850f1232d404f80e105e258c40678157147a262c1b083692dda0b1c8918c8482af1e143c4809f2c06) (q (ReplayFast.packedGroup 6 0x5e410a8193086a2e141248513086e0c1449a93f119810c167e39147243a3cbc709427393a250fa124d3fb0f4a38aa114cbbb2d5a0c9c6ee42058c16095433584128393087c1108aa0835b072482b4025ab0233bc1ee93e11a1e09f45be822902c200945f7830515ee56340d6956d19f20b4c16f80c719be06941de82050f1a0fc2012c27d05ea009412480d31a161ec4b7596bb10da52ba124c1ad2b0233bc5be822904fa0bd401283d72ada12e469182d305be337c4ab8899111a0ee419896c324fd06b657b944b19f2031cac08cef045a55b416f8cdf27c2343c169827d111e0c6412493b504e604140d6870d10ee345cab793f30f5a31ec72b42498a26456c124431995ee512c67c80c72b0233bc116956d05be337c9f08d0f05a609f425c8e7517de069413996c31e7109ce67783dd16fa4ed40b08105040a21dc449952684e308f4aed426f86366062124c37707a233bc0678af70a26346c11783d71a46092428b810506fa334413e956d29220b4c16f8331106a395466f424987ae144c1e880cf1a86348c68d8cef0f9e2bdc1178249070a2422124c513106a346a11acaeb19de322c5948cec843b00fc6ec80768427047c5d741bd88d616aa0bbcba5054105ce0348102827f10dc35840fd8a76359c29c40cb8f421682049c7a50b4101a603480fd171620b4288843705a2144c06580930862448c6b48d38819703f4065813f2ac9032e21b86b101fa2e2c049968d00d210dc41685110862144cbda80ca827f01a421b80fd171620b428880930862144c35881ed1c66032e50182d12246080c69c8f1b019503f6049804901fa3d540b9813f03da37ca0b9c09301fa3d549d780490a5607b4b4680bd0afa51bc04783d30a1a091c53e413f827e14c40f68caa827f04540de8e57196103f621b86b100d210dc17882d1012603f46f983d7086201a4024885d086e280c8ce876d124103f6049811500d2012442e8437086205cc0bb82f114061fc407e94e30b6e04fc29f9543196104fe5018049137e134ca3b84ef0a16008cb46898723de0f5c109813e81fb10c40498069086e280c3f8804910ba03f40f380bd038f31bc138417780d210dc5c9417380d210dc5c98069086e05cc1788a0282e7024c218804910ba01a421b817717164d542d9817303ce31ba0b9cca90f421eac28c85811c36140c10482152e5a05cc9fd89d3061610344ad8d3882ef1e843d68093086212448ad817700922174034843719522e2c28c879909de261c49083b10eda1a6c1eb8761151505de04980690092217421b84310a1a2a3c9aa85b701fa2a64a3782332d1903f607e876d049103f602483d723965a8c6f980bd238a57740e38efd0879024e17880cf024e01a4024885d086e10c46408a0301260f4c07e8d392e66310a07ed1231bfe0de2049c069086e280c024885d1902024c0678127086202e407e9695083a24d406a89ff27be245c69c8cbd2e66369a07ec0b900d210dc501804910ba320404984310eda15f44904093812610dc024885d17163204034882d0a22033c21894312246280c41680cf024e34e45b49733017231b45e78c832fba3162049d4310126012442e85090faa0f5c21b8b8b190201a441682430a220f2c067812701c610c46489561020e4d541e785050b6616ec6a68a1d13ba20246279123142a0e941a792a51fc203f48dc4093809221741eb8069086e2e2c5018c81105a14441e580cf024e20248918235040501a6024885d02ee08742848093043a090c024885d025a10dc03482a1143a16cca7140698126012442e812d043a0f2c034812722dd08d678d86ce80d3024c10e82430a220f2c0bb804910ba04b40678431046a09cc97e935519225584a1885050b6616d42db8c2f181a5024a388069124a0eb211ac235043a012442e8093025a513409380e3086e10c41228bcb18a22f1c8f584e7027d08d6049821d048605dc024885d025a5134067812701c610dc21893550ade041c8a98bcb189631442da8caf0b860d3434d8c6d02722f3a10ec21d09fa087404980490a8605dc42e812d289a033c0938377086e028c1eb876107a61cd41d7850b016208d42e5826f096e0c648cd91e51966129c68697ff17d912de6fd8ade84df0ddc8a98e80846b024c024885d025a0f4c093837708622d1c11a868e843b05dc049804910ba08743b091cb2d464f743138c72843b09bc0bb804910ba024c096944d06ee10dc0518431081e3244ab0821d180611ee8078fcc843b049c0718bd1043a5a545e3421d97a2033c0938941156a10ec10e82411fe2101c4d094e711fe504c45f847708f6129c2e19795179d09be05c809282ef012442e8093025a033c0bb8511075e09140f683d316dd05de024885d012604b4a268437086205dc1eb85770a6a22020bbc093017210c4049804910ba04b49aa84370b6605dca268579110108d6024885d012604b4a268127086e44f48a941778a8e12dc15082351439024e178804902ee02f41eb8093086e13ec1658569112a045442e843126aa16cc2da85b704de079c0ed81e305de14a428c871b0ecd14a61cb8a5d1492037c17a84470a5237e49cf4177812610dc27d8895003a008c048808f14ba23cc315804907ee05da315c43709f6024c048808f14ba23cc10488951d8e19e2049c43709f615a444a862b0122023c52e80932aae) (ReplayFast.packedGroup 6 0x164a6a81130f3a2a045d187e700ee031411381aa8613185c21c8087000248c47e58961114e23540a790d9037e22bc402937b06ee00dc929830906624c3c0f291a50542494419b805929aa1e745408ba300ee031428f822712b10c2692990d924624854360816f0cf507969eb930f069e38ec8d241bfa46249643d492510bae50d435c81bf09de38e43d4925103ca05e42a582f1035907963a095210bde30641298519048a0f94b9083a9041234aa0a7c0870002053c1da9258829f48c47e580870002175c4b088ab1246012c35b92510d7e588c929816f0dd1021e30b843904a648c40f290d90096021c92c84e309ba494c92886b7023b13dc09084cf0a5645e4991921524b2185c910827b234a318c06c8b0510b2053c4ff856f0a31021e0258253295216a42f7869f06861fdc92880870046007c08e811b172a135c167965124a60ce41eb96b10f0605440cc830886731bdc37986c70a162db42e341e58c2e10e47e5923109d2137c92c92510f521164910812b03c900069188fcb006e488430b8c6112c222bc4108805067243640c1800100ed0ce630b843924423f2c918896112a6469430a806711521fb44558923114e2354630825300960ce492c85a90bde494434f87f7242a58b4b1e84ef0a360d0c011811b155a249c91782e308910d0e0aa815307ae499219cc5d70e464e0cb0e816f242a5ea492943378fea2582191ce3906332e2c52241ad825e06b4152ce3924a509ce918925109be5202109d23124a2137c92c82132902044c7e5923100820ffc2f582c5086a517491e905714f6016c45388bb20b1084e918925109be044c7e589312441051e8a7923114c2212c92a92211006453c0978fcb05a2051c977818314fe24bcc0a923d234a13dc17e8d28841f0ddc1498fcb0066060c10782d1229e084c9188a611096200c21a8249acca48f2109c3771c3a083e10791a505822e2c109422b886248f2109d2551f96079690a811124625b6c09798150306253c0f29258841f4854088829306a23f2c019818300b218b43fd807683cb137c7539250835f251c94f95210fee2d420b7c77524ad05b65598afb15d260e438741678336084a094c63f1bfd04960a896ad040503fe37998391dd5034e4e894ae80ab015400f9833052620cc21b84351c5239bc031c0d301e6018c7cc40d39eae3f748b1929514ca389a031cd911fb901565c280d326aa007c03198330c160a4402a8b850c7a080c7c58dcf025203fc0f2968c81ff00fc10d80df22be1482069c01f0c7260ca031cb85003e60cc64e8055007e005c1a18207035e30a202ac60b003e0a44069983300aa179c06784350e7a50c428c84c90ea1015600f98330c160a44a32863d0406005ca07824325763e2c6e785210aee149c24a913c807f324401f820f04122cac0b380ff045605bc18c938f042a09b4031812500aa0f444958b190bd236345c240558406185c02a827280c7018c01f820f04122cac0b380ff04564e3c18c821504da09540b68f070492080c30b8273844604146ee96ad04521f147a18273113a24f43e48b7084e74e14bbd416da71e2e1201fc16701fe08ac0b7938f0632080c0318215041209541a7816d06ce0a9414982c104fa09cca36803f15fe350c0828139105a0f4c1e88bf32b362fb2152c16d02ea059c07f822b02de0c64031938f0c2e3e3494789f705ea327c1528d0516f22bbc61d8cff10460412115c0630c1618f47c6828f02ea609c28c40ff8c76018c305863f051e0d9c2888e650c16018c147816d1f1a0bd40b7938f0632080c0b382150412056412a822b06460ce41a68139066e03fc5f28ced19de0f5c3e58cf3079a539c66b88ff12663c321a6c2a5060903fe17a8203069a31046818d1b027216245f68af51e0e03fa1a6c02b29a20cdc152857286730954a368d6886472de45be8b5316ea0c8c65983378a8610dc6e743059a0615cc5bc8d0518762bbc3e58db880ab09245c2403f858218f4149816702de4e3c18c820300c60854104820f0c160954524834f02da0d9c082946d04e607446a18aff105a015401f82ef1709015610a843522ce125c8ad403f807e0974421884b0212207c02a8fe92dc23f5202ac03f0496056430b818100aa365c2f1843524da389c937405582120444b7083370672051477391f10e5216b40d280550e1109ce7e39211228e4e84915416f886e179c9c783190406059c03182150412083c12a834d02ea05bcc19883316560a4c31e875104e61b245c28f07049208a4182434d8bce4e3c0b38063042a0824107834d30662cac3a886c706d6293450985190faa27845c2436ba71e0824031834d3066083c595868d0bce08543a885c518022e121a6c5e7271e05b41b3834d187a0dac160846f0e7a0fa21b5c5e70e7a0d9c18c938f06d611bca43436b852609f40e88304869b0dac1a6873913161bca1a6c36b0f72182c12a85e70eba302218cc11b02ce4e3cb2e8b84860b451c90d8a191b21059e182938f0c16360c160820f041205ac62682150bce1d440b383190f4a1a349fd86c90c7a033c30b863f170a595ca238513113e080c8ad8599086e4a6218cc305271e182c6c182c1041e08240b58c4d042a179c3a886c90c7a0a4c0b380cf00c6203c9c58b8513a601242898b09171d0c169c7860b1b060b04107820902d6313431e8293019e))) (q (ReplayFast.packedGroup 6 0x134427b923d00b6060c8a7810d142248c2086c0731c3a020e86c81450002043448f808324b258c422940838106453c7e5803300e60a4c0a284b11d5a178c56e8843108a1fa43f6843724aa10c491e811d0242336a086d0d90106453c03982932462298442588ad021a29ec92c410d9c720002041c073058a0812000c1ad00e6000404182d0800300040398293021a48c4c0a81aa821b043492c8741028a043e2f6878e821b04340398293000243648a78add108a1fb442187e90bc6494c2738fcb006605142588ead021e48f421b9255023a1534090d75d2c7239246f586bd0d761c84af4866f0e7d043e218810d800243648a7925309ce4d1a000d25300e60514041800113060b44165814f04be496490a86c1023a10c491884e3021900060419255028a000404592590182488439184ba8183012c35b408b82421b245e14083886e2602039c14500e6020c21b92310116494c2718318811705140458ca30116020c21b92311f96051421a923d00b6453c30491a902f2066c50892208117020c21b923100e6051486c981509d2397c92c40838106021e0a28431010e48c2041c10f24aa01cc0a28fcb010603043d4808b05764882060d0d900e64964a26936e811701cc0878083028a1ea42f7898709de586461e4083a1b249548a785d90496454c7e5923d00b61004019814509623ab46f68bcb19b6210c4258845044e04cc0bd87e910061fb43f386d10182022c041883c821f49540a28fcb021e453c8a98035025648840a39231086248f40df87232eb904ae0958045009a26dc82b411d9f9649548a78ded108a1fb4425880310861fa42ec80350496454c0a284b11d5a48f41648bcb080238d47248deb12161b4438e87210ce6191c3258996821f051402586b7295201cc910810f24b2012c1299255028a10c491884e3023a494a087d4a924b249542ea804b028a3f2c91e82d709de5a4ca384073821e0434a26807321b2043c0869255028a453c0a09221035e06fe92c85ed0c2106be2ec81451f9637843918849108a248c3f6961d02c64854991923c828301cc86c810f021a0134095c6b7028904360869254821f043c03990d9086e53c4918914f11f206bcb3f9258821f01cc86c84370336051409096232cba2912039cfcb00e6060c910810f0e9205e401981450256092410983ab075e4964453834f02125b846a4921482573f2c03981832442043c3a48145229e10dc9188d91072604ac92c914f1b220e4c0a28fcb24ae032454292148257182c12a86c924f2179c24792f0821f3f2c039818102f605142588ead24aa04ac8a781bf021e207491e82c91bda2f2c4d788430fd258e472495e9018e23a447688131076071407c412ba89a0002087c43125dd043600092ee80e705147e5803306122074039814302224854268810d07262a1447c410d8a1a2d6a039c14500e61b243d485ef289a1bd439e81e880e73f2c0199259289a08ac4578805114e1fa400092552462051421a894f247a485402d812b0daa01cc0868e2d234a0c8c9e8410d828a4964918894f242a3f2c21a923d00b60c2440e8ead244224c40a0810f021a0884191841f018e02ac41e432389de1342184c309037d0c667209258837f22ac4248fcb229e0c646f681be86331d8c918430991563f2c019821384264964a26822b83e648c2109c1450d9236940d6c2f1063105be21b9152828b49447e581ad24b21afc152914f006a178c0b790d90226138410988431096212446a881f124613040a291730a36070c2ab876f0af6494a109c16f21b20a948a781ad24b22b74109915282df08ac92881ad054a0c248a98fcb229e00d492c962324a64e6c0b78828845706b4152830924aa49648a785e31f9648840a38de1246221143f6816304550c2692881ad24b20a9421b923109ba59248a742a5971609ce1788608842710dc1094205a4aa2e2c00041ada4a206b4102827321b2137c5c5923084e7413c152800124a9081610281ad24a209cc152c4370e7a48c426b944724a509ce7e5914f006a23e49109255028e48c42f68431247a0c24ad9921504c65d7419c8cda840b06b492881e521b2136c15241ad835a0a4c10281e521b209248a9843704e509262f7945d064508160d68fcb244223e463082a30e7a469410286cb2c81081614985ef290e11bc10241ad835a092486c433987063712184cfcb006a1c6cbae4249a09e06be0f29221246207a439e85e71b22453c1298d07035e0f4c37941e9a4624954000814683cb066c0a741ada4a2044c7e58033035a48840c1814310361ff40f292552db65994115923083cb10d40e3c2491f9506b692881ab246206b40dfc43724a906b60d592311716453c2ec93a52c6206b20d5c40f1b22453c0009255058a30ea0a7c15107ae4eca0a3c40f0c12053c6e6840f028e453c7e585e5081e06ac0f48980835701140e393cc829f3f2c02c805b234a48f4207814704aa019c168909726d2103c4d589810c1202540f480450b822f544e1838b28624ec42fe8518828f37340a390d8810f26ac17e8980800348c47e580370c2e0ffc7568439010e258400088a7021223540a790d9037e1b641848543035648547d881110d82205c4a796e30cf60324390817b043e1fe20d5c961115e201445388d526f60ddc01b861707fe0cc498781e5234a0a84928824d066e) (q (ReplayFast.packedGroup 6 0x201448c8e6687e327241d283e9b0724a9c7f492c920ea22d491543c587ae33cc1eb85131a3e069c1de88b31392033c08a805f13aa026462e96ee87470ee40c981b107ae05240a58513019e045406c8b05036a52b457283a30056353c57743a395ca534401585450ced069e1de826d07ae05240a58513019e04541e2827d0506161c06c81a70746347a1eed25b2fc10e8e1d183bf9cc233f457d8c99145e53f20d3c0cf022a0ef41e2828313aa052c2c380990292036404b89c904fa09b41dc83d70de6144c0d383dd0746033c08a814902960a0c2c380d904fa0efc1f4983919cd0fa60678115050627540a58587013227242358a2c877f033c1df8aed191a33d418d94c8877f08c409780cf077e2bbcc1c855b08e213b21dfc9c904da5f8447e8869085a0efc64743dd819e04540a4814b078a0ef4141858701b209f413683d70a262bd40828cf719da324c5ec842d10d2226413741a78de6144c0d38d033072426422890a2834f1bcc1d28293025e144c067817907460fa4577983907ba42348588f7d209a08c4b0784010bf2174c03c824f161a2b5c72287fd0e3e1a6c0d380cc87d31bcc097822f07ba323c1f4877529ce2424451826f19cd0fa62af81eb21590f76c1c855b2132115c27643c5877a0f5c3798513019e2ecc94f8ccf0aa627241dfc1eb3072120a1dcc50d077a064c0a4814b019e045403383b929450ef61d282ce8773036446b43b5961200021d2c63d0a26033c0c9843503620f441d28d430763456c00043a58292052c11980cf022a036452f41b1819e045406d81b087471f3c5fb43a1899a3942094c399025108ee256823a871718f421143858f8a36ca1b6c44d08a90dae73a89a682c717540b1424d849a233a152c5b305490d3601a8b86868f010c478433d80460cf21a2c7cd07e90476093811c86872d542e74339930a4b42035c06d00d507f62a781fc8647094c6154319802626f2184c69713350b7e4f68c2c85af0ddc5834285850a4322164c68328550a962df8428850f011463741f99546332c59d41f1886a61020e6c55f03e1062e48088ff104e504c0c581f90399097e60f8347182509263c493808457016cafe4217824e44f2109d2cb0d61083e2f185df268108163328d5683d333bc88b8b7c838f2d8467741c598462d720dfcd7b0ed611220d6c95f18b505b602280ad009a1822056c16d015a012c026804505e606b452883cd03b207ac0f0845d1b560d8c181821a835f1d243c841adaafa05b60b683d3105a0114026849b11a505b6022804b05e6004c00a804d015a05b40d781ab035a0b7c46981eb0032445469087890f021e1c34686a11cba10d42f941af808a012c0b680ad002e00542de85bf0e2a0efc1b782871e023aec6fd41ad851a3aec5d4806106da52bc206416d815a012c02680450032005416382d104fa18f431f863903a205b417981ab05e60f1475d8e5d18b61f920d5c65720ed05b6056804b058e09f4026804514a21eca056c04b008a06ac056816d035a06bc41682d128ae2e120d7c16d035e06b628880ac82db144c056c0ad02da06b40d7d4d3075106b60cd816c815b05b43a4804b008a0bcc0d5804b02da00540098757015a0f1447d40ad835605b41d181510356012c165830302da06ac1d18013015905b60228103035a004c02581ab05a20b1c3058291008a2e1417982df035e5cec5d9814b07a62bbc0b68af4835f06ac02582d10c72004c163860b0522011417983030ea2005c16f83451372013400c81af11a60b4431c878916861b34690843513c506be0d5804b05a218e400982c70c160a4402282f306061d444dc81ad0c7a06bc52787e507a215f4022804d11a506be02581ab05a206b40228b8500260b1c305829105e60b7c18186390ea2005c1a282d30c7a09b402688d3020a07aca2383d9081231143429739095a39aa0d6c1ab0096301a0d5c1c500260114026804b035606bc0df83c905e60b4c1e981ad105a0f440a880cf054e56344fe92d4838b01140098289051e16f4026801517ae3cca0dfc06130660a244dc87a6835f06ac1e881af074205420d7c19b075506b695c96ce835706ac6b4804b009a0114215946514a106ae02680132c360184c1986b0829f079409640b58c5202d20a3caef1a062ca46824145828a010c01d9078828b36748b8403dad8222245a24009805e00f442e803d005e4aec0048035006240e40048035006240dc819871b0d32051448985a305721d920a2c009006a00c481b803d08fa1fa472484312061002601e814500761c6c7d38f9f08fa10dc2188fa31f3a17542fc80090fd2244c30e86991f49051601e847d0e363d947ba8f7d0bc610dc2188f791ee217e400487e91226187434c8f7a807b00f47018f9b006240ba0a0c15107ae33c2099c6830cfe1a047c0958a8257129c99c41219f1a4afc356411d8d061a04bc7410d9676085c2508b2e814318f474840878b7e16dc1468f2481073b7c05040738d96027c37b4001828a00040418073086e48c4043925911ea26aa043c08300e610dc04382a5021a48847e5923d00b6453c0a280012bfa05e48d48608821b04ac0414073854a020c000807313065bea041c10d028a436403980832442083c26884f7247a13bc7e5818300660a4c0e387fb130e1fa416093d1234904367e5814521b201cc0419221041e) (ReplayFast.packedGroup 6 0x5774a7f844708450b76346851305b90c1631c830486ff033c658430586fe18cc18283d30bd2272c6b480cf2df632121bfc3b106fe0c1431983d30bd217ac1778d651ad253fc2f4951f300a27921d8c5eb0c660c141e985e91aca040c6b4437f860a18cc1e985e90bd61cba182c3d30c6e18e43199123019e35a489185130c66033c1da42dd9ad20ec211bc60b0c7a360c11b803e8397049c08a86311425068e9f98a46831327a44c540e587a22f9c77c851107a22de42268aef0a16340c68280e519fe2b3448088fd110621a40c4839f03465dec0e581832bde09b424241cb8a222bbc6818d050f9610420d1d5811b36323c1368671063e25720c4cef90a220f445bc844d15de142c6818d0501ca33fc56688fd111a058425687cb1e3637bc182806f06fe1be4a61977b191e33d473283c929fe0cc466c82d3076d039668281a3095a2de4566890111fe240c41394131026039433a8c3a81cb07ec10080e50311068e2568b790346323cac08a95159a240447f8903104e504c409818909960b740fd80e581ca072a265c0eb039606941e48cd885bb02ac51d41a3852612b43e58b790e360f8c338831f018a28cc435892d12ba51043538a390c92174c2fd8cff29de068c0d282dd0c421fb442f44c98e060e0c9ac44bb825e4f8a25bc14b0205128606a8243019e28245d8449582a237741014491805651d2247d2d31b46470a245c98b07b1120e015968e88df092c128915c88ab4d6c7774453962a2aa477540ff8ede03fa226c541257a2ae221ec2871c6510b60a88bbb040510ae3da9004885313fca048a448847456c343441f8bde4702209c9f710324aa2204c4b10a01062e09c818a852b1a6c14a91da86d30da454b43f58cde1f2cacf436986d22aea1f8c93503a210721f4cd2105e50b7e73d82df0ae90f7621a82c30c7e18f4081812d07ba2d1c1f49431091653cc60743e98c7e0b0c09680cf0c72306451f43dd8d2a074420e83c5aa425022031c0631c510dd60f484a71db904360328375086e260408683cb086a10743d88c9100022a4c30489710a4e140cab08ab5048208542a185190c7e1d244e591e5094e2bf2086c437130204341dfc73d288d043621b860905e210dc21a806513020dd40008215077e182449a81ed19623e341e2810c877f10d421b806513020004149860906ea085449a810c84bb12ac656410d952617042a182ef05e207b4b46810d230a51842c693ea821b26140518c8f1186518c942945907c6479c8a4922d21aa016c324825d080208649268843030205ec25580c5035220e46084065886e26040008435086e019409381031526194cc02941928121ccc2e28819193a04b44e580d1019e049c76d85b113460432032c001086e2a4c30494090b8250642e283bf22b615b4032918516210efe000843715261824c0294090b8a16d4a0c80950b822d043598c21252e123c8c243758002033c08a8513086e26045498609077e18a4319939906ea173c3e9843f0ae90f167a9846316010efe0008513019e2c221bac0cf0b6e16fc08a868127322d043e981ed117908565a0863b0c7a10d41ba8a6d295a0ef49cc82150fc22be41d643bd8c7a425c1c543b98b8a0cfc17443a5a31e188c00042e1aada0b8453342b1856200d46f689ad0536210c1c18b3c8747177c7db436b8616361418641b7824e3792068c2ef0b8a16d41b585c905e202c429680b90afa3b242bd82430a5e33ec08389d101a204b46269821036e0f62068c505024e0344657881908710df605883cb0889097e6ca825e855b1cf4a6041f78b5642ba08fc11f175e00ac0aa41f58c9a004c9cb41ebad463b4a0ecc221015608120d3c1a707ae311c2b28c3a83670f2c62f41b1864e00020d3cbbf0ace30ea0c9d2691a32437a0a5c06908710526a9e82b9055a3e9206cc81912c5025eab290ed0a3100c6412944c805700c40158096819b01a4030409783ce0bca018c149029608cc01881d9099500c60f583cd0296079c01894e30b6a26641744031879a28f2015c1eb029200aca2694f12952052c13585b703360f441e686d3006252441758b2d012e0a841eb85130466033c08a8a5f00c2036420689fd171a1c6204bc0cf089e50e45058537081a3072018c14b005609ac2d981490466360c4e781d9043500ae0cd83d10a2e05240a58513019e04541eb83b9077a09b401581930362069c5ec83a3036600c457a8ced192660e4286831b1a1a1c047ad8ccf0506161c4f789d5012e036404c8cf7019a1d343a987551a2a33743b5833f1eb906ce28980cf0366339c8f681f48367144c0678231036607dc6478aef063637e4a6841f7b072156c2cb879503ed06ce118851317b209b40a4814b019e04541be81b301b20e940fa8aee874b0e9464783dd19e90e9611881f5b0723cb20d9c1930296144c11980cf022a2c1444881b3036a0a0c662854903e90e8e28983d7034e2f641dc819303620ef413681490296033c08a8d1f19e60efc06c83a311220a0c2a941a7877200ac1de83d70de627241d282930292052c2898233019e04540bc8a5f01b22ccc9a0933d2142402498485d52a5900ae1e281a7077a0ee41eb86f3074a272401583e90063144c681402b877a27241e281a707720f5c37983a5052605e41f88ce700561dd4b79402ba54e3fa4964907500b600c445a80770056))))) (q (q (q (ReplayFast.packedGroup 6 0x19a489f831f001e0f4c69d400580020bd4002807125ca004416282bf25c636bc7f68583238500467f6800100224b8c35883be80234b3402d800500e210041f7800129da4b2c17d8027002600bc83c90f925ce03ac55f896d053e470c0fa883324e2114c088887d00220204078c2eb23e901c600283ef00024a6403882f120f23fb415a80eb157d01c694c8005126a0bd496683ef022a0004149826704d210e416091c309720b847f680591dae215c429880310c221c403882ed2812123a038c3ef000241e4a1080eb00e20dec19440e980020bc4b3a9078800b45c407883fb000a05e414992cd1c263fb2007c2ef23ea192443a82db25a6003c07490f9078a2534b1a93a325be139c0e18e7f25c103a61f785b8800b03c48b882f500024b942ef800525320a4c9668fed08720d3416188432e9a470a002c37701e2104c17a82ef2ada3fb497282ef23ea19241bb91710bbe0a4c05192cd08020004778803500b60d34b3082571d360b4442190f9044e05fc074863f0352079c002883b17ea25ac484882d06565d9c5f640f18826028c8b892cd08020004778842525320aa47f6803500b610e497285df069a0edcb308257108603a407890f905de079c8fa8649035200145df428780560a1a212c44d21f2066c7f692e5259a00048b885df069a21143f68ee925c61b7c22690f902da104c0f382f5259a00048b88fed05564b942ef834d10864dec76b88450fda3ba4971884b1006042401a83ed07922694195869d0e924b8c8e191711fda00d49668105290e5b74b32980324e24e14212444d9fda4b94966800122e2177c1a688450fda3ba4971802725ce0bd4155884326f63b5c8e18109089a1d241d58453869e0d74b709270889b3fb497292cd000245c42ef834d0556212c401805b006a4f12212ca7925bd104e49a83e887df0fbc4f9917101c600047f6842508260b42212c10301720fbc0678127000204b40138daf2afa377487c441387f60eda208d561281e31321f7c00113e645c47f682ab024e310c6d789f322e20fbc1fdc5df25c90fbe00089f322e23fb407183b79d36016c1db43dd87a62ff21dfcdaf0572310a0c2c18500090ede21a92cc876305a4ace943a84bb09740f443ad875a11ac23492c2875b41cc233906e83df00ac0f7437fa67e4cc4270911c86fb37acbad8913093e35da189cf7f26050c469db82cc860b37940938b1a84cb0d1c13242df82a2114a156c31306190a0e63e8c52849328841f74209858a0eba0f8c5250a31032e108820b019614f20c7c40d000103be5a080ee8137149c6a880230889021eb4e8076804f0efc0138bfe805b2a9c5634027805a045421b873d0bce009c31e86290fa6234cad983d307ae4f1c65886b316820fec1468a470849009e1e9802d004e350c0864027805a021c21b88d3004e10d449a915b060a1a1a043c027005a10d421b873d1032234c0438935012f456ca048686810f10340864027805a10d421b873d0bce144c12482df013607c422e8b1f010e0f5c3ea968d1962168434397b50416338404b94872f7e009c5888139021a0c445de4097886e4f1c090972100c1021e21b809b03e2117416f82490a2614140168115086a1cf42f38283055a1bbcb4b8ec9075a025c0c786c70d8a32c410481b9010d07c616f8789305e0a0a04dc2df005a045421a84370bce07c42ce859f0f26026c31493c7185e60bc03041f185be14140168115086a10dc39e85e711a602540f883d70faa5a342d08c3d040e082c53494ad082507c616f873d055a3b240f8940885bf10d421b873d0bce0efc46982df060a0df474686ef1d921b1c9f5853d040e0844c2185a086fb0b7c21b83bf11a6141401683d70faa5a342d08c3d040e32742b88bfa860b50242e28c9c85bf18f401683bf086a2c7c39e84370d0e2c5c2828b130e02144c0138fb50492185c08680f312d21ad2124c245305e20b2016c02d04922ffa057c971283100b6081837d086a1cf401683f1021900b639e85e705be179c39e8437060a0df4317837f024e033c1db83b107ba1a1c9c68907281250642e480af005a4b845bc80cf0ace156476483d7169100b618c802d223611b488f4319a6ca4022016c4370d0e025414980cf01c601e43fd88050ffa4dec457884508221774b6c89450582011c28c83190059104621a9309267248242728763231a0b0408685f723b50f7616f8687120e5024a0c85c9015e43441e2846d1dee40221e2cfed030643e2057c0cf0a320114057803c85bf0f143c482de876f2e74396842107120ec61e289e486ff0df418283dd02190df60938792860b049c3c994110e7a1f5c3794283886e1cf42f382ad0dde5a5c3ef8425149906ae33887c50d51007e08681ad0582182c00f82910e2e0b7412a8dc90c7a018c1778edf035614640678d42835714241be8d4280c706ac179401f835a0b0431e830507ae007c141806706fe201c5c28cb1019e22243d887a30526018c4f2853316310dfe30581ad05061ec44068064835b0f5c7c6801d06fe049c6588dbb168206b21bfcde502190c161618f8d002636a400e879707ae0c140938cb103590c16161864505bb0f5c2da85eb060a0b0c16e8f8d003a316c1bf830505860f4c36f42dd860a0b0c1e985e90b6e16d412a8a290c6631cc1d783a706ca0b745a1851304aa28a463988d305de) (ReplayFast.packedGroup 6 0x2c41f8817f0306447c669818d08da111c76d80d121a10636067812703d105fe00180e3254a1484b80416f82e650940008293000600dc067812701c601e43ff880510e222bc197841507da07a42904167a12e3e340a5414d86f21ec4bed860f05ad052622184450b6a4d720a3c15104061c4c681411f806e105208dc3d31bf103c62bb86270af903a6013812c810f1c041aa40839e9a1eec650407fa0720acc857407198e244ba02fc1492bc501361d78060807b25ec4f7821a805313bcb1c401183a60002004c003001e002402681e503362ebc085957d03ce10c4b118167194e5a241bb8437025e0044805930b231e4cfc1d18ee2802310c4b4480290022400c21590051eea13649e04011841e09b401a8d2d1086212c42481091006248c01e805b0022599472c9287266e4cc41138df50a46319a008c03504da336c64d975d0022089c291969b20c100f69849305007a4c0a008c011193500a68c69189230e1dd426c8028809b000c0048437209e10c4038805f00d2013403f408193d602ac575404d809a047c0cc8a5f04aa00044aa808105d60c0c70e830481030bcc2f88417010501fe026805f0056066452f807f06062e2c179407fa7da1da4144405f809a047c653812f02a22ebc53896fb03ce078408d807f0a320914ab283d70b421e8c5ca9457256a4adc95892af00be13643ba8d05174e356454a840a80ff386c28187a300024feca2b805e80e3013408f851702a22ebc0a681e1023617f4a7485b30be20b44439405fa56a3f8495992a5116a41b2017c4831c610026001800f086e0134004802f00be01c48ec91b923ba44ec2f6843107360b347d991cd2da2271c4d78cdb0fee1c6c0bc836f070101c602f8437005e01340389167231e462c7cf85ed073617ec8ae83512b5a4dec4898001127e4632038c43100be10dc0268071267e4acc98385ed0c220e6c99884c3250d01c602f85d900e24adc158900a80e310c402f804d0bda18441cd807120063f847eb84c31ff101c62f6804d073610dc017805f059a04bc0384075869a0002038c03500b217ec2ec89c7135e26b472c858b0fee1f14113836f169a30ca02fc437005e10dcabe81e703ca0e92017c2eb117200040f2933f201647749a0858524150026001800f009a1b640178009289a17c41758031025a34fc000957d07a2350a004c437009a059cb11819b2afa054c0a681e7142e002401dd033231a11cc8c4402987ae3422004c04d0336054c085957d03ce00a46538377025e00248ed933d26664ce494490a109b200ec02f8b791bea1c6c390834f06a60ea477682451a0500266538009213611cc997400994e2329c03880092082475c01d803d89b22b52004c04d29c610c453485b5091a1124065803d0f56063438d80091a4e0a6c239909e80e32f24038845f213a147426c8d0080e320c498b402f8006013408f800300d2000c0078437117200bc94391b324de457483087231e4100be21b88b9194e01c48b3802f20d901c621b88b9194e01d4038827b208200be01d802e80eb462c8ec909f26620d4492240718e46041413d913b090a5132017c5e304c2212c4018843021211bc01784312d3a021c03a822700e201fc8ec887f266101feb6881dc80e31b042f18261108604249bd87e923724a9483692af25663fdc12693bf1dae28c4612807f0e3a1c843ac835a80bf178c5298260805f3f847d98fd71f3e29cc801401181d60002007c293000651340b78002800b0204ab496cc8007001421a86b1000236bc00792e3000641e4017829305ea000402f917105d64b948fa801110dd017e14982f511ee211c438832d002303ac7f6400385de4b8c0008005001e36bc017829300224b942e982f507de47d4a7f864900be45c400182cb0cd20a0413f94a30ede602c60b84f7203e1bcc55b8d04805f00bc000405f857e3fb442791c280230bc400092e325320adc6d782d11885003e008800500be19440074063a3460bbc83b405f800236bc000805f1fda03ac178907880bf0fbc57b400f800a000484b82a11b5e310a002c001001e001497186b11b5e00be62182b91fd90016007800507de000485e802f001e1d2402f81c107564b347f6805b25ca003c0028001069e018c6dd821305d6470c83c91f5053e0bdc13a406380be00bc3a4802707a60f440e08fed001e00048b882ab05bd017e007800507de2c6c000402f80c2003c0028f8d00be00740098b4108ea51a41b383ef00c616d42f5802f1751018e030800f000a3e3402f801d00262d0423a946906ce182c1f7811500e2173c0178dbb00c501c6007800507de0ee4a7682f3005f2ed405e401187de350c000400f85264b347f6805b001e004442b880301d1004621c800f0582470c7f692cd000217dc078400fa5ca4b347f6805b052600048b885df001e03ac72c400f85264b948b885df00023fb401a82611092248c421937b000e213412584390c7a185c966805b000a0fbc778907905de47d432485f723860b0c94c802725ce00443b787710eea1dcc00792e105f207b4017807106d2051c36e9224828f1c6c20086e7108217fc48688fd1056164c59897950a2a2a7a038c71b1fda00d414983ed1df20e3cb7d83c4805f1dbc571882d3072051a008c2c325324b9c97282ef23ea192414985df00023fb401a8261108e247442180070c7a)) (q (ReplayFast.packedGroup 6 0x138c810909d2c4641b4157822b1bc2421442284350fda427c69985a280b30164836804b006e030202cc08b002200dc81985e5081e051403382930096098442287ed1092222c1bb80590082427c6999633071a42141a793ac81173dd401b90330096428c020822b02a5019e02c80370022103c081818f00c60bca025c0590022009c84f8f75006e40cc2f280411c4226b484290410096425a02cc00100b224d401b8011081e0fa202cc0372066012c7ba82ab086a042a025c011006e40cc207829327de3644a0088d305fa38e417f403780820044207804b213e175c000805905263dd401b84390d62074c30f9041057e019c836808d04fa03c404597390a1a2db2078c0591eea012c84f80410022103c14980370bae00040e9861f2082023421c86150a160bac493408d9eea012c84f80410022103c02c8293006e175c00086b103a6187c82088d320ee10e4081860d2ca2022c28b85110e1a2a7c1e880f0811701647ba804b213e0104008840f052600dc2eb800103a6187c82082bf20da234c04596632145022e257952106450166000804b213e042c15c8f7480970164820801100963dd46d48015058a01042078001053e41dc5a98c7b054d0166008804b05f6408401390a309d236a4009804102de20cc830834f0d8239da025c0272146012c810906d00223dd400082b527ce054a025c04b0022009c85184e3213a103c65182fe80972214008906d1eea00dc0209041054601647368011004e428c7ba803703e501060bc808d2042022c0898011008205fc0a0804b0f52137c84d417f8226004485184e90096050683681831ee9012e00882c5057e3dd484f800114ee4102020c11300961c6c0bc80111eea060c83683ab069e050485184e9008241840b79041066e427c21a908514f6229c9bd8a41053e0002020c011214613a4025871b02f23dd40c1906d07560d3c0208d112dc105067ba81831c7241b2089c1130281054e21a908482270304008840f1c72234a085c0010d62074c62140c182a605fa025c1791eea042c008840f0182012c089802702ff428c81980112ec24082089d03300223dd484f81532042044c54190a282a7004420780c1ac46234a025c0111eea00dc207804b214605048508153213e05fc81080c121360bfc35f86e50eea588c84e417f802229ec40b88a920c21fb4201904102df0afc0fa415382821d24082414182f23dd4085d06d03064084046d6fb0117004420788d28097094c0088f75006e05e420780270bde427c2eb811320da060c810804b0116054c718909b2cb629c40a881410fee042c83083d7172a0944361982d17361bcc36383cd0a1610e42e3842f16da1224b2882e9211e4104046904882271d040824011a0f200445c59032802341e421b909f002200248104011801e044c13188450fda176430b816f210a00446f5416f886241e2089c0331ee903e6336886681ef1c0411780ab0ac203dc07c82bb017e07ec100872509321cdc279843b022613844988476829f02ac7d040fd81fa3a342838c3c81a3178c1d140b784ce09a413e82e081371e8c27c8bde80f3500c26895a128dd015e081805700f20bc47cf407980f2040c02b80b1016e034404d885d0005026e08180b90162015c03c80d112e60c64293809b07963fea068d00b00d2000c18c97610b4e3e2203cc0570206400c03c80d101c701a400140d1a0161374b24407980ae400c12d81030002015c0938069004e000c8a981d5200e47a462184df029e3e2202bc1030172033c0a8816f00ae27cc081800102e602c40688079004e000c09384350e92206407182ab231a0594b65894481c7509400180e3034e02bc0bf964502ca575c2fa417f81c64624aeb9304815f334cb65911a80f303440b7805713e6040c0b9800311f2069c013942500f210d40bf90d10306334c29380ae81a3015c4f9817301a223e40138003139a177407192c100f2060c21a81a881a3015c3a4816f01a2033c1d740d182de015c4f9956102e6000c09380e328224f7c1208be90726034401394250e9220646578165063a3642068c9f3048205bc02b956128222fa41c983d301a205cc4e68665188d05be0c6805701d20a4c4f981730006038c0b79425086a05fc03c8183035342fcaeb910480f3038c03c8f49100a42fc8c788af14f505be013805793e605cc02b816f05a1015e0b980d1000227ccb818dbf01c6454c7a48103017206a402b97328353033c0c1971080af05cc21c800301a200044f997031b7e038c9dc81a9212e50c48a98a61108e21c417a83290206069c72c80571e92364405c80a306ee5bccbf98bcc83530a548ec4119886a5a72068c103024e0344621880b0232049c0688c4302e6000c081800105560bc4bb590bf02ca46343278027128a4fac8c796450a3629ec8c388a711aa1e7208cc12701a2310c0b98003006e040c05880b903520004ab082ab05e2000c093976b02ca463432780270bba25149f58caf0b4e146c32e9187248e2edc8ae81191c8610520d4c12701a2310c405810281a303440c6c3c70205053e0a78b9281a305cc068816f87ba04b407487412ac2000408180b10172033c71c82f105de3a2c7e781570d0e0b2c1b281d1037e122a068c10301a2009c5c940d18206034431f8b9281a3040c06882f127dd03460b78173284a040c00082930006) (q (ReplayFast.packedGroup 6 0x49c62184a700ad013637085ae803f007c9c0801b009a38e4096404d803e0f4c00d80cf2695007e121801b019e049c00f8245282214445fe810313e638e41e58cfb02ce01a416f82a1103250241508aa700c9007e288801e80871a640de401f80361bcc639401b8036007c02b812727be035489e401b93e6040c00d8043003e013402b8c07019e02e40938afd094e310c56d8073003e15f49404073803e015c0678127009a301c57e89d9094e310c50182b505523e9423181b708663e6a026c057019e049c1ba4043820605cc021804d13ca02c417783e7036d01360b989ca808705cc16889cb0c7e10d400f83f100b1006e021801f00ae033c0938375019e1f4400f805700e60de44ec870d2f92013406a82a501ba2e5c00d874b086a24d40d640738c7e27cc1684043819e0f5c00f8057024e051c2538494803f27cc288824300e6104408180690086433c05895410caa095416880272ac202e4416940f00fe038455282e7003e0f6203fc24300e61044081810700860954aa089dd05a2009c30580b9105a503c19e83d90faa0b743ae810d03a21ee203cd74504c101ce02182432ac2503c84b8be9096d010e2888103019e60841e18073058e010c4ad80b1079614140938057188601a44f2849d00fd010e0938c433042015c0679403009a1e8c3d887110e1a580c03c8105093a040c058804307961b3c1c482828087015c0938c43093a040c03489e500fe128420e8435008501fe0938c4300ae033c5ac844710324b1a026d7c9009901ce0938d050786015c24e82c7036501361b7837302e2048c06940199886311c55f8bbf03b230d200bc017003201342be40198032013628886f280331bcc285899d0e821cec00b8e7b0aea217400c8015171601a401385ed081e1bdc5cd8a4d052e562c2e5804d105e2c2400782d1060d005e00b93b300e5005e0348027002e1bcc28885170e8201fc06080e280e7024c2f6904f00d201ccb5e8d4503de5ff442e8019002a004c013843101961cc439d850b0bfa2674078871b17162f742a484931b62349c8ad87f130525f94188407f90ba006400a80690bda10c4827817900fe005c6a296bd015a032c285899d0a9203c60da89c10e89032e2f68e8d1d9207c2056d04f00d201fc00b809384720f9200bc85d0032005c00a84310bda300c12f851101fa3a347648f45088e032c9118497040e024a03fc07f015a4344235912b03064042071c0e31692049c00484a9153503065038b8b209e15f405680c10e3610c4693846b2779038e5a78b4b1692199409540c1827a4ce4895919521564d240768dd6815b0eb4958404d8fb242ea024c7d907b500b61e986b10c7a0f5c3e98127022a00b46588e85304e279c31d8513174a0132016c2f10fa64f1c02487810fa60f5c35883cf05de18cc016867d0d6500b601680952732111a016ce85024e32c431e8f8d143e19640568cab042218f409386e3021a00b400440ad8c7a3e3409386cd149e1a04004863b15b22b1c1c38ae103460c547a8408dafca05da024c0490c7a02343e98ed30ebe1a046cf84292c62012431e81ea8093049c08a804907ae5a3465883d3015a03049dd91cb1a7a1ebc52340c1824e0f5c65880ad07a601246188027011a0302024c127022a0f5c65880ad00c2012442e945e815b1f4c071877f015a2e92071c127022a517a060d5ff148d02b601394b8811b065cbf293dc811705ac24840878dc2021a03fd02520de060c7bb406380fe3dea02cc21700ad012e18784e914a9010e59186991c5d01068ab8463229100ee6e3971c806f347c67e84a315f500c670a84dd09d24462004c031001200dc01d86b100b200de004803700820bbc071846d240a192402186910062355448d86b10c76364408286e1004e4cea020c001104a4ce40d382ab201100de0718009006225148c640098d62022c0208b41000207b400480370d62103c02582ab00c6447c22b8027221a030429391191dfe3642031c1270879012e2078041006e049c7c485c11f69010600480590d61002601b8031104a049c85f8009081e012c02082f30002018c58d404b806e00c485f8009024e170402540318d620bc4018404b881e41dc1788164806f1ac401b808d0096463402cc0590115023601b82f1231a1ac401380f1268100de04682f105de07b40938cb116825f2c358882500d200dc0308f8d0fde06e42be403780d2000c22b86b1004e02b42ef8b41000204bc50a8543006e1a441bb874901e2482c805931d0c920aac1a680c112360414421851b0a4e1ef439488d5266a24ec26f84c112661d3c3bc40f180d25d8400140ad968204bc50a86b1004e01a48c7800302ca030429380ad230d0306a0c93eb05ca257c2bc40ad89d2009c2c8851b11b21e72046c6b1002211c4045c437000501d68c4933b2ec2446a02cc6b10bca103c00893e908e201642328641277101660258041077a0fa2020c041009700c435840418d6210dc3588435082500c60088041001a00c423880028083010431e8a4a808300040088041015a013c001804b00b211c400640598d062a3cae7404bb052269431e8209224641a495a40418c7a53b201bc6170d610046008804b214500467ba8011006e40cc2f2804100b2212c033c8ad023d016600880372066179403a40419eea1b6402c8691006e40cc020801109d2) (ReplayFast.packedGroup 6 0xf640dd84551c59006603480410092015c020819105e20bbc01b83c90e92009c0898019134a252c0e086611f1a601455382de803320640a9801929fe502481194091f6a34740b2913d01e6144c096403780ae009c020819105e20bbc01b8de503e253fc3a48819279650240328fb5055605946e597a5286d00de1788057008200dc08980a306ee00245a087490c5218cc0bb857d0f4a1a04341899f300a144c0908141180a3ed4553815901e6062cbf980ca80cb310c8b586650006334c0b297612681015e02082f100ae017c034860708c65daa02bc041006e06441788e390d62310c0348daf28ce5c3c274954f187d012601683d3024d010602b806908720124020805703220bc4034803700ce50749b4834f1c72019419c406784f22614130884326f638e403292391f92435491b91a10e0e08344608e3a80cb36442e8946108ae0bf486b9761249d015e0348435009201040138f2f03220bc44c282611096200c4218109006e042c089806500ce1744a3080571e3601dc7e497611fa501deb7e807680cf009c797898504c2212c456884326f61d8c7e4923b043205e43a483ab069e0ce44688f8680cb009c87090d508ae364486b806728c10106178806900820002024c03705e201240328e3922b101960c882f1009242dc7cb91570216044c03282a100fa08d48a484e9019238fc8a2407da2ae02548a6845100010196178804922ae019404a914d1d0a115c8a4406585e20124089803705de45040c890b700fa455c08582352292019403384572299019e82d964480cb45241ff86d91f2e019489a91570bb6192412791510d7e019c41f86031f59019e8a480671f2d01f630b91570c92150c1bb826d1f1a2344c1982bd05ea45141a7885b2dc2225c43e887911b6218443a82db05b24534adb807d1aea1e742939150809301a408982f1032200dc71c804929ea1744a308f2f0566064c13288430212015c032c2851ea613a46b94057950a60cc1a7800108c6435491d97612dc2484a024c1131e5e4ab414c8265108604244da96490c0e435491d88d13066116c909403780d20bc40c88065006e01243a497070e8e1ac402b83d30485015e08583d92d4607a49ee85bd0ec24fac531835f23d613fa024c03700ca01a417882ef021601242f9805707b20e9c1d7802d033a065452b808d06ee07ac3ea81471d0107aeb5191cb0f1607ac52c876128862f746f284fe80af012401b806500d20bc41fc83d300ae090e00c808d80be181c236847a80af044c0e094b9011a0b7a024c03700ca0bc4177810b022601241e982471f1a015c0e0824305bd015e122815300ad091e03494ff134a2064122809684873c7c1228c0280930f641d383af005a472c4fb85cd05ba325a01bc065032201a417882ef0216044c1e783c9006e06740ca8a570a2e0e9c0248243048e0d7c46e850d1fdd091e6018377080e3c7c1ae8f8d0ed653fc6ad81e50d0d090e2898036809301248c88fef099e0d7c12f847b18750126601847b162a4d3497a846300e900de1e483cf00ca064403482f1075e1d24358934b06ee300c23d840718862aa4bcb83711fc5007e00f80488037006c01b4189803e062205bc01f016d090600d825c807b007c01e4239803e488a040c01b010108d600d85a4812f006c04b422b803610b2072c01b01c907e600d81f881b3007c06c42298036378a111c01f068502d600f80b4843f006c11a41c98036072210dc01b0451064600d8190842f006c12c4213803e31da108c01b0765083e00f8d2e8413006c11141fb80360e1a0fac01f154907ce00d8dda83e3006c58741ef803635f20f5c01f16fd07a600f8b8883cb006c94b41e1803635aa0eec01b23d9074e00d89c483a3006c9ba41bf80362c420dbc01b15fd06ce00d8974835b007c99441a9803e4e420cbc01b1611063e00d8cc0831b006c5e2418b80362a720bfc01b166505de00f88bc82e7006c3e14171803637ba0b3c01b22bd054e00d90bc828f006c8ce414580362b820a0c01b0c0904f600d89a8825f006c6a3412d80362eea095c01b29d5049e00d8d688247006c6a1411f803632b208ac01b3021044e00d8cb08217006cb464107803e1d7205ec01b0179040e00d824681fb006c57740f180362ba2074c01b15f5038e00d8aea81c3006c57340dd80362bc206ac01b15e9034e00d8aa0819f006c55f40cb80362aba060c01b158902e600d8ac28163006c56940ad80362bda04dc01b1595024e00d8ab280ff006c568407380362bca032c74100ca0f3c1e487ea80cb006c3a080270db2064403482ef2d1a32c41bb90170de6548401683d30efe1e14b90806529fe10345d282a1148e041462186fb0f62026c3e28727097a250c6478ac918aa228c1374065805a502428980598036108a00cc01b0031015e00d83b4803f045400dc1030172006c02c80e9025a040c00f8057019e049cb1884390e821464213806507ba1cb2032c01f00ae049c067801b00b204b407481032c6210e43a08519084e118489b80652efa1082032c065003e033c5bd406580360164074812d0206028c00f837700ae033c093963108721d0428c842708c22e742109137043e3cd42ae818a80b3006c0678059075e01cc081801b00ca1d241509097029501ce08182ef003e015c09394ff227901661209547003e0162032c01f1882)))) (q (q (ReplayFast.packedGroup 6 0x11409f89490a1a0124030837700820126358843507150106358813f0cc220940228513008211fc0308027009236a4023958d1682291c26888d30a86015c08640498d6210d473e813f00c20114412851300821a0400580510352234c319866108fe15d421f80490169015e10881412de63c5c9a780c080930e9c1a081ac808b0854358404180361ac2017d0772cd2234a00dc63d00921bc421b8061008a006c5a08040803710dc017801a808b10dc017801b0c7a10dc0308629008a015c3d187a502260a3414795dd12fd015e31e843700c24f1c0898f8c809300bca694041808a182c31e81df03ae08dc4398a57150e25fa017c437033601840cc802b02da182c31e93ed02aa289c017828d01be04740e980ee803741dc00d867d0d0243ea00dc8d30d661f7c3e9849a802f010423580411716006c00b8789086210dc02b804908d24d2202bc041002e1e242349010809303b464d8469261901065c5801b209e01a480d8431086e2ee4020908b215e3dec0318e7300f101065c58069086e2ee400b8789209e406c218846703ee010c8438f7728460df200dc0170f1201a400d903508ce40e200dc46b002e1e2423491948033487c000400b800e07b401b9565000e00dc87286b10c7a002c00c83cd00120f5c020817f028a3c6419081e5003608a424080f08083001c01b86b10c7a002c1e682ef168200640f681e729fe0ef40d180690c7a009c1af8140806f00640058127000e00dc1eb80411aba144c3d2801900920bbcbb1830c80930064091800a80831d1c01bc00b006e00640914037800e078c01b81ed0fb602cc05d82ef03ce53fc89e863f00d21a1c21c8c150ca6084c63d4037800e0bbc00c800b03da078c01b82c30b42048ca7f84b900d2025a01bc00707ae1bcc00380b305de006400581db03da048ca7f816700d22f6c343940914d231ec2de8b9704fa13e4020401987a2001a005c00700d207b44c04007806e043400c882500d200dc00c829303220bc402b800724721c2ca318e391311001e17a82ef29fe0bc400c803703220a4c05180490b2a2614752914923ce3f2486a923704c21924421800705b6002c044808512ce095c0c0817b02ce20f202bc2f10032042c089805705963b64706405780ae4ecc0338057006e00640c882f105de044c16582930e1601941498377069e0e441cb833907b208243b58beb08c619946778bef049202b2033c05705e200dc00c80a3059609b469180e90956348c64c8bf301d20314338830104420faa02bc2f10032044c165805700cb4fe4148405785e2006401b819107a60a4c1a783970732055c02b833900921c2a02bc789130101262318000806f00dc1e9802d02260bbc1788191003201a4024812307a653fc165806705963f3c140980a80930f4c1498027058618fc31c862f020e012409194ff111e12e41868c7b06d61a2c3d896a307521b5c2a181790a2644f47da80af02ca046410e40498586009c1e9829302460f3c9f9859129fe223c63d8fb5009203cc6e893b9219a06fa024c165000600c46c8403785e200640248037073e3c4c03482ef08724fe4328892729fe141427b913d0de615f460181c480930064178819100d200dc1e4804900ae009c1cf8f130a0a300c0cb857d00e9015e1cf8f130a0a065c0014049873e0e7428c8391073e3c4c1ce80a306ee09142a18105199a0744024805717de0ff45f940578392015c5b98b7d0c263b0c5c0405782725fcc07f81611a2501265bc8d0519b234245f38227040900de00c82f105de00dc1ec8049058618fc31c970500ae35e41b5404985965c14288827d00ad01065d08dbd281100de02480690032064417882ef02160f6401b92c500ee2094165810b022601041cb806529fe048a03bc76b004e18f4161807709aa0d7c0c740778b6e4be409140378afa0f641e08037002a01a4177810b022601dc03e812329fe31ec02c407d9c5a0d7422a94ff00c901de4128018809314340244065a27a025c34385c528320d243b5404980d2006417882ef0216044c1ec804900ca2094020c2c30082048c033d4ff0502305c21c406591360b2c3a483d90752048c38b8d8124c253fc14e87af1c160162024c04911360b2c28383a91b020cfc09186390d15012616186b10a0e01061ac8122806f01a400c819105e20bbc0858113017a023c048804107920124033807700ca0b0c04680372fca01f2046c5071f9d01f61e4812280ef02f40818a5702ea0ea451580bd012a0b0c358857d04363382033c0bd0122023c52e4049817a02440478a5d00820f2405e808f00320bc417780490206295c6da83630616226c091404980820f2405e808f00320bbc024806586162094091404980820f2405e809500320bc4161804907324bac02bc0a10245012600c82c300d20bbc089975f29fe1a241484041817a006402083d907ee0e741c88db514ad010600c9001017a0104379806903220d1c00c9001011e0a4c17880a30b220984423887107b20fb41fb839d0722295c62481591e26015c032891500921ec43d68dc080cb019c0e4806480cf024c18f8bd280cb0194078820501d1019618f8c89040a326202bc591068e0a4c051832f06560f8c0628bef00ca072402b40658ad615842828db680af20e40d28cde8093223c3a882c30be5010605e809505e201a46e88164806f) (q (ReplayFast.packedGroup 6 0x33a4071802116ea011c6778055094a016467687cb2e160fd447e843b10d22314b53841900ce5c946798077020a017466386251c3601d426284c7079a0d2c634407780ae01fa033c05508fa011c03c405980ae1414674405780ae0f5c679805919d60f3466b875507be011c67787bf00422dd40b080550cde01dc25880670e7e13ca033c06700ad01de0238cef07ae33cc3df856f036a015433780e30a7610ec0b488c90f3e019e380880080af0164675802116ea038c0238cef00aa19bc25280c719da1f2c1fa970b0876240447e89032e4a239c462881319e65a9c33a841b00ae12c427888cb132a335a02bcc3700aa011c67780e319da2dd40b08227094a11f45008a0502ba12fc2798105198e1c1402b81230106196c10f405980aa11f4023851b00f101560238cef01c612ac67280550a22011c67780e319da077402c8c8b024619c451a89fb13d501660338be501be1a340ee8ced008e33bca1683d719ae33cc3aa805880cf011c6778067008e33bc0718cf303b201ea02ac077008e339402a912328ae512c03e4075808e33bc04280e280ab01d4082804700aa01f6091800080ab038c0108be50442011c67787c50d1a144c6768acd120223fc48188e7282622fc409807d186e049c05580f70832015203ec02117ca05e40238cef01c6512c66384bf2aaa106453a843b0156158423c84770cc62e64ab597eb034a335a03bcce5008e01dc282800119d2049c091944b2b1a24d4663826d083252f203bcce5020a33b4040802117ca0224ac68ce704da00845f28ced1e6a2404441807d04fa01dc663407d83ba33b40238cef01c630dc093861b00f902260238cef01c628d4645408199ca04140238cef01c62dd41b0970d186e240c40989290112331ca258c8b0476290c0404089869e0ea444340859916048cc12407d964a5d9c3cd872a8043144c010404780fa011a03fc50b19d101f63ef807d16ea038c41290e5278e30dc89183af009a52da03ec513008f33b4023800880f755ac66b407981c633bc6758ce5121e231c499807913e233ca03cc0e319d633bc672890f118e504c1eb8be5044202ac2aa952280ef57bc03ac50d19d10086676804703ba145c286810519d2339c3e387010b36240449e802106ee5ee4031c3d719e500866768517020a1f1c0ee80470b3623fc4998901127a239c2868ce90e02339c0158233140228142ac819f302e056466384f309ea008425884b519d64dac67997b930721df4031948f0cca199c32f8e1e808f038c25184ad008d019e67687cb01c60f3c0808cd680ab12b438095170402015201fc019020900ee2b1943b11fe24cca0988fd111a242425687c107be1decac381a52a561d54a0b80a50ef21b040ad803f00761fca023ccef0082339201dc0c30009007e09c949c80330f4c02380670c7e007c09483d70d6218fc28b803b02a2000410d801880cf01140008047a1ca065a00fc02707a6007c3a082d11406011c37586ed07ae1dfc2e3809f07aa145c554814d0405007e5c5801e808f0f5c28b8150803f1bb402382f104d6007c3c486eb0e62262c0c483d50e82601ca05845c808f1cc43c48047009e062400a898b2b16117200fc6eb0dda267c0e5801e80cb4d0c06a40638526178202cc4a7039900f619286a4806f1ef40fe40238056083a006c517021a0ddc2898233005605e42868059074e01340b58437086a24d401180090016234c83b854301ae00f400696690a4e25ba006c543004e0ddc7c2934f03c20aac69a8037001900f60b98f0f2de60e8201bc46b196d008e02683a707ae009c3f2881913ee47ac011946f006e17acb2783cd14b2036201bcf850b2220dc69a803d0556014c12b4023804600dc7994059821a0f5c289802b058a0b0c31e8195086e10d441b80630246563425c81f5053a01ec2ba805880c7048c11980db0079015e13e8c57073202da02ac4ad1d2e28ea028c11f04550066b87801921bd01360288c2700ae0154028804d060a0f4c623405780a23c0c6fd405580a20c141e48c34809b014402a831f188601340e082210386011408287bd0636069c0c6857f0dc20502026c1a50eaa0144022810516a6013461d4055819e0146022830507a20f4c1e48105054e015418b80f101d2024c02880d280ab0c141538045020a0f241e983d117a6322464c8b6500a31d540d2813d009b1ef4026404982a204b407f4045a1ca054c0288049008a0f2404e87490e8229ac77c8377177e30d40678c3316a6057c5548186809343940938517009243941e8809d15520544b878c4280a30f440224049a1ca0124ac6804507a20f4c1e4809d105a0ab4b4a82d325a901268728127009253b4009883329e2513496590e507a20f4c77c83c9013a20b47328331083e4fcc5a980e5269e01fc05c80cb0e86026a024d0e5008a0f441e983c9013a20b402482d3028e4b52024c045105a02741e483d307a24394a7f82f32d2a028c61a8c47177e277c6204045a1ca049a01fc3e3018a20ea00dc6b1086e018431e86290a1a0114024828f003a0a2c013801b00aa00fc21a804116820b242818051098a0b8c05a405188962792024c4370a0a009c21a801b0a16010400481e51b9e268c4f24045886e018428284350a1a18cc314863d0a16010400480452762386cbd8867d0d661f840fd404580120a2c4d281f88083) (ReplayFast.packedGroup 6 0x8b402087cd07e6228401083d717da28842b38d02805300a40064031816e09f4163402f87a6347a013c00100430084082851100390086255802701ba007400180e90cca1c6c28980fd01a61594c1c80990042167403995bb0091009e282801c802f238c477817c80270244006400f8cca0032004cb7302722f8a001c5110026144c0018009171601a400b8431086e014428283d7079e003c082804f00c6019c0198055034a1d6c259856703fd003e0a884ab008604b47c890c5221201c406895d680130f5c28981510026003c2848027021600d41eb85110026144c0a88003001e142401383d30016002458c40278a0a00ba007c7890006144c288824511a600240058c8480070f5c2898151002614443ea800f0006009c01886352a4200443c485a106da081c2b893ea804f003c02380270f12234a013c02707ae042c22c814a808f003c1eb851302a2004c2848015021600d628284ce802b012c001400f8a2201440078505137d003e034801107ae144c0a88b8b203610dc21880130ede003c2f68b3906fe0c4c00a803515123e2201ac40100b6011c6f68035108610140538966802b100458e933320064cd436d8034801f01a400883d70a2605445c5901b081e003c21b843100261dbca71801516720dfc189811701a2100402d804708be37b401a8843109621144b387e910061fb405384050da1011e88f93411b124cca00ad4e3002a14440288069002210dc2188b8b0a2654844a384490f121f541eb8245163e011c0448fcf088101463ea856d0a1216844a385ed021e081c11c401380a202341eb809b00220f4c07e80ab17f20c9c009409b811a12ac07e40518a260f5c034851105e2023400583d300a230e425588f91c5100be46990770b3e026c0178a5b0b8a4b7204dce0f0c6a000c2358f6e81331bccc1c934c812f0bac1564095873e0b3a009c0130c1100b601680368107020c07f80368013002412040918012184a047c00901c902360048d048117002462140898012088a042c009038d020e0048ddc8103002445840258012009203fc009042d01f6004855080cb0024032407b801206da03cc009031d01de004817080eb00246e3406b8012049a033c00917dd018e0048cde80c3002464a405f801202b202ac00916f9013e0048d0e8083002468d40378012348a019c0091a2d004e0068013006500d612585f90ba637b42c78f15108500ce21b80690066174c5c58431205a1d9400090531ed2306c021837c806710dc0de8000805b0c9c07440298012347c3328d1a80470024091401d8012065a009c46b000100367e8801304e60032009cb8b001b0034034800d22ae00d4009805f24ce10c400086412482350424e8f3e801b1824009805f001a3c2c0f782d1034e498a009c00d0026455c00e9239004e18249358f0b03de48a493182af284d0076b25800c80270034c308272801b004c006800b0c11004e5c59157086e017c13c926721c23f4401982631086212c42280010fd2200c3f68e7104ed00367e89229001a004c15d9267086e09ca009c00d245209cc009843724cd004e02790e11fa2060c019843124825994402891902c62174935400da1c23f44914818322ae004c93382790c02375c710966100d649040e184311fa248e4304810b0019004e7e890e10306009c93595fd00b610d4920400d909622b442187e921c2258494d84df24ba116461e8029248100260048013027e41da004c04100124e3400982f2801320940048149271a00740b7876b0266008c0e086b1001a21441ec83650fa62832011c825003a04cc00480230f4e1abc3ec83ae8047209400e813300124e346dd8851035e60dc1b283af0fc22e5a00ec02d002a562c4a58825001200b400a8447053a008c00e8bc1075d00b641294ed0d61008e04c8115131e111a00ec009104a0524a26938d2a06013452e852f00262912004c6b1001210dc412806113763ef2004c825027e01840998ec5027e2094030813312964e3409f801d104a018409980230c7607ec0044023904a1e9c35787d922461abc3ec8ed30f4e391c412850d0046022c22740238afa3fbc1ec401d827e004cbce401b818603ea009c00b21ca01a40308023104a5f2c5a0801b0fbe06e45d28013003a02f40f995648047209401b828700d20184a3c8055004600b40898289051a08fc2de857d008210a202ac825011608cc56080cc806f1a0caee8063005604aa011c825009a1a0caee803700aa02ec011405580aa006c412982700990156412804d0d065774095882500c60132011c023197100de02a8825009a1a0caee812b104a013401b8063951e0bbca814037806e08ac079800880ab209402686832bba02ec01198270037006c28c4047829e047a01bc0371fba01a45b540379fce118c7f040218f7a1c0465a8037034260ac47186931271001e0108be519ce001c676855d008e33bc02a866f01c6129411080c70f96121c20c83b1015600440a586171d0a1a8c22b8002800f339c02a80e3008e33bc2528511000e33cc02cc6f3307219949a0400799ce038c0108be500aa11f40238cef094a031c03c80ab0ace15b41e7851319ae2dd4b56815101ea0f7c0d29025030a001c09240578de660e49e7402199ce018c071804719de0154252802116ea031c02b8675102a24b4192866f0f7e1994353405780ae))) (q (ReplayFast.packedGroup 6 0xf4c601401b8052001c548801c801b006c00f800500ee01f4006401f803e007401080292b02001c193939306ee00c200fc01f004a335400dc3d30052006c00e4025803e00740128be107a200fa012c02b00520074a1d801f13f223fc499941311fa0bd411787cb0042613c00383c91df233140828755004a54ac3bd941727ca00e2015c029003a50ec00f89f91212228c47f8933282623f417a822f0f9600845b8802b020a073c00383c9198a1d5447083d117c20094a95877b282e00e637f86fd10cd00ae014801d2876007c015803917c226cc01fc007064e00f6007801c807300a400e943b003e27e44fa88ff282608bcc27800707923314a4e8131007500ae48488a31206204c014822f003a0084619832500562dc40378675068a51fc05f800719920f241e8868d198a4e2c75b8be0805700746198903125200a428b81050cca00f200fc029003a006c00f83d3000a342200fc01f07a2007401c802b177d00e600f83c90052007417a80050042008c61a802b864a003a011d43b11fe24cca0988fd111a08bc3e587552a561deca4e94172b0e4f94a2880a902225b3419a886510c6207c49181430dce006600c9768803f00a400e943b11fe24cca098901110623f41178005003e00ac01c8022807750ec47f9413045e00ec09b949c8073007401080290e065da44c883d1003a008438d83c926c60bd40148b35004a0f4c5904025911a1f2c012402b879200a400e943b11fe24cca0988fd05ea08bc1e883d304e20414381888d000a00a400e87cb004234245078be719b20096a9587552b0e1dec4ca941711c2514436080f88047023c082401f800a023c1368029003a50ec47e82f5000a008408287030032007c1ce8097058d007eac683c9005200743e58b7316ee19bc4ca83d31701006638183e1287623fc4998901127a220c41388fd0f960e0c1ab8df72f1a1324bac86c102221864a6a8855124621ec374833b06121dea004d587293a0444a9580390075001600283d7003e03a400c8029003a008400480070462613447f8933079a2eac078401f803200a400e8009003754cc0034005803200a400e8009000e0014a9980928013001400e802907a2024c1e48be300123be41e9810517e65fecacb4009803a00141e8801b020a0f4c5f98009008a003a004c3d1000a00245e983c917c6006c08283d317e61d54014801d0126576c1cf820b2b2a1b6431f89ff2b9e0b4200dc029000a0f4459f801d012600245e98361177e56045f0805d07a62fca00cc559005100260148559003a0bd40108029001200740108019020a00a4bb2890312520e1447e8869000a0f440498bbf063e00d41bb83d314362fca00cc00500320f440494019803a19c401487cb004208bca1d831f0df223f47a788690c2e257413683d1012a2efa002c0050052007451a801b005215740128105000a0064112801d0042613447f9413038603c4a4e8ef90259006e014855d000a0f2400cc2f5005200740108009800e008ca9740058052089400e80210aba613448488a3003200144528006800b006401281050052089400e80210aba6134481881311fa22343e583d307923be40048395073e011400697c70052089400e802117022dcc0698991131a2dc45a981a507761aac4ef801b066602a4002400983860094082802b1df205441e483d30fba00640148225003a00842ae984d11fe24cca0988fd111a4fec101820b027204d409d8009003e26444c681a50eaa0eec35589df116e0b54a28833105a600143db86d91cca4e2c029883313fd00ae1e9804119310066012810500323be400c802b004a00fa015c02b038600a4112801d00421574c2688ff282615f4055804317020f24ae381a519c5010e33293388057070c00e83d3079203a433281b28033009408280290aba001c0238043003200aa023c01d005254cc0584043800e00a400e855d2a6600940828043003203a2021c0070052089400e80210aba613448488a311fe24cc3b78a25175601ac0788025020a3bd4070850f01d200a4112801d00421574c2688fd11de240447381c301ba542c25f840900e500ae0038029044a0074010855d309a242445195330386001c1bb80e9025e28941ec802b00d5007e671801f1701010600e8021005208942ae984d0162009408288ff2826613c0208006803701b400d404183863be41e48f09293a322201ac6711652559c4ae40258052089400e80210aba613448488a3004a001c5c88025000e00a438d855d201a00d403590ee806b009400380290e36089400e80210aba613448488a3006a008ca8a403586ee001c01a80310c8500d600e8a91005100961e98025000e00a400e8965152203a2012c1c30afa00a438d855d003a00943328098804b0074010802901d202ac1e4955f19c5007600e8029004a001c1e9803700be0f241e880631446019a012c05f00521f3c012803707ae019c1e7810100c5009601a802500cd00d61f6804100d6008c01a805f00525bbc5118377010a018c015c07f2ad900961f68035004a0154014802b0466157cb788377302e0212020d53b005100d6012851700a9009601487cf00be08bc2cd88e51212022cb7788a302f21f3c1f6805f06ee01d4012826f00c100be0a88082805300a4017802907a22fb402080d503b20f2466e402980ca00a4032800701aa) (q (ReplayFast.packedGroup 4 0xcc3a984b303421ddc00b846311be13aa006c009000a144c0068055004206c2006c00d000a14440828505001208b41f69117001e0c9c03c8087009d003e0028511020a141428983ed004e0202006c0050a2204142828513000600b45c08d13146e3422004c0050a22001402f8021000603a402c80fc800b002400280fc8013006c1e9801d001a00a41e88009146a2fca006c009001a0f4c64c4009803a0034004804d001d00260068029003a1f2c0108009020a3be41e883c90026275c4ed8b6517a632242b181a5007604c44bb4013801204141cf83d1005200743e58021003e0c7c338886b125a2574ab386a880130074010800907a208f41ce8c4507921e8c00980190ce2007c435892d12ba559c0d5401f803a00a4482801f287500660068029000a00743e5802117a632242b18023034a321c25d897680270034014822f000a0074010831f17a632242b188110eaa008c0d289df11fa321c073899280130034014822f003a00841e880132e1a23f447f888d282600f418f89d713b62f4c2b183c900123222009c01307a21dbc006801d00522d9403d941f287623f4434803480271dbc0068391003201ec0094019803a0084014970d120624a4012855f00310096521801c80330034002801d004200a400c8c86801b003408d801a803f) (ReplayFast.packedGroup 2 0xa003400385110012000c12286f3001e00044169623001600440758013002a10dc02b81d5006d004e004800f000a0034003882d0016004405583d117cd003e002800d000e14440018021006e0234c1c82450a8604143f185050a26013c01787012b76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37900 : (runProg 6 (evenMask 217) (s37900,get4 s37900 0) p37900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R (R Z6861 u68 68) u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R (R Z4377 u26 26) u90 90),Z7465,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5146,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z6038,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,(R Z6999 u118 118),(R u1 Z200 1)⟩,⟨Z950,Z4676,Z7609,Z950⟩,⟨Z1983,Z5310,Z1983,Z1983⟩,⟨(R u127 Z2840 127),(R Z6239 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3760,(R Z7135 u118 118),(R (R Z401 u68 68) u104 104)⟩,⟨Z1154,Z4836,(R Z7774 u118 118),Z1154⟩,⟨Z2229,(R (R (R Z5567 u26 26) u90 90) u106 106),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z6563 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,Z4034,Z7268,Z576⟩,⟨Z1403,(R (R Z4978 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5832,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3213 94),(R (R Z6734 u68 68) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3420,(R Z6894 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R (R Z4412 u26 26) u90 90),(R (R Z7505 u88 88) u104 104),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z5187,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),Z6088,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z244,Z3618,(R (R Z7020 u104 104) u118 118),Z244⟩,⟨Z977,(R (R Z4737 u26 26) u90 90),(R Z7650 u118 118),Z977⟩,⟨Z2038,Z5456,Z2038,Z2038⟩,⟨Z2878,(R Z6350 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z441 65),Z3820,(R Z7157 u104 104),(R u65 Z441 65)⟩,⟨Z1199,(R Z4888 u106 106),Z7805,Z1199⟩,⟨Z2316,(R (R Z5584 u26 26) u90 90),Z2316,Z2316⟩,⟨Z3082,Z6616,Z3082,Z3082⟩⟩,⟨⟨Z618,Z4104,(R Z7310 u88 88),Z618⟩,⟨Z1439,Z5034,Z1439,Z1439⟩,⟨(R Z2504 u104 104),Z5854,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),(R Z6760 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z6925 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z792 79),Z4472,(R (R Z7537 u88 88) u118 118),(R u79 Z792 79)⟩,⟨Z1912,(R (R Z5231 u26 26) u90 90),Z1912,Z1912⟩,⟨Z2695,Z6138,Z2695,Z2695⟩⟩,⟨⟨(R u15 Z302 15),Z3675,Z7047,(R u15 Z302 15)⟩,⟨Z1000,Z4771,Z7682,Z1000⟩,⟨Z2108,Z5506,Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z6398 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3863,(R Z7188 u88 88),(R Z482 u26 26)⟩,⟨Z1277,Z4908,(R (R Z7832 u104 104) u118 118),Z1277⟩,⟨Z2347,Z5650,Z2347,Z2347⟩,⟨(R u108 Z3113 108),Z6658,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z669,Z4174,Z7354,Z669⟩,⟨(R u94 Z1479 94),Z5060,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2532 113),Z5923,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),(R Z6785 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R Z6964 u104 104),(R u65 Z127 65)⟩,⟨(R Z887 u22 22),Z4552,(R Z7561 u88 88),(R Z887 u22 22)⟩,⟨(R u38 Z1935 38),Z5286,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2764,Z6186,Z2764,Z2764⟩⟩,⟨⟨Z349,Z3708,(R (R Z7093 u88 88) u118 118),Z349⟩,⟨(R u86 Z1052 86),Z4810,(R Z7750 u104 104),(R u86 Z1052 86)⟩,⟨Z2146,(R (R Z5530 u26 26) u90 90),Z2146,Z2146⟩,⟨Z2977,Z6478,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z519 15),Z3886,Z7226,(R u15 Z519 15)⟩,⟨Z1371,Z4935,Z1371,Z1371⟩,⟨(R u38 Z2363 38),Z5745,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3153 127),(R Z6711 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4324,(R Z7393 u118 118),(R u94 Z709 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5102 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5994 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),(R (R Z6822 u68 68) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R (R (R Z6867 u68 68) u104 104) u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z743 79),(R (R Z4390 u26 26) u90 90),(R (R Z7472 u104 104) u118 118),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5169,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6054,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3582,Z7006,(R u1 Z211 1)⟩,⟨Z964,Z4696,(R (R Z7616 u104 104) u118 118),Z964⟩,⟨Z2015,(R (R Z5419 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z6255,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3764,(R Z7143 u118 118),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1174,Z4855,(R (R Z7780 u104 104) u118 118),Z1174⟩,⟨(R u108 Z2275 108),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4048,(R Z7274 u104 104),(R Z587 u44 44)⟩,⟨Z1413,Z4988,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3222 94),(R (R Z6741 u68 68) u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,(R Z6899 u118 118),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R (R Z4420 u26 26) u90 90),(R (R Z7510 u88 88) u118 118),(R u15 Z764 15)⟩,⟨(R u100 Z1797 100),Z5209,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2679 100),(R Z6095 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z258,Z3633,Z7031,Z258⟩,⟨Z981,Z4747,(R Z7660 u104 104),Z981⟩,⟨(R u38 Z2045 38),Z5461,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2884,(R Z6363 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z450 65),Z3829,Z7167,(R u65 Z450 65)⟩,⟨(R Z1203 u22 22),Z4892,Z7814,(R Z1203 u22 22)⟩,⟨Z2327,(R Z5601 u106 106),Z2327,Z2327⟩,⟨(R Z3095 u44 44),(R Z6623 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),Z4116,(R Z7317 u88 88),(R u15 Z630 15)⟩,⟨(R Z1443 u90 90),Z5042,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2514 49),Z5859,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R Z6939 u104 104),(R u65 Z68 65)⟩,⟨Z811,Z4496,(R Z7542 u88 88),Z811⟩,⟨(R Z1922 u102 102),Z5236,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),Z6146,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3684,(R Z7054 u88 88),(R u15 Z315 15)⟩,⟨(R Z1018 u88 88),(R Z4777 u106 106),Z7686,(R Z1018 u88 88)⟩,⟨Z2125,(R (R Z5513 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u113 Z2946 113),Z6418,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z486,Z3873,(R Z7205 u88 88),Z486⟩,⟨(R Z1285 u90 90),Z4917,(R Z7849 u118 118),(R Z1285 u90 90)⟩,⟨Z2351,Z5726,Z2351,Z2351⟩,⟨(R u108 Z3117 108),Z6670,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z689,(R (R Z4200 u26 26) u90 90),(R Z7360 u118 118),Z689⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5067,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2536 113),(R Z5958 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R (R Z6796 u68 68) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3536,Z6972,(R Z139 u68 68)⟩,⟨(R u86 Z903 86),Z4634,(R Z7565 u88 88),(R u86 Z903 86)⟩,⟨(R u38 Z1939 38),(R Z5292 u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2775 u22 22),Z6199,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z359,Z3721,Z7109,Z359⟩,⟨Z1075,(R (R Z4814 u26 26) u90 90),Z7755,Z1075⟩,⟨Z2156,(R (R Z5536 u26 26) u90 90),Z2156,Z2156⟩,⟨(R Z2990 u26 26),Z6534,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),Z3984,Z7234,(R u79 Z543 79)⟩,⟨Z1382,Z4955,Z1382,Z1382⟩,⟨Z2367,Z5750,Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R (R Z6717 u68 68) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,Z4348,(R (R Z7404 u88 88) u104 104),Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5109 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6003 u68 68) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R Z6828 u68 68),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R (R Z6879 u68 68) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4396 u26 26) u90 90) u106 106),(R Z7489 u88 88),(R u79 Z748 79)⟩,⟨(R u38 Z1729 38),(R Z5175 u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2634 113),Z6067,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3593,Z7010,(R u65 Z225 65)⟩,⟨Z969,Z4712,Z7631,Z969⟩,⟨(R Z2024 u104 104),(R (R Z5425 u26 26) u90 90),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2859,Z6290,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3774,Z7148,(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),(R Z4876 u106 106),Z7795,(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5575 u26 26) u90 90),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3057 127),(R Z6594 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z594,(R (R Z4067 u26 26) u90 90),Z7282,Z594⟩,⟨Z1425,Z5006,Z1425,Z1425⟩,⟨Z2454,(R Z5842 u106 106),Z2454,Z2454⟩,⟨(R u63 Z3234 63),(R (R Z6746 u68 68) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,Z6908,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4444 u106 106),(R (R Z7524 u88 88) u104 104),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5219,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2684,Z6102,Z2684,Z2684⟩⟩,⟨⟨(R u86 Z276 86),Z3642,Z7035,(R u86 Z276 86)⟩,⟨Z985,Z4753,(R Z7669 u104 104),Z985⟩,⟨Z2083,Z5486,Z2083,Z2083⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6378 u88 88),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z460,Z3843,Z7171,Z460⟩,⟨Z1235,Z4898,(R Z7820 u104 104),Z1235⟩,⟨Z2331,Z5628,Z2331,Z2331⟩,⟨(R u108 Z3100 108),(R Z6631 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4136 u26 26) u90 90),Z7324,(R u79 Z646 79)⟩,⟨Z1447,Z5048,Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z5865,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R Z6771 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3500,(R Z6949 u88 88),(R Z87 u68 68)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4524,(R (R Z7546 u88 88) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1927 38),Z5254,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2739 113),Z6159,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3694,Z7067,(R u79 Z331 79)⟩,⟨(R (R Z1022 u68 68) u88 88),Z4783,Z7740,(R (R Z1022 u68 68) u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z5518 u26 26) u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2955 113),Z6434,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3878,(R Z7209 u88 88),(R (R Z508 u90 90) u106 106)⟩,⟨Z1343,Z4922,Z1343,Z1343⟩,⟨Z2355,(R Z5732 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3126 63),(R Z6695 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4242,(R Z7370 u104 104),(R Z695 u30 30)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5072,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2541,(R Z5966 u68 68),Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z162,Z3547,Z6979,Z162⟩,⟨Z934,Z4648,(R Z7590 u104 104),Z934⟩,⟨(R u38 Z1943 38),Z5299,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2815 63),Z6210,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z370,Z3735,Z7115,Z370⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R Z4820 u26 26) u90 90),Z7763,(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2203,(R (R Z5540 u26 26) u90 90),Z2203,Z2203⟩,⟨(R Z3013 u90 90),(R Z6541 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z3996 u26 26) u90 90),(R Z7250 u104 104),(R u79 Z555 79)⟩,⟨Z1390,(R (R Z4966 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2384,(R Z5819 u106 106),Z2384,Z2384⟩,⟨Z3182,(R Z6722 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z726 15),Z4360,Z7433,(R u15 Z726 15)⟩,⟨(R Z1629 u30 30),(R (R Z5113 u26 26) u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2577 113),(R (R Z6022 u68 68) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3324,(R Z6844 u68 68),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R (R Z6883 u68 68) u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),(R (R Z4404 u26 26) u90 90),(R Z7500 u88 88),(R u79 Z754 79)⟩,⟨Z1765,Z5181,Z1765,Z1765⟩,⟨Z2658,(R Z6076 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z7015,(R u65 Z233 65)⟩,⟨Z973,Z4724,(R Z7645 u104 104),Z973⟩,⟨Z2029,(R (R Z5430 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2871,Z6318,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z426 1),Z3800,(R Z7152 u104 104),(R u1 Z426 1)⟩,⟨Z1189,(R Z4883 u106 106),(R Z7800 u104 104),Z1189⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5579 u26 26) u90 90),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3068,(R Z6603 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z604 108),Z4080,(R Z7292 u118 118),(R u108 Z604 108)⟩,⟨Z1429,Z5010,Z1429,Z1429⟩,⟨Z2478,(R Z5848 u106 106),Z2478,Z2478⟩,⟨(R u63 Z3239 63),(R Z6752 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R Z6915 u118 118),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4456,(R (R Z7529 u88 88) u118 118),(R u79 Z788 79)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R Z5227 u26 26) u90 90),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R u100 Z2689 100),Z6118,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u86 Z287 86),Z3649,Z7041,(R u86 Z287 86)⟩,⟨Z989,Z4764,Z7674,Z989⟩,⟨Z2099,(R Z5492 u106 106),Z2099,Z2099⟩,⟨Z2912,(R Z6390 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z472,Z3858,Z7178,Z472⟩,⟨(R Z1259 u26 26),Z4902,(R (R Z7828 u104 104) u118 118),(R Z1259 u26 26)⟩,⟨Z2342,Z5639,Z2342,Z2342⟩,⟨Z3108,(R Z6643 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z657 79),Z4160,(R Z7336 u104 104),(R u79 Z657 79)⟩,⟨(R Z1469 u30 30),Z5053,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2528 113),Z5872,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R (R Z6777 u68 68) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R Z6953 u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4536,(R (R Z7551 u88 88) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1931 38),Z5265,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2750 u118 118),Z6170,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3703,(R (R Z7088 u88 88) u104 104),(R u79 Z341 79)⟩,⟨(R Z1045 u22 22),Z4805,Z7745,(R Z1045 u22 22)⟩,⟨Z2142,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2142,Z2142⟩,⟨Z2965,Z6454,Z2965,Z2965⟩⟩,⟨⟨Z512,Z3882,(R Z7214 u88 88),Z512⟩,⟨Z1366,Z4929,Z1366,Z1366⟩,⟨(R u38 Z2359 38),(R Z5737 u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3139 63),(R Z6703 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4314 u26 26) u90 90),(R Z7380 u104 104),(R u94 Z703 94)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5096,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2545 49),(R Z5978 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R (R Z6816 u68 68) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3557,(R Z6994 u104 104),(R Z166 u36 36)⟩,⟨Z940,(R Z4658 u106 106),(R Z7598 u104 104),Z940⟩,⟨(R u38 Z1948 38),Z5306,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2826 63),(R Z6227 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z377,Z3741,(R Z7130 u104 104),Z377⟩,⟨Z1133,(R (R Z4824 u26 26) u90 90),Z7767,Z1133⟩,⟨(R u108 Z2218 108),(R (R Z5563 u26 26) u90 90),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6554,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z565,Z4018,(R Z7255 u118 118),Z565⟩,⟨Z1399,(R (R (R Z4972 u26 26) u90 90) u106 106),Z1399,Z1399⟩,⟨(R Z2398 u102 102),Z5825,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3200 u30 30),(R Z6728 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4371 u26 26) u90 90),Z7453,(R u15 Z731 15)⟩,⟨(R u94 Z1645 94),(R Z5141 u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2597 49),Z6030,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3341,(R (R Z6849 u68 68) u104 104),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R (R Z6863 u68 68) u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R (R Z4378 u26 26) u90 90),(R Z7466 u118 118),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5147,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6042,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3575,Z7000,(R u1 Z201 1)⟩,⟨Z951,Z4680,(R Z7612 u104 104),Z951⟩,⟨Z1989,Z5311,Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z6242,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3761,Z7136,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1167,Z4851,(R Z7776 u104 104),Z1167⟩,⟨Z2241,(R (R (R Z5568 u26 26) u90 90) u106 106),Z2241,Z2241⟩,⟨(R u63 Z3025 63),Z6566,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,Z4036,Z7269,Z579⟩,⟨Z1404,Z4980,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5833,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3215,(R Z6736 u68 68),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3432,Z6895,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R (R Z4414 u26 26) u90 90),(R Z7506 u88 88),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),Z5189,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),Z6090,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z247,Z3619,(R Z7021 u104 104),Z247⟩,⟨Z978,Z4738,Z7651,Z978⟩,⟨Z2039,(R Z5457 u106 106),Z2039,Z2039⟩,⟨Z2880,(R Z6354 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z3823,Z7159,(R u65 Z446 65)⟩,⟨Z1200,Z4889,Z7807,Z1200⟩,⟨Z2318,(R (R Z5585 u26 26) u90 90),Z2318,Z2318⟩,⟨Z3086,Z6618,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z620 15),Z4106,(R Z7311 u88 88),(R u15 Z620 15)⟩,⟨Z1440,(R Z5036 u106 106),Z1440,Z1440⟩,⟨(R u49 Z2509 49),Z5855,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z6761 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,Z6929,(R u1 Z45 1)⟩,⟨(R u79 Z793 79),Z4484,(R Z7538 u88 88),(R u79 Z793 79)⟩,⟨(R Z1918 u102 102),(R (R Z5232 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,Z6139,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z305 15),Z3677,Z7050,(R u15 Z305 15)⟩,⟨Z1005,Z4772,(R Z7683 u118 118),Z1005⟩,⟨Z2109,Z5507,Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6410,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3864,Z7194,(R Z483 u26 26)⟩,⟨Z1280,Z4910,(R Z7838 u118 118),Z1280⟩,⟨Z2348,Z5657,Z2348,Z2348⟩,⟨(R u108 Z3114 108),Z6662,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z671,Z4180,(R Z7355 u104 104),Z671⟩,⟨(R u94 Z1480 94),Z5061,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2533 113),(R Z5947 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R (R Z6791 u68 68) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3522,Z6968,(R u65 Z128 65)⟩,⟨(R Z888 u26 26),(R Z4624 u106 106),(R (R Z7562 u88 88) u118 118),(R Z888 u26 26)⟩,⟨(R u38 Z1936 38),Z5288,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2765 38),Z6194,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z353,Z3716,(R Z7094 u88 88),Z353⟩,⟨(R u86 Z1053 86),Z4811,(R Z7751 u104 104),(R u86 Z1053 86)⟩,⟨Z2153,(R (R Z5531 u26 26) u90 90),Z2153,Z2153⟩,⟨Z2979,Z6482,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z3919 u26 26) u90 90),Z7228,(R u15 Z529 15)⟩,⟨Z1375,Z4936,Z1375,Z1375⟩,⟨Z2364,Z5747,Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R Z6713 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4328,Z7394,(R u94 Z711 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5103 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5995 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3300 127),(R Z6825 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3376,(R (R Z6868 u68 68) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R (R Z4392 u26 26) u90 90),(R Z7473 u104 104),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5172 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6062,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3585,(R Z7007 u118 118),(R u1 Z212 1)⟩,⟨Z965,Z4700,(R Z7617 u104 104),Z965⟩,⟨Z2016,(R (R Z5420 u26 26) u90 90),Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z6270,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3765,Z7144,Z406⟩,⟨(R Z1176 u88 88),Z4856,(R Z7781 u104 104),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5572 u26 26) u90 90),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3050 127),(R Z6574 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4064,(R Z7275 u104 104),(R Z588 u44 44)⟩,⟨Z1414,Z4989,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u118 118),(R Z6742 u68 68),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z6900,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4424,(R Z7511 u88 88),(R u15 Z765 15)⟩,⟨(R u100 Z1800 100),Z5211,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2680,(R Z6096 u118 118),Z2680,Z2680⟩⟩,⟨⟨(R u38 Z262 38),Z3637,(R Z7032 u118 118),(R u38 Z262 38)⟩,⟨Z982,Z4748,Z7664,Z982⟩,⟨(R u38 Z2046 38),Z5462,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2885,(R Z6370 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R Z7168 u118 118),(R u65 Z452 65)⟩,⟨(R Z1204 u22 22),Z4893,Z7816,(R Z1204 u22 22)⟩,⟨Z2328,Z5604,Z2328,Z2328⟩,⟨(R Z3096 u44 44),(R Z6624 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),Z4120,(R (R Z7318 u88 88) u118 118),(R u15 Z633 15)⟩,⟨(R Z1444 u90 90),Z5045,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2515 49),Z5862,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R Z6766 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R Z6944 u118 118),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4498,(R Z7543 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5243,Z1923,Z1923⟩,⟨(R u49 Z2717 49),Z6154,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3689,Z7056,(R u15 Z318 15)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4780,Z7733,(R (R Z1019 u68 68) u88 88)⟩,⟨Z2128,(R (R (R Z5514 u26 26) u90 90) u106 106),Z2128,Z2128⟩,⟨(R u113 Z2947 113),(R Z6422 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z496,Z3874,(R Z7206 u88 88),Z496⟩,⟨(R Z1286 u90 90),Z4918,Z7850,(R Z1286 u90 90)⟩,⟨Z2352,Z5728,Z2352,Z2352⟩,⟨Z3119,Z6690,Z3119,Z3119⟩⟩,⟨⟨(R Z692 u30 30),(R Z4228 u106 106),Z7361,(R Z692 u30 30)⟩,⟨(R u94 Z1530 94),Z5068,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2537 113),(R Z5959 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z146,Z3542,Z6974,Z146⟩,⟨(R Z914 u90 90),Z4636,(R (R Z7566 u88 88) u118 118),(R Z914 u90 90)⟩,⟨(R u38 Z1940 38),(R Z5294 u106 106),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2806,Z6202,Z2806,Z2806⟩⟩,⟨⟨Z365,Z3722,(R Z7111 u104 104),Z365⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z4815 u26 26) u90 90),Z7756,(R u94 (R u86 Z1107 86) 94)⟩,⟨(R Z2157 u44 44),(R (R Z5537 u26 26) u90 90),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2992,Z6535,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z544 79),Z3992,Z7235,(R u79 Z544 79)⟩,⟨Z1387,(R Z4959 u106 106),Z1387,Z1387⟩,⟨(R u38 Z2368 38),Z5751,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3166 127),(R Z6718 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4352,Z7424,(R u94 Z716 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5110 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2571 113),(R Z6014 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3319,(R Z6840 u68 68),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z6880 u68 68),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),(R (R Z4398 u26 26) u90 90),(R Z7491 u88 88),(R u79 Z749 79)⟩,⟨(R u38 Z1730 38),(R Z5177 u106 106),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2635 113),Z6070,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,Z7012,(R u65 Z226 65)⟩,⟨Z970,Z4714,(R Z7632 u118 118),Z970⟩,⟨(R Z2025 u104 104),(R (R Z5427 u26 26) u90 90),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2860,Z6298,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z3793,Z7149,(R u1 Z415 1)⟩,⟨Z1181,Z4877,(R Z7796 u118 118),Z1181⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5576 u26 26) u90 90),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3061 127),(R Z6595 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4068 u26 26) u90 90),Z7287,(R u108 Z595 108)⟩,⟨Z1426,Z5007,Z1426,Z1426⟩,⟨(R Z2475 u44 44),(R Z5843 u106 106),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3235 63),(R Z6747 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z6910 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),Z4448,(R Z7525 u88 88),(R u79 Z785 79)⟩,⟨(R u100 Z1847 100),(R (R Z5222 u26 26) u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2685 100),Z6106,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u86 Z281 86),Z3644,(R Z7036 u118 118),(R u86 Z281 86)⟩,⟨Z986,(R (R Z4754 u26 26) u90 90),(R Z7670 u104 104),Z986⟩,⟨Z2084,(R Z5488 u106 106),Z2084,Z2084⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z6379 u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z463,Z3847,(R Z7172 u118 118),Z463⟩,⟨Z1247,Z4899,(R (R Z7821 u104 104) u118 118),Z1247⟩,⟨Z2338,Z5630,Z2338,Z2338⟩,⟨(R u108 Z3105 108),(R Z6639 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4140,(R Z7325 u104 104),(R u79 Z647 79)⟩,⟨Z1464,Z5050,Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z5867,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R Z6772 u68 68) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3501,(R Z6950 u88 88),Z88⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4528 u106 106),(R (R Z7548 u88 88) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1928 38),Z5260,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2743 113),(R Z6162 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3696,(R Z7083 u88 88),(R u79 Z334 79)⟩,⟨Z1023,(R (R Z4799 u26 26) u90 90),(R Z7741 u104 104),Z1023⟩,⟨(R Z2134 u106 106),(R (R Z5519 u26 26) u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2956 113),Z6438,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3879,(R Z7211 u88 88),(R (R Z509 u90 90) u106 106)⟩,⟨Z1355,(R (R Z4923 u26 26) u90 90),Z1355,Z1355⟩,⟨(R u38 Z2356 38),(R Z5734 u106 106),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3127 63),(R Z6696 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4244,(R Z7375 u118 118),(R Z696 u30 30)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5088 u26 26) u90 90),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2542 49),(R Z5970 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3550,(R Z6980 u118 118),(R Z163 u36 36)⟩,⟨Z935,(R Z4650 u106 106),(R Z7595 u118 118),Z935⟩,⟨(R u38 Z1944 38),Z5301,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2820 63),Z6218,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z372,Z3737,(R Z7116 u118 118),Z372⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R Z4821 u26 26) u90 90),(R Z7764 u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R Z2212 u44 44),(R (R Z5541 u26 26) u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6543 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4000,Z7251,(R u79 Z556 79)⟩,⟨Z1392,(R (R Z4967 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2390,(R Z5820 u106 106),Z2390,Z2390⟩,⟨Z3188,(R Z6723 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z727 15),Z4368,Z7445,(R u15 Z727 15)⟩,⟨(R Z1630 u30 30),(R (R Z5114 u26 26) u90 90),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2593 u118 118),(R (R Z6023 u68 68) u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3325,(R Z6845 u68 68),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z6884,(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R (R Z4406 u26 26) u90 90),(R Z7502 u88 88),(R u79 Z757 79)⟩,⟨Z1782,Z5183,Z1782,Z1782⟩,⟨Z2665,Z6078,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3615,(R Z7016 u104 104),(R u65 Z237 65)⟩,⟨Z974,Z4733,Z7646,Z974⟩,⟨(R u38 Z2032 38),Z5432,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2872,Z6334,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R Z7154 u104 104),(R u65 Z434 65)⟩,⟨Z1190,(R Z4884 u106 106),(R (R Z7801 u104 104) u118 118),Z1190⟩,⟨Z2295,(R (R Z5581 u26 26) u90 90),Z2295,Z2295⟩,⟨Z3071,(R Z6604 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z607 108),Z4092,(R Z7293 u88 88),(R u108 Z607 108)⟩,⟨Z1430,Z5030,Z1430,Z1430⟩,⟨(R Z2479 u44 44),(R Z5849 u106 106),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3241 63),(R Z6754 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z6918 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z789 79),Z4460,(R Z7530 u88 88),(R u79 Z789 79)⟩,⟨Z1871,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1871,Z1871⟩,⟨(R u100 Z2690 100),Z6130,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u86 Z290 86),Z3651,Z7043,(R u86 Z290 86)⟩,⟨Z990,Z4765,Z7675,Z990⟩,⟨Z2104,Z5496,Z2104,Z2104⟩,⟨(R u49 Z2914 49),(R Z6391 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z477,Z3859,(R Z7181 u104 104),Z477⟩,⟨(R Z1260 u26 26),Z4904,(R Z7829 u104 104),(R Z1260 u26 26)⟩,⟨Z2343,Z5640,Z2343,Z2343⟩,⟨(R u108 Z3109 108),(R (R Z6647 u104 104) u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4164 u106 106),Z7340,(R u79 Z658 79)⟩,⟨(R Z1470 u30 30),Z5054,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2529 113),Z5879,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R Z6778 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3514,(R Z6955 u88 88),(R u1 Z92 1)⟩,⟨Z864,Z4540,(R Z7553 u88 88),Z864⟩,⟨(R u38 Z1932 38),Z5266,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2755,(R Z6178 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z343 79),Z3704,(R Z7089 u88 88),(R u79 Z343 79)⟩,⟨(R Z1046 u22 22),(R Z4806 u106 106),(R Z7746 u118 118),(R Z1046 u22 22)⟩,⟨Z2143,(R (R Z5526 u26 26) u90 90),Z2143,Z2143⟩,⟨Z2968,Z6455,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z513 15),Z3883,Z7219,(R u15 Z513 15)⟩,⟨Z1367,(R Z4930 u106 106),Z1367,Z1367⟩,⟨Z2360,Z5738,Z2360,Z2360⟩,⟨(R u63 Z3140 63),Z6706,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4315 u26 26) u90 90),(R (R Z7381 u104 104) u118 118),(R u94 Z705 94)⟩,⟨Z1553,Z5098,Z1553,Z1553⟩,⟨(R u49 Z2546 49),(R Z5982 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),(R Z6817 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3559,Z6995,(R Z167 u36 36)⟩,⟨Z941,(R Z4660 u106 106),Z7601,Z941⟩,⟨(R u38 Z1949 38),Z5307,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2829,Z6230,Z2829,Z2829⟩⟩,⟨⟨Z378,Z3756,Z7131,Z378⟩,⟨Z1142,(R (R Z4825 u26 26) u90 90),(R Z7768 u118 118),Z1142⟩,⟨(R u108 Z2219 108),(R (R Z5564 u26 26) u90 90),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,Z6555,Z3018,Z3018⟩⟩,⟨⟨Z567,(R Z4024 u106 106),Z7256,Z567⟩,⟨Z1400,(R (R Z4975 u26 26) u90 90),Z1400,Z1400⟩,⟨(R (R Z2399 u102 102) u106 106),Z5826,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3201 u30 30),(R (R Z6729 u68 68) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4372 u26 26) u90 90),Z7458,(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),Z5142,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2598 49),Z6031,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,(R Z6855 u68 68),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R (R Z6865 u68 68) u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),(R (R Z4379 u26 26) u90 90),(R Z7470 u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6046 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3578,(R Z7002 u104 104),(R u1 Z206 1)⟩,⟨Z952,Z4684,(R Z7614 u104 104),Z952⟩,⟨Z2001,Z5312,Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z6246,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3762,(R Z7138 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1168,(R Z4852 u106 106),(R Z7778 u104 104),Z1168⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3030 63),Z6567,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z582,Z4038,(R Z7270 u118 118),Z582⟩,⟨Z1411,Z4983,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5834,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3216 94),(R Z6738 u68 68),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,Z6897,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R (R Z4416 u26 26) u90 90),(R Z7508 u88 88),(R u15 Z762 15)⟩,⟨Z1791,Z5190,Z1791,Z1791⟩,⟨(R Z2673 u36 36),Z6091,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z249,Z3620,Z7024,Z249⟩,⟨Z979,Z4740,(R Z7653 u104 104),Z979⟩,⟨Z2040,Z5458,Z2040,Z2040⟩,⟨Z2882,(R Z6361 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z447 65),Z3826,Z7160,(R u65 Z447 65)⟩,⟨Z1201,Z4890,Z7812,Z1201⟩,⟨Z2319,(R (R Z5586 u26 26) u90 90),Z2319,Z2319⟩,⟨(R Z3092 u44 44),Z6619,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4108,(R (R Z7313 u88 88) u104 104),(R u15 Z621 15)⟩,⟨(R Z1441 u90 90),(R Z5038 u106 106),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u49 Z2510 49),Z5857,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R (R Z6762 u68 68) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R Z6930 u118 118),(R u65 Z66 65)⟩,⟨(R u79 Z794 79),(R Z4488 u106 106),(R (R Z7539 u88 88) u104 104),(R u79 Z794 79)⟩,⟨(R Z1919 u102 102),(R (R Z5233 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2701 49),(R Z6142 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3680,(R Z7051 u118 118),(R u15 Z308 15)⟩,⟨Z1011,Z4773,Z7684,Z1011⟩,⟨Z2121,(R (R Z5509 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z6411,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3866,(R Z7202 u88 88),(R Z484 u26 26)⟩,⟨(R Z1282 u90 90),Z4915,Z7839,(R Z1282 u90 90)⟩,⟨Z2349,Z5693,Z2349,Z2349⟩,⟨Z3115,Z6663,Z3115,Z3115⟩⟩,⟨⟨Z676,Z4188,Z7356,Z676⟩,⟨(R u94 Z1482 94),Z5062,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2534 113),(R Z5954 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R (R Z6793 u68 68) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R Z6969 u118 118),(R u65 Z129 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4628,(R Z7563 u88 88),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1937 38),Z5289,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2767 38),Z6195,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z354,Z3718,(R Z7100 u104 104),Z354⟩,⟨(R u86 Z1057 86),Z4812,(R (R Z7752 u104 104) u118 118),(R u86 Z1057 86)⟩,⟨Z2154,(R (R Z5534 u26 26) u90 90),Z2154,Z2154⟩,⟨Z2986,(R Z6486 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),Z3959,Z7229,(R u15 Z531 15)⟩,⟨Z1376,(R (R Z4952 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u38 Z2365 38),Z5748,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3163 127),(R Z6714 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,Z4340,(R Z7395 u118 118),Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5104 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),(R Z5998 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3316,(R Z6826 u68 68),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R Z6873 u68 68),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4394 u26 26) u90 90) u106 106),(R Z7484 u118 118),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5173 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6063,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3589,Z7008,(R u1 Z213 1)⟩,⟨Z966,Z4708,(R Z7628 u118 118),Z966⟩,⟨Z2019,(R (R Z5423 u26 26) u90 90),Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z6282,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3767,(R Z7145 u104 104),(R u1 Z408 1)⟩,⟨(R Z1177 u88 88),Z4857,(R Z7792 u118 118),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5573 u26 26) u90 90),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3051 127),(R Z6575 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4065 u26 26) u90 90),(R (R Z7276 u104 104) u118 118),(R Z590 u44 44)⟩,⟨(R Z1418 u26 26),Z4991,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6744 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R Z6903 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4428,(R Z7522 u88 88),(R u15 Z766 15)⟩,⟨Z1808,(R Z5215 u106 106),Z1808,Z1808⟩,⟨(R u100 Z2681 100),Z6098,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3639,Z7033,(R Z268 u22 22)⟩,⟨Z983,Z4749,(R Z7665 u118 118),Z983⟩,⟨Z2050,Z5463,Z2050,Z2050⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6373 u88 88) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z455,Z3831,Z7169,Z455⟩,⟨(R Z1205 u22 22),Z4894,(R Z7817 u118 118),(R Z1205 u22 22)⟩,⟨Z2329,Z5605,Z2329,Z2329⟩,⟨(R Z3097 u44 44),Z6626,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4132,(R Z7319 u88 88),(R u15 Z634 15)⟩,⟨Z1445,Z5046,Z1445,Z1445⟩,⟨(R u49 Z2521 49),Z5863,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3254 127),(R Z6767 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z6945,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4500,(R (R Z7544 u88 88) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1925 38),Z5245,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),Z6155,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3690,Z7058,(R u15 Z320 15)⟩,⟨(R Z1020 u68 68),Z4781,(R Z7734 u104 104),(R Z1020 u68 68)⟩,⟨(R Z2130 u106 106),(R (R Z5515 u26 26) u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6423 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z506 u90 90),Z3875,(R Z7207 u88 88),(R Z506 u90 90)⟩,⟨Z1287,Z4919,(R Z7851 u118 118),Z1287⟩,⟨(R u38 Z2353 38),Z5729,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3124,Z6691,Z3124,Z3124⟩⟩,⟨⟨Z693,Z4236,(R Z7363 u104 104),Z693⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5069,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2538 113),(R Z5962 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R (R Z6802 u68 68) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z147,Z3543,(R Z6975 u104 104),Z147⟩,⟨Z917,Z4638,Z7569,Z917⟩,⟨(R u38 Z1941 38),(R Z5295 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2811 63),(R Z6206 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z366,Z3724,Z7112,Z366⟩,⟨(R u86 Z1108 86),(R (R Z4818 u26 26) u90 90),(R Z7757 u118 118),(R u86 Z1108 86)⟩,⟨(R Z2162 u44 44),(R (R Z5538 u26 26) u90 90),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3002,Z6538,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3993 u26 26) u90 90),Z7237,(R u79 Z550 79)⟩,⟨Z1388,Z4962,Z1388,Z1388⟩,⟨Z2377,Z5752,Z2377,Z2377⟩,⟨Z3175,(R Z6719 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u94 Z717 94),Z4354,Z7426,(R u94 Z717 94)⟩,⟨Z1606,(R (R Z5111 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R Z6018 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,(R (R Z6841 u68 68) u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R (R Z6881 u68 68) u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R Z4400 u26 26) u90 90),(R (R Z7494 u88 88) u104 104),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z5178,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),Z6071,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,Z7013,(R u65 Z227 65)⟩,⟨Z971,Z4716,Z7643,Z971⟩,⟨(R Z2027 u104 104),(R (R Z5428 u26 26) u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2866,Z6310,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z420 1),Z3794,(R Z7150 u118 118),(R u1 Z420 1)⟩,⟨Z1187,Z4879,(R Z7797 u104 104),Z1187⟩,⟨(R u108 Z2287 108),(R (R Z5577 u26 26) u90 90),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3062 127),Z6598,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4072,(R Z7288 u118 118),(R u108 Z601 108)⟩,⟨Z1427,Z5008,Z1427,Z1427⟩,⟨(R Z2476 u44 44),(R Z5846 u106 106),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3237 63),(R Z6748 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z6913,(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z4452,(R Z7527 u88 88),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5223 u26 26) u90 90),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2686,Z6110,Z2686,Z2686⟩⟩,⟨⟨Z284,Z3645,Z7037,Z284⟩,⟨Z987,Z4757,(R (R Z7671 u104 104) u118 118),Z987⟩,⟨Z2086,(R Z5490 u106 106),Z2086,Z2086⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6386 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z466,Z3848,(R Z7174 u88 88),Z466⟩,⟨Z1248,Z4900,(R Z7822 u104 104),Z1248⟩,⟨Z2339,(R Z5632 u106 106),Z2339,Z2339⟩,⟨Z3106,(R Z6640 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z648 79),Z4144,(R Z7330 u118 118),(R u79 Z648 79)⟩,⟨Z1465,Z5051,Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z5869,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R Z6775 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R Z6951 u88 88),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4530,(R (R Z7549 u88 88) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1929 38),(R Z5261 u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2744 113),(R Z6163 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3697,(R Z7085 u88 88),(R u79 Z335 79)⟩,⟨Z1037,Z4800,Z7742,Z1037⟩,⟨Z2135,(R (R Z5520 u26 26) u90 90),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z6442 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3880,(R Z7212 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1356,Z4924,Z1356,Z1356⟩,⟨(R u38 Z2357 38),(R Z5735 u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3128 63),Z6698,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4252,Z7376,(R Z697 u30 30)⟩,⟨(R u94 Z1542 94),Z5089,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2543 49),(R (R Z5974 u68 68) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R Z6806 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3553,Z6981,(R Z164 u36 36)⟩,⟨Z938,(R Z4652 u106 106),Z7596,Z938⟩,⟨(R u38 Z1945 38),Z5302,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z2823 63),Z6223,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z375,Z3738,Z7117,Z375⟩,⟨Z1129,(R (R Z4822 u26 26) u90 90),Z7765,Z1129⟩,⟨(R Z2214 u44 44),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6546,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4004,Z7253,(R u79 Z557 79)⟩,⟨Z1393,(R (R Z4968 u26 26) u90 90),Z1393,Z1393⟩,⟨(R (R Z2395 u102 102) u106 106),Z5823,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3194,(R (R Z6724 u68 68) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4369 u26 26) u90 90),(R Z7446 u104 104),(R u15 Z728 15)⟩,⟨Z1631,Z5116,Z1631,Z1631⟩,⟨Z2594,(R Z6026 u68 68),Z2594,Z2594⟩,⟨Z3328,(R (R Z6846 u68 68) u118 118),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z6891,(R u65 Z24 65)⟩,⟨Z758,(R (R Z4408 u26 26) u90 90),(R Z7503 u88 88),Z758⟩,⟨(R Z1786 u36 36),Z5184,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),Z6086,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3616,(R Z7018 u104 104),(R u65 Z238 65)⟩,⟨Z975,Z4734,Z7648,Z975⟩,⟨(R u38 Z2033 38),Z5439,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2874,(R Z6342 u118 118),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R Z7155 u104 104),(R u65 Z437 65)⟩,⟨Z1191,(R Z4885 u106 106),(R Z7802 u104 104),Z1191⟩,⟨Z2300,(R (R Z5582 u26 26) u90 90),Z2300,Z2300⟩,⟨Z3073,Z6607,Z3073,Z3073⟩⟩,⟨⟨(R u108 Z610 108),Z4098,(R Z7307 u88 88),(R u108 Z610 108)⟩,⟨Z1437,Z5032,Z1437,Z1437⟩,⟨(R u108 Z2492 108),(R Z5851 u106 106),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3242 63),(R Z6755 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z6922,(R u1 Z42 1)⟩,⟨(R u79 Z790 79),Z4464,(R (R Z7532 u88 88) u104 104),(R u79 Z790 79)⟩,⟨(R u38 Z1873 38),(R (R Z5229 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2692 100),Z6131,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3671,Z7045,(R Z295 u102 102)⟩,⟨Z992,Z4769,(R Z7676 u118 118),Z992⟩,⟨Z2105,Z5503,Z2105,Z2105⟩,⟨(R u49 Z2917 49),(R (R Z6394 u88 88) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3860,Z7184,(R Z480 u26 26)⟩,⟨Z1273,Z4906,(R (R Z7830 u104 104) u118 118),Z1273⟩,⟨Z2344,Z5647,Z2344,Z2344⟩,⟨(R u108 Z3111 108),(R (R Z6648 u104 104) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R Z7341 u118 118),(R u79 Z659 79)⟩,⟨(R Z1471 u30 30),Z5058,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2530 113),(R Z5899 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R Z6779 u68 68) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z6956 u88 88),(R u1 Z104 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4544,(R (R Z7555 u88 88) u118 118),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1933 38),Z5267,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2756 38),(R Z6179 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3706,(R Z7091 u88 88),(R u79 Z344 79)⟩,⟨(R Z1048 u22 22),Z4807,Z7747,(R Z1048 u22 22)⟩,⟨Z2144,(R (R Z5528 u26 26) u90 90),Z2144,Z2144⟩,⟨Z2971,(R Z6466 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z517 15),Z3884,(R Z7220 u104 104),(R u15 Z517 15)⟩,⟨Z1369,Z4933,Z1369,Z1369⟩,⟨Z2361,Z5740,Z2361,Z2361⟩,⟨(R u127 Z3151 127),Z6707,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,(R (R Z4316 u26 26) u90 90),(R Z7382 u104 104),Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5099,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R Z5990 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3297 127),(R Z6819 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z194,Z3560,Z6997,Z194⟩,⟨Z948,(R Z4664 u106 106),Z7604,Z948⟩,⟨Z1977,Z5308,Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6231,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z379,Z3758,Z7133,Z379⟩,⟨Z1148,Z4827,Z7770,Z1148⟩,⟨(R u108 Z2223 108),(R (R Z5565 u26 26) u90 90),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3019 63),Z6559,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z568,Z4028,(R Z7263 u118 118),Z568⟩,⟨Z1401,(R (R Z4976 u26 26) u90 90),Z1401,Z1401⟩,⟨(R (R Z2400 u102 102) u106 106),Z5827,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R Z3203 u30 30),(R Z6730 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4374 u26 26) u90 90),(R Z7459 u118 118),(R u15 Z733 15)⟩,⟨Z1659,Z5144,Z1659,Z1659⟩,⟨(R u49 Z2607 49),Z6034,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3352,(R (R Z6856 u68 68) u104 104),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R (R Z6866 u68 68) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),(R (R Z4380 u26 26) u90 90),(R Z7471 u104 104),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5168,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6050,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3579,Z7005,(R u1 Z207 1)⟩,⟨Z961,Z4692,(R Z7615 u104 104),Z961⟩,⟨Z2002,(R (R Z5418 u26 26) u90 90),Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z6254,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3763,Z7142,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1171,Z4853,(R Z7779 u104 104),Z1171⟩,⟨(R u108 Z2274 108),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3037 63),Z6570,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z586,Z4040,(R Z7272 u104 104),Z586⟩,⟨Z1412,Z4987,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5835,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3219 94),(R Z6739 u68 68),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z6898,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R (R Z4418 u26 26) u90 90),(R Z7509 u88 88),(R u15 Z763 15)⟩,⟨(R u100 Z1796 100),(R (R Z5208 u26 26) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2678,(R Z6094 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u38 Z251 38),Z3632,Z7026,(R u38 Z251 38)⟩,⟨Z980,Z4743,Z7659,Z980⟩,⟨(R u38 Z2044 38),Z5460,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2883,(R Z6362 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z449 65),Z3827,Z7162,(R u65 Z449 65)⟩,⟨Z1202,Z4891,(R Z7813 u118 118),Z1202⟩,⟨Z2326,Z5600,Z2326,Z2326⟩,⟨(R Z3094 u44 44),(R Z6622 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4112,(R Z7316 u88 88),(R u15 Z622 15)⟩,⟨(R Z1442 u90 90),(R Z5041 u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2511 49),Z5858,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R Z6763 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z6938,(R u65 Z67 65)⟩,⟨Z810,Z4492,(R Z7540 u88 88),Z810⟩,⟨(R Z1920 u102 102),(R (R Z5234 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6143 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3682,Z7052,(R u15 Z309 15)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4776,(R Z7685 u118 118),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2122,(R (R Z5510 u26 26) u90 90),Z2122,Z2122⟩,⟨(R u113 Z2943 113),Z6414,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3868,(R Z7203 u88 88),(R Z485 u26 26)⟩,⟨(R Z1283 u90 90),Z4916,Z7841,(R Z1283 u90 90)⟩,⟨(R u38 Z2350 38),(R Z5725 u106 106),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3116 108),(R Z6667 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z682,(R (R Z4198 u26 26) u90 90),Z7359,Z682⟩,⟨Z1499,(R Z5066 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R Z5955 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),(R (R Z6794 u68 68) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z6970,(R u65 Z130 65)⟩,⟨(R u86 Z902 86),Z4632,(R (R Z7564 u88 88) u118 118),(R u86 Z902 86)⟩,⟨(R u38 Z1938 38),Z5290,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2770 38),Z6198,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z356,Z3719,Z7108,Z356⟩,⟨(R u86 Z1058 86),(R (R Z4813 u26 26) u90 90),(R Z7753 u104 104),(R u86 Z1058 86)⟩,⟨Z2155,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2155,Z2155⟩,⟨(R Z2989 u26 26),Z6489,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),Z3980,(R Z7231 u104 104),(R u79 Z539 79)⟩,⟨Z1381,Z4953,Z1381,Z1381⟩,⟨(R u38 Z2366 38),Z5749,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3164 127),(R Z6715 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4344 u106 106),(R Z7401 u88 88),(R u94 Z714 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z6002 u68 68) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R (R Z6827 u68 68) u118 118),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R Z6878 u68 68),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4395 u26 26) u90 90) u106 106),Z7485,(R u79 Z747 79)⟩,⟨Z1712,(R Z5174 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6066,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R Z7009 u104 104),(R u65 Z221 65)⟩,⟨Z967,Z4710,Z7629,Z967⟩,⟨Z2022,(R (R (R Z5424 u26 26) u90 90) u106 106),Z2022,Z2022⟩,⟨Z2855,(R Z6286 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3773,Z7146,(R u1 Z411 1)⟩,⟨(R Z1179 u88 88),Z4858,Z7793,(R Z1179 u88 88)⟩,⟨(R u108 Z2278 108),(R (R Z5574 u26 26) u90 90),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3056 127),Z6591,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4066 u26 26) u90 90),(R Z7277 u104 104),(R Z591 u44 44)⟩,⟨(R Z1420 u26 26),Z5004,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5841 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6745 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z6907,Z35⟩,⟨(R u15 Z767 15),Z4440,(R Z7523 u88 88),(R u15 Z767 15)⟩,⟨Z1817,Z5218,Z1817,Z1817⟩,⟨(R u100 Z2683 100),Z6099,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z275,Z3641,(R Z7034 u118 118),Z275⟩,⟨Z984,Z4751,(R Z7667 u104 104),Z984⟩,⟨(R Z2055 u36 36),Z5484,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6374 u88 88) u104 104),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z459,Z3832,(R Z7170 u118 118),Z459⟩,⟨(R Z1208 u22 22),Z4897,(R Z7819 u104 104),(R Z1208 u22 22)⟩,⟨Z2330,Z5606,Z2330,Z2330⟩,⟨Z3099,(R Z6630 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4134 u26 26) u90 90),Z7320,(R u79 Z645 79)⟩,⟨(R Z1446 u90 90),Z5047,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2522 49),Z5864,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3256 127),(R Z6769 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R Z6947 u88 88),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4512,(R Z7545 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1926 38),Z5253,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2738 113),Z6158,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3691,Z7062,(R u79 Z328 79)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4782,(R Z7739 u118 118),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z2131 u106 106),(R (R Z5517 u26 26) u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2953 113),Z6426,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3876,(R (R Z7208 u88 88) u104 104),(R Z507 u106 106)⟩,⟨Z1341,Z4920,(R Z7852 u118 118),Z1341⟩,⟨Z2354,Z5730,Z2354,Z2354⟩,⟨(R u63 Z3125 63),(R Z6694 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4240,(R Z7368 u118 118),(R Z694 u30 30)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5070,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2540 113),(R Z5963 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),(R (R Z6803 u68 68) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z158,Z3546,Z6978,Z158⟩,⟨Z922,Z4640,(R Z7571 u104 104),Z922⟩,⟨(R u38 Z1942 38),(R Z5297 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2814 63),(R Z6207 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z369,Z3733,Z7114,Z369⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R (R Z4819 u26 26) u90 90) u106 106),Z7758,(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2189,(R (R Z5539 u26 26) u90 90),Z2189,Z2189⟩,⟨(R Z3012 u106 106),Z6539,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z3994 u26 26) u90 90),Z7249,(R u79 Z551 79)⟩,⟨Z1389,Z4963,Z1389,Z1389⟩,⟨Z2378,(R Z5817 u106 106),Z2378,Z2378⟩,⟨Z3177,(R Z6721 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z719,Z4356,(R Z7427 u104 104),Z719⟩,⟨(R Z1627 u30 30),(R (R Z5112 u26 26) u90 90),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2576 113),(R Z6019 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3323,(R Z6842 u68 68),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z6882 u68 68),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R (R Z4402 u26 26) u90 90),(R (R Z7499 u88 88) u118 118),(R u79 Z752 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5180,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2647,(R Z6075 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R Z7014 u118 118),(R u65 Z232 65)⟩,⟨Z972,Z4720,Z7644,Z972⟩,⟨(R Z2028 u104 104),(R (R Z5429 u26 26) u90 90),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2870,Z6311,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z424 1),Z3799,Z7151,(R u1 Z424 1)⟩,⟨Z1188,Z4881,(R Z7799 u104 104),Z1188⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5578 u26 26) u90 90),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3063 127),Z6599,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z603,Z4076,(R Z7290 u118 118),Z603⟩,⟨Z1428,Z5009,Z1428,Z1428⟩,⟨(R Z2477 u44 44),(R Z5847 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z6750 u68 68) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,Z6914,(R u1 Z39 1)⟩,⟨(R u79 Z787 79),Z4454,(R Z7528 u88 88),(R u79 Z787 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5224 u26 26) u90 90),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2687 100),(R Z6114 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u86 Z285 86),Z3647,(R Z7039 u88 88),(R u86 Z285 86)⟩,⟨Z988,Z4762,(R Z7672 u104 104),Z988⟩,⟨Z2087,(R Z5491 u106 106),Z2087,Z2087⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6387 u88 88),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z470,Z3854,Z7176,Z470⟩,⟨(R Z1256 u26 26),Z4901,(R Z7827 u104 104),(R Z1256 u26 26)⟩,⟨Z2341,(R Z5634 u106 106),Z2341,Z2341⟩,⟨(R u108 Z3107 108),(R Z6642 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4148,Z7333,(R u79 Z656 79)⟩,⟨(R Z1468 u30 30),Z5052,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2527 113),Z5870,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R Z6776 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R (R Z6952 u88 88) u104 104),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4532,(R (R (R Z7550 u88 88) u104 104) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1930 38),Z5264,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2745 113),Z6166,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3699,(R Z7087 u88 88),(R u79 Z340 79)⟩,⟨Z1038,Z4802,Z7744,Z1038⟩,⟨Z2141,(R (R Z5521 u26 26) u90 90),Z2141,Z2141⟩,⟨Z2961,Z6446,Z2961,Z2961⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3881,(R (R Z7213 u88 88) u118 118),(R (R Z511 u90 90) u106 106)⟩,⟨Z1364,Z4926,Z1364,Z1364⟩,⟨Z2358,(R Z5736 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3137 63),(R Z6702 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,(R (R Z4313 u26 26) u90 90),(R Z7379 u104 104),Z702⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5091,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2544 49),(R (R Z5975 u68 68) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),(R (R Z6811 u68 68) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3555,Z6993,(R Z165 u36 36)⟩,⟨Z939,(R Z4656 u106 106),Z7597,Z939⟩,⟨(R u38 Z1946 38),Z5303,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z2824 63),(R Z6226 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z376,Z3739,Z7129,Z376⟩,⟨Z1130,(R (R Z4823 u26 26) u90 90),(R Z7766 u118 118),Z1130⟩,⟨(R u108 Z2217 108),(R (R Z5562 u26 26) u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6547,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z562,Z4008,Z7254,Z562⟩,⟨Z1394,(R (R Z4971 u26 26) u90 90),Z1394,Z1394⟩,⟨(R (R Z2396 u102 102) u106 106),Z5824,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3198,(R Z6727 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4370 u26 26) u90 90),(R Z7451 u118 118),(R u15 Z730 15)⟩,⟨(R u94 Z1644 94),Z5125,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2595 49),(R Z6027 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3335,(R Z6847 u68 68),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,Z6893,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4410 u26 26) u90 90),(R Z7504 u88 88),(R u15 Z759 15)⟩,⟨(R Z1787 u36 36),Z5186,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),Z6087,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3617,(R Z7019 u104 104),(R u65 Z239 65)⟩,⟨Z976,Z4736,Z7649,Z976⟩,⟨(R u38 Z2034 38),Z5440,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2875,Z6346,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),Z3817,(R (R Z7156 u104 104) u118 118),(R u65 Z440 65)⟩,⟨Z1192,(R Z4886 u106 106),Z7804,Z1192⟩,⟨Z2302,(R (R Z5583 u26 26) u90 90),Z2302,Z2302⟩,⟨Z3080,Z6615,Z3080,Z3080⟩⟩,⟨⟨(R Z612 u68 68),Z4100,(R Z7308 u88 88),(R Z612 u68 68)⟩,⟨Z1438,Z5033,Z1438,Z1438⟩,⟨(R u108 Z2493 108),Z5853,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3247 63),(R (R Z6757 u68 68) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,Z6923,(R u1 Z43 1)⟩,⟨(R u79 Z791 79),Z4468,(R Z7536 u88 88),(R u79 Z791 79)⟩,⟨Z1911,(R (R Z5230 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u100 Z2693 100),Z6134,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z300,Z3672,(R Z7046 u104 104),Z300⟩,⟨Z998,(R (R Z4770 u26 26) u90 90),Z7677,Z998⟩,⟨Z2107,Z5504,Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R (R Z6395 u88 88) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z481,Z3861,Z7185,Z481⟩,⟨Z1274,(R (R Z4907 u26 26) u90 90),(R Z7831 u104 104),Z1274⟩,⟨Z2345,Z5648,Z2345,Z2345⟩,⟨Z3112,(R Z6651 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z660 79),Z4172,Z7342,(R u79 Z660 79)⟩,⟨(R u94 Z1478 94),(R (R Z5059 u26 26) u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2531 113),Z5915,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z6780 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,(R (R Z6957 u88 88) u118 118),(R u65 Z126 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4548,(R Z7556 u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨(R u38 Z1934 38),(R Z5285 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2761 38),Z6182,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3707,(R Z7092 u88 88),(R u79 Z346 79)⟩,⟨(R u86 Z1051 86),Z4809,(R Z7748 u104 104),(R u86 Z1051 86)⟩,⟨Z2145,(R (R Z5529 u26 26) u90 90),Z2145,Z2145⟩,⟨Z2976,(R Z6467 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z518 15),Z3885,Z7223,(R u15 Z518 15)⟩,⟨Z1370,Z4934,Z1370,Z1370⟩,⟨(R u38 Z2362 38),Z5741,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3152 127),(R Z6710 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,Z4320,Z7387,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5100,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),(R Z5991 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3298 127),(R Z6821 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3561,Z6998,(R u1 Z199 1)⟩,⟨Z949,(R Z4672 u106 106),(R Z7605 u104 104),Z949⟩,⟨Z1978,Z5309,Z1978,Z1978⟩,⟨(R u127 Z2837 127),(R Z6238 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3759,Z7134,(R (R Z400 u68 68) u88 88)⟩,⟨Z1153,Z4835,Z7773,Z1153⟩,⟨(R u108 Z2224 108),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3023 63),(R Z6562 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z573,Z4032,(R Z7265 u104 104),Z573⟩,⟨Z1402,(R (R Z4977 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2401,Z5828,Z2401,Z2401⟩,⟨(R u94 Z3210 94),(R Z6731 u68 68),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4376 u26 26) u90 90),(R Z7461 u104 104),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5145,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z6035,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3353,(R Z6860 u68 68),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37900 ok37900)
