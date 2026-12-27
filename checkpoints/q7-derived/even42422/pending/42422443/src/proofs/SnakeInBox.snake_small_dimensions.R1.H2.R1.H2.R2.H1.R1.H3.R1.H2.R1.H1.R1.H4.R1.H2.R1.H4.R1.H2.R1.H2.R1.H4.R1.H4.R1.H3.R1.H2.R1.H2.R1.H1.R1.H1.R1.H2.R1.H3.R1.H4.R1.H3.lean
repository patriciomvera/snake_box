import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s19843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 786460) (lf 57349) (lf 57349)) (node (lf 103365704237196) (lf 909835989198389318) (lf 103365704237196) (lf 103365704237196)) (lf 53332287348761) (lf 8658067553)) (node (node (lf 11476787339) (lf 95665833639982) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 7969930263337716285448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638257863) (lf 3195205)) (node (node (lf 7748434236364146507923) (lf 1117024657305698416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 9002902902068126203924) (lf 532543) (lf 532543)) (lf 16040943823) (lf 3539327)) (node (node (lf 6509830161) (lf 891817740988891178) (lf 6509830161) (lf 6509830161)) (node (lf 44535523139655) (lf 8707836081472738623544) (lf 44535523139655) (lf 44535523139655)) (lf 113643749955258445950943320) (lf 136347495137304))) (node (node (node (lf 73733) (lf 8855211866882985787432) (lf 73733) (lf 73733)) (node (lf 7583686697) (lf 1044949475577888848) (lf 7583686697) (lf 7583686697)) (lf 778319) (lf 3318163)) (node (node (lf 11610988677) (lf 12214599734) (lf 11610988677) (lf 11610988677)) (node (lf 35737953443865) (lf 9002812825677532119052) (lf 35737953443865) (lf 35737953443865)) (lf 136904835915945) (lf 3342673)) (node (node (lf 48929945346069) (lf 891817738707189768) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 7969840210036866383914) (lf 1613893) (lf 1613893)) (lf 141303419314385) (lf 774698303697911824)) (node (node (lf 126456052433030) (lf 1004417078058942514) (lf 126456052433030) (lf 126456052433030)) (node (lf 12396716473473078771728) (lf 9002983988851651575868) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 136905641107641) (lf 1116992771199516696))) (node (node (node (lf 9597689991) (lf 963862685274521640) (lf 9597689991) (lf 9597689991)) (node (lf 11216124835161132302352) (lf 6789032397843495747592) (lf 11216124835161132302352) (lf 11216124835161132302352)) (lf 1990885) (lf 3440925)) (node (node (lf 9346855575561) (lf 1117005965339246656) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399583387) (lf 7969876222341210996748) (lf 103916399583387) (lf 103916399583387)) (lf 8255266859) (lf 3162467)) (node (node (lf 12550627475) (lf 1004403881369075724) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 8707709977384637136946) (lf 963883583311200390) (lf 963883583311200390)) (lf 16577880243) (lf 9150341744470226436112)) (node (node (lf 10994736874783114616842) (lf 1004417078461595704) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1777875) (lf 8560199086184591867974) (lf 1777875) (lf 1777875)) (lf 16846315707) (lf 113256140750872))) (node (node (node (lf 92918464454789) (lf 1116987273641459756) (lf 92918464454789) (lf 92918464454789)) (node (lf 958515) (lf 8560117987306438590472) (lf 958515) (lf 958515)) (lf 958565) (lf 3457327)) (node (node (lf 936836693155233932) (lf 136353804124246) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4362575917) (lf 9002812830075578630164) (lf 4362575917) (lf 4362575917)) (lf 13429788193594314407980) (lf 3375481)) (node (node (lf 1564827) (lf 1004410478975811604) (lf 1564827) (lf 1564827)) (node (lf 13624713357) (lf 8707709980683172020280) (lf 13624713357) (lf 13624713357)) (lf 16712130791) (lf 113259361976336)) (node (node (lf 368683) (lf 1062954528037240892) (lf 368683) (lf 368683)) (lf 2007189) (lf 2105583) (lf 94562295316508)))) (node (node (node (node (lf 155655) (lf 963883575726948380) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1044943978019749958) (lf 1433647) (lf 1433647)) (lf 1549304248486510616) (lf 8658034753)) (node (node (lf 1155085) (lf 131953073193006) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 8560262102494514708488) (lf 8120639543) (lf 8120639543)) (lf 16577781959) (lf 3342661)) (node (node (lf 10182728842672787832836) (lf 122609640030271) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564859) (lf 9003056024455457079316) (lf 1564859) (lf 1564859)) (lf 16040714415) (lf 11543273516)) (node (node (lf 1315106069726691332) (lf 1044957720505810986) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 131405666967751) (lf 7674728343549600366652) (lf 131405666967751) (lf 131405666967751)) (lf 113643749955257345633878072) (lf 819749693805658136))) (node (node (node (lf 172037) (lf 8855220874082240544808) (lf 172037) (lf 172037)) (node (lf 4362444841) (lf 1004421478253002834) (lf 4362444841) (lf 4362444841)) (lf 12987084341976450662432) (lf 3293449)) (node (node (lf 5301739535) (lf 12482773050) (lf 5301739535) (lf 5301739535)) (node (lf 136901614297257) (lf 7969822179145682452492) (lf 136901614297257) (lf 136901614297257)) (lf 136905372803241) (lf 3539287)) (node (node (lf 48932092846101) (lf 1004418174752014344) (lf 48932092846101) (lf 48932092846101)) (node (lf 1459221259480481796) (lf 8707746001783609655338) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1153054011731837136) (lf 1116971880478343184)) (node (node (lf 860201) (lf 1044957721042681906) (lf 860201) (lf 860201)) (node (lf 16174948497) (lf 7969885260326791331908) (lf 16174948497) (lf 16174948497)) (lf 136904835801273) (lf 6442975256))) (node (node (node (lf 1171591) (lf 95669054717996) (lf 1171591) (lf 1171591)) (node (lf 102816619585683) (lf 6789068426640514777096) (lf 102816619585683) (lf 102816619585683)) (lf 1990891) (lf 3408159)) (node (node (lf 44531361882121) (lf 136347495694400) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001260044443) (lf 8707800028486463782924) (lf 138001260044443) (lf 138001260044443)) (lf 15906726091) (lf 3309929)) (node (node (lf 10478020867438799962124) (lf 1004411577950584844) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1663051) (lf 9002893911361545863218) (lf 1663051) (lf 1663051)) (lf 9224480056519836713138) (lf 94567664025616)) (node (node (lf 96218878664843) (lf 1044940129259290680) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728709) (lf 7969930299621600002122) (lf 1728709) (lf 1728709)) (lf 14020102025499227619388) (lf 117656066375704))) (node (node (node (lf 92368171745412) (lf 11543511084) (lf 92368171745412) (lf 92368171745412)) (node (lf 958521) (lf 7674692286165279014920) (lf 958521) (lf 958521)) (lf 15638241477) (lf 3359031)) (node (node (lf 3422724115) (lf 16643981408) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311917) (lf 7453313349478921994260) (lf 68723839311917) (lf 68723839311917)) (lf 15906726061) (lf 3187075)) (node (node (lf 1564815) (lf 1004418175557320724) (lf 1564815) (lf 1564815)) (node (lf 1712325) (lf 7969876246530466807864) (lf 1712325) (lf 1712325)) (lf 16577880247) (lf 131951059927056)) (node (node (lf 7315234859) (lf 909834889686761540) (lf 7315234859) (lf 7315234859)) (lf 65426915254355) (lf 2056431) (lf 95663954444316)))) (node (node (node (node (lf 1204357) (lf 136347495694364) (lf 1204357) (lf 1204357)) (node (lf 16040452239) (lf 1098987173548294214) (lf 16040452239) (lf 16040452239)) (lf 67626072694811) (lf 17249018097)) (node (node (lf 9887652997285959254020) (lf 95663954804782) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339772715033) (lf 6789068428839538032652) (lf 31339772715033) (lf 31339772715033)) (lf 13282196226605860044900) (lf 3342663)) (node (node (lf 5838675991) (lf 1004384089891045384) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268288241696) (lf 7674674290458467172394) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7584194665) (lf 548928)) (node (node (lf 12282306695) (lf 860290894866645042) (lf 12282306695) (lf 12282306695)) (node (lf 8781650092566125265038) (lf 9002893916859104002108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905775456473) (lf 11677319192))) (node (node (node (lf 10000343173) (lf 92365419708456) (lf 10000343173) (lf 10000343173)) (node (lf 7583834157) (lf 1044957723592818776) (lf 7583834157) (lf 7583834157)) (lf 876645) (lf 3244301)) (node (node (lf 13892722831) (lf 12483264570) (lf 13892722831) (lf 13892722831)) (node (lf 136351858475176) (lf 7231970430594467725324) (lf 136351858475176) (lf 136351858475176)) (lf 1117020816129425576) (lf 3318163)) (node (node (lf 84628054144109948558278664) (lf 1062954524547579912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1630279) (lf 8707800044979138199594) (lf 1630279) (lf 1630279)) (lf 7852679251) (lf 79171279880208)) (node (node (lf 3825541129) (lf 1098976173398679602) (lf 3825541129) (lf 3825541129)) (node (lf 12470512453668972421186) (lf 7969930296323065118788) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 9187586568371679461560) (lf 13825064984))) (node (node (node (lf 1630343) (lf 819749696624312364) (lf 1630343) (lf 1630343)) (node (lf 102266796662930) (lf 6936741458422261956616) (lf 102266796662930) (lf 102266796662930)) (lf 7315726437) (lf 3178789)) (node (node (lf 114908697059469) (lf 136347764326464) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227824150619963546) (lf 6936741465019331723284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846250187) (lf 3244397)) (node (node (lf 86441664369572614215221262) (lf 1044957718492545036) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 8560226096787239862322) (lf 13893197963) (lf 13893197963)) (lf 13724936103172250681444) (lf 95667175669776)) (node (node (lf 129205167055019) (lf 1098983324787834936) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443400341) (lf 8560262142076933308496) (lf 16443400341) (lf 16443400341)) (lf 1056891) (lf 131948912312344))) (node (node (node (lf 1006739467) (lf 94564443177004) (lf 1006739467) (lf 1006739467)) (node (lf 958485) (lf 7969876220142187741192) (lf 958485) (lf 958485)) (lf 1099008067021611204) (lf 3350935)) (node (node (lf 5570453523) (lf 16644014200) (lf 5570453523) (lf 5570453523)) (node (lf 8389107741) (lf 8707691946493453205524) (lf 8389107741) (lf 8389107741)) (lf 15906676909) (lf 3416479)) (node (node (lf 2214830105) (lf 1062954525352886292) (lf 2214830105) (lf 2214830105)) (node (lf 1712269) (lf 9002902921859335503928) (lf 1712269) (lf 1712269)) (lf 2039929) (lf 79171280388112)) (node (node (lf 892973) (lf 1004418178778546244) (lf 892973) (lf 892973)) (lf 119311441649815) (lf 2023615) (lf 12482723868)))) (node (node (node (node (lf 873778601320824964) (lf 6715389554328785485864) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 3154485265) (lf 1044957722653294666) (lf 3154485265) (lf 3154485265)) (lf 1826911) (lf 3219847)) (node (node (lf 11610988683) (lf 102266795671606) (lf 11610988683) (lf 11610988683)) (node (lf 8120705081) (lf 6936741460621285212172) (lf 8120705081) (lf 8120705081)) (lf 13282196226605860044840) (lf 3342667)) (node (node (lf 12282159239) (lf 1004403881100640264) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 7231970447087142141994) (lf 680003) (lf 680003)) (lf 132507192107217) (lf 16644595832)) (node (node (lf 100067236446342) (lf 891817741525762098) (lf 100067236446342) (lf 100067236446342)) (node (lf 53331750412305) (lf 8560226102284798001212) (lf 53331750412305) (lf 53331750412305)) (lf 141303956283609) (lf 95665833492504))) (node (node (node (lf 13221666949) (lf 11275075624) (lf 13221666949) (lf 13221666949)) (node (lf 7583637521) (lf 1062977070374420584) (lf 7583637521) (lf 7583637521)) (lf 942187) (lf 3424537)) (node (node (lf 13892706439) (lf 786496) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 8560136003903971360780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449976939) (lf 3473761)) (node (node (lf 84628054252200188107194376) (lf 1004384090159480844) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12027736546106338197510) (lf 8560118010396182773810) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577896691) (lf 756683906530738192)) (node (node (lf 15637749897) (lf 882810542673657912) (lf 15637749897) (lf 15637749897)) (node (lf 16309215443) (lf 8707836088069808390212) (lf 16309215443) (lf 16309215443)) (lf 8389615723) (lf 16107044888))) (node (node (node (lf 9740061023700435124228) (lf 927836086473326636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1089973376620322962) (lf 9002812823478508863496) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 7852630117) (lf 3326245)) (node (node (lf 114909770817677) (lf 136353267253326) (lf 114909770817677) (lf 114909770817677)) (node (lf 35738222026781) (lf 7305712375291212873748) (lf 35738222026781) (lf 35738222026781)) (lf 1941613) (lf 3482023)) (node (node (lf 1564833) (lf 1004400583371014164) (lf 1564833) (lf 1564833)) (node (lf 15906513099) (lf 9003074055346641010738) (lf 15906513099) (lf 15906513099)) (lf 8121147479) (lf 79171280175120)) (node (node (lf 1053937981860438154) (lf 891817742196850748) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14564237461) (lf 9003056057440805912656) (lf 14564237461) (lf 14564237461)) (lf 1007727) (lf 131949717749784))) (node (node (node (lf 9597722763) (lf 11677466670) (lf 9597722763) (lf 9597722763)) (node (lf 12416639127) (lf 8707754990291166740488) (lf 12416639127) (lf 12416639127)) (lf 7449927751) (lf 3506497)) (node (node (lf 14161191059) (lf 1080981566635507798) (lf 14161191059) (lf 14161191059)) (node (lf 1548474) (lf 9002857866071852417044) (lf 1548474) (lf 1548474)) (lf 16175194347) (lf 3383707)) (node (node (lf 2214797329) (lf 860288695306485802) (lf 2214797329) (lf 2214797329)) (node (lf 15906414733) (lf 8560226100085774745656) (lf 15906414733) (lf 15906414733)) (lf 66528306077753) (lf 95660598853656)) (node (node (lf 103915460059277) (lf 1062957277017636932) (lf 103915460059277) (lf 103915460059277)) (lf 9076798002144061472918) (lf 9445859000902036996286) (lf 136347495432220))))) (node (node (node (node (node (lf 90117) (lf 16107044892) (lf 90117) (lf 90117)) (node (lf 129754989961386) (lf 1004413780866187334) (lf 129754989961386) (lf 129754989961386)) (lf 66526426882073) (lf 8658067521)) (node (node (lf 11476885643) (lf 113261375242286) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 8560226073697495678984) (lf 1515577) (lf 1515577)) (lf 1908967) (lf 3227973)) (node (node (lf 1220629) (lf 122604673818632) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 9002920916466635718676) (lf 516155) (lf 516155)) (lf 16040943791) (lf 1597464)) (node (node (lf 6510092321) (lf 1004411579963850794) (lf 6510092321) (lf 6510092321)) (node (lf 61028331806795) (lf 9002983986652628320312) (lf 61028331806795) (lf 61028331806795)) (lf 113643749955258445950812216) (lf 8321728536))) (node (node (node (lf 4630585349) (lf 9150359772062875484200) (lf 4630585349) (lf 4630585349)) (node (lf 4362461201) (lf 1044957723055947856) (lf 4362461201) (lf 4362461201)) (lf 1827031) (lf 3326211)) (node (node (lf 774698310208405636) (lf 131953610063926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524816023593) (lf 6936804511016068513804) (lf 66524816023593) (lf 66524816023593)) (lf 136905372803301) (lf 3162451)) (node (node (lf 48929945346057) (lf 1004411577682149384) (lf 48929945346057) (lf 48929945346057)) (node (lf 178127595151426) (lf 8560136020396645777450) (lf 178127595151426) (lf 178127595151426)) (lf 9445818464107210014928) (lf 79169132363792)) (node (node (lf 1384489) (lf 1004418177570586674) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 8707908141265799938108) (lf 16174948559) (lf 16174948559)) (lf 141303956185305) (lf 12482723864))) (node (node (node (lf 10134560903) (lf 963862685677174824) (lf 10134560903) (lf 10134560903)) (node (lf 11216124835160998084624) (lf 6936606350433440595976) (lf 11216124835160998084624) (lf 11216124835160998084624)) (lf 1876163) (lf 3490077)) (node (node (lf 1140973581) (lf 1117010363385823296) (lf 1140973581) (lf 1140973581)) (node (lf 138001394393259) (lf 7674755338759085572108) (lf 138001394393259) (lf 138001394393259)) (lf 7181262891) (lf 3228003)) (node (node (lf 12550627467) (lf 1004406080392364044) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177349128326) (lf 9002857882564526833714) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846315731) (lf 6420241635954756255760)) (node (node (lf 10994736881380184383498) (lf 1004418177973239864) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14564352197) (lf 8707773038774536716358) (lf 14564352197) (lf 14564352197)) (lf 16846250171) (lf 1117005965339246616))) (node (node (node (lf 756683911430455428) (lf 94566322012204) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7852154901) (lf 8707691939896383438856) (lf 7852154901) (lf 7852154901)) (lf 827461) (lf 3211569)) (node (node (lf 936836693155233928) (lf 786522) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362575901) (lf 6936804515414115024916) (lf 4362575901) (lf 4362575901)) (lf 13429788193594314358828) (lf 3424633)) (node (node (lf 1826971) (lf 1004411578487455764) (lf 1826971) (lf 1826971)) (node (lf 1941707) (lf 9002857885863061717048) (lf 1941707) (lf 1941707)) (lf 16712130775) (lf 117657408552976)) (node (node (lf 7315234859) (lf 1099000917242314812) (lf 7315234859) (lf 7315234859)) (lf 16443285653) (lf 2105567) (lf 11543085084)))) (node (node (node (node (lf 9518817189505810874372) (lf 117654187327516) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 11142328850567594852366) (lf 1044957722384859206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16711885015) (lf 8657969249)) (node (node (lf 9887580933094851559428) (lf 136351119769646) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953558569) (lf 8707836055084459556872) (lf 35737953558569) (lf 35737953558569)) (lf 2023655) (lf 3162439)) (node (node (lf 10000416900) (lf 127558314950719) (lf 10000416900) (lf 10000416900)) (node (lf 1564855) (lf 9003074038853966594068) (lf 1564855) (lf 1564855)) (lf 8855513644349823500462) (lf 13087637548)) (node (node (lf 12282355881) (lf 1062954526829281322) (lf 12282355881) (lf 12282355881)) (node (lf 8781650092566125297862) (lf 7969876248729490063420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905775554793) (lf 94562295316504))) (node (node (node (lf 4630683653) (lf 100066832859176) (lf 4630683653) (lf 4630683653)) (node (lf 3020234769) (lf 1044950575089516626) (lf 3020234769) (lf 3020234769)) (lf 12987084341976450596896) (lf 3326217)) (node (node (lf 5301723147) (lf 1080966172667019322) (lf 5301723147) (lf 5301723147)) (node (lf 12416630952) (lf 8560117989505461846028) (lf 12416630952) (lf 12416630952)) (lf 1117024664621465828) (lf 3277145)) (node (node (lf 48930482233353) (lf 1004421473286946824) (lf 48930482233353) (lf 48930482233353)) (node (lf 1459221259480481796) (lf 8560181056392919564330) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1153054011731804368) (lf 79173158895632)) (node (node (lf 3825541129) (lf 1062954527366152242) (lf 3825541129) (lf 3825541129)) (node (lf 131955422773392) (lf 8707755023276515573828) (lf 131955422773392) (lf 131955422773392)) (lf 9445854497302812360920) (lf 131948912050200))) (node (node (node (lf 13355835527) (lf 8855220876281263800364) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 7231790284410349322248) (lf 133603213631667) (lf 133603213631667)) (lf 1990851) (lf 3440927)) (node (node (lf 5435957261) (lf 8322285632) (lf 5435957261) (lf 5435957261)) (node (lf 7010609527555859234970) (lf 8707836057283482812428) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15906726059) (lf 3342697)) (node (node (lf 10478020867438799912972) (lf 1004418175020449804) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 50033081278475) (lf 9002902918560800620594) (lf 50033081278475) (lf 50033081278475)) (lf 2007157) (lf 8855211853688846254096)) (node (node (lf 129204361732267) (lf 1044957721445335096) (lf 129204361732267) (lf 129204361732267)) (node (lf 2007251) (lf 8560226109981379395658) (lf 2007251) (lf 2007251)) (lf 14020102025499227553852) (lf 6443188248))) (node (node (node (lf 92368641532038) (lf 131952938975276) (lf 92368641532038) (lf 92368641532038)) (node (lf 7852204053) (lf 8707709954294892953608) (lf 7852204053) (lf 7852204053)) (lf 16443613413) (lf 3424567)) (node (node (lf 5570207763) (lf 1015904) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 7674674278363839266836) (lf 68723839311901) (lf 68723839311901)) (lf 16175177957) (lf 3219847)) (node (node (lf 1826959) (lf 1004421474092253204) (lf 1826959) (lf 1826959)) (node (lf 15906513093) (lf 8707746009480191049784) (lf 15906513093) (lf 15906513093)) (lf 16577781975) (lf 136349106503696)) (node (node (lf 59926403964941) (lf 1004413780731969604) (lf 59926403964941) (lf 59926403964941)) (lf 48934106587159) (lf 2056415) (lf 1116988373152940060)))) (node (node (node (node (lf 1138823) (lf 1117024657037197340) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 1099000917913403462) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 12765570287405265141786) (lf 17249009904)) (node (node (lf 9887652997286160605188) (lf 1116988373153349678) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 66524279136281) (lf 6936642381429482881036) (lf 66524279136281) (lf 66524279136281)) (lf 108807751488355205487820840) (lf 3162443)) (node (node (lf 5838921751) (lf 860280996443275272) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 7969822195638356869162) (lf 565315) (lf 565315)) (lf 7584194641) (lf 1597504)) (node (node (lf 15503646889) (lf 1004406082942500914) (lf 15503646889) (lf 15503646889)) (node (lf 8781650092016033906830) (lf 7674737350748855124028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905775456441) (lf 927837185984806936))) (node (node (node (lf 13221568645) (lf 1080956277062369320) (lf 13221568645) (lf 13221568645)) (node (lf 7583670289) (lf 1062972122102333528) (lf 7583670289) (lf 7583670289)) (lf 876647) (lf 3293453)) (node (node (lf 11745222795) (lf 13825065024) (lf 11745222795) (lf 11745222795)) (node (lf 16644513960) (lf 7305757406889440149516) (lf 16644513960) (lf 16644513960)) (lf 1117024664621465768) (lf 3375457)) (node (node (lf 84628054252200188107210772) (lf 1062972116733624328) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 47834057990151) (lf 8707908131370195288106) (lf 47834057990151) (lf 47834057990151)) (lf 7986896979) (lf 1116971880478375952)) (node (node (lf 7046766601) (lf 1099000916571226162) (lf 7046766601) (lf 7046766601)) (node (lf 12470404365078690807826) (lf 8560226106682844512324) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 9445854497302006923448) (lf 14362001432))) (node (node (node (lf 1122313) (lf 9150404810258172526636) (lf 1122313) (lf 1122313)) (node (lf 133053390700723) (lf 8560054936911655288840) (lf 133053390700723) (lf 133053390700723)) (lf 7852597349) (lf 3195173)) (node (node (lf 114908697059465) (lf 117661569302606) (lf 114908697059465) (lf 114908697059465)) (node (lf 9224227823600260169882) (lf 6789203541226405904404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846250155) (lf 3309933)) (node (node (lf 1319067) (lf 1099000914021089292) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 9002947954557074407474) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712114419) (lf 100065222246416)) (node (node (lf 129204361715851) (lf 1099000916973879352) (lf 129204361715851) (lf 129204361715851)) (node (lf 1777861) (lf 8707836094666878156880) (lf 1777861) (lf 1777861)) (lf 1056887) (lf 136347495694360))) (node (node (node (lf 2885787659) (lf 1116987273641672748) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 8560172030501967134728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892455) (lf 3375425)) (node (node (lf 10134659219) (lf 9150548944137946316878) (lf 10134659219) (lf 10134659219)) (node (lf 68723570745373) (lf 9002839851673342902292) (lf 68723570745373) (lf 68723570745373)) (lf 1080994218402152620) (lf 3506557)) (node (node (lf 2214830097) (lf 1062972117538930708) (lf 2214830097) (lf 2214830097)) (node (lf 15906513037) (lf 7969903268128231079992) (lf 15906513037) (lf 15906513037)) (lf 66528440295481) (lf 1116971880478933008)) (node (node (lf 7315234829) (lf 1004421477313478724) (lf 7315234829) (lf 7315234829)) (lf 9076798002144061571270) (lf 1958111) (lf 524316)))) (node (node (node (node (lf 1089541) (lf 774711499179786280) (lf 1089541) (lf 1089541)) (node (lf 7583686701) (lf 1099000918181838922) (lf 7583686701) (lf 7583686701)) (lf 794719) (lf 3252619)) (node (node (lf 95117487743109) (lf 12214337590) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825541145) (lf 8707628891700623392780) (lf 3825541145) (lf 3825541145)) (lf 13282196226605860028456) (lf 3457359)) (node (node (lf 14429642887) (lf 860290892048072712) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 7305757423382114566186) (lf 1630403) (lf 1630403)) (lf 141303419347177) (lf 1597564)) (node (node (lf 126456052433064) (lf 1004411580500721714) (lf 126456052433064) (lf 126456052433064)) (node (lf 62127843434513) (lf 8707800054874742849596) (lf 62127843434513) (lf 62127843434513)) (lf 141303956283577) (lf 100059853537304))) (node (node (node (lf 882786900221427845) (lf 131952670539816) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7583834129) (lf 1099005865245966440) (lf 7583834129) (lf 7583834129)) (lf 13060808272824844976194) (lf 3490073)) (node (node (lf 13892968591) (lf 16107044928) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648939) (lf 8707709956493916209164) (lf 103916399648939) (lf 103916399648939)) (lf 8255283307) (lf 3490145)) (node (node (lf 3959660571) (lf 860280996711710732) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 8707691962986127622194) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846332147) (lf 92368640737296)) (node (node (lf 128105521160329) (lf 1004410481391730744) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 8707908145663846449220) (lf 14430134419) (lf 14430134419)) (lf 8389615707) (lf 16643981336))) (node (node (node (lf 9740061028098481635332) (lf 94564040310828) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 466995) (lf 7231952413996934955016) (lf 466995) (lf 466995)) (lf 7315693637) (lf 3162411)) (node (node (lf 114909770817673) (lf 13825441870) (lf 114909770817673) (lf 114909770817673)) (node (lf 68723839311931) (lf 7674647256766074994708) (lf 68723839311931) (lf 68723839311931)) (lf 68727060930605) (lf 3277173)) (node (node (lf 1826977) (lf 860288693830090772) (lf 1826977) (lf 1826977)) (node (lf 14027415693) (lf 7231970454783723536440) (lf 14027415693) (lf 14027415693)) (lf 8121147447) (lf 1080943082922835984)) (node (node (lf 1053944578930204810) (lf 1004411581171810364) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 16443449493) (lf 115457138689183988937637950) (lf 136347764326424))) (node (node (node (lf 10403029131) (lf 95663551938606) (lf 10403029131) (lf 10403029131)) (node (lf 16577405111) (lf 7969903241739952013320) (lf 16577405111) (lf 16577405111)) (lf 7986798663) (lf 3522881)) (node (node (lf 12013723795) (lf 136347495694426) (lf 12013723795) (lf 12013723795)) (node (lf 12685099180) (lf 7674728321559367811092) (lf 12685099180) (lf 12685099180)) (lf 16175194343) (lf 3408255)) (node (node (lf 4362346521) (lf 1004403883382341674) (lf 4362346521) (lf 4362346521)) (node (lf 1941645) (lf 8707800052675719594040) (lf 1941645) (lf 1941645)) (lf 66528305946681) (lf 4295196696)) (node (node (lf 130304812884139) (lf 1062972120760156228) (lf 130304812884139) (lf 130304812884139)) (lf 9076798001593970114710) (lf 2105473) (lf 8322023452))))) (node (node (node (node (node (lf 548869) (lf 16643981340) (lf 548869) (lf 548869)) (node (lf 129753983303820) (lf 1004418178912763974) (lf 129753983303820) (lf 129753983303820)) (lf 66526963769369) (lf 8658034801)) (node (node (lf 13624500363) (lf 11677679662) (lf 13624500363) (lf 13624500363)) (node (lf 4362543159) (lf 8707800026287440527368) (lf 4362543159) (lf 4362543159)) (lf 16040911047) (lf 3260741)) (node (node (lf 1946361877) (lf 122607492390962) (lf 1946361877) (lf 1946361877)) (node (lf 516151) (lf 9002947938064399990804) (lf 516151) (lf 516151)) (lf 16040911055) (lf 136352529055768)) (node (node (lf 1319056) (lf 1004421475568648234) (lf 1319056) (lf 1319056)) (node (lf 61028197556239) (lf 8707908139066776682552) (lf 61028197556239) (lf 61028197556239)) (lf 113643491687329514818043960) (lf 774711497837576216))) (node (node (node (lf 106501) (lf 774711503206318120) (lf 106501) (lf 106501)) (node (lf 7583834159) (lf 1062963874087403600) (lf 7583834159) (lf 7583834159)) (lf 1827023) (lf 3178761)) (node (node (lf 1140973575) (lf 12214829110) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023577) (lf 7231952416195958210572) (lf 66524816023577) (lf 66524816023577)) (lf 132506789388457) (lf 3277139)) (node (node (lf 48930482233365) (lf 909832137216704520) (lf 48930482233365) (lf 48930482233365)) (node (lf 178125514752004) (lf 8707709972986590625834) (lf 178125514752004) (lf 178125514752004)) (lf 1153054011731837160) (lf 9663873040)) (node (node (lf 466985) (lf 1004421476105519154) (lf 466985) (lf 466985)) (node (lf 14027448465) (lf 9003074060844199149628) (lf 14027448465) (lf 14027448465)) (lf 141303956185273) (lf 524312))) (node (node (node (lf 1122439) (lf 963862687556223016) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 7969624018563054534664) (lf 1466419) (lf 1466419)) (lf 1925351) (lf 3522845)) (node (node (lf 1140973577) (lf 6443188288) (lf 1140973577) (lf 1140973577)) (node (lf 102816351084699) (lf 7969930265536739541004) (lf 102816351084699) (lf 102816351084699)) (lf 16040960235) (lf 3309923)) (node (node (lf 85835946946058649289785356) (lf 882810539720867852) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035945575395639430) (lf 7674728338052042227762) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16846315699) (lf 6715389541134645952528)) (node (node (lf 10994736881380318601226) (lf 972882535221231672) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16443449555) (lf 8707800060372300988486) (lf 16443449555) (lf 16443449555)) (lf 138004951548090) (lf 113258019799064))) (node (node (node (lf 79174032212100) (lf 113261241024556) (lf 79174032212100) (lf 79174032212100)) (node (lf 499769) (lf 9002839845076273135624) (lf 499769) (lf 499769)) (lf 15906709733) (lf 3244337)) (node (node (lf 936836693155217544) (lf 16107044954) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8389140541) (lf 7231952420594004721684) (lf 8389140541) (lf 8389140541)) (lf 16175177963) (lf 3449251)) (node (node (lf 1237135) (lf 1004413777510744084) (lf 1237135) (lf 1237135)) (node (lf 1663117) (lf 7305793459875714990136) (lf 1663117) (lf 1663117)) (lf 16712130743) (lf 9664413712)) (node (node (lf 4094009387) (lf 891820491177246788) (lf 4094009387) (lf 4094009387)) (lf 1098997070428668052) (lf 2105535) (lf 95661806960668)))) (node (node (node (node (lf 1106053) (lf 6443188252) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 1062958376529264710) (lf 11745452175) (lf 11745452175)) (lf 16644776150) (lf 8657969217)) (node (node (lf 9887652990688889487364) (lf 11677958190) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737953558553) (lf 8707908112678497615880) (lf 35737953558553) (lf 35737953558553)) (lf 1892551) (lf 3211591)) (node (node (lf 1237015) (lf 1004379691844468744) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 6936804527508742930474) (lf 1564847) (lf 1564847)) (lf 1974385) (lf 963877534184423468)) (node (node (lf 11745435783) (lf 860288695843356722) (lf 11745435783) (lf 11745435783)) (node (lf 8191291231262545068174) (lf 8560172059089269456956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905775554777) (lf 11543085080))) (node (node (node (lf 565253) (lf 102265856147496) (lf 565253) (lf 565253)) (node (lf 7583670313) (lf 1044957723190165586) (lf 7583670313) (lf 7583670313)) (lf 106390194929471083827036192) (lf 3178765)) (node (node (lf 5301723143) (lf 12483035194) (lf 5301723143) (lf 5301723143)) (node (lf 16644513974) (lf 8707691942095406694412) (lf 16644513974) (lf 16644513974)) (lf 9150666052579048063144) (lf 3359067)) (node (node (lf 48932092846089) (lf 1044940126038065160) (lf 48932092846089) (lf 48932092846089)) (node (lf 1876165) (lf 8707755008982864412714) (lf 1876165) (lf 1876165)) (lf 1153054011597586640) (lf 79169132396560)) (node (node (lf 7046897705) (lf 1098976173398417458) (lf 7046897705) (lf 7046897705)) (node (lf 1728595) (lf 9002902928456405270596) (lf 1728595) (lf 1728595)) (lf 9445854497302812360888) (lf 136347495432216))) (node (node (node (lf 1237127) (lf 819749694476828716) (lf 1237127) (lf 1237127)) (node (lf 133602945163411) (lf 7674512142180183867400) (lf 133602945163411) (lf 133602945163411)) (lf 1089999768121016514) (lf 3473695)) (node (node (lf 5435957257) (lf 1117024657037197376) (lf 5435957257) (lf 5435957257)) (node (lf 9224227824150620029098) (lf 8707908114877520871436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040943819) (lf 3178861)) (node (node (lf 270359) (lf 1004421473555382284) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 9002920932959310135346) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121131123) (lf 774698309066784784)) (node (node (lf 102815948431499) (lf 1062950674377728056) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728661) (lf 8707800062571324244042) (lf 1728661) (lf 1728661)) (lf 14020088513050675347516) (lf 136347495645208))) (node (node (node (lf 92368641532036) (lf 136350985551916) (lf 92368641532036) (lf 92368641532036)) (node (lf 499733) (lf 7305793433487435923464) (lf 499733) (lf 499733)) (lf 15906676933) (lf 3506487)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (node (lf 4094009373) (lf 7969822183543728963604) (lf 4094009373) (lf 4094009373)) (lf 132507057823917) (lf 3375485)) (node (node (lf 8191210140627507527822) (lf 1044940126843371540) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027366541) (lf 9002893914660080746552) (lf 14027366541) (lf 14027366541)) (lf 16577781943) (lf 9664692240)) (node (node (lf 499757) (lf 936856487451033668) (lf 499757) (lf 499757)) (lf 48934106488855) (lf 2023663) (lf 95665833492508)))) (node (node (node (node (lf 1204359) (lf 131949717749788) (lf 1204359) (lf 1204359)) (node (lf 3154485289) (lf 1004421477716131914) (lf 3154485289) (lf 3154485289)) (lf 12765696389844703002650) (lf 3162371)) (node (node (lf 95117487743115) (lf 95665833902126) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362543145) (lf 7674512144379207122956) (lf 4362543145) (lf 4362543145)) (lf 13282160193960349040680) (lf 3195211)) (node (node (lf 12282159251) (lf 860285394489851912) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 8560118005998136262698) (lf 581699) (lf 581699)) (lf 7584161873) (lf 14362894422)) (node (node (lf 12282355847) (lf 882810542271004722) (lf 12282355847) (lf 12282355847)) (node (lf 1712209) (lf 8707755018878469062716) (lf 1712209) (lf 1712209)) (lf 136905775325369) (lf 95663954444312))) (node (node (node (lf 10000375941) (lf 113260972589096) (lf 10000375941) (lf 10000375941)) (node (lf 4362412049) (lf 1099000919121363032) (lf 4362412049) (lf 4362412049)) (lf 942183) (lf 3326221)) (node (node (lf 13892706443) (lf 14362001472) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 7453331359479384997900) (lf 1531963) (lf 1531963)) (lf 1117024664621449384) (lf 3408225)) (node (node (lf 84628054252196339615170568) (lf 1098983321566609416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12027736550504854511682) (lf 6936804531906789441586) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8255332435) (lf 6346436645261274316816)) (node (node (lf 12416524425) (lf 860290895269298232) (lf 12416524425) (lf 12416524425)) (node (lf 12470512451469747699730) (lf 8707800059272789360708) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 9445854496202495295672) (lf 737304))) (node (node (node (lf 22541666230281) (lf 102266124582956) (lf 22541666230281) (lf 22541666230281)) (node (lf 133053122240658) (lf 8707628889501600137224) (lf 133053122240658) (lf 133053122240658)) (lf 7047258181) (lf 3227941)) (node (node (lf 88520417976457) (lf 13825212494) (lf 88520417976457) (lf 88520417976457)) (node (lf 1548349) (lf 6936777493816350752788) (lf 1548349) (lf 1548349)) (lf 15772246187) (lf 3342701)) (node (node (lf 1319063) (lf 1004396185324437524) (lf 1319063) (lf 1319063)) (node (lf 14027415749) (lf 9002983983354093436978) (lf 14027415749) (lf 14027415749)) (lf 16712114405) (lf 102264245534736)) (node (node (lf 837765199746654346) (lf 882810542942093372) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 2007257) (lf 9002983999846767853648) (lf 2007257) (lf 2007257)) (lf 1056879) (lf 8322285592))) (node (node (node (lf 5033271307) (lf 9150666019036560490540) (lf 5033271307) (lf 5033271307)) (node (lf 11437512784544570728470) (lf 8707745983091911983112) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 7986815079) (lf 3408193)) (node (node (lf 10403094675) (lf 1117005965339394126) (lf 10403094675) (lf 10403094675)) (node (lf 12685099180) (lf 7969840197942238478356) (lf 12685099180) (lf 12685099180)) (lf 1957999) (lf 3539325)) (node (node (lf 4362346525) (lf 1099000914557960212) (lf 4362346525) (lf 4362346525)) (node (lf 1941701) (lf 8560199078488010473528) (lf 1941701) (lf 1941701)) (lf 70926621122649) (lf 79173159485456)) (node (node (lf 7315365933) (lf 1044942878508122180) (lf 7315365933) (lf 7315365933)) (lf 8191327264458147414166) (lf 1958079) (lf 6442975260)))) (node (node (node (node (lf 872488965) (lf 94569274638376) (lf 872488965) (lf 872488965)) (node (lf 4362461225) (lf 1004418179583852624) (lf 4362461225) (lf 4362461225)) (lf 778331) (lf 3285391)) (node (node (lf 9731940485) (lf 963870381587300406) (lf 9731940485) (lf 9731940485)) (node (lf 8120639529) (lf 6789203536828359393292) (lf 8120639529) (lf 8120639529)) (lf 136905372803303) (lf 3211601)) (node (node (lf 14429905047) (lf 882810539452432392) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 7453331375972059414570) (lf 1663171) (lf 1663171)) (lf 132507057856721) (lf 79166716444688)) (node (node (lf 126455515512966) (lf 909832140035276850) (lf 126455515512966) (lf 126455515512966)) (node (lf 62128917192721) (lf 9002947960054632546364) (lf 62128917192721) (lf 62128917192721)) (lf 136905641238745) (lf 12214255640))) (node (node (node (lf 1105927) (lf 136350717116456) (lf 1105927) (lf 1105927)) (node (lf 11216124835161132335144) (lf 1099005867393450088) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 1892581) (lf 3375389)) (node (node (lf 7600842263877932630150) (lf 16643981376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648923) (lf 9002857861673805905932) (lf 103916399648923) (lf 103916399648923)) (lf 7315742795) (lf 3514795)) (node (node (lf 6107144219) (lf 860285394758287372) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 9002839868166017318962) (lf 118211393151111) (lf 118211393151111)) (lf 16443662515) (lf 7600815242275805528080)) (node (node (lf 127555698237576) (lf 1004411580903374904) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605092909203) (lf 9003074065242245660740) (lf 133605092909203) (lf 133605092909203)) (lf 8389615675) (lf 1015832))) (node (node (node (lf 9740061028098951421956) (lf 94564442964012) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 499763) (lf 7674674271766769500168) (lf 499763) (lf 499763)) (lf 893029) (lf 3195179)) (node (node (lf 720655664502898824) (lf 14362083414) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4094124061) (lf 7969795161945964691476) (lf 4094124061) (lf 4094124061)) (lf 110016824881924623630630956) (lf 3309941)) (node (node (lf 1269911) (lf 1004403881905946644) (lf 1269911) (lf 1269911)) (node (lf 1663173) (lf 7674692312553558081592) (lf 1663173) (lf 1663173)) (lf 7986667575) (lf 1116971880478670864)) (node (node (lf 1053944579064422538) (lf 1004421476776607804) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 2007237) (lf 2105595) (lf 11274616860))) (node (node (node (lf 11476770955) (lf 95663954591790) (lf 11476770955) (lf 11476770955)) (node (lf 12282388631) (lf 8560199052099731406856) (lf 12282388631) (lf 12282388631)) (lf 16040927463) (lf 3547567)) (node (node (lf 12013756563) (lf 1117024657037197408) (lf 12013756563) (lf 12013756563)) (node (lf 1548460) (lf 7969876226739257507860) (lf 1548460) (lf 1548460)) (lf 16175194319) (lf 3441023)) (node (node (lf 6509830169) (lf 860290894329774122) (lf 6509830169) (lf 6509830169)) (node (lf 1062963874826322060) (lf 9002947957855609290808) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 70926621024313) (lf 117653515763736)) (node (node (lf 130303739125901) (lf 1098986074036666436) (lf 130303739125901) (lf 130303739125901)) (lf 1777753) (lf 8658067577) (lf 13825064988))))) (node (node (node (node (node (lf 90119) (lf 1015836) (lf 90119) (lf 90119)) (node (lf 129754989961356) (lf 1004421477447696454) (lf 129754989961356) (lf 129754989961356)) (lf 1549304248956297302) (lf 8658034785)) (node (node (lf 7453250302387237781643) (lf 11677728814) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655833) (lf 9002947931467330224136) (lf 3825655833) (lf 3825655833)) (lf 1958119) (lf 3293509)) (node (node (lf 1946329093) (lf 107764958093380) (lf 1946329093) (lf 1946329093)) (node (lf 516143) (lf 9002983966861419020308) (lf 516143) (lf 516143)) (lf 16040911023) (lf 8322048024)) (node (node (lf 368681) (lf 1044940128319766570) (lf 368681) (lf 368681)) (node (lf 100949364644900102929432590) (lf 9003056044246666379320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 113643749955258445145505848) (lf 11274616856))) (node (node (node (lf 4630618117) (lf 95668786282536) (lf 4630618117) (lf 4630618117)) (node (lf 7583686673) (lf 1099000918584492112) (lf 7583686673) (lf 7583686673)) (lf 70925010280529) (lf 3211529)) (node (node (lf 3154255887) (lf 9150666024534118629430) (lf 3154255887) (lf 3154255887)) (node (lf 66524279021593) (lf 7674674273965792755724) (lf 66524279021593) (lf 66524279021593)) (lf 136904835899561) (lf 3424599)) (node (node (lf 48929945329673) (lf 936853734980976648) (lf 48929945329673) (lf 48929945329673)) (node (lf 1459221259480481796) (lf 9002857878166480322602) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1085498367919587536) (lf 79171279847440)) (node (node (lf 335881) (lf 1044940128856637490) (lf 335881) (lf 335881)) (node (lf 132505178595473) (lf 7674737355146901635140) (lf 132505178595473) (lf 132505178595473)) (lf 141303956054201) (lf 117653516058648))) (node (node (node (lf 13355786375) (lf 783720897457799212) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 6567707497755597504520) (lf 3959873587) (lf 3959873587)) (lf 1990887) (lf 3359007)) (node (node (lf 1140957193) (lf 131948912312384) (lf 1140957193) (lf 1140957193)) (node (lf 138001260109995) (lf 8560226075896518934540) (lf 138001260109995) (lf 138001260109995)) (lf 16846266603) (lf 3211625)) (node (node (lf 10478020867438799962132) (lf 1004410478438940684) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466157489704943750) (lf 7969876243231931924530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16309182643) (lf 774698305040252944)) (node (node (lf 102816082665643) (lf 1004421476508172344) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564352149) (lf 8707836089169320017990) (lf 14564352149) (lf 14564352149)) (lf 68727329366077) (lf 117654187327512))) (node (node (node (lf 756683911430455428) (lf 117659287601196) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 466965) (lf 7231970428395444469768) (lf 466965) (lf 466965)) (lf 16443580645) (lf 3326257)) (node (node (lf 1204243) (lf 16107044960) (lf 1204243) (lf 1204243)) (node (lf 35738221912093) (lf 7305739396888977145876) (lf 35738221912093) (lf 35738221912093)) (lf 132507057873069) (lf 3539321)) (node (node (lf 1826967) (lf 1004417076045676564) (lf 1826967) (lf 1826967)) (node (lf 15906463885) (lf 7674728341350577111096) (lf 15906463885) (lf 15906463885)) (lf 16577880279) (lf 9664462864)) (node (node (lf 3020251149) (lf 1004411581708681284) (lf 3020251149) (lf 3020251149)) (lf 48934106587207) (lf 2056439) (lf 11677319196)))) (node (node (node (node (lf 1138821) (lf 131948912312348) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 1062972120894373958) (lf 16040452267) (lf 16040452267)) (lf 50033349713947) (lf 8657838145)) (node (node (lf 9887652997286160605194) (lf 9150512897748741242926) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 66524816023607) (lf 9003074032256896827400) (lf 66524816023607) (lf 66524816023607)) (lf 1908841) (lf 3260743)) (node (node (lf 3691192343) (lf 860268901815189512) (lf 3691192343) (lf 3691192343)) (node (lf 4362575929) (lf 7453313361573549899818) (lf 4362575929) (lf 4362575929)) (lf 62129722695761) (lf 107213927219244)) (node (node (lf 15503581353) (lf 1004403883919212594) (lf 15503581353) (lf 15503581353)) (node (lf 8781650092566125297806) (lf 8707746011679214305340) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905775554745) (lf 1116987273641295896))) (node (node (node (lf 9463472261) (lf 11274813480) (lf 9463472261) (lf 9463472261)) (node (lf 4362444817) (lf 1099000918718709842) (lf 4362444817) (lf 4362444817)) (lf 843877) (lf 3195149)) (node (node (lf 11745239183) (lf 136351925076026) (lf 11745239183) (lf 11745239183)) (node (lf 136351858475176) (lf 9002839847275296391180) (lf 136351858475176) (lf 136351858475176)) (lf 1080992019110461608) (lf 3391835)) (node (node (lf 84626873552489231146975240) (lf 1044957718224109576) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613957) (lf 8560226092389193351210) (lf 1613957) (lf 1613957)) (lf 1990771) (lf 9663905808)) (node (node (lf 7046766601) (lf 1098983324385181746) (lf 7046766601) (lf 7046766601)) (node (lf 63228026216531) (lf 7969903274725300846660) (lf 63228026216531) (lf 63228026216531)) (lf 9445854497302812229816) (lf 8322023448))) (node (node (node (lf 13355901063) (lf 100067101294636) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 9002677715489687502856) (lf 133603213598867) (lf 133603213598867)) (lf 1876069) (lf 3522847)) (node (node (lf 79724190736521) (lf 131949717749824) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150620029082) (lf 6789167512429386874900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040943787) (lf 3195245)) (node (node (lf 221207) (lf 1044940126306500620) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 7969930286427460468786) (lf 15772278987) (lf 15772278987)) (lf 8389599349) (lf 783705504295010320)) (node (node (lf 129204227498123) (lf 1062972119954849848) (lf 129204227498123) (lf 129204227498123)) (node (lf 14161584277) (lf 8707836091368343273546) (lf 14161584277) (lf 14161584277)) (lf 14020102025498824900668) (lf 8322236440))) (node (node (node (lf 1138699) (lf 11543740460) (lf 1138699) (lf 1138699)) (node (lf 958525) (lf 7674728314962298044424) (lf 958525) (lf 958525)) (lf 16443547845) (lf 3359035)) (node (node (lf 5570256915) (lf 16107143280) (lf 5570256915) (lf 5570256915)) (node (lf 8389107757) (lf 8560117993903508357140) (lf 8389107757) (lf 8389107757)) (lf 16175177901) (lf 3391869)) (node (node (lf 1318945) (lf 1044957719029415956) (lf 1318945) (lf 1318945)) (node (lf 1941713) (lf 7969885253729721565240) (lf 1941713) (lf 1941713)) (lf 16577650871) (lf 8855364976076177129488)) (node (node (lf 368653) (lf 1004417079266902084) (lf 368653) (lf 368653)) (lf 103367511432038939215151126) (lf 2023647) (lf 12214255644)))) (node (node (node (node (lf 1204363) (lf 6420241649148895789096) (lf 1204363) (lf 1204363)) (node (lf 4362461229) (lf 1044946177043005514) (lf 4362461229) (lf 4362461229)) (lf 12765696389844702937114) (lf 3187075)) (node (node (lf 9731940491) (lf 1116988373421981742) (lf 9731940491) (lf 9731940491)) (node (lf 4362543129) (lf 9002677717688710758412) (lf 4362543129) (lf 4362543129)) (lf 13282196222757368004648) (lf 3293515)) (node (node (lf 14429642899) (lf 1004400582565707784) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 8707691958588081111082) (lf 614467) (lf 614467)) (lf 132507192107241) (lf 1597536)) (node (node (lf 15503646895) (lf 1004410480989077554) (lf 15503646895) (lf 15503646895)) (node (lf 62128917192783) (lf 8707773033276978577468) (lf 62128917192783) (lf 62128917192783)) (lf 141303956283625) (lf 1116988373152940056))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (node (lf 7583834153) (lf 1062977068226936936) (lf 7583834153) (lf 7583834153)) (lf 843843) (lf 3326229)) (node (node (lf 11745222791) (lf 737344) (lf 11745222791) (lf 11745222791)) (node (lf 67624059232299) (lf 7674692288364302270476) (lf 67624059232299) (lf 67624059232299)) (lf 1925227) (lf 3440993)) (node (node (lf 84628054252200188107210760) (lf 1099000913752653832) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12027664488512300269574) (lf 7969822200036403380274) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7718199347) (lf 6420223621556246741008)) (node (node (lf 15637881001) (lf 1004406083345154104) (lf 15637881001) (lf 15637881001)) (node (lf 12470512453668770955282) (lf 9002947964452679057476) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8389615731) (lf 786456))) (node (node (node (lf 9739988966106397196292) (lf 11543248940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133053390676114) (lf 6789203534629336137736) (lf 133053390676114) (lf 133053390676114)) (lf 860261) (lf 3309861)) (node (node (lf 114908697043081) (lf 131955220676686) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362575931) (lf 7231925398996240449556) (lf 4362575931) (lf 4362575931)) (lf 9224444023324234301610) (lf 3285391)) (node (node (lf 1319055) (lf 860285395295158292) (lf 1319055) (lf 1319055)) (node (lf 1712331) (lf 9003056040948131495986) (lf 1712331) (lf 1712331)) (lf 136355885498596) (lf 9664200720)) (node (node (lf 1053944579064430763) (lf 1004410481660166204) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1777813) (lf 8707908152260916215888) (lf 1777813) (lf 1777813)) (lf 1007735) (lf 1117024657037197336))) (node (node (node (lf 5033517067) (lf 1080958476891324460) (lf 5033517067) (lf 5033517067)) (node (lf 12416639155) (lf 9002893888271801679880) (lf 12416639155) (lf 12416639155)) (lf 7047274567) (lf 3440961)) (node (node (lf 12013707411) (lf 117656066457686) (lf 12013707411) (lf 12013707411)) (node (lf 12685099180) (lf 8707709960891962720276) (lf 12685099180) (lf 12685099180)) (lf 7584211023) (lf 3359103)) (node (node (lf 6509830173) (lf 860285396771553322) (lf 6509830173) (lf 6509830173)) (node (lf 1613965) (lf 7969930289725995352120) (lf 1613965) (lf 1613965)) (lf 66528306077785) (lf 1116971880747565072)) (node (node (lf 7315234829) (lf 1044957722250641476) (lf 7315234829) (lf 7315234829)) (lf 9076798002144061571222) (lf 1827007) (lf 131948912050204)))) (node (node (node (node (lf 1409359877) (lf 774711501327269928) (lf 1409359877) (lf 1409359877)) (node (lf 3154452497) (lf 1004421478118785104) (lf 3154452497) (lf 3154452497)) (lf 778327) (lf 3293443)) (node (node (lf 11611021453) (lf 1116992771199598646) (lf 11611021453) (lf 11611021453)) (node (lf 8120639513) (lf 6936777489418304241676) (lf 8120639513) (lf 8120639513)) (lf 132506789404841) (lf 3293521)) (node (node (lf 963870385950048390) (lf 1004410478170505224) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 7674692304856976687146) (lf 1728707) (lf 1728707)) (lf 141303419347153) (lf 756683904919994384)) (node (node (lf 126456052383878) (lf 936853737799548978) (lf 126456052383878) (lf 126456052383878)) (node (lf 1513271052884099088) (lf 8560262131081817030716) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 136905641238713) (lf 1080963973643681816))) (node (node (node (lf 4764803079) (lf 11275305000) (lf 4764803079) (lf 4764803079)) (node (lf 11216124825265393434640) (lf 5460866824533992112136) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 1925349) (lf 3391773)) (node (node (lf 1187857) (lf 1015872) (lf 1187857) (lf 1187857)) (node (lf 138001394393267) (lf 7674728317161321299980) (lf 138001394393267) (lf 138001394393267)) (lf 7315742763) (lf 3539297)) (node (node (lf 6107389979) (lf 1004400582834143244) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442498) (lf 7969840214434912895026) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16577880275) (lf 8855193839290336739344)) (node (node (lf 10994736881380318609451) (lf 1004413779926663224) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1089988771729391762) (lf 7969903275824812474438) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8255135803) (lf 963883575726948376))) (node (node (node (lf 92918464454791) (lf 1080958476085624876) (lf 92918464454791) (lf 92918464454791)) (node (lf 417813) (lf 7969822176946659196936) (lf 417813) (lf 417813)) (lf 7852564549) (lf 3244331)) (node (node (lf 936828446616682632) (lf 131955757547606) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389107771) (lf 8560090972305744085012) (lf 8389107771) (lf 8389107771)) (lf 13429734148749317144620) (lf 3252619)) (node (node (lf 1269903) (lf 1004406080929234964) (lf 1269903) (lf 1269903)) (node (lf 15906463941) (lf 7969840217733447778360) (lf 15906463941) (lf 15906463941)) (lf 16712130803) (lf 79173159223312)) (node (node (lf 1417261) (lf 1044940129527726140) (lf 1417261) (lf 1417261)) (lf 1613973) (lf 2105591) (lf 963862685005709340))) (node (node (node (lf 13624254603) (lf 1080959575597252654) (lf 13624254603) (lf 13624254603)) (node (lf 16577388723) (lf 8707773004689676255240) (lf 16577388723) (lf 16577388723)) (lf 16577798375) (lf 3178821)) (node (node (lf 14161436819) (lf 131949717749856) (lf 14161436819) (lf 14161436819)) (node (lf 1564735) (lf 9002893894868871446548) (lf 1564735) (lf 1564735)) (lf 16175194287) (lf 3473791)) (node (node (lf 4362346513) (lf 882810541734133802) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 8560262128882793775160) (lf 1695823) (lf 1695823)) (lf 66527500640313) (lf 6442680344)) (node (node (lf 130304812884109) (lf 1099000917779185732) (lf 130304812884109) (lf 130304812884109)) (lf 66526963769431) (lf 8658067569) (lf 14362001436))))))
set_option maxRecDepth 524288 in
private def p19843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abe37886ae8c9b1be4326461f8df2187a356c6f90d5919be37c866e8cd31be433446c58dae1b6a355c6d70d55199636f86648c631b7c318469d8dd61a72331c6eb0cc5192e374864a88431ba421046a38dd21a8a2edc6ff0bb51b0e38085da8d831bec2ed464f8dfa176a326c6f70bb510ee361843a8c971b0421d46478d8a10ea0a8c64d02a118fe32781508c47192c0a8461f8c8e0542005c6230015185630f800a88431854005441f82ee106c21586b50de218fc09d81470dde16f42e486b30df219bc13182b986060ae220ac41d08290fbe20f83ee870f10841c343b786320eda214c41b0851319e0c18c66980f12346034c3b898630ea60bc547182d0e4e212839286a70c741a9438d884a0e321c5c42507150e46212839085a70c2416942cd86120b32165c30905950efe18f83be868b0c6c1a243fb88460fea1fcc42307f10fde21183f685030c2c140434786360d1a1a1c31b06850cfe18d833e86830c6c1a043f388460fca1fac42307e902de18d80b69803108c6004c0d8616303263bc4670aad31d627f852a98e704cc638c6b70c731b9431c42138332067c24382128c9319240a84c6f80560ca2636c4470aad19ae372866a98d713fc29246dd8d0e1b72245c48b090616b2634c5f9042205b205bc051091a0d1a059c0b701660062194c3130651319e20d860f08511d6e115822d0eb5314e6338c5310571e1c146882a98a70a846294c678f4a226c148882e98cb11942584c6382ee1afc0a386458cfa1912216c41b0859318624184b098bf13ec27c844c8dc71b9437144ad890612b262ec31d09aa1132167c309059d316e62a8c5698b300540314c57808a067a62ac48b090e17e2629c79d05161e92628c6c90c531ac43144c4f863612041a14c4d8906066a168c30905a1312e26a808503b531262fe854f0b91311e22a8496988b141c281844c88130f9c2044c4380e6070a195c1eb06553106201840111d130fe22a8328987b222c45e82230ed5290606580cd14810c9e0138326987701dc0e1432b88b612fc1898073004e0caa343c6b10d0d30e623585568c6f19c431b45c5888a111c2e24bed891a2fb261bc0af01c130ce301831098630c4c193c45b064d30963638650983f0c6c2128423068d039603b81c081bf03940ab80de977b118422e8bbc982f03fc1df4273860a09ca60ac4430d0130260118326980f09dc5f6424d80322fc4126828097071ad45afc6f10c7d01b6202806c966f02bc0714aed827a105a1c7c42501760e3a368c0af01bd1aee33c865b8d7a1aea313c03517f20062310c3090b8613e42fc461b8a8e03fc12a4617831216d602c846d8ca6110e375862683eb13fc29441bf8882113c2218b7f08ca119c5c08b830b6a07d41378b5f0c42307c130846d166e19fc34182570c2e186c15a82bb0cb61b4458984bf037e088426f462188862dfc2328c148b6b195c310868708db110c5bf846916d20c4c0168c3083eb110c5bf846916d200b42338b8308ca2e04227843f0312077c0f48c0903e9110e2218a5f035e008422785b508da2e040f881890caa186c3188c3316e6309403a808d01922ff22dac44314be06bc60b8b8308822da42da827104de09845768b5f166e03dc12b82bb1626301c5548c19806a042a2dac44314be2da40108c3316e60c5c2278c188b6316d42ef85b0986730cc1898c36986730cc61bc35d16d130d66098654986730c434386210cae0c842218a5f182e2e0c247844108e206bc1b3827104de09845548aed16be2cdc60380f704ae0aec5894c31889e0c9a617c1af031130b600e80c9011930ae30d86d109bd30a60d481e10311110e60b8b830886005c007827102162bb2191c3130645309e28884de984b0ddc5544443982e2e0c02284429847143c610c4bd09bd110e221827104c22bb459b803101ee006260fc27104c22bb407b8b36983b1a0c609c6df0da107d60fa826118262c4a60dc5110929305e227846f16d20c4c0168c171833195c3108687064d305e2378b69005a113c608846b182b07c45c04c1383b62d7c15d8b36982306a40c44c0f81ee042a195c1c30cb6185c33f832a981b15bc08e82809817031c52f4c0983d207dc589807d1551301e01381e7180b118c0c44c038a36145c2fc4c018ade04741fb4bff82a21abc378864897fb0da45bb4bfb8b16165c2fc46e1874613f4294406d860a043c2ad82750b0e19a437c86e080d701b4006806a8b2316442d185f889c701340cf44e189c610c4270452d97f2042a293c5270bc214b25fcc0f501e605b21c7c509071d2fd61868212800b00140018bf497ef10941c746938dd21a4a345c6170d151b1e374865a8d4b1a3434a461d8c3a1a92000c005000211dc19c46198c321b1a346c6190d192fd625e834c8d2f188434b465f8dbe197a5f9c117023600625f8c119022a00625f7c52908ca14aa5f6c051033d227e07b82548f43017c03080188f371e8444f829f05121e6a44fc7a1113e0a1c3d647a185320a1414b87a0953707c40f781e115352fae28a851317092fa607b8be78a7a09525f1c27705592f86223824b03412cd65f08be316692f9654f826115792f8e134825b16852f861328be0966b2cd45f0c26f04ba2cf259acb3504c22d8a5efc5130a2a2e8a5eec049009a05b2192c313064928fe0108029004a28fa5edc1830621) (ReplayFast.packedGroup 6 0x77c68c81ef03c225fc49d83791315255e687895712b6097c4c6495784ce255a487c0290042243a6a0c37113d934fe185830d0906068465ac00d196927461f189d09a7b226c14988bc92ff077c0f08d1912fd34ee2ce84aa92af096c6878956982b01cc03a89e992fe34a44f4402380460ca460a805892f3077c0f08d1912f134e62b8879a83871b1c0e149d5807e275269acd0f134d3466184830b061a075c68c81d49907115c23189f493bf205c111881a8927186424949d986120c2c07b825880b700fc02d49d5818e01624dac3db0b6507961848d0f03ca265412e82f913a90796184802d03ca097412d8991136a0bdc0ef8c82936b00b468e89df13b226d4643891b1a5a0ca2643c1b51a0126460d1830b03520aac4e441e59a1e269c0f281a3035e340448a41e599ee0c240ef8c8712ee079417b89909a4b06241a681df190e25da691cd0f1a3a0c2c1868261005a26644d58d350332068c69c8d2183e20622508c30906160c340cc819b002a34924fecd1d06120c2c1868a1113fa343c4d5802d1a46111469a8199034634e40c481df03d2348269cc1a308ee34de3298619183534d66918445005a0c241868013008a077448a8977035e34bc0f481889a4700b4184830b061a066c0d081a30026011448a8d2f0312077c0f48d229a1f0c24185830d04a609442238015034127f6184830b13fa343c4ca4a1186120c2c4cc8d0f142134ce039808c9a63186424a4d2f8cae1a1c3584d2d804211dc01f86890d0218ac32c861900b2062411984949a570c240c4825d03be0bd44f04d2986120c34646c4d5010a0772336cc8d0cd9349e0d08d25888e0962236c46d0311348e0ea89769a43075c4bb4d1f8aee1eea68ec30b061a346e24680510341346622280130341345e023834489bb304c26e4d158c620232643c309061a321a689c3a901c134462288c269a1f14f412946318c621952686c6530c321954609845703e2144426f84330925342e23b803f0609342623b8c469a0f14dc07883b49a0b0c2417c4d0386160aaa680c30b061a33fe022819899d7100c6754cfd85ca1af267dc2df05ca22a267cc6690ce5235667c8cfb11aa0e6c3b34cfb873a0e5c3b04cf98ed2235c1cc88e699ef00b4641c3231906062267ac44706860ef41fd4cf38c2212a429245418a8a1502678caeb04e22df2658c019016632c2677cbf50396063c2264ced8bbe17b4292488f8c02223a675c1110ab20fba674c1a714d5339e37785ce94c3069c0d48a608c4f01f431348d991b223b2672c3971005338e1fe840507fe0fcc3d94bdb82ee04f45ed842899970a4c6654ce1874a0d0a66fc29319bb043c2ad827499b707bc5564acd83de2b3266cc7b71883310446e4acb83e207bc5654cd789b6173a66ac11d07f504de0be813699a7334447084050f6533461ff84010f75332e0878cca8f931f6c1ff87c8999f00cc0344ccd801e004c0344ccb8c0e05f42028136999305ec1728603052e0c4265ec5dd0b82170c5f7844c99731d741cc88c091b30e5c46c4cab8a1202ec1c846dd8dba1542320c1131971188e65e8b34896b01f418144b399560ca2181c4cb03b105163b5839911b10316259843d0969030e09d830302e603140a280c3018e188c31c812e818b190431e86390c3e03140974cc789a6076a662c147029e04ba661c10502e2051a660c5bb0b9532fe01880648d731a6c35c4cbd81ee094265dc11d07f1223e21486ef0b9102a605480a7111d1bc630086f0997315741394c4b871e312c37d4cb78d660cea65ac015021519263248146996700d40514cb183922fd2657c48d00a20d12656c1c70df702ec37d4cab892e32a630c8680994f02140ec4c958612325264ec6ef085107360e68c9c994b13bc1034ca38d5e1ad230ac0f10c2932863218678993f320c1944195832a327612480189937027c1034c998c6a1b5264bc5670bf132562e082cf0a8315042fc4c93892e324630c8652991f19e4646c65b0859322e02380649913180419d4c878996075a642c5cb18e31b5c33a4137885a31c409b46cf8c321b3a641c6590d11026e030809b01bd3206188863b026d31fe276844c8deb1bd41fd4c7d89de149a63dc18b0f35093e2e08141049e0b4a63cc0af18d3071c5fa46f58c360b4a324cb5f0c91191632286f4987f01140ce46f18de20cea619c483033930a62dd8416981302bc5fa4bdb97060522576c0af0df91d6e35d833a8e03119c258463b8c7619e237fc0af038e1bf627f8bf48df714245fa46f988d2120425846f78c3a1a1220ac5bb08291bc62e586ef8dae1ad2323c3290d0e191a30ac6150c8d1bae30084288dd303fc2a382568dcb18e409b46df861a31a2126c30b049901b6149806c8db708a43ad46d9804630fa35ec30118651ac61898c0881cb130c072442b883a2bb21a6c45718510cee20d842a866b0c5419a4305862a0cea13ac30504e90c1e18b834c84170c1c105467d86022f6a188c301062119ee0158324876b0c641da4337862a0cda19cc31506710ec618c83b087670c641d94413883a104a20bc41d082d18fe33e863e8ce319f433d46438d7a190a31dc6bd0c75002e338800a8ccf19c433346598ce2196231ac6710c6918ae338862a8c2b1ac430a469f8d621a7a319c6b10c651a6e36c869a8cc31b6433046a78dca1a9a36bc6f10ddd)) (q (ReplayFast.packedGroup 6 0x1094211876311ba0e64469493d88461eca236c1830c1e16ec1728cfd18e2172202ec01d018e07bc236805c926315c4211840518812436211842512a2115449e894d129e25b4498802d06521a2432c8189129224344bbc03112e30114034494992a215fc4a081b50d1219640c4895108461094486c90d016e24d44a4493192da254422a893092db06a44a849319262256e36486870645253e49c894f04e2254a4a7c93912a2253c2b8802b08aa0ca43408619035224c24abc2770555253e49c8c390a7a097c49f493d927a25424a2c31f182d24f60d4802d08aa0ca43408619126224ee2118571081924d634086190d1218ac23b803f092a08cc02c4341808e0d02498c423084a3424496c0b71291249e22a81a919ed116e30085ce81db12f422d80ec8ffb33943fe492588aa0eac2868921864624766548494923706cc60d491589061a62489c0cb0119241e1308271148d1bde228868d19220622373c07501191aa603a84bd060d1a6613b819e8d2b11dc24b44df84ee09521a4c56f19a90796016832481e303c429b83b683c719c437340ed8652307426f40c186521bdc1da40779a1e03040f2869901da01dc1a48457127a26541b98d2313f903060f280c100421a6403b834908ae078c68789ab132a34bc17fc1f70311078e0f181e58d320da407640c19a1e241c34c80770692115c0f280c1132a0ca4344865903120d3469281f105fd03060f280770d3203b41a4845701820dac1aa81891356267432a8511097a30aa0f2c69901da01dc0168025132a0db449e40ed81da077c68c80770d52078407641e38692115c4c681e481db01dc076834908ae1a540f180210312194432b86530d1618a430c890e83c7078c03b834908ae26344898029004a24540f28d0f06f224f248ac07706160c344d5893112e201144ec84470341244e1a4869508ae0624329861907251a5603b8d1d0d29243e23b803f092a01641cd8338920f01dc184830b061a111422481a1002a011412c891485ff01dc184830b061a26ac4c5893103ba011400b8d2683c701dc34c82ff1a5207c40f18907097e1aa2483c34900ee347436786948d53343c4bb42ff80ee347417f86959a1e266230acc3509bd0bfe03b834903c607c436784bd1a1e26720f1c07701db343c4cf407780ee0ddc07686150692115c68e82ff0d32062434a86551826078c25f84bd130234a4500469983520d2234ac34908ee0bfc076861508ae34dc0c4468d88ee143c24a42ff85fe347450680ed00ee18541a4845703520624329861907260da4512439388ee1a9217fc37500ed03b603b80c186421a3203bc0770182077c68c81ef03c224ea060c0770c2a0d2422b8d1d05fe0e4c02981af0312194432b86530d1618a434386190d62241c4f289451a920c5423b805b182a0c1402c849702f2044421080c101da03c431f86a919d50e4e30a834908ae0e4c0c481a304ba3404682891a872701dc30a834908ae195c34383290caa304c32b8633128a305404680cb07260dbc4f640778c2a0d2422b8d1d00ee1a544f284770d32247468081a3031219543298c130c320e4c1b989ed0d4b145424a4699869234744f2847708ae06bc01f81890ca2195c329868b0c52186419c8059092a0e6c6a0469580ee18541a4845718220d2422b8c9e80ef01dc643825b12f101de30a897f03be34641a484571a3a0ca433f86930d2a248448981e912620d9c1b98925124e01dc2618381060d1a56344865903be346430a834908ae263468e81af1a5a26040f281e91a551a360f8895a8c2b0084016825b04c21854487891d07c624d230acc87137227444ab43938692115c4fc8c27097e12f44f44349931a0d2464389c904b634d21a4c98d0c2a0d241bd8a36869326341a481df03d226421a4c98d125a1854352834913ea1ac4344865900421dba1a4c98d072618543528d1d141224b401f802106420db41b08a21142e0e041a4898700ee07a434683068693185468c809f06911a36185830d0d321a5432c868d03120ce40d1847303351a964c68c8308ba0de451b4615931a24b44a78615146e1a94218896c8d4b26344a789a70c2a28dc49686a5096e28444c384c3142e0d7c0f24a11934e0084184830d03ba01bc0d380c71a2a06224d3c98d03be079c4c8cd19130d25b64c68d1d141200fc2178c8306d60d7c5108a17070201d46a283388d4b263430a8a37129e24b401086a5031206ac4c846a5931a347450486510cae1a4c34386b113ea0dac1af8a21142e0e0403a83068c2b26344a7892d004211740fb86a5142e01d430a86570c661a1c6168a2106d20ca44fa4615931a0e4c0fb845d1a3a282401f8021062a0c2c18681890346066c5088473134e098412f8a3b12da0f4451585370c291a964c6894f03ee117449680211a52261c352876f834e0622352c0730cae18cc2f2c0c701190e4e25f84bd130e34a450b4001870200143528000869326344fa834906c2285a1a4c5f51a3a05a41a483930bca263426c852513ea2824496836d1442144c1c080cd0edd078e228851109be077c0f181f31a3224ea6a7c51103e6137a6a6c4770929352e0228cbe8d9f114423b850f092a1b3c26f462d8c5a1a4c1834d49923a00fc4f24d478a56038428a80cb0edd351635283069a87089c69fc23b10f1263669f830b061a31340db895692b7) (q (ReplayFast.packedGroup 6 0x109405b89228f03108c212833e8e57108c21280b713791c1e361867b011611dc092808b08ee1c162118425016e09844cd46f38846109449646c386e603dc33d80270d8630644a946dd836a315a361c3730d6619ec1b980270116178c2f7890d128e0f642d5894d0aee10aa359c0f718311ab603e81d88d4b178c2f789b5187119ee1b980270cf60dec1f189468cf7009c1bd890c8ab301146674373804e022c49c855908ae19ec4b9837912c200b419486810c320dcc4b3869b88ae06a43524683884a01fc1a9467b804e24e4045864906ee2582324c457005a0ca434486590352348231ac4bd0c950d6631d8310862f108c21284770af5009e012808b08ae009c21281ef0c7a195c3198687062e13241ac835f06a60ca4037891313dd0c5e045863d0caa304c0f78457004e0ebc18b895512e612fc6134317811618f432b86870352009422b83df07c20f5c19489ff13f627cc2bb8d0c804f009c31a808b08ae009431e86570d0e0f7c19489eb13f612f41e683df07c20c5a31ac08b07c20f5c1ba802508ae18d431fc3290d12196431ec02508ae07bc6084635804a115c21389ff13e607bc0d485770c3f324c0c445d58aa2136c24d4317862e194432b8687065227c44ff84270a62192a2e5c457185d16fe22b81888b0f108c212803f0af702dc50744598996076a013c96508b2009c4b3838112ce022404585f302d6178c0ad84251a8d009e2bd8961004e022c22a83290d06304c1b78973097a353a2bdc369011617cc2f1842512ce0e041ba89730a46143c46b4459884a108c22c45598846109423b8459816e258a215c42311d2334447044278846109423b840f816e279a1f5c03f08ee11542128925017e008a195c423084a02dc5034151835e016a09fc031036a25c2092c423084a02dc509412188461032078c4cb09e502b629e80a581ee095a048c27717d1022e090809107d627dc0a88951004e022c0568463014a25bc1e88a2d065233dc33f86a301e226a414d8be904ee272a052c0a5020a02b2052c3eb13ee118c052896f01220fac4fb815112a2009c04580ad07960f545168a3101d60ca433f86a30766100440640a587c2022a048c08b015a0f844b7810507d627dc0a88951004e029419286890c6a01d4048812182a207bc4a840a5811602941e58a2c814b05444a88a19075e262403983eb13ee009c189808b015a242c20c83e107aa25bc5188125024203ac1b18a39186219fc34484210c6a01cc01381eb06560244046813f0b7e10ac0528bfe82a3022c0a883d514610ede211838391ba0e5c46f415181160dec1e58a2d0be6178c211842506ca0dc450c8a230a4605441f589f7081e19fc351808b07c225bc1e58a2d01d600ac056890b08460ecc1db8427070604144054427884610940828808870703ac35183b3084610641c1839711f1103e1f589f701160f8433d896e87d70f7404543838b761804200817d0d460c640758121076a02ac299863f0d7e1b0c1c18c888117022c4fb83eb07a628c42f785e30b56103c1ae8a18881f0d0450580ad079228b41f3840f07020da4511440f8846109449888f287d724bc04589f7015a0f4c1ef8a31024e25ba045c02d147a09c404543b7881e04fc50c83af06c60d944c48a3906562542045c08b12de28f42a780ad08460f5c5188403080a23da045c96f147a0fac29883b708be0ca434286c50d1218d433f86a3062602b448585e3083217bc2128551011628e42e383d7146216ac21380e7076a044420088f5102202ac0b8813d0c91109e13489cb08be042c01a895104c207dc4d48cf703460ffe13b82ae811725bc2dd80ad0be6178c2f784d906de022c5118171027a0bc41eb8147146216ac32186f30b9617fc213852b11f9022e1bd836f06c625445118a1900ea032c04543b7876e0fae5168a3d063e15621dbca3d08be0ca434286c50cfe1a8c056853107620edc075896f07fe0fac2a8840308b10ffe51e80ad0bc617bc14185ad07fe100422cc3d714610ffe47d83d70af628c21f5c96f147a02b42f185ef07d60f5c2a785ab11f50fae088817d08021804639842887d3011c60f4341884610941a043af884a0e1604284d506a509ae29e8256820f236447440ad815a28c41eb896f07aa09c451e40ad927a108c21280ad079209aa056c3fd015a24f448585e3083217bc1d78a3d0f9616ac2dd810708b218041ff87810e0a04f40bb82f10ab228b41f283eb07d2040c0a3863d0d5a187c3268385082d15662118c17079a26a4131896e88b30ebc51e85ef07fa178c2d587d2875f24f42118425079609ae516815187ce02dc5054107884a1f02056c7c312de1cac51c893d1216106421287cf0e0e1f143ea8783027a05dc08383dd07960f544fb8a2d146200ac61880eb07ce0fac33f80ab0c3e0544359869b015a0e1c2ea833a815b1f5421287c50be6178c1ca83970a461f62055c0ab015a1082083c7d50f0605dc3e787c312de1cac51c893d0bc617bc51e845904d615c42d583d3078227dc516810718620ebc36e426b8faa24f421187db0f92156430384290d6e09ac37185868f87178c21185ef07ae0f843ea8a310b561f223e0c7c107fe1f0a3e5c7cb127a178c2f78a310b561f32395c36f14460dec0b5815b084a1f143ea839901c21caa4a4c42312891f361ff87cc8fa71f542a787d28ec7) (ReplayFast.packedGroup 6 0x340462d42ff804a0bfa31fc45518dd07ae2288c2280db181c036407383d601ca1e2c56f0789172e01085ca864f05dc644431386260c9a2eac60f0cf912d60fe84b48b0f07b40f08b228af7054c0af80e08aef07b40f08b1e8a6f115435841c1834a2982039c073097e070222fc45f065114ce2b78cba8a4711f423f85f884e7156c139450180fa01e45fa438786761ae41c344f780660192259c5ed0bd2152462f4491802a045c67a4485890a0d0a215c42b019a032c522442b9502031c562442784da097456e4421846608ec42b44138826097c1388b5288272c141308ada881f103c130825f1601103e56c82711695100e2018b5704e22b7a201c26104be2c221f5c54104ad0f8e21280b102d90f460bd8132878b335408e83c507f10d360ba817f02f61c72199c5010899052609e814883d305dc0a3414982ee052209fc16b02b6344a055c3dd07aa024418a80ad091e0d3422a80ab004e0dcc33d83d1066604fc4a68a331452269401685370c8e12dc25e86831429054601680c0827f0ccc24780ab06e60f441ea867b069a123c013837307c602440f4813f08aa00b4194867f0d121a8c31581511252245c1f4c3e71a0d0f8e22a8091126207a409f895b08aa02b468484910a22103a199c48f01560dcc1e883d5012219ec013834d17d209dc0f4c5ef091e178c2d9845503d2253451989c7005a06b41b88a1f07d230c20f4c1e9085615fc1b8894083d317cc2f18423084a123c29181e90afe238447488d907ce28720f4c5f30bc6123c29184231386273c4e083e70a1e237a055c34d066602ac0f4845500560ca4340861901220cc41f589490bde100a0f4c0ab03d20d3422a802b06521a0430c80ad04be1a6c4d040ab87aa02ac12f89a4815702ac022834d07aa024422a802b06521a0430c867f0d8e109429e826704da271c4ee81b507c609dc34c85710332095412984451a12082400b82bb06a6061c4c280e5142907a619980ab069a024422a802b06521a0430c83310bde097c0f4894907d6100e67187b683d302b421281e9035224fc06b892481d303ac07489a287db01140324333869a115401583290d02186419980ad03521252199c33307aa14542888a1f06de28ca199c34d0122115401583290d021864199840307d706a46844333884604143ff40ab879602ac048834d08aa00ac19486810c321a24315867f0d461a2c21183eb024e24a41f380eb066623721f5c68b005611541ea8091125606cc1f5890f143d0cd629e84de866705f419880ad083217bc6718127080212444948903066a0ed427b83970c1614cc29a864d196d02ae1ea8091091e0d3422a802b06521a2431586370cfe178c21185ef084a1ecc3da87b10f6e0f2c05580e701d603a451489a319a214f426f85b281570ccc18a8109015610840bb813d06960fb40a8892a87db10641f683e712122ffc209434d87aa024421189f3084e0d3448f81270f660f9c1e589f0869b0d34213c48f084d11ce29e8556886f07dc37b440f835e24ca1ffc60717b50fa634086190d190f8e0da83fe869b17dc0b5827104da099c12f834d13c6274c4d98045036a09dc34c844707d10d3612f826704da0f744eb89bb132e06d429e85f302d6011413b819904a60cae15d8bf4862f097c4d94091862e04940488783015a123c1a6832b04c209c436187c4869b008422b891b03e21b2c32c85ca8657108c212857a862f10dc3e0831901221e0c01081af08ae02b4247831706e619ec1f1840f0db21a24340862b0cb218642e58495123608cc2c38058862f099c39583170b42048218bc0910f06099c3958423084a0cac093825f0f8a09b429e80b7062e02443c18021035e115c2bb827700ba111412986f30d060ad415d8a0313060d340f08c25187510de211848f063e305c3e28437024a0f4412f8372886f108c18f8c170e09103e2118425081d0c5e21184250f9507a601684570c7d02461a081e913b6123c18b809104da0dca048c25d04ca1f14048872a83d3123c18b81e9084f0f841b941e9808a07a422385f702d6097c13387c50e5609dc0da83e984a60aec1094317824a09c40f48447091e0dcc13082690f8a1cac13b889e83d307a43e287cd0e560fa4056848f08ae06b42ea826906e604941f189e7005a0f6c195857f096507a60f4825b0e5507a612f848f027e0dca056c48f08ee10dc3c1870706e602b43e2825b027e1caa056c48f08e611dc21b878307d21c1c1b9842f0f9a1cac13481ad04ca04941f189db0a7a02b421386a505760c5c4c181e919ed1c1e23b84370f0611cc2eac25f04ce1f143e6872a886f06bc23b84370f8a10bc247825f04c20dcc3838125062e0f8c21381f119ed10de3e783fd08ee178c2f7848f086e1cac2d9812d0f8510de3e783fd08ee178c2f7848f086e049c2ea81250b56347a2eac4370a7a09b423b84730f0215de2f9816b13b609dc12a8253002a0aec5fa81a0886f11dc24783730e0e10dc0488124886f123c010831708ee009c37987cf086e15dc2ea86d90f91175621784350d121a1434086590d8a18642ea81888f9f11dc24787cf024a1f4c01383730de600d41308c0f0f891f4e23b87cf04e204923e2c423084a1f123e7c47707aa0caa3e6c1b5008a1a623e5c0b713b51f261bb84268f8b02dc4cd47c38afe1eea3e0c423084a02dc50247838846)))) (q (q (ReplayFast.packedGroup 6 0x17b407185ab07fa215c434846f0fc60b8c47d40e387120844071816f0316215c434878d109e11bc436860d08bf337c202866c887720843e6881710be08744254389921a03963ed886a8127024c07287b9027308c43d2409390ba0e2421d809301ca07840f881ed027206d428480bf0346113c22f818d041e24c42428b3300422cb401f880b1a99117e2538283105110ee04980e503c207c409c8389041e062c58b88bb051a228a1c4c90d01c9086e162816c8127086c072885d02720e2425380931219043609b810d021e044444e840b07f1024e0f081f1041e024c43180d915350e2610d80e5071204e2049c50903c207c40d1844f036a0634107893110c6024c2428b33165a00841b689350a6e2ca21c4c85b1219086e0728231043607b409c85e10bda0e2425385b30b5a0ff42a5845f10fa08c410d88810bfe05f4180843b0dde10b222fc1e103e207b410782fd164910ee33d88808713039411881e103e204e4486820f031634f458b4359880a22f2180c231072e249428488b281cb0394435413582f60414171835902690ade07e816c81cb039409c81b50272039402985e10bda0adc25385b30f1a215c481886f044a18345f582e51092062c37242b790ba04e407280bf034613d41c488f70f1a215c43687ab02f60c04112860d01ae212421d820f03161444427892f139a2ab458b855b0cd219ac31e86730c9e194418884c1056e1b1c621443b887e113c5c28aab05fe009432886570d8e18cc03986e7162a2dd41078ca6871304e40dc80e590d62174072839507120a0c21d809302de215c3f188690c1a21bc17583270d760c421c4c0e510ba02fc09c81a3089e10f40de846708d2129c1c488f708be33dc52d445f8042062432b86290d0e016401f8b6508be2dc2072c85d0272037c23780e5037a11a425381a3089e23dc67b8b6688df21a41cb88f910c910ee09c885d01cb0394253828310d2215c43687e30f1a21dc175886e81cb1f6405f81a3087e10f448386c306b610f41c4844f041e10ec288846f14a629f407286c70ca20624016836d14e511be01081890ca2195c363862900b200fc59580e5178110ee1ad844f0e1224f44988a79151a29fc261847701ca1974363865f0c32194421d8189005a29d423784970a9a2a3a49ec0210312194432b86c70c52016401f8b2d01ca2f0a483c0bf1092068c2278509031a121449e8511120d24f65eb8a85178a16d601085cb007e16d2499c0cd0ed124c61078a54925f1e3466f884e920f08240d18a83041e008459781890ca21b1c0728bcb06c233dc5d94863841e2cc428a8b3289bb137432a485d87e21084435485b83160ab215ec0fd057905260ba82eb0d7904e60a4813911ba21aa42cc6af0ce920863e6881710411a6e489869a8c6300940c38d328007009400181878c6206220a4c149030e0524487883a825f041409747cb920e293c12f8a5882932074435823710ba08dc40b850910b20e5c43187e105e20c9c35a8b5f0112052442d469b91ba20820a6c029031104e634d8a9a826b04e40a6813482e705cc19386a50d6e1ad4063863916be33123a5c14f028d1a961938b83029508ce11987cb10421a943a5492d8c02107a36cc91d00a21b62495c40d07820fea494c6090db5229e453829f05121e7a453c8a7050e1f5a3d5cbeb16f614445bc473f854e1eaa36dc17b190108ce39f86db0465243648689258462086c43c482991da1ee4473840510511f363e6821b045a209a489c90f1225248e46f88e708021ee2419c22d105d20a6473881111751f363e68833042e20a248ec0510339246e114883a922720ec11488ba921f08b4118882e91e723b420288e6846708cc39d487f8c1205ec47943f190fe08cc1188756809f013c1f88344857b0af412b490d9176085c444487f8ed208bc45d47cd8452085443f473f8f9a1b6c39f42638c7219ac37182730266098c2c1490b8c4a0162429c511176921464288853050a2182484c2971035240e42b82970f1923ee0c1880c87130e24028834291f314243ed442188421d2247bc86d10ae089414788e1109123d643682a510ad23ce66f8cf9062123860c5884e91bb1ac440e48d9819a008a46bc2c103b521de0bd887690a30a2414c884c8dcb0ff40bd8311101a19dc372810f10a1211e639842c902f211c1128237102d211e40d8221108d21de202880c8127024c43ac16501b9204663386bb0ba920363078c8f0ba9202e6288058901300fc01147ff94c6031c55647db90921f6611288568fab0a7c3c547d38c661b9a049c43f087a17d438380dd07c602bc285408f818e1d22001c0930006023a3e7c047189d1f36117822b10651f2e3e58747046e1cd23e5c2390476206a3e4c8770a9e21d23e1c2a70f151f063e08299052e1f5a3e0c8cd053e1eaa3dac54f05322d8a3c1c2ef117d1e0642b871d85ca21ba168c20f0a150b36220843f087a17a4166827704aa00540a081a1041e0b42383c15302be0372382c51510d51bce02383428db3142424246cb923a0ca2361c3a50a151ae6288886a8d3710fc21e869a8d6308dc42b46a5846a217a34dc20f033a004c0ec42cd8bd20b34167820f0106076234ccc4519dd112e2f48cbc849b112c1264437804a10da02ec1a700b91a36228891a8d07118c67b467d83e22b3233dc5ff19ad107e16f841e8c8f) (ReplayFast.packedGroup 6 0x1d6e38687f28e9f1e9411287908e1304e404f87090272037c10284cf0a170e94285474b99a63362126c1910499162618f85888e871ea40b887f485df14f4177450b890e142a39bc6f311791cd61ff88b883e707cc46343ff87fe239a386c803044a1f9a377c09f01bd052e17186ef1942052a384c139013e1c22352c1770d491c2e445822511d91bce112888a8dcb1fac11288128d7f203c11287e88cf71fcc45f86f3117119c617188068cbf0b943da455b8ab608942c1c2e305ca1fb22adc2e305ca2052174c5f50bd217cc2f082e888df23f4464822511250ffe112888680f701ec03c816c85d331540d041f3919e1bcc3fb4139822607cc09c87a5042e1e420f9c2e9022607cc179c21711790bbe35d83e485d3044c0f9821705d21fec08981f3042e0ba43fa840502fa0bbc14f83fe85db0e0445942e9822607cc10b82ed02e211bc4658105028e23120f9c13903e6222a173c1550e1907ce09c82e703e62232173c139110d07ce0f98139022610143f282a505d220420f9c13903e6044c43e889505ce05c4114c105028e22420f9c139111a1014303817102260bcc21486b50d7e1b5c33881f3045221ea26dc40502fa0ffe2a786070b0507ce30383ff03e63302237c29f0226101430382ed0dc9098e20286f2827313fc131846f0fa204e4237c46f04c613fc473446f822608c41168263012613fc36d87f51062232c17984db11920bf414f885b16c10c06021811e84c7098c27f87b904c604e609c811285270e5c3d8426384c613fc4768263022608c445e426382260a4c18084ff1146098c45d4301831613fc48981128527044c180823108de0a4c44d446f8226062c487442183de2a8a20fc1f119b50a4e305842084c70a4c202817d0c0e098c17086770ba9098e087855b04c5044e43480930b9219ec20f84a909f613e42f085ed02261c2c2d641138cf613ec27e841f0b92024c25482830552197c23785ed0bc2154c2d583fd10ae154c427886702261adc633465f89f613e432f470b8aa6197e385844c883f107c32f447d88fa12ba377c17505c60c42336c181073210b2322c66d10ad04ce0b883110cee19e431c86430265051e09e85bb028e191462445c98f1a1724436467b8dde21aa2e4c8690cf6172208cc281023206722e4c86f080a05f42e481370fc5172630385c90fc11c3e30086e48e1b059407047098752037a1dcc3b907ed1bce2fe81770b910b6e16d88fa8ddf107c3ed46ed874a0382372c1050ba51b6e26284f28d87133c35645c985e217222e9c17108521adc35a863916be04ce3a581328b93153c2c1c5830851141637685c886671414199446f8bda11ba20fc41f09fe21aa237c40b08dd107e434878d0ba61a9c20f45d38a06141c28480930bda107c1fe85d3089a11be1dc811b87ee0fcc08d8342883f11bc0be841f0d7e19c442b8cc910dd0c7e18f831b07e51af616b88548d770c7c2a3844c8d4f1004433455d90d20e5c43243ef805e01a2089c55d022617a42f686a70cd60fba32ec24b059d19060d48b7e8ba70c7c18d870f07e61004386458997e60fe21f7c3ef0c820eb412285488b0b16242e985848433086410b865c843321e410c87568cdb21241118748817b02f40b6465d8ea208bc43c45838d6e1ad437186d70b06175c62446518b7604f42e48645028d024e32e866d0126194404984ff042908a617482a50d79085635d8229042a21e235dc827042e20ba328c4a50ca119ee14c87d48ce70f0c1fd466d8cda024c252865d0ca119b604984ff0cbf207442b821d1091197632e83a90125197632e80930e9213fc3ab82170ea1197604984ff0cba215c11188488cbb08bc10c88788c77041431d465189d6149a327c64f0ca2197411482150e9d19763a3821d0e85194632787350e6e085c39c464f8ca208ac327465193be0864413464f843e2122098c10505e20c9c35b86b50c722d7c098814f03d118ee17886a488b7327422d45b383522f622a6c6070a9e0c9c1788ce68983318c19d445f88261454201410d808e0e32049c093021a038e489886a812704343dc845f021a038c04984c10a9a119423585ed0bc216ac1fe85ad05060aa402988e71146183c170810f0db5153608688f30a9a117c260810d01c6014c0c588ed054a228c087892905ce200a2a6c4c108be085c08688888983043445d445f821a21aa09bc2eb1021043609b8231021a237209bc10d10662372086c45f0462043418088b8821b117c11888b901c6117c118805301261194235843d0bc217b430581370b5a0aa42d5828307fa249428486f3021a1e9209bc231121a13043d2860b0462014c1ac8137021e062c44d44c198f6243222fc46f012611ac23280e30bc217b422f81b50b59129e087813688bf21b407187db10d2014c3c68ccb11c1038e253845f01c6246c22f886a894f117c071891310bd125e0d481a71505117e071891311b90f46307875b0ba90b36303842081c7024c2328389037a0a0c0c580e3059a125c23585ed0bc216ac1fe88bb0f72228c4738803021e0b8408285d50c760f42210c17d08bd107e305842c859b024c23281bd01c60e2417e82cd0462142445c88b30fe622a445f860b072e107a071c86b01c6108224bc3890126119413ac18b055a06f2071c86b01c60dbc049416f8cd609d2071c09308ca06f4141846b0bc2)) (q (ReplayFast.packedGroup 6 0xbe459a448589fa1212262c4c5098e17e205ec07b0179233e583826115b913a627884e90899233617c8200843709f410d45498bba1522465c4c509963022463c1a9173d231663488c385f2081a460c1a50f551f5e2b187d69163194c2198d3090a722c428a885291632ecc2898bba8fcb2f7c3f248ab8ac60fda054c4ff015122762ef85ed0a55225e3748c0c912b06a45e84893816213f41d38bf68f27212c3c94891903a1d2402a878c80b704b402d488f992618f2444c16d01b601aa443c4a30f2922062238441095521f6130826f04e22b5243dc87b04be09b45a1487b95f20974570487789fa0cf41c841398272303243ac1ef152516d60d785b490cf108c64b4863888e110425842598a82096242fcc0d082f062c159433b8676328c20b42df86c60e3a0cdc19b189a14aa0a7c2df029d1cfe2548526856f0a8c39f41158616045415b85650501149662f85248fa7117430a82fe8e030bfc01286958fa6195a337c017001e042a334c59d0e0117f62118425106516f60dc85588a0b0f9c685445b8c02116a123c457035e172c6488694829f0a2412385bd0bfa153c28286690cde053a42dc7330176203242ac177111d212e2aa85530899212662f852a9067120419f482988ce12aa18ec31d08d620a2188cc85062120c627e8bf6883b02c41c8441b883a106c471447f88fe159c226482d8066322a414c4c908991a8602c862b0d410f4600e80588307060c1e84821861615942fc44e789ce31fa40fc3a7101b0144406481789461274226481581262fba409cbdd0341203624683428ff715ac1fc47f78586331a3f5c445087e12c23f4c54104a51f9e009819e8a87150c29f85f8847b07bc31e81a90caa199411e47e180a2313a3cfc483033d14ee29d85390bf11e660db8c6083eb18440fa4797938e27140b647958ac2157c22647938ac6102c2d547838ac60fe209ac29702690b5e67d88bf05ae22c23c0c48309550b863c082e10f05012e1a2804b17ed1dfe02380668ef717a42ee8524815702ac045477989521dde308852a8eeb12042574773834e0bfa3b8c4bd0ebf07c468842d9905a1f7416c882e8eb7083c33d474f8c161804467474391d622e417588008e6f007c19442d1899e0b421dcc5670771181630287e08923159c24842ff88ba0bfa399c48d12391b6624386d88e63004400a80688c13035c1034485808e1212110c6090442222410e88ba8443088411b88788cf7011433d40dd815e03720cdc48703351cb65bf81b314bd1c9e417883d054a1e1a168c48705a112fe25e84bf161d15762ae886a8e13206c3c282a510451bce40c881f0f0a332c411429385261ee233dc487033919ce23284ae8c630d242064609904e20bc112883a8b0b20f441c84050f0d13d654d811283e707cc27a45838ce6103227ac77b0e850a3e14782a50f3d0e1e47a878c83d304f40f442b991720ae445d433188ae098a193c3f90e950ae61cb88b284e7101445c426383ce18c2114c869080a1e320f9c77b02f605d43bf41e381fe0f9207dc5e9028203ec169417394ca031c557414f84e6053c15c414b8a9e33240f18584828f2a9c0638a5c828b0a7c13141398dd20d22054c1f309fa04e40a280a90f2a04e40f984fd028a02a43ad87f7117205e411186f304521fa2054c13903e613f40a284f50152051c30487a50532088c38487790f2619e41cc865b064d051e27a813903e613f40a280a9080a051c14f867a828f088c2c18399110502a63bd874f0fd61f9c054810505e218040a388c1197218ec1c38173018e0cc43cd813107fa100429988c2828f18041788105052e052c0658172828b05143ac87730e4e1dd4398834d0f2e04140a38770828b1cdc3bd8725028a1cb43af82630eb905163cb860f062219e432d81450f321db20a2c7330eee051419347f79196088c44a47af85ca1fda3ccc5fd080a10a2304c79904461eba237c60908dd052e082814a8ff309b4582458385320604111858310191fde16f88aa87db00bc1f647eb8ff2088c3f547e7912e088c46847d5853e1e9239bc7370eba0a7c3914737852e0a64394450b8a161cda3e0c02f00c91ec630083868f2f0b943b64709844605fc384877905d61e62113c2230f4907ce3cb87b1044e07ca3d8c7971a7e22223cbc1390e6f1d5c39b87688f2b1ea411187948eb7224c11188c88e9f1eb411187968a17350c2854737844a1d421dfc3bf07c91bce37982230b051bce17187308dcb0dc429346bf910e088c3b3406d8a2a01b2285c88903e7088c45d41398a1607cc09c83a9037231f2237c5fd11950a4e14987b683e707cc3dc874f03e7142c23787c10dca1f8447980530faa07cc35f881103e51b96237850b102623f44798053119a183c3e0813488df11bc14f873688df142c029846f0f6218143ad81350cf511be23786e50de61f9a07dc5f50be603ec15b47f58c1a0c4235fc1350d7d1fb60da82808fcf182c09a88bc8f631cd4202874e8de71ec423786f306b11c2630483108a171c243f380df0a32131428547e7813e04e23f2cb9b0a222e623eac55b0fa90e36058838c8fc3181c30488c68fb72e042888b7e8fb311dc34646178042185a3ebc3bb07ed1dee0c1817702fa1dea3eac8cf05e21fda3e6c5330e951ed60aa88748f631ec43eb43ff91f60ffa372c6e50ff11ec63d682250f2d) (q (ReplayFast.packedGroup 6 0x27fc231802d06521a24315805b126e00c460747df84b609a44d947b3815604841338423084a02dc1e5854b04ca1ecc1f0896b12d2258c1f38843108a210418d87de8f670a0c2f781670f660a04055818b08ce11cc25483e107ba258448686828f6702ac1e58423084a0f8405b867d04ce25ac4b4896312220f9c09687b291fb099c134897491f30f7c34189fe91ef09a451a48f591ea2574132895e91eb099c13689b682431674090434788461094240834691c307c40d3842091bb237414d82950f4923763c38297105d2366133896a918b265c12f89609183120c257488988c6097c4448917134200fc0d388d89113258c12f899a910f167c43fc4230e9513ce26581fb09e521f62118317128a157c4b4487b884616a42064129824e04a448c4561945e09844d14405822210122afc271145d0c5e18b897504c2256218bc271062d139e2b0855f0bda139c679414b853e052a275c4e509d6113243bc17d020a331243ac4670b3e11ca42fc2611539216e1388ad290b304f4661484b88ca13ca0ecc08509aa0762424cc55090602aa423c0b90031105609e841510b20522405c38f10190cee09e817706751b060d4845700421abe01f80cd10160e4a34ac1f10d0517860f780c700421a543b945ad8b760c1419b847907021b043578c2889d317b42f085ac8937120c38b44858906121224cc49b085e12620f3c1e709d108ae0f3822a904b079c443482383ce212a23fc1e708fd14960f38524902f079c424479583ce1e52273c1e709cd07360f381cc8667079c19944b383ce12ca3ebc1e719611a660f386988c4f079c31347a183ce31123bfc1e718bd1d3e0f38bf08e37079c5f9471983ce1e8200cc1e7003111360f3844c81db144c076471783ce2fec269884a89eb083c10284f485df11041774715805a3012389c40b0fad1c3e05c88768e07183c3a740b383ce02ca177c44705dd04c60bb8130849b15a412646bb85e21c3a31dc1710c751a76146887e82df05bc33b45d181622fda2e7c1e103de2a622e6c5cf0ba2173233ec4830372315a165c2cf0596134c356459988161e0a2c6c58d0b3217e228cc5190a3e14ea32fc5ed0bc216aa328c03300cd18560f385c10b86205a261c11d0ade24ac29943ef83ce154c2aa869883cf1c4c38d83ef03ce0b944088716891718446354485837212ba238c4ef19e50fbe1f7870283d304140f4440582fa211a18dc1770c0219420f3c71703ce1c541fe831b0e061c5c2028718889f0bac6618ca11991079e2008702838701d4012846303ce130c19481c30cfd112e137826d160d1086010845d0c2a06221f7c2970e250f8e0ef86828683179c2ee85ae863f21f443d431d84be295a18dc563063d092e27e838a845710f4223849d0a4907462b2848b023106561a08733061a074424283e304560654308844b0bf108ae46e8bec832b092c1f1822b0e121ccc6578bed03a212141f1869b199a0fbc18d81ed03de07c40ca845905ee2aea0cac283181a065415d803104ce21d2125c73317da32bc23881d1090a1ccc5f683e3101a0fbc246885b04561a6c657831b074630345fb8c4b09aa0aec125844d089e0c7432f81ed0841197e40d88250cbe208a227c41f0a4e206c412882308ce197a115c73303a2121434d83e3195e14341868341008e23044068bed06fe0fbc46e844b0bf2184411581a9034a1aec33e852118c2312c233806912ee006c3bf8c0d0576113c340869d073e33c2227c44f10be22241378b6c9113113c194485f86522d6a3bfc73303a21214186834117da23741f1844b0bf21844159467d8456238433e87488d7700cc37c88e10efd0d661ac87a4845708ac35d444b890a1a6c269844a8f271d2435dc23510ad112e242869b195e0c341a0831b08951a6e42d8bf48897216c2468bed023a33340ed844b059222221f7c04707dd11c6603885e87c71ccc0e8885b090a31a402383ef05f232921dccb7d04ca2e72116c4ef18d50746399804703a21f3c3ba80bb0a1211940718c6907de230a071c69b01c608b435841d183a201aa15bcaf704e22e920e8c2b7101a011c399885b0db20fbc0e886ed17ee312c1b188c483a332bc603880d008e0c6c36c83ef091a0e9437d81d118f215ec15982fd059e17743c942b7901a1ccc42d8caf0db22fb437d88dd023a123415b830d181a0ee41f180db17ee135423883f70dd21aec63c88f50b0a06fc489870891eb0f2c2d844718db2216c4068caf17da0474399830d07720f8c06d8bf7181a011c1a086fb11ba0fbc0348033091a11c447b8c4a88e30c3412582c718ba17e447a86128773203402383ef074a15ea15bc8c1195e2fb408e88dd056e0fdc406806b008e01a401987330df61b64246885b0dda2fdc1e5847107723172460c80d00d61b6442d83a506c62fda22fc1fb05f90ade1ea880d00d60adc36c885b08be1bb44608bf68ddb0e94406445f808e01a4018880d00d60fbc15b885b180e1bb406d845e91830d8c46042b7995e102c15b48f785f20d8c10348f58b320d8c23842b7995e20345f688dd0e661bec36c830d06820adc42f82c70c2617e215bccaf17da1ccc42f88ed17da09dc023806900621cc415b81a915de09c41358b86904f20bc111882691e704dc3ee48e1874e149a46ec4890ade345a260c17709811bc60bb86f08587134c16181dc91a3) (ReplayFast.packedGroup 6 0x8763a88757043a1cea1a3c12b04a90b2616481da86771cec1cc8834866f0c2430a80e68287050c00c432b919e09c412f8b548653027c173432589fa11f2191c1a70d290c6600e85e4862f0d9c449431585761ba2162c04d00920302157c0ff0a8e137a031c25f168209dc031426b858a0302031c1030dba121c2238045036a06644f082b704be0abc2cd8b4104d6042426f82c70022302403143078db21a6c399417581060302097c175052e04ba182c0d902510026004849a85f7002428c42f580121c5a15ac0090b1909ae00487e8817b002405e42598012131210dc009043509160048590838b002412c4115801204520e1c00907d501ee004807a82db00242a1416b801214ea0b1c009102505460048820827f0024291412b80121502094c0090c4d049e0048c94824b002436f410980123152077c0090c8d03b60048c0281d7002431040e980122fe2073c0090bf10306004816c815b1e542d740ab801214b2052c381007e1a841cf40918a262382045c433060d0176017897080af01140dc8c32807b0bac0c1402b804a3452013c447088212ba00fc6530c323532005c8b508021e92004c00907ae0024015800b04e221ec1b9400b80120f4c004802b10f6022c0d4805d00ae022c4ba863f0d02186405680091276311a004c01f0012002c2fe805d0386258a00fc009196a00ac092800b068e03b44cd400b801202440454009814a017401581250012268c43e855f196a1acc013894a801303a4060800b014a002400f805d0116141449b891f04e20f7c488401f8016030405280e9001200ac092801f196a0f7c0768996803f002c06080a501d200241f3805d00560c5c02b8369003e02ac1c08337007a03b2055c0ab04e20d744b240ab80ba0d7450d405780ba27fc1388960803f02ac4b3400980ba0c841f2802d064a19fc35183e7005604940818cb5003e14c41da8009060a02b4045805701da245a02bc3e7005a0c9433f86a30a620ed40048305015a022c19b80ef07621a1435586c50d1218ac231812905aa00ac0928057025603b40db890501ce15c415940e7860a11ec23c8419080e15442dd86010c9a16b465b405787ce108c3e3877d00ae10241cc85750981007e02e802b024a26cc49b850501da022a005c68b0cfe002c0f2813e80171a3c355861d0d2218ac31b80c107ce0c54074805d0846109418b80e712ea24dc0758127003e042401f800b076a0ecc3e387bf00ae10241a585350732181c19d40e78d1e18741f38129005617cc0b582710a620dcc1da80e704ee06dc128832b189904fe0158125020632d41ef89970d66009c4a340c1824a2694060896b01ee00ac65a8c19129a009e076802681d304fc074805d0056054418b816306e50546052805d024a00c40858c0f07be039c4d989a3132e14c42308150827f0294092813f0062303c4d189a507ce1f1209fc0e912d60174212887d06e60f9c3e7896281d3029402e8103018203a41f284250f9e0174052855f08460ddc1b480ab038a0f9c4698763027e0eda0e2c05d038709c450940ab80ba02aa074c5e300ba17bc2d5887f018301741388a34815709c4513405d80ba02aa05bc46b09e50176015859f08ce155c3d3802b07ba0f8443a88c508c602dc092893f07aa26940e18917024e017205bc1c307c200ac211842506ee0dc405588750182231405b888881830ddc0e1802907c200ac1ea83cb024a10942cf84670f9e21d42ab899b1346269446280e90a5e0f9c23180c083870f84015812506e621d44ac4129838602ac09441c3838600ac4438128838704a41ea83e113ba09b44b541298252278c0e181ed04da25d409289b3005623e40d38163126d070e1368125136625d401386b312a5058e02280ec825309bc094802b036e09bc0928993005609dc155802a825304944c9827112be03dc0138c19128503b60db8914814b0eb41e583cd10f900ae194802b13a6029413789b6814b0ca409489cf014a25ec0f0802b13a609c44ae82fd07be08144dd837106ca00b44e080ed137d04a619480a512f60d8c1ba837b05f226fc4dd8941056a070a052c3290056274c138895d024a263c15d80a5088e0ebc4df80f7025217cc17a81f903f625044e785e1123200c402281b90fae30fa094c3290056274c0458453015a108c092898f128a270c298831904e2009c0b1894113760dec1b289cf064604a44df416783b6112412b4163804e0ddc4a0415b802e076a094c6350cfd048615d82fa805702ac1948125131e119c2398329084604944c7894513860f844ae816302d6059c0ad81210f2e03ac2fb85eb0bc610942b883dd137600ac47a81290f9e26f41f383250cfe1b1c34586a3076a10e421a884903720c1461f800704120714398826a838b0ad415d81c512f504a6231891902521cdc34286ab08121caa092c25f048a0ca4092895d06e60c5c2cf846707ba155c4b087a71222158449c837b034e1a544b947a78376218a2b0c3dd12c224440f783e9834e1a0a092c3e1079a0914130856107c20f7c4ff846307ae28d4191867f0d460fa409243298f6602ac3d987a702420ca446c47a787c21eca194c7b307c21ecc1e5832904ce108c21280b712d20f9c4b1432986520a5414d84230f4d1ece47e828306520a5414e85ef0bc60f5c2d788bc86531ecc47e87df04d204941eb88f707be))))) (q (q (q (ReplayFast.packedGroup 6 0x179c19a44538f1a1a9c43444418f1a21bc43486bb0fc510e621c886105421e3a21cc2a30f8508a6114886c851b206c3c2828d103110d642b88fb10d10a7614d8295053a1eb2218c4ff0cf510961bd80de88471e5419b4419905620ba1f8c80d049909ae185811d04d630321f3c7fb034109ce3d482731191033e06a80ce87b7046c0b28bf683db04ac0f642f78c22164c19b82f68107020c46b43a783b6120c3f34217842e1d9a067c0cf01d21c620f7c2d30b8207ba1ccc16b02da0f921c9c36f01bd0d9e24087fa84830c2407380eb81d6090219ac4d708fd0c5e2e082d2860b1f44082880e812f025c38d4129802604a2181c35117ed0866456821911410bee44b8c0085e7179c15f828085db01240cf42cf888a315a165c82f107e23cc41c42b7905e23ec41c41d783ae2bc2143c4ff061a18443ca80e6849b0ff43e641098212067a124c4c704831704226422f91d608bc478423190ce15ac226422f8f7a0b344524219829e23a210bc72f0eda1c940a2876a842b226c45e8cdd0f4905f60be872283e3093c16981ef8b8611320f6c16d020107962b685690899078628385031046197a0ecc4d101cd075e12f8b3a83ab163c2cd80e6825b132c2264129802e047a011c02303be0bf2005c00b117101b603682cc824f16542d380e681af226c14387a4814b144445d88a311da1a743dc40a3825a1ee2034cab70196031c5344067819a1d82031c30f105d008e03480a3017e035c0f881ed03c2019c59281ef1576008c5c7836d173616f45358ce900420d841c78b97101a2e541c080a5046222ca011c0bf08c6018c5358ce90046049c4048b94824f120c10780af061a207c0288305056e0024414402380c633a45358463041e02bc05f802306ca2fda051c1f103da07840338b2503de2aec0ef807d0145035e06b81f103da07840338b2500d22e8c22b81a903de2aec0318a6b0042049c5c7836d14d62e8c5cd86af172a0d84405412780c629ac5d184570352049c05f83a50047008c406803f1729049e03180bf174606a45cd851514d62e8c10485370d121a0433386190482126414c857116c2043620b82ac80c70834186804501aa04a457b806304ce2d8206bc1f103da019c0f78abb0dca0fc2051c0a31966004457b82b704ce097c5b083351681024e5b1827115c5019e1bd8069021a13fc04984cb03de07b4186806708ca146c241844d02d60752033c10d00ce0ea4086806900ce07b40f780df01ae07b40f78ab908ae2adc0d4806701be065455983930d921a1c0f2897100662ac2033c1ed03de2ae4034810d09fe0c340338127031e147c27582fb03ab04ac5f24127835220bc117873a80cf07b40f78ab9035201a408684ff0a1a14ac55b861100ce062c0938a43019a1d5c3b587530d3a1c92093c06903da07bc086850d0352019c06bc18f036a2a8c275826904b62af429e8a9e80cf2adc0938045032a019c3288ab30036035c558410d86f607b40f780690126077c489818b01e211042358abd17ca09c444f8a92812707840f680690df6173c1b38b1d01262bb44068b1b021a161c28e857707021d8411788b2821b14341bc8b19005a06a406bc47701ad024e03481df07e2302404986da81af1154365406980d2035c0db821480d304341b88068821b08640f681ef00d207c455d836b15622ae40d4890d0a1a0e9c0868477101a2aca086c457124101a6034810d096a149c486410d843201a40f881e103da035c5928215121a06d4179810c80d307b40f781f11576077c2e78303001e004c03480d7043206d406f41279486033439d406983be193c03480de821b07840f68577164629443608b1a81af086406b81ed03e2043416581df03b212d45cb86c3173617444068b950702220c10b88b2821b07bc0f880d703da077c55d8249021a06f410a410d83be035c0ea81ef03e2035c0f681df15760c0c265800f0026020c0eb810d00d2243428b8126821b077c06b81f103da07bc55d84cb03ae0c0c0418013001e076455a82190732043455c845700d22434286889307ce20345598d4d0d921a1c126836b03ca2ac2126c90d156e1de4176821704990926241830309961194009808303ae11345f085c1059d075601780450d5a01f4222824903a90bce18b880c849b21e43c882a51115035e0f6839903c207c42e7897d164a035c23283791632118c10c82f314a2120c48685170a3609344068caf1a36224c60684c902561132179c05701ad093605f88091635035e0f685cf042a04340ef81bd005e011420c80d7121a0bcc3088779102a205c174809704990bce0f08b2307b60bcc44543db8afe15e45908b2707b6099c56844198f82173a204c7d51179101e08481a087d7011c3e043e78bd2024c3bf865d05d1049e24f84650a36049c22642cb87522432124c0190342050412482ca821b07b408643dd81ee00621ccc1a5021b07840f881ef161a2d8425a8aa28083010408643298892094a0acc3990e9103860ac816901c1019624f84ea8087010c1948064879b177c2f68528858308141608206873321941cc8868876f0ddc54843b183de0ec21d9c1ef07650ec61d9843107610ed622e846116150ece0658187804a061c1d643b1819601d431683ac875f1c6c1fa43ad804a1b9a056c82301590e7e5ea8261169d0dce2598528869720dc41c84010f0d) (ReplayFast.packedGroup 6 0x59e0df8c610e590506234877482730d641394109821222fc17887f2822b2bf412f8b4682130b9433840ef9002238c20a88ea81a709bc3fc4073976e09845a2405d80ba01ca052c14103e1020e21e8c6c80e725dc039836901a619f426f822109be029403580ef010615542a987a101a61cc45f38073052a076c011828b06961ae40eb408381a619f426f822101a6029407787310b62102c18084e900d60c342828c57088e09540418c7911a1020e03980831669034e26f80a50212155424280a5021201ac26f807301de034c1108195078a154c2aa830b00461e840cb8bf510460a342698453056a0c9c28382e2821301ac05284df00e603bc66680db01a604540ca81d50272168c1488109087607441b781dc8213137c039806b014a03bc09c8291032a034c06d8115199a07542d1830b090a119408484f517ea059c0edcc7905f218220b3c1db0fee086c59a413989be088407780a509d201cc03580d301b60454666830b17ea059c63c88d104fa04e20b3c2530436059a129c2fd166907562d88533004e0efa077c4df044201cc03580d3014a03bc66682ab061609e423d81d50562049c1648bf481df0aac039806b01de07561858279027311ec1b782c081df065415585330616137c052806b00460ac4229843b181209dc0cb832b03aa208a052c4df0442137c3098073032a01ac15980a5081a094c07780db01a60c2c606811d069204e42a3847b057a0802129c29d014a01cc20683fd0566137c03580db01a6008c1ca82b10876094c604413984d604e2129c45904d61182052c4df018a0acc052874b053a0c9a052c05300e60e5426f80c505660654299835300d60a741b78609040a0b541d28221038e094c1a580a503ad0d4e01182290a0e1bca1a5caef04be2ce2193cb7f05962da2189c4570c3d0c16102845f040d0b2e0118926852b0dbc03941d985360a543c54073860a01ca099c023026501ce46e807282670694341407386960b2c0ca8385026607645538b6716f60c4c33f86c700ae0824655807316221354042821e83b30acc09982ab06160b2c2c985a503b20c9c6668352864f0654193434b8596137c21342cb870a12b415982ab0ae20b2c2d08195070a0d2c5d98ba7157e115c0d48477111d0d2e0118683035216cc13b826116a10b2e1c28195095a0aac26f853306962254165438580d606541c28cab0cf610721c2c0230266137c1c2855c8213011402b84f50211133614b82928827147c10241d9899a07621c2c363070a0812193ccab00ad0c161ae813389be04cc2de842706f904ce46e813285c724243c24133826615641be413386ea065419384df00d604cc25683270566168415584df032a01ac4bb813304ee104a099c38d07fa0ae416582370a320b8c408830511fe1f443018132895b008c5b3892716f103be62b850501de071c2e243278ab20c9a084c1510211117e0e382f8864f0df426f8327084f1194460432786fa06544b8803100d60b9c19387830af6137c110834b08be0aac13b84270bd20ac43ad82d31199109e2138c0888bf008c28388dd0881109e14182ab04ee0b2c22f8427118d0d2e1a5800b046e248a193c559064d11263418bb0864f137c19384ad08ca0df2193c04500d6065417380e1064e008c159829d0a0e11020f1c0f703c50c9e193824d0bbe179c08444458576095a0eac4d3099e075221fc59b08910b2626982c8859f1e0c229428d8396140a041c47b059e020a145c28b05190a46222843f095d0a2e145884d05221e2a291c5e70bba16aa28fc38506f9000e22b80028a331ff44004507834a190214ec29d0e4d1416680804519fe02bc1094503832e1132279c01118b1137e089806a8893163c12c8822866f184419b440588021012177c44905dd090e0118242847f008c11f42bf8a8a0afa0bbc1770dd5135e08b871284370c2c10d41f783ee1f4a153c2a70eb909b6136826f15e510e621c8708843f0d4c1be421d843a087c11a887889a31d3c14042c1840e0b0417c43878f4a04143f941dd840a0aec0ee41138226027c1c343a9834e29721c3c3a9070d0aee10282bb040d0e1e1c3811301be149c02b86ff118513263418b66898f06a45bc44c5852e1eea259c16d07ed0c9e1fe8326894f0a1414b879c893720e40c1882e89231b9c64c8c2085d71f7441f82eb105d0c4645c8743062111f623e880486230c44475425384a2124412943118c060c4210cc21911d5126638d83f688fb1fc4403814f0fdd0e9e4788805125a22ba1c3c4ef0227044c0118387022611541d344418d062da21d3c0230881044e08983a688f7036c06980c0822712a4089447990ae1c7421a42318462039a230c8570d7a10d2115c611045511663c6886d109e0b3443444238f1a213c25388688227008c089881c857f0afc129419b88ca3182089c023022610e422a844082270ea430881a303360e9c2118023022614a2211c51d084a18442b2830b04b2145c24e84a3199a108c22c804515da06721d3c3a90c2214ac158c0230225066e0cd802310ad066e1d481a303360ac4011828b074e2fb423084790906319427183cd125511e60d18bed113a29844b8809d05ce24aa239c1a714bd0e9e22a819b8752068c308819b15da13fc0fa88cb18ea2fbc21183a688c3068c0df8c610c810a2e150828b0f1111560118228866b)) (q (ReplayFast.packedGroup 6 0x31e40fd82d9168506be0d78aa1046e0ccc52c41af835e0ddc5a441af835e06dc0998b3c835f017452c802307d1007e22b81af003e172a1a3c457003e053219dc63318590cce1998b59034e008c341837516910cd62d48c648667031c0d38023004211743b986570c660234003861686570db4293432986c22d32193cc6f15c10c7e1bc8aa0863b008c38242c385fe07dc329843309250afe089809f10d508ce119836f00ba1092129c45d04a504d60de816680d301a43a4410782260ae414981070a32181409a42af80ba037a153c1130572044c266427b96d209760118682846f06e402e422780d6059a093c0250311012668d8049034103463c882270e4902ae055842506de02ae05580df024e0344055828319360e941ca87b5004620342cc827a824f034417e86ef074a0e5405587b505aa0a0c199880d0b32049c0058326824f044c0c18734815703440938035013e02ac0858c0f09ae0bf417082370b52008c229825c846f044c3f2823684f7114c23c411f8bbe1522068c1b701a103661c188d281a303641c980d081b30dec068c0d101be0e944068395024e0a0c15683f1048e0364565847881b3049c06880df0cde0ab413d818b074a044c64d820505a20b0c30980e681a3049c06882ad03460a0c0c58023013e044c06c82fd05c21f943e482a681b300d408580f9013e044c1b083d90452047c1c6831c81a3049c055c03501a203640554237804621aa0adc37b0725049e0db812701be08dc0ad82af06ee0f920adc2bf0b2a169c154809f046e044c1c482b102b50afe5f18237863e027c17e415b82b63022093c36f024d01b6011806c824f0dc4093406d8226213c43688690f1a01b44354127824e008c10387b5057e0ca40c6818f0656338411b432b872a0a0c1fe8478846f1e0c22982368653044c07242bf97c60c7a13bc511047d049e1948be304ee0abc15f832b0562049c1b483e486570aec17c432985fa0ca4195833388be0812195c1df017e04943e584030b6a103a194c2ad04f61ed41d283f1101a24ac195432782260ffc39a87f3070e1e9438185d2863b157423c431788c62ef2188c05100310c2e0e283fa85430aec19481dc82fb0d340be4179869a0c2c0bc875884830904150430b869a05f43d44309802e0eec24c417d830205f210dc21b068d0c0e17686fc860306941d442eb834a131a171c4ef016505860e283f682a705840a9429f853e136a16fc623012508563cd8214858f0bc443b415d8bda0cd20a9c1530155021e0ae8165010d056e0ad80e684db1e845fa4093858e09b404941c58bbe07120eac1d504d20ee20eac1d507710b1e133826504d22be211bc44b046d05a60b485f517ed08de11b8af481ff151c07f82c685a70aa410782e8858f02d41998bf6805300a40128a9484a30dd4059424f831a1f5a124c7d7034108e60dd805c816702cc11c805c848f0f1c3184239836a02ca11bc2711741025604a80ce84370c241284211803202d418141f3836a01720f7c0ef1a3507860db88c081670dec1c980fb036e02ca0c8c8bf11de089444640fb843603ec3b482370ead050e28a8768821b07f41c940b3816607f41c9850b021a02cc0e381fb03be0b5c2b8836f05be23544068246824b0aa468d40b386f602ca08fccaf1802346a059c393016503ee11c8235117503be37d880c8167142c10086fb01660be40c283d700760b8c0c880ef031a062c20585a7042203ec08f84f10df60b8c0c6818f01de079c12485ed049e050c092419783420aa40ce40ef831e06340f3824f0fad02ce1c980ef0076065c10081e105f2142c0c780b3049e079a0f0c0ef0076065c1008191855a09dc0c8819305f213c40f381ef049e050a077c19705d6080416a82f90726142c154810300ee136414181e10df6063c5fa843f02be059429182d30c36227c455812b0bf6235407782c7117103be0f9818311d603bc40088e30f6e0c44208844e85d7065c1568be30326062c10082f90a161c1c18b81e6832f0acc155827704020be41108d0303c22fd40cb815f0a460b4a171c21b0756235424b40b383c202cc5fa4197887e065c15542c991de23ac1cb88da848f2e64534824717250b1e3d2840511690b063418afa857b1814300860b120102d605a8846809301241c84087810e1c6a15ac68317110a9e3418b9084df177c2f385ed04610976153826f04ba2d52153cba104c22cfa0e2c5e70bda17c4118415b89a60b1c0ad81c4854b0bac24d42a394ce031c558406980d2032c0668a4282eb008c3224081810205d2150c0f703850a2e6058aa883b70a2c0ed40d7894e035a14dc611066e070a14ac4bd11c10a462048299098909ce53880c71581087610e8272851b0d9c226847f09650a2e14582a1054d0a2e39182a30e5109e62348c6084e7209c39d426b8746203212ac0a10075075e29981d68097012c419425389ba062210dc73b105e08ec41d41f1867620e20d6c1a508e502e61c880b91865051e520814683571cb40d681aa83b71c7c3a082a50e71076623488c08233046462641d789c60fe20eac26f16b906ae0d58a8882cf008c0b38023103a008c0eb81d5022622440ec8a5e83ab008c0ea41d78046114c26b85630f1a0a6c0ea81130c2222442d7855307960f846008a4904aa0c720eac6b110d5059e114843902ce20720e8c3a50839) (q (ReplayFast.packedGroup 6 0x62c04981fb038e0b7a049c04303e6024a05bc36f096a037c15781b5016e010c049c3d705fa024a05bc04303f60dd405983d70125010e1ba8109020e01742358043025a123424380b701e2068c0e881df012e04ae1b782b48087041c02e807708d603c402180af041e05ac1f78612808714e429e8447020e017423580f100be01840d087ed06de010a083c46b021a03c206cc8dd0549025e08980e1026500ce083803301b20e5404b880d0b32064a04bc09705cd041e06c856301c2014c22a810681c304ac097805d00be027c1ca82e701c203644068599065a064c2ef85e70ace101c05786988327160c1fc412b81b2027c1ca82e700ba017c095816d00a6064c40683fa83270ff42b1810682db0fdc1fa8489068504ae095809f072a0b9c06c880d0b3104ae1ca809f00ba04bc02f82e701b2014c095880d02da0fe43fd85ed0a7e079c28f8c08825704ac0b6c3fd020d04ae04f839505ce04aa097c80d013e0e5417380d90ade01743f685330692151c1e184130326079a06cc2a701b104463fa816c81b3044c28c811305260ae406c811100a606a433b8639025d06a608982b902920b220b6c5d511cd04ce011855c8147028c303846e814723a430788bc811f1234655408b8116069c0d4816c8117008c0dd8369035e04cc5278b0501160dd458581e10a26028a045c213160a022c580840b195d022e04781af0266293c01f820b1606022c0f6408f835e11a404781a31181082e0d78133149e0d8454b80c906be2c2c01f820a842706bc234808f0f01082e1e884430ca60bfa0f0c1af08d2023c0f041af835e07b61bb8a96835f06bc527803303da068c4b841ed86d22c140f68b031612115c1d941ed86be2c2c58481a916120da458281b18a1e115c17f88b103ed022e03a801d0192022c48540a3960e023c0518af2835f06bc54b81ed019a06c20f6cb09035e2a5c1bc8b0b0a22008c15f808f0ed106c61b68b04835f2c2404480c7035e2c2c1b58053011e2c140a1c0df028506be2888451018e0074044802300a6023c2488b0306aa037c3b4408f835e293c0478b0b03620c8c57f41b1811e2c2c0d88a97035e293c2f0835d160506c60d78a4f034e008c04783b50042062432a8c13161614340d88c21160506c60d8836115fd06c60d78a4f011e0c8c585408f811e068c0d78a4f036606c45848af309060cd4034408f8046023c54b837903771a0c57f408f89de06bc5278113011d06be0d781ed03762a5c57f836902662c2422b8b050a4e0ecc1af8b0283db04cc0dd8aff06f20caa0ddc25d035f04cc0d48b0882db293c0998b0882d3068c02e413380ba16f457f81bb02662bca069c25b0001023e011808e80cb0dec03483d706ea01940dc803a80cb01941b185170a3a146c0698bf702d2057c0b281ed0169034e08980690a3a12a427784d901a6008c0ac40d380460f543f180d310de05b4438854d10e505b62dd86f110d1022e349868b007e0e04045833882a7059414082ec829b1c6c185413f8dfa084c0a681a08257346c1f3412982be054a04cc09907b90486532826114ad02ae05581bc81db0484049408182520202034c4ef00d101266578cab009101a61b180690416147428d851708ca0194272816d01da09bc0d783f281db145c28d820b00d201940b5812b06c6127c254851d0226012c1258023045205641cf406989de044c0358069090613aa034c51d02ce082c27280ed0a2e044c43185c106f60b5c17b802300d103b628d846501da04fc41284b084170c3408981ef89de05d20d7c48100960f6c146414d893e06f2067c03f0046069c30b409588ce34ea046c4d7042101c601180cd0c2d00060d78b570002144428a8b5906de2d4a000c1af16ae115c0d480011692008c38a86570d0e01c405f808d1a960c9a046c1af16ae06a40008b4900461c5432b86870a6e2962042c1fd01dd00060008b5906d601c45a980cb063d000603881af16ae06a40118085012a2d2c0468b5301961bdc5508001065102360468084812b02140678b53011b02545a684bd035e2d5c0d481f70119033e04a8b4d035e2d5c0d4802303d61b3400286d4812b01c41aa8b5301960d845504085835e2d5c0d48457004633dc5a44071835e2d5c0d4845700460b6452c82cb16b214440388b490e2a19543298c130c3230845a68d4d169602140ca4071835e2d5c1658b5905b229644d889ad00ba06d459e809500e202361b68aa080e314440d484570046009431e8263058607dc32b86550afa15cc25c84bb0c6619942ed808d04ee1984038820a812b06bc5ab82cb16b2144416c8a590352008c4d78b530a4e0ccc5a68085169610dc1a3831d0ed22a8404a8ae0810b0b6452c81b5035e2d5c1658b590a2201140d48457004626bc2468345181a346c0f78209010a08fc33186530c7a05345508b3515c207e40678cb286670b2c5ac81af16ae06a401181eb097a1b3c36686d5169600163498659101a16fc1bf8004859706bc5ab81a908ae0b2c5a4836b06f22d4c550835f07662d32165c1af05962d5a16cc9af00a60b640d781bd01562d5c01185cb0ca6186432a8c130cca06a41998b590d1a10cc3af433380461d240de8333041213bc2854333847e143412842d9835e2d5c01185b51696172c32a866503521ccc36c820901de09dc5ac873b035e2d5c0d48023103a) (ReplayFast.packedGroup 6 0x2ee414a8a7080e32f2402585bd177e060453d405185f20aec17e404f95360814114403b8076148403283d30dc2013201dc00b093e014402784a9011602a41ea83c107ae0f4c0dc84a502261f8465780bb0e1e061401d40518952008c03283d307aa0f041eb81b9094a068c028868303460c5c0388bb7175a060453b40718346002c054802300e201e413882c080f30c5c0d1818104e2292a038c1a3022614345d58ba714da05642108255025e12dc0a6840c80a332ac005403b97ee03041b2834f0076113410880fd023d01361b8880d004606e403281a30a1a013403c8071002606e401d8521095202a401184a50f32019424f82290e9608140b5844d039e01441e583ae80f3013440684a9004606e403281a30a1a0934038404d802606e401d880d095202a401184a50f32127c1ea840d09860d5c03d85e7125601340438117049201e203dc4a900ca0d5c406840d098602a429083d5002612943cc80a702e20574011805100f32144076800080a3068c0e581cf05420004011813080270f5c00940198316002a009c0510046004c25484a50f3206e4032811300f601e41ef8207034600640bf4079822601e203dc20500f31d24114828a80a312a41484019995e005c22f8d1a802f300418a8c0c802732d40098caf095212943cc81b900ca127c0d181130a1a005c65981df0e9600641b080708033044c65981df006a00640d1850d00a2068403c879b1702297c25f842080f3044c106818501d1014601a8113003203d4079818b035e177c37081850179005e00b8c18802700d425484a50f3206e4032849f00f205540ab801300a201f403f813f02ba14cc6008c0d101a03fc27e852102f1014601a801901f205b424c81bb074620c2009c03500ca004c028858906e20f3203cc035095212943cc81b9093e04a401a8163019e01e403e807b023a04fa067c1630e360f7400c80c1181a03e409980bb02d901c6067868314e22ee45d488e108ba00fc25e8071175e0d6c22440cf95961a0c5388bb904e6033c5d441bb838a0d3c0b640c38836030a0d7c3dd09a106a61fe82cf0451050e23381430899064e011876e832308240494181807e01c20bfc05f02fa031c3418b6b16ca033e22e80ce82fb1a0c52d40b18166081a045c0a90161020604f82ae80030204045825f00010206130885a80ef01dc040413f80ee04fa0bcc077048105de03b829a82eb01dc17a417180ee08c20b5c0770731058e03b82c4817b01dc05e416180ee09620adc0770489051603b81c280f701dc03d414380ee05aa099c07702c503a603b80e8818301dc060400980ee083c00441318d06096c1338ad6804f01dc0dc84f304ae070c218802681d7179c075412f801e005c127412d804611cc22040b989fa32ac05c4125995e135c1884119872a050a088cc370015043627e804b049503c6171820481cf120c08c40e1822613bc3a440d180461e4c40e40b780220c22055c17d02f1010e08980428137067c223843d04da0662046c2d30379018609281bc80971204025405f8d062a92005c0610226002c01180e5008b027c022400b812622fc049806102260b543f9800b07fa1e940b887350dd61ad45af81e9116d002e030811301261e9400588bd0e6a0b5414f400b8126018408987f305aa008c07282210e6a002c1c3831b116d002e3f982d50156152c04f8113117617fc3d287f302e20e1c66184c116be0e5415c86b50136037c214823700be002c32f808c815704f445b409380c2044c0c8809301561c2c39a81450e1902ae03081130126008c07281910e6a02ac05b854b199219d436b86790c8619dc31c82970226060c2e683950a261bbc4018053058d02de055806102261cd40c88603012605ec05b822501a204440c186750a261b5c660888481a301840898297012502de01180610226039405587350126088414b81131022060c1fe8401072a237c04d86ef09ae038411b805f0cbe0842022c113008a081a055c0610226156a022c0450401024e3c882250f71018603081750a1613bc04988be814f01dc07340938a1602ac61e809307fa1d5c45c818110f2028c05387f30a9e1c440bb82f110aa116c35b85d70bb216e42db86e30b02123c3af84510a4e1b341ca83a30c9622cc23b87b0816314ac03285288157024c285817509de22e4285821d0eae1fcc39f839507fa22fc0688131018e18ea049c8bf00c2024c61e88b901a205143f9409382ea0874285861109ce12a42d585550aa613bc29240618d7e018461e80930eda0b9414f80d08127088c44682230532153c236888480c305d410e850b0c22139c049806101a1024e3b6850b043a0b94049873f072a060c14b80d0812707bc285408f850a1d4a030c175043a142c238817f052e088c285821d111a33f433c865b0c0612a427d84f909fa220c35f866d07fa208c2d54043808a010c078404983e6056a021c0450126056c02181f3046e02aa022c10d06de017402f806109e207f40fd80930086132c173804503ca1fb40e686e918020dd4059818b03aa32bc646838d01c101160fe82e709e207ec0498043099607cc02e809b008a075407080b100920ba468d841c8093023c34c820f0fae01241de8160815716c41488455037d024e04980b7061a010c26580ab03fa041e1b786d08157212c05582328127010c05b805d03e6)))) (q (q (ReplayFast.packedGroup 6 0x9455f406580461722029c2750015001e0038071031601b2003c00700a62cdc1b880dc80a701a4003805302aa008c1d2880d00c901a6003805300e2068c011806905fa0b8415a406986ee037a032c1a9120611e2029c2b100460e5406f8501072a044c2ae841d013a0492003c007056207cc11b804f0046019448187aa800f0ac40f98071046e014c0c78c090316008c1ca80db00ca001c38c84d708a6240c42b860d0845001e03b81d30816001a032c11310d501664408c7680af11741614041812e235201fc477062500de233804a8067068c02e8496803b11940254007904616c2001c00706d2000c00e8070800f000c0388007003b068c13d4007800e00dc00e8b770a4e032c02b4007807e001c52f805900660d8402084f680b300fc46a8b7680af0de4554403f817e00de00e8b7f16ee01a4001c00714be077c01b80bf046e027c5bf85071552115c13180250c7a000c58986570caa010c34f866518262e043ed803f09c2090c376880d026e2ddc1bf83a0806f00dc1b7803709de015c5b483790065015e00e850707c500de5c0803716d200743248b7e806f0da45c081df000e297c5bb801d0a4e2dfc283803306c22dcc25e86cf006d00fe5bf8b8103be2dbc37b803f16ed00ce554805706ea2e045bb800714be00740198b7f0046019436981eb00b101961bf86970d5201661ae8b7280af2ddc00e8b7f0a2a02545544037905a2dba00ec00714be06fc02b81b900022302003c065000e0db45bb836106f22dcc5c084bd0121001e003801d08c60dd45b4401d80a6001c1458023155200740c986570c660eb41b18b72800f008c554805916fe014c5c08065006e068c1b4800716ed0196029812c80b301645c0807916ee143c24780650152027c29389328153016403c8b77091e014c55480c90a4e046203cc48f00a606ac03281df007d019603c8395004611e202cc06500b201e65bb80cd00d3008c03c831c80cb01645bb848f00a6019455481fd037a1b041838b6e80cb01645bb80c90112123c0298c7d0231016626c80a9091e014c09a848f00a606ac0ef8440807f0da4220403797fa297c01b814116de00fc01081ad019a060402c842f08ba18945c0868b00c900de0348aa906da2ddc0898037035a07c2034c0691702297c05a85e116e502d61aa8b770226297c06481ad0e7502a61b58b80814f004c0008c328143107c0bf408b824205cc063885e8077120c27f803a805700ac17f408784d2034a03ec4650379012e2588013095500de1b0803706da11a4192807d17ee012c37c84d7016901f6192838a802b16a40134001802a004c02e8027053a04b400a80010a42009c009807d053a2ddc02e86f919562dbc043836116e5021e52f80cd0026044c1c081ad0e7901f600a801300ba059c0ef80010a4201a401381130856076c52f8aa917022ddc0d6800680eb0a740a340158026017403a80270002177c241801517da32bc0b381c705f501d601380130002177c24180ef002b075c3a5400180d2004c0138c61090600043708015037e0fc465a819e802b009c14e40018026005403a8027053a000203ac02708ce004c6304015802613fc03a821b002a1e7a03ac2370026059c034802709fe318413c827d04fe119c0538075038e0bcc101407583c60512013c4ff02261844033801300d2127425181f506e201f405680750aca054419b84d30dfa054c013820502cd01f6033801300e2019c27f8593066e01a40fa8371118501d603384a3093a004c27f8113060605d41a082870396089a033c4ff0eee18440334005800a2bac03a836915c9001603a8ae5076e01d45728395000a01f452480750b7a2b9203ec07515ca069c03e845d15e20d7c57483b106fe0e044068ae680fb069c011807515ca0ecc574835f000e2bc203ac07515e201f452481690d2901d6011807507d2292203ec32100f901ee240807a80eb01740d1807504ba2b9203ac36b0b7a001603a8a4902d22bbc5758515010e022c293800506c20254548400595e22bac0118ae9097a07ac36786cd0daa0014573409581961da2045caef15d6145401183791522032c0708768810f2bbc05f808715e20de40218a9106622b3a043c11315d60c7404f81b1152101d65778aeb0a2a014c06680750a4e0c74377876880eb2bbc57580cd03661454011837906be2a445748075063218bc331807f847e0644121407d80460fa4572407b812a004c334407982261d22038c0d10226038a033c36f18d5001e064845d024e185c32b80070675019619c838106be2dca027c0431811013628482d101dd00ee33984f48027004c027832f0952013403283cd093e00ec033807b0e95019e24f81a300ca00ec25480a9009a013c1bb8067079a0cbc1ae807880cf0f3408985bd147e01c41ae80670792046c19f4071865e0f34011850d08ba062432a8c1318420d7403d807080cf2f4c5e78bc715160e04033407997ee043405b80b4809f12a401184a5093e00ec03281a300f2013c03f80230a1a1a0c56081f7096e11341778114809f008c114804f00fa0be40e3800a80f312a40268065079a02a4011803b034601e43a58229016e0284127800a80f314341b2802300f21a0c11c8afd04ce1102026c3a306d2013203fc683177101f6103845480f70f2408d849906a2046c1fb8165106101e60118683175e) (q (ReplayFast.packedGroup 6 0x7c00780290b7e19546098665017e00ac037805d0af60b9c13b875f0e32082425b81dd07920402018c03102d20f8a018c09f01be00b6005836f005a0c1404f802c805f1d2c01a40258a1231e2010c35d1799007e1ef800e802b003c00a801f006611a43cc801f006616940d183cf008611a401c895706e6076200fc2eb0b7a0c0200ac1a300ba069c24b8301149a010c1388a86801f00544068025002a003c240800b003e00842328059071e0d941824021895e009c025401f8016016400a80ef039232bc007807b00420cf45db8073003e00241ee4025801e00940db8b66804b002c02c80210df6005400784810a12072c01b803e8043203400a401f84e22bea007c05918fa005402c8025001e214c01c8b6701de07ec00f400f801e00945d98021005e068c55f82090c7a1954332823f018e06d4537402180b2009400a8bb3001e2afc077802f034608245b3818b047a0c3c5c481fb176a0a3c02b400f802a01341f58059006207e45c48025038e2ecc00a808510a600bc0d18bb508a2008c5378021001e194c30c8495034610cc3d78252806300540778024805f00540ca883b036629ba012c03100b200941be8205191a0aec5a2825f00e60f8457d4025804a005401781b500c2014a017c059004a00545b381bd008e00bc133825b15f602645a2403180722d9c0128015009a06f40238cbf00a100963998014803f09945c440158016005400f8ba7009a00941f68b67034629bc0de80210062195c314805b1762013c5b34025974e00e45da845d03e629bc00786530c321f640db8bb2802b01745378021002a2d9c0d2801f174e00945da845d001e195c314805b1762013e1ea803f84d22eda012cb6700b207fc0318b88802b01745378039176a2e9c22e800f0ca618643ec8bb3009a0acc00a80fa803f2afc012803f003e068c0d3805d14dd007e01c8bb5174e008c17f86570c52013c0db81b51766214c00f8a6e809f2e9c02e89d514dd00fe01f8b67034a2afc026804f14de031c39d404f80ba00fe01f8c7b16cd00fe011802516ce06942b8803f16ce069455f804d009e1cec063823714dd013e02681b9031629bc063800c807f2e9c01f8bb2809b008c03381a300d2017c11b80d5176600940368b67009a2e9c0058477031634e4189404d801601a402f80d5004a008c03381a3046e2ecc2df86550cca044c05f8209009a09dc0278bb480db01a402f80d5004a008c03381a3046e2ecc2df86550cca02fc01c885300fd01a6088809f00b1019e040805880bf1bbc02cc2e105fa2e22018c00f04d211745db8031176901461338afa8093200c397823b0fe5010e2cf84670106012a01dc8bb07361d5a01cc03909de0dbc00e80398092094442e40378286165c01b4031802601642cb84a10b16058401884670b3a02b2018c013006100d620680028063167c02c401d80e20ac43bc8064802f0bc442c40118bba03aa007c02103250036047875680130044005800d001e005c00e8417001100761158197003700542454017806a006c01c800f01660c140054011803a003e0218009003600d4008800d001e00c413f8017186600ec0bb88630336111200bc031002e149c277801a806300c401a801701be010c07d400f806200d400b80df008603ec00d800f09de019a007c031006a005c06f8043001e070403a873a801f00246068039195e010c01a800f0fd6066c05c821e802f017c00b80090aca006c01a820700860f5c1f0830500a2039c2d8406780860034115819d07ae009a00bc05f00860a7400b826b006a00c401c800d00ce008c05381c102fd019e1238008802f010c14e805f006200e401a80c50382028400d803500be08141038009195e0f5c00b405f8086017c232851d1181017e01881c1072a0364021c0190011007601c82e30035002600482ad0012010c0db8009003600e401a80f10016010c0068031011a002400d8039006a071c23882f90161002602181a3006200e401a81bd0906002400e80df0f36017c37680a080bf01f4025401d80ce0e540188043037a0024241801d001a068400d8035040a071c10382d50026068c081847d04320af41d384c102761d5444c828900bd019e0068031008606f424181a1003600d4004801d040a071c00980670432085c520839d114d019e0188043037a002424180390026220444f80370346008c04384c88013010c01881bd0026003424181a10346006c0118039006a002465681c7040a041c1d588d501ae1322004c031008606f4009800d0906068401a8067072a037c46a86fb00120be416f40678036010c0d18023007200d417c820705ae04aa021c2ab001a00c40338035008600e45f68c530141019e3cf81c080bf00d40118031007205f4063805e80870aac00d8043022613b40188035001a1e7c0cf81990382111c44f80670e7610642ab808a808703ec006800b015e01a4021809a80d30aac6298031007200d4006879f17da0704050401b80e2006c009885d00e2006c00980070711006e011801b0226001c072401b806201a40188071037a00e401a801b0ae20aa40368071037a0a0c01187e303460b8417e868300ee0a8c390407780e2068c01186830546299c5c687470e8a1d340918313029211d40b7406d80e2008c0d1803907ae0b8417e8683171501a60298070805b001c0054025805a) (ReplayFast.packedGroup 4 0x4c00580710c2208b4002801311ba0022008c839046a22e2004c00b000a009c27f800d02b6128c24e801107aa0ff4009807109de07d41ca837100121d5c3b382db0ea90026002801300e213bc03581730ffe171c15b8235117200243f9400d800a004c41f88bf046a1db2004c92d1151001600680051152005c44d8757002a043c02480d70041001642e800b038e03ec0c6818f002e003400c803901ae0e1c0028009197e042c07b807d01490066005885d001a32b4459803b038e081445f8049070e042404486a51171005e00c80fa801b005400e801f01f6024c0c5800d0eda33f433c86430092005c3b2401f82f6005200ec23b11ca012409e823b11de113c00a40138026008c42b800b003a01941708395004e0ff40c5884f050a10d2009c4ef0016062c00584ff0026122c676877b0a4e0e543cd800b055a00bc014801f043100a663481c702be059407786f4803f1e6c11782d7003e060c44d814f1179008608282dd0185007e3d188af059a226200ac7a50f7208ec392400f813e00b406f802d0062003c1ba8237005a00c40078015017e077c00f8ac917ae115c0c38020803f08dc0168031001e005405f81df06ba007c56387011795007e0168031001e0d7400f8029002a077c2df8655182600ac3b88ac28057077c0168031002a))) (q (ReplayFast.packedGroup 2 0x8d441e814b0f0d00463ab876b02961c92001c011000a004c004829d00e231f41ca80030eae00f43974003800a004c0388c7d072a0044004829d0156005440680170006161411a8138802f0a7405183fd085a1adc33582a5005e08d42618214802b00140098071074631f2008c005002600443b34009800a) (q (ReplayFast.packedGroup 1 0x1043774001800a004c0058001056600e400d4001801a00140098009053a01ac0058003091e00041ea83fd0022005441788bd0f4a01542a78a64802b) (ReplayFast.packedGroup 0 0x10006002c022800680070004005800705f2003c0168113004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19843 : (runProg 6 (evenMask 217) (s19843,get4 s19843 0) p19843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h24 h26 h36 h76 h82 h83 h88 h90 h96 h100 h102 h106 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have good : Claims4 f s19843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1123 u82 82) u88 88),Z6570,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,Z2249,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z5463 u96 96) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1390,Z6864,Z1390,Z1390⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨Z455,(R Z5872 u126 126),Z455,Z455⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7144,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2846 127),Z3886⟩,⟨⟨(R u15 Z767 15),Z6314,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1978,Z7680,Z1978,Z1978⟩,Z3092,(R (R Z4919 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5205,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u24 Z1189 24),Z6642,(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3326⟩,⟨⟨(R u102 Z292 102),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1411,Z6970,Z1411,Z1411⟩,Z2682,Z3696⟩,⟨⟨Z569,Z5994,Z569,Z569⟩,⟨Z1712,Z7439,Z1712,Z1712⟩,Z2902,(R Z4735 u76 76)⟩,⟨⟨(R u83 (R Z969 u81 81) 83),Z6424,(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R Z2054 u38 38),Z7726,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3113,(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5298 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1207 24),Z6719,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u113 Z2527 113),Z3454⟩,⟨⟨Z354,(R Z5730 u96 96),Z354,Z354⟩,⟨Z1481,Z6996,Z1481,Z1481⟩,(R u49 Z2718 49),Z3765⟩,⟨⟨(R u79 Z656 79),Z6056,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),Z7586,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2953 113),Z4782⟩,⟨⟨(R Z1046 u17 17),Z6468,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z7773,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,(R u127 Z3163 127),(R (R Z5032 u76 76) u112 112)⟩⟩,⟨⟨⟨Z179,(R Z5371 u96 96),Z179,Z179⟩,⟨(R u26 (R u18 Z1297 18) 26),Z6826,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,(R u49 (R u18 Z2550 18) 49),Z3540⟩,⟨⟨(R Z403 u88 88),(R (R Z5777 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1511 26),Z7106,(R u26 Z1511 26),(R u26 Z1511 26)⟩,(R Z2777 u38 38),Z3858⟩,⟨⟨(R u79 Z749 79),Z6132,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1957 102),Z7641,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3049 127),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u24 (R u18 Z1077 18) 24),Z6526,(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,(R u110 (R u106 Z2181 106) 110),(R u127 Z3250 127),(R (R Z5077 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5166 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,Z6590,Z1129,Z1129⟩,(R (R Z2266 u36 36) u42 42),(R u63 Z3271 63)⟩,⟨⟨Z247,(R (R Z5470 u36 36) u100 100),Z247,Z247⟩,⟨(R u26 Z1398 26),Z6875,(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 Z2634 113),Z3641⟩,⟨⟨(R Z481 u42 42),Z5930,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7171,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2852 127),(R (R Z4275 u36 36) u100 100)⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z6340,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z2009,Z7690,Z2009,Z2009⟩,Z3097,(R Z4939 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5219,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u24 Z1193 24),Z6656,(R u24 Z1193 24),(R u24 Z1193 24)⟩,(R Z2477 u46 46),Z3357⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1429,Z6977,Z1429,Z1429⟩,Z2691,Z3724⟩,⟨⟨Z581,Z6008,Z581,Z581⟩,⟨(R (R Z1736 u36 36) u42 42),Z7451,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R Z2909 u88 88),(R Z4749 u76 76)⟩,⟨⟨(R u24 (R u18 Z983 18) 24),Z6440,(R u24 (R u18 Z983 18) 24),(R u24 (R u18 Z983 18) 24)⟩,⟨(R u102 Z2072 102),Z7736,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3117,(R (R (R Z5008 u76 76) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z5317 u36 36) u100 100),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1273,Z6736,Z1273,Z1273⟩,(R u113 Z2534 113),Z3462⟩,⟨⟨Z366,(R (R Z5748 u96 96) u112 112),Z366,Z366⟩,⟨Z1493,Z7020,Z1493,Z1493⟩,(R u113 Z2732 113),Z3799⟩,⟨⟨(R Z695 u46 46),Z6068,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1871,Z7596,Z1871,Z1871⟩,Z2961,(R (R Z4789 u36 36) u100 100)⟩,⟨⟨Z1052,Z6482,Z1052,Z1052⟩,⟨(R u110 (R u106 Z2167 106) 110),Z7798,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,(R Z3200 u46 46),(R (R Z5046 u76 76) u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z5378 u36 36) u100 100) u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z6832,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,(R u113 Z2570 113),Z3572⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1515,Z7110,Z1515,Z1515⟩,(R u102 Z2789 102),Z3866⟩,⟨⟨(R u79 Z754 79),Z6148,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z7647,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R u127 Z3057 127),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u18 Z1083 18),Z6538,(R u18 Z1083 18),(R u18 Z1083 18)⟩,Z2192,(R u127 Z3254 127),(R (R Z5098 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5188 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 Z1174 83),Z6598,(R u83 Z1174 83),(R u83 Z1174 83)⟩,Z2314,(R u127 Z3295 127)⟩,⟨⟨(R Z272 u38 38),(R (R Z5499 u109 109) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1402,Z6889,Z1402,Z1402⟩,(R Z2668 u36 36),Z3651⟩,⟨⟨(R u15 Z519 15),Z5960,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1629,Z7427,Z1629,Z1629⟩,(R u24 Z2872 24),(R (R (R Z4515 u36 36) u96 96) u100 100)⟩,⟨⟨(R u83 Z951 83),Z6406,(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z2028,Z7696,Z2028,Z2028⟩,Z3105,(R (R (R Z4956 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5264 u96 96) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1197 24),Z6680,(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R u49 Z2510 49),Z3375⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5671 u36 36) u100 100) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6982,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R Z2697 u100 100),Z3756⟩,⟨⟨Z587,Z6022,Z587,Z587⟩,⟨Z1765,Z7472,Z1765,Z1765⟩,(R u49 Z2920 49),(R (R Z4764 u78 78) u112 112)⟩,⟨⟨(R u24 Z987 24),Z6447,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2104 u42 42),Z7749,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3121,(R (R (R Z5013 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z5348 u112 112),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6782,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u49 Z2542 49),Z3488⟩,⟨⟨Z383,(R (R Z5752 u96 96) u126 126),Z383,Z383⟩,⟨Z1497,Z7071,Z1497,Z1497⟩,(R u113 Z2743 113),Z3813⟩,⟨⟨(R u15 Z741 15),Z6092,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),Z7615,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R Z2986 u42 42),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨Z1064,Z6490,Z1064,Z1064⟩,⟨(R u106 Z2172 106),Z7824,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3232 63),(R (R Z5051 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5408 u109 109) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z6843,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,(R Z2593 u82 82),Z3613⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5788 u36 36) u100 100) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1519 26),Z7116,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u102 Z2798 102),Z3875⟩,⟨⟨(R u15 Z759 15),Z6162,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7659,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,Z3071,(R (R Z4894 u109 109) u112 112)⟩,⟨⟨(R u24 (R u18 Z1089 18) 24),Z6548,(R u24 (R u18 Z1089 18) 24),(R u24 (R u18 Z1089 18) 24)⟩,Z2224,(R u127 Z3259 127),(R (R (R Z5128 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5195,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z1185 24),Z6620,(R u24 Z1185 24),(R u24 Z1185 24)⟩,Z2401,Z3320⟩,⟨⟨(R u102 Z283 102),(R (R Z5588 u36 36) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1407 26),Z6935,(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R Z2672 u36 36),Z3670⟩,⟨⟨(R u79 Z555 79),Z5984,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2888,(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R u83 (R Z964 u81 81) 83),Z6414,(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨Z2039,Z7715,Z2039,Z2039⟩,Z3109,(R (R Z4965 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1201 24),Z6704,(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u49 Z2518 49),Z3434⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5713 u36 36) u96 96) u100 100) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,Z6989,Z1470,Z1470⟩,(R u49 Z2701 49),Z3761⟩,⟨⟨Z591,Z6032,Z591,Z591⟩,⟨(R Z1788 u36 36),Z7575,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2940 113),(R Z4773 u96 96)⟩,⟨⟨(R u83 Z1006 83),Z6454,(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨(R u106 Z2112 106),Z7761,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3126 63),(R (R (R Z5018 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5365 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1287 u81 81),Z6817,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2546 49),Z3496⟩,⟨⟨Z394,(R (R Z5766 u36 36) u100 100),Z394,Z394⟩,⟨Z1503,Z7098,Z1503,Z1503⟩,Z2753,Z3830⟩,⟨⟨(R u79 Z745 79),Z6120,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1953 102),Z7632,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u63 Z3024 63),(R (R Z4855 u96 96) u112 112)⟩,⟨⟨(R Z1072 u81 81),Z6498,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u106 Z2177 106),Z7831,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u63 Z3238 63),(R (R Z5055 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5454 u36 36) u96 96) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1375 83),Z6854,(R u83 Z1375 83),(R u83 Z1375 83)⟩,(R u49 Z2606 49),Z3618⟩,⟨⟨(R u65 Z441 65),(R Z5861 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z7127,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,(R u127 Z2834 127),Z3881⟩,⟨⟨(R u15 Z763 15),Z6302,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1969 102),Z7670,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3086,(R (R Z4906 u76 76) u78 78)⟩,⟨⟨Z1110,Z6562,Z1110,Z1110⟩,Z2240,(R u127 Z3263 127),(R (R Z5146 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z6572,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2252,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z5465 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1394,Z6866,Z1394,Z1394⟩,(R u113 (R u83 Z2624 83) 113),Z3635⟩,⟨⟨Z459,Z5874,Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7151,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2847 127),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u15 Z768 15),Z6316,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1980,Z7681,Z1980,Z1980⟩,Z3094,(R (R (R Z4920 u76 76) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5206,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1190 24),Z6644,(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3327⟩,⟨⟨(R Z294 u78 78),(R (R Z5614 u36 36) u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1412,Z6971,Z1412,Z1412⟩,Z2684,Z3697⟩,⟨⟨Z574,Z5996,Z574,Z574⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z7441,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,Z2906,(R (R Z4740 u76 76) u96 96)⟩,⟨⟨Z970,Z6428,Z970,Z970⟩,⟨(R u102 Z2059 102),Z7730,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3114,(R (R (R Z4992 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5299 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1208 24),Z6720,(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u113 Z2528 113),Z3456⟩,⟨⟨(R u24 Z356 24),(R Z5741 u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1482,Z7009,Z1482,Z1482⟩,(R u49 Z2719 49),Z3769⟩,⟨⟨(R u79 Z658 79),Z6060,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),Z7587,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2955 113),Z4784⟩,⟨⟨(R Z1048 u17 17),Z6472,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u106 Z2164 106),Z7774,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u127 Z3165 127),(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5372 u96 96) u126 126),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1298 26),Z6827,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 (R u18 Z2551 18) 49),Z3546⟩,⟨⟨(R Z404 u88 88),(R (R (R (R Z5779 u36 36) u100 100) u109 109) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1512 26),Z7107,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R Z2779 u38 38),Z3860⟩,⟨⟨(R u79 Z750 79),Z6136,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z7642,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,(R u127 Z3050 127),(R (R Z4862 u36 36) u100 100)⟩,⟨⟨(R u24 Z1080 24),Z6532,(R u24 Z1080 24),(R u24 Z1080 24)⟩,(R u106 Z2182 106),(R u127 Z3251 127),(R (R (R Z5078 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z5179 u78 78) u112 112),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1155 u19 19),Z6592,(R Z1155 u19 19),(R Z1155 u19 19)⟩,(R u106 Z2271 106),(R u63 Z3272 63)⟩,⟨⟨(R Z269 u38 38),(R (R Z5471 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1399,Z6876,Z1399,Z1399⟩,(R u113 (R u83 Z2635 83) 113),Z3642⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z5942,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7172,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2855,(R (R Z4276 u36 36) u100 100)⟩,⟨⟨(R u83 Z948 83),Z6342,(R u83 Z948 83),(R u83 Z948 83)⟩,⟨Z2024,Z7692,Z2024,Z2024⟩,Z3099,(R (R Z4941 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5237 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1194 24),Z6662,(R u24 Z1194 24),(R u24 Z1194 24)⟩,(R Z2478 u46 46),Z3359⟩,⟨⟨(R u15 Z315 15),(R Z5660 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6979,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R Z2694 u100 100),Z3729⟩,⟨⟨Z583,Z6012,Z583,Z583⟩,⟨(R (R Z1737 u38 38) u42 42),Z7458,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R Z2910 u88 88),(R (R Z4750 u76 76) u126 126)⟩,⟨⟨(R u18 Z984 18),Z6442,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7739,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3118,(R (R Z5009 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5324,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,Z6738,Z1274,Z1274⟩,(R u113 Z2537 113),Z3463⟩,⟨⟨(R u24 Z369 24),(R (R (R Z5749 u96 96) u112 112) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1494,Z7029,Z1494,Z1494⟩,(R u113 Z2733 113),Z3800⟩,⟨⟨(R Z697 u46 46),Z6080,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1886,Z7604,Z1886,Z1886⟩,Z2965,Z4796⟩,⟨⟨Z1053,Z6484,Z1053,Z1053⟩,⟨(R u110 (R u106 Z2168 106) 110),Z7800,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,(R Z3201 u46 46),(R (R (R Z5047 u76 76) u109 109) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5379 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u26 Z1304 26),Z6837,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u113 Z2572 113),Z3575⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,Z7111,Z1516,Z1516⟩,(R u102 Z2791 102),Z3868⟩,⟨⟨(R u79 Z755 79),Z6152,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1962 102),Z7650,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u127 Z3061 127),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨Z1086,Z6540,Z1086,Z1086⟩,Z2193,(R u127 Z3255 127),(R Z5100 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5190 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1179 u88 88),Z6600,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2317 u46 46),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨(R Z273 u38 38),(R Z5504 u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1404,Z6890,Z1404,Z1404⟩,Z2669,Z3661⟩,⟨⟨(R u15 Z531 15),Z5970,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7429,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u24 Z2875 24),(R (R (R Z4516 u36 36) u96 96) u100 100)⟩,⟨⟨(R u83 Z952 83),Z6408,(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z2029,Z7698,Z2029,Z2029⟩,Z3106,(R Z4958 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5265 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1198 24),Z6684,(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R u49 Z2514 49),Z3378⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6983,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R Z2698 u100 100),Z3758⟩,⟨⟨Z588,Z6024,Z588,Z588⟩,⟨Z1783,Z7486,Z1783,Z1783⟩,(R u49 Z2926 49),(R Z4766 u78 78)⟩,⟨⟨(R u24 Z989 24),Z6448,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2105 u42 42),Z7751,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3122,(R (R (R Z5015 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z141,Z5350,Z141,Z141⟩,⟨(R (R Z1283 u81 81) u90 90),Z6790,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u49 Z2543 49),Z3489⟩,⟨⟨Z386,(R (R Z5762 u36 36) u100 100),Z386,Z386⟩,⟨Z1499,Z7095,Z1499,Z1499⟩,(R u113 Z2744 113),Z3816⟩,⟨⟨(R u79 Z742 79),Z6100,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1923 u109 109),Z7617,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u106 Z2994 106),(R (R Z4828 u36 36) u100 100)⟩,⟨⟨Z1065,Z6492,Z1065,Z1065⟩,⟨(R u110 (R u106 Z2173 106) 110),Z7825,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,(R u63 Z3233 63),(R (R Z5052 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5410 u109 109),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1364,Z6845,Z1364,Z1364⟩,Z2594,Z3614⟩,⟨⟨(R u65 Z434 65),Z5826,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1520,Z7117,Z1520,Z1520⟩,(R Z2801 u126 126),Z3878⟩,⟨⟨(R u15 Z760 15),Z6164,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1966 102),Z7662,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3080,(R Z4899 u112 112)⟩,⟨⟨(R u24 Z1092 24),Z6552,(R u24 Z1092 24),(R u24 Z1092 24)⟩,Z2236,(R u127 Z3260 127),(R (R (R (R Z5138 u36 36) u78 78) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5197 u96 96),Z35,Z35⟩,⟨(R u24 Z1186 24),Z6628,(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R u63 (R u15 Z2411 15) 63),Z3322⟩,⟨⟨Z285,(R (R (R Z5598 u36 36) u96 96) u100 100),Z285,Z285⟩,⟨(R u26 Z1408 26),Z6944,(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R Z2673 u36 36),Z3684⟩,⟨⟨(R u79 Z556 79),Z5986,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7435,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2896,(R (R (R Z4588 u36 36) u100 100) u126 126)⟩,⟨⟨(R u83 (R Z965 u81 81) 83),Z6416,(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨Z2040,Z7716,Z2040,Z2040⟩,Z3110,(R (R Z4980 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5274 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u24 Z1202 24),Z6706,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u49 (R Z2524 u17 17) 49),Z3437⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1478,Z6990,Z1478,Z1478⟩,(R u49 Z2705 49),Z3762⟩,⟨⟨(R u15 Z621 15),Z6042,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),Z7576,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2943 113),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z1016,Z6456,Z1016,Z1016⟩,⟨(R u106 Z2113 106),Z7766,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3127 63),(R (R (R Z5019 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5368 u96 96) u109 109),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z6819,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,(R u49 Z2547 49),Z3517⟩,⟨⟨Z397,(R (R (R Z5767 u36 36) u100 100) u126 126),Z397,Z397⟩,⟨Z1504,Z7100,Z1504,Z1504⟩,Z2768,Z3847⟩,⟨⟨(R u79 Z746 79),Z6122,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1954 102),Z7633,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u63 Z3025 63),(R Z4856 u96 96)⟩,⟨⟨(R Z1074 u81 81),Z6500,(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R u106 Z2178 106),(R u63 Z3247 63),(R (R Z5056 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5459 u96 96) u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u83 Z1376 83),Z6858,(R u83 Z1376 83),(R u83 Z1376 83)⟩,(R u49 Z2608 49),Z3619⟩,⟨⟨(R u65 Z446 65),(R (R Z5864 u109 109) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z7130,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,(R u127 Z2837 127),Z3882⟩,⟨⟨(R u15 Z764 15),Z6304,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z7671,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,Z3087,(R (R (R Z4910 u76 76) u78 78) u96 96)⟩,⟨⟨Z1111,Z6564,Z1111,Z1111⟩,Z2241,Z3264,(R (R (R Z5147 u78 78) u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z6580,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,Z2261,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5468 u36 36) u100 100) u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1395 26),Z6867,(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u113 Z2632 113),Z3637⟩,⟨⟨(R u26 Z471 26),Z5902,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7157,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2849 127),(R Z4116 u76 76)⟩,⟨⟨(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),Z6332,(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112)⟩,⟨Z1993,Z7685,Z1993,Z1993⟩,Z3095,(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5207 u126 126),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u24 Z1191 24),Z6646,(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R u127 (R u79 Z2447 79) 127),Z3351⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5616 u36 36) u100 100) u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1413,Z6972,Z1413,Z1413⟩,Z2686,Z3703⟩,⟨⟨Z578,Z5998,Z578,Z578⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z7442,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R Z2907 u88 88),(R (R (R Z4741 u36 36) u76 76) u100 100)⟩,⟨⟨(R u24 (R u18 Z981 18) 24),Z6432,(R u24 (R u18 Z981 18) 24),(R u24 (R u18 Z981 18) 24)⟩,⟨(R u102 Z2060 102),Z7732,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3115,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z5302 u126 126),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1235,Z6726,Z1235,Z1235⟩,(R u113 Z2530 113),Z3458⟩,⟨⟨(R u24 Z359 24),(R (R (R Z5743 u96 96) u109 109) u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1490,Z7017,Z1490,Z1490⟩,(R u113 Z2727 113),Z3773⟩,⟨⟨Z692,Z6062,Z692,Z692⟩,⟨(R Z1815 u100 100),Z7590,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2956 113),Z4786⟩,⟨⟨(R Z1049 u17 17),Z6474,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u106 Z2165 106),Z7780,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R Z3175 u109 109) u126 126),(R (R Z5035 u76 76) u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5374 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z6828,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,(R u113 Z2568 113),Z3547⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5780 u36 36) u100 100) u109 109),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1513 26),Z7108,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u102 Z2782 102),Z3861⟩,⟨⟨(R u79 Z751 79),Z6140,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z7643,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R u127 Z3051 127),(R (R (R Z4863 u36 36) u100 100) u109 109)⟩,⟨⟨(R u18 Z1081 18),Z6534,(R u18 Z1081 18),(R u18 Z1081 18)⟩,(R u106 Z2186 106),(R u127 Z3252 127),(R (R Z5091 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5183 u78 78) u109 109) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u83 Z1167 83),Z6594,(R u83 Z1167 83),(R u83 Z1167 83)⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),(R u63 Z3273 63)⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5472 u36 36) u100 100) u126 126),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1400,Z6881,Z1400,Z1400⟩,(R u113 (R u83 Z2636 83) 113),Z3644⟩,⟨⟨Z512,Z5956,Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7423,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2859,Z4292⟩,⟨⟨(R u83 Z949 83),Z6402,(R u83 Z949 83),(R u83 Z949 83)⟩,⟨Z2025,Z7694,Z2025,Z2025⟩,Z3100,(R (R (R Z4942 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5248 u36 36) u100 100),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u24 Z1195 24),Z6664,(R u24 Z1195 24),(R u24 Z1195 24)⟩,Z2479,Z3372⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5668 u36 36) u100 100) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6980,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,Z2695,Z3733⟩,⟨⟨Z585,Z6018,Z585,Z585⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7459,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R Z2911 u88 88),(R (R Z4757 u78 78) u96 96)⟩,⟨⟨(R u18 Z985 18),Z6445,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2083,Z7740,Z2083,Z2083⟩,Z3119,(R (R Z5010 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z5341 u96 96),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1277,Z6741,Z1277,Z1277⟩,(R u113 (R Z2540 u81 81) 113),Z3464⟩,⟨⟨(R u24 Z372 24),(R Z5750 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1495,Z7034,Z1495,Z1495⟩,(R u113 Z2738 113),Z3810⟩,⟨⟨(R u15 Z727 15),Z6084,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z7611,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u26 Z2969 26),(R Z4798 u126 126)⟩,⟨⟨Z1057,Z6487,Z1057,Z1057⟩,⟨(R u110 (R u106 Z2169 106) 110),Z7801,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,(R Z3202 u46 46),(R (R Z5049 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5380 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z6839,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,(R u113 Z2573 113),Z3578⟩,⟨⟨(R u1 Z423 1),(R (R Z5786 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1517 26),Z7113,(R u26 Z1517 26),(R u26 Z1517 26)⟩,Z2792,Z3873⟩,⟨⟨(R u79 Z757 79),Z6158,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1963 102),Z7651,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u127 Z3062 127),(R (R (R Z4867 u36 36) u100 100) u126 126)⟩,⟨⟨(R u24 (R u18 Z1087 18) 24),Z6542,(R u24 (R u18 Z1087 18) 24),(R u24 (R u18 Z1087 18) 24)⟩,Z2198,(R u127 Z3257 127),(R (R Z5101 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5191 u78 78) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1183 24),Z6612,(R u24 Z1183 24),(R u24 Z1183 24)⟩,(R Z2318 u46 46),Z3317⟩,⟨⟨Z276,(R (R Z5505 u112 112) u126 126),Z276,Z276⟩,⟨(R u26 Z1405 26),Z6894,(R u26 Z1405 26),(R u26 Z1405 26)⟩,(R Z2670 u36 36),Z3663⟩,⟨⟨(R u79 Z550 79),Z5978,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7431,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u24 Z2878 24),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R u83 Z960 83),Z6410,(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z2030,Z7703,Z2030,Z2030⟩,Z3107,(R (R Z4962 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5269 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1199 24),Z6688,(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R u49 Z2515 49),Z3380⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,Z6984,Z1447,Z1447⟩,(R Z2699 u100 100),Z3759⟩,⟨⟨Z589,Z6026,Z589,Z589⟩,⟨(R Z1786 u36 36),Z7567,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u49 Z2929 49),Z4768⟩,⟨⟨(R u83 Z1004 83),Z6450,(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨(R Z2107 u42 42),Z7752,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3123,(R (R (R (R Z5016 u36 36) u76 76) u100 100) u109 109)⟩⟩,⟨⟨⟨Z158,(R (R Z5353 u36 36) u100 100),Z158,Z158⟩,⟨(R (R Z1285 u81 81) u90 90),Z6791,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u49 Z2544 49),Z3491⟩,⟨⟨Z390,(R (R (R Z5764 u36 36) u100 100) u112 112),Z390,Z390⟩,⟨Z1500,Z7096,Z1500,Z1500⟩,(R u113 Z2745 113),Z3817⟩,⟨⟨(R u79 Z743 79),Z6112,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1951 102),Z7626,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u106 Z3005 106),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R Z1070 u81 81),Z6494,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u110 (R u106 Z2174 106) 110),Z7826,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,(R u63 Z3234 63),(R (R (R Z5053 u76 76) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5415,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1366 u19 19),Z6846,(R Z1366 u19 19),(R Z1366 u19 19)⟩,(R u49 Z2596 49),Z3615⟩,⟨⟨(R u65 Z437 65),(R Z5833 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z7123,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,Z2806,Z3879⟩,⟨⟨(R u15 Z761 15),Z6168,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z7664,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,Z3083,(R (R Z4900 u112 112) u126 126)⟩,⟨⟨(R u18 Z1094 18),Z6558,(R u18 Z1094 18),(R u18 Z1094 18)⟩,Z2237,(R u127 Z3261 127),(R (R (R Z5144 u78 78) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5198 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1187 24),Z6632,(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R u63 (R u15 Z2417 15) 63),Z3324⟩,⟨⟨(R u102 Z286 102),(R Z5602 u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1409 26),Z6959,(R u26 Z1409 26),(R u26 Z1409 26)⟩,Z2678,Z3690⟩,⟨⟨(R u79 Z557 79),Z5990,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2897,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u83 (R Z966 u81 81) 83),Z6418,(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨Z2050,Z7717,Z2050,Z2050⟩,Z3111,(R (R (R Z4981 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5275 u36 36) u100 100),Z88,Z88⟩,⟨(R u24 Z1204 24),Z6708,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u113 Z2525 113),Z3451⟩,⟨⟨Z349,(R (R (R Z5715 u36 36) u96 96) u100 100),Z349,Z349⟩,⟨Z1479,Z6991,Z1479,Z1479⟩,(R u49 Z2706 49),Z3763⟩,⟨⟨(R u15 Z622 15),Z6050,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,Z7577,Z1809,Z1809⟩,(R u113 Z2947 113),Z4776⟩,⟨⟨(R (R Z1022 u82 82) u88 88),Z6460,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2125,Z7768,Z2125,Z2125⟩,(R u63 Z3128 63),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5369 u96 96) u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6822,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,(R u49 (R u18 Z2548 18) 49),Z3519⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5775 u36 36) u100 100) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1506 26),Z7102,(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z2775,Z3848⟩,⟨⟨(R u79 Z747 79),Z6124,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7636,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u63 Z3037 63),(R Z4857 u96 96)⟩,⟨⟨(R Z1075 u81 81),Z6516,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u110 (R u106 Z2179 106) 110),(R u127 Z3248 127),(R (R (R Z5063 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5460 u96 96) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u83 Z1381 83),Z6860,(R u83 Z1381 83),(R u83 Z1381 83)⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R u65 Z449 65),(R Z5869 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z7132,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,(R u127 Z2840 127),Z3883⟩,⟨⟨(R u15 Z765 15),Z6306,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1973 102),Z7672,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z3089,(R (R Z4915 u76 76) u78 78)⟩,⟨⟨Z1112,Z6566,Z1112,Z1112⟩,Z2242,(R u63 Z3265 63),(R (R (R Z5149 u36 36) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z6584,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R (R Z2263 u36 36) u42 42),(R u63 Z3270 63)⟩,⟨⟨Z244,(R (R (R Z5469 u36 36) u100 100) u112 112),Z244,Z244⟩,⟨(R u26 Z1397 26),Z6868,(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u113 (R u83 Z2633 83) 113),Z3639⟩,⟨⟨(R u26 Z476 26),Z5915,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7166,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2850 127),(R (R Z4119 u76 76) u126 126)⟩,⟨⟨(R u26 (R u18 Z875 18) 26),Z6338,(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨Z2002,Z7686,Z2002,Z2002⟩,Z3096,(R (R (R Z4927 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5212 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1192 24),Z6652,(R u24 Z1192 24),(R u24 Z1192 24)⟩,Z2471,Z3352⟩,⟨⟨(R u15 Z308 15),Z5650,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1414,Z6975,Z1414,Z1414⟩,Z2688,Z3719⟩,⟨⟨Z580,Z6002,Z580,Z580⟩,⟨(R (R Z1735 u36 36) u38 38),Z7443,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2908 u88 88),(R (R Z4747 u76 76) u112 112)⟩,⟨⟨(R u24 (R u18 Z982 18) 24),Z6438,(R u24 (R u18 Z982 18) 24),(R u24 (R u18 Z982 18) 24)⟩,⟨Z2066,Z7734,Z2066,Z2066⟩,Z3116,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5316 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1236 26),Z6735,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2531 113),Z3460⟩,⟨⟨(R u24 Z365 24),(R (R Z5747 u96 96) u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1491,Z7019,Z1491,Z1491⟩,(R u113 Z2731 113),Z3794⟩,⟨⟨(R Z694 u46 46),Z6064,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1817,Z7592,Z1817,Z1817⟩,(R u113 Z2958 113),(R Z4788 u96 96)⟩,⟨⟨Z1051,Z6476,Z1051,Z1051⟩,⟨(R u106 Z2166 106),Z7789,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3195,(R (R Z5043 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5376 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z6829,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,(R u113 Z2569 113),Z3551⟩,⟨⟨Z406,(R (R (R Z5783 u36 36) u100 100) u112 112),Z406,Z406⟩,⟨Z1514,Z7109,Z1514,Z1514⟩,Z2783,Z3864⟩,⟨⟨(R u79 Z753 79),Z6144,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1960 102),Z7645,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3056 127),(R (R (R Z4864 u36 36) u100 100) u112 112)⟩,⟨⟨(R u18 Z1082 18),Z6536,(R u18 Z1082 18),(R u18 Z1082 18)⟩,Z2191,(R u127 Z3253 127),(R (R (R Z5092 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5187 u78 78) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 Z1168 83),Z6596,(R u83 Z1168 83),(R u83 Z1168 83)⟩,Z2313,(R u63 Z3274 63)⟩,⟨⟨(R Z271 u38 38),Z5486,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1401,Z6883,Z1401,Z1401⟩,Z2647,Z3647⟩,⟨⟨(R u15 Z518 15),Z5958,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u24 Z1617 24),Z7426,(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z2871,(R Z4300 u112 112)⟩,⟨⟨(R u83 Z950 83),Z6404,(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z2027,Z7695,Z2027,Z2027⟩,Z3101,(R Z4950 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5258 u36 36) u96 96) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1196 24),Z6672,(R u24 Z1196 24),(R u24 Z1196 24)⟩,(R u49 Z2509 49),Z3373⟩,⟨⟨(R u79 Z334 79),(R (R Z5670 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6981,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R Z2696 u100 100),Z3735⟩,⟨⟨Z586,Z6020,Z586,Z586⟩,⟨(R u106 (R u102 Z1756 102) 106),Z7471,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2912,(R (R (R Z4758 u36 36) u78 78) u100 100)⟩,⟨⟨(R u18 Z986 18),Z6446,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2095,Z7743,Z2095,Z2095⟩,Z3120,(R (R (R Z5011 u76 76) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5342 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,Z6747,Z1280,Z1280⟩,Z2541,Z3467⟩,⟨⟨Z380,(R (R Z5751 u96 96) u126 126),Z380,Z380⟩,⟨Z1496,Z7070,Z1496,Z1496⟩,(R u113 Z2739 113),Z3811⟩,⟨⟨(R u15 Z731 15),Z6090,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),Z7613,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u26 Z2978 26),(R Z4802 u96 96)⟩,⟨⟨Z1059,Z6488,Z1059,Z1059⟩,⟨(R u106 Z2171 106),Z7810,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3203 u46 46),(R (R (R Z5050 u76 76) u109 109) u126 126)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5381 u36 36) u100 100) u126 126),Z194,Z194⟩,⟨(R u26 (R u18 Z1306 18) 26),Z6841,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,(R u113 Z2575 113),Z3589⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5787 u36 36) u100 100) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1518 26),Z7115,(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R u102 Z2795 102),Z3874⟩,⟨⟨Z758,Z6160,Z758,Z758⟩,⟨(R u110 (R u102 Z1964 102) 110),Z7655,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,(R u127 Z3063 127),Z4880⟩,⟨⟨(R u24 (R u18 Z1088 18) 24),Z6544,(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,Z2212,(R u127 Z3258 127),(R (R (R Z5117 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5193,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1184 24),Z6618,(R u24 Z1184 24),(R u24 Z1184 24)⟩,(R Z2319 u46 46),Z3318⟩,⟨⟨(R u102 Z277 102),(R Z5508 u126 126),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1406 26),Z6900,(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R Z2671 u36 36),Z3668⟩,⟨⟨(R u79 Z551 79),Z5980,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2886,(R (R (R Z4576 u36 36) u100 100) u112 112)⟩,⟨⟨(R u83 Z961 83),Z6412,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z2038,Z7710,Z2038,Z2038⟩,Z3108,(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5271 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1200 24),Z6702,(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u49 Z2516 49),Z3420⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5712 u36 36) u96 96) u100 100) u109 109),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1456,Z6985,Z1456,Z1456⟩,Z2700,Z3760⟩,⟨⟨Z590,Z6028,Z590,Z590⟩,⟨(R Z1787 u36 36),Z7573,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2932 49),Z4769⟩,⟨⟨(R u83 Z1005 83),Z6452,(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨(R Z2108 u42 42),Z7753,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3125 63),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5363 u36 36) u96 96) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6806,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u49 (R u18 Z2545 18) 49),Z3495⟩,⟨⟨Z392,(R (R Z5765 u36 36) u100 100),Z392,Z392⟩,⟨(R u26 Z1501 26),Z7097,(R u26 Z1501 26),(R u26 Z1501 26)⟩,Z2750,Z3823⟩,⟨⟨(R u79 Z744 79),Z6118,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z7631,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R (R Z3013 u90 90) u126 126),(R (R (R Z4849 u36 36) u96 96) u100 100)⟩,⟨⟨(R Z1071 u81 81),Z6496,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z7830,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,(R u63 Z3237 63),(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5416 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u83 Z1369 83),Z6847,(R u83 Z1369 83),(R u83 Z1369 83)⟩,(R u49 Z2597 49),Z3616⟩,⟨⟨(R u65 Z440 65),(R (R Z5859 u112 112) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z7126,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,(R u63 Z2814 63),Z3880⟩,⟨⟨(R u15 Z762 15),Z6298,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7668,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,Z3085,(R Z4903 u126 126)⟩,⟨⟨(R u18 Z1095 18),Z6560,(R u18 Z1095 18),(R u18 Z1095 18)⟩,Z2238,(R u127 Z3262 127),(R (R Z5145 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5204 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1188 24),Z6636,(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R u63 (R u15 Z2420 15) 63),Z3325⟩,⟨⟨(R u102 Z289 102),(R Z5606 u96 96),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u26 Z1410 26),Z6960,(R u26 Z1410 26),(R u26 Z1410 26)⟩,Z2680,Z3694⟩,⟨⟨(R Z562 u76 76),Z5992,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7437,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2899,(R Z4734 u76 76)⟩,⟨⟨(R u83 (R Z967 u81 81) 83),Z6422,(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7724,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3112,(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5276 u36 36) u100 100) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1205 24),Z6713,(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u113 Z2526 113),Z3452⟩,⟨⟨Z353,(R (R (R (R Z5716 u36 36) u96 96) u100 100) u126 126),Z353,Z353⟩,⟨Z1480,Z6994,Z1480,Z1480⟩,(R u49 Z2707 49),Z3764⟩,⟨⟨(R u15 Z634 15),Z6052,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),Z7583,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2952 113),Z4781⟩,⟨⟨(R Z1045 u17 17),Z6464,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z2135 u109 109),Z7771,(R Z2135 u109 109),(R Z2135 u109 109)⟩,(R u63 Z3140 63),(R Z5030 u76 76)⟩⟩,⟨⟨⟨Z173,(R Z5370 u96 96),Z173,Z173⟩,⟨(R u26 (R u18 Z1296 18) 26),Z6824,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,(R u49 Z2549 49),Z3521⟩,⟨⟨(R Z402 u88 88),(R (R Z5776 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1507 26),Z7104,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R Z2776 u38 38),Z3854⟩,⟨⟨(R u79 Z748 79),Z6128,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1956 102),Z7638,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3045 127),(R (R Z4858 u96 96) u126 126)⟩,⟨⟨Z1076,Z6522,Z1076,Z1076⟩,(R u110 (R u106 Z2180 106) 110),(R u127 Z3249 127),(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5461 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u83 Z1382 83),Z6861,(R u83 Z1382 83),(R u83 Z1382 83)⟩,(R u113 Z2622 113),Z3632⟩,⟨⟨(R u65 Z452 65),(R (R Z5870 u112 112) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1553,Z7136,Z1553,Z1553⟩,(R u127 Z2841 127),Z3884⟩,⟨⟨(R u15 Z766 15),Z6310,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,Z7679,Z1977,Z1977⟩,Z3091,(R (R (R Z4917 u76 76) u78 78) u112 112)⟩,⟨⟨Z1122,Z6568,Z1122,Z1122⟩,Z2248,(R u63 Z3266 63),(R (R (R Z5151 u36 36) u78 78) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19843 ok19843)
