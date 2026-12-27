import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s23363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105557411463192) (lf 57349) (lf 57349)) (node (lf 59926403964941) (lf 1004418175020449804) (lf 59926403964941) (lf 59926403964941)) (node (lf 12765570287405265141786) (lf 8707800028486463782924) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162371)) (node (node (lf 11476787339) (lf 95665833492508) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 122608700391472) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 1044926379994775590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193)) (node (node (lf 14161191059) (lf 136347764326444) (lf 14161191059) (lf 14161191059)) (node (lf 1459221259480481796) (lf 1004417079401119814) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722499121) (lf 891816085010481200) (lf 62129722499121) (lf 62129722499121)) (lf 3457393)) (node (node (lf 1826977) (lf 16107044960) (lf 1826977) (lf 1826977)) (node (lf 62128917192721) (lf 936849886690279432) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905775554793) (lf 8707773033276978577468) (lf 136905775554793) (lf 136905775554793)) (lf 9663873040))) (node (node (node (lf 1089541) (lf 864786790262095896) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 1004411578487455764) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 876645) (lf 101165002260500) (lf 876645) (lf 876645)) (lf 3244301)) (node (node (lf 1171471) (lf 1015836) (lf 1171471) (lf 1171471)) (node (lf 33539064438813) (lf 1004406082942500914) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925227) (lf 9002947947960004640806) (lf 1925227) (lf 1925227)) (lf 3293511)) (node (node (lf 1237015) (lf 927837189072076846) (lf 1237015) (lf 1237015)) (node (lf 50033081278475) (lf 1004421478118785104) (lf 50033081278475) (lf 50033081278475)) (node (lf 1153054011597586640) (lf 1044949469739221040) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3391869)) (node (node (lf 6509830169) (lf 122605479125012) (lf 6509830169) (lf 6509830169)) (node (lf 16309215443) (lf 8707836055084459556872) (lf 16309215443) (lf 16309215443)) (node (lf 2056315) (lf 9003074065242245660740) (lf 2056315) (lf 2056315)) (lf 819734300642869264))) (node (node (node (lf 4764803079) (lf 16107044888) (lf 4764803079) (lf 4764803079)) (node (lf 3959873587) (lf 1004410480183771174) (lf 3959873587) (lf 3959873587)) (node (lf 1990891) (lf 972878684514615316) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 44531361898509) (lf 927841584031383596) (lf 44531361898509) (lf 44531361898509)) (node (lf 1573053) (lf 122609506648144) (lf 1573053) (lf 1573053)) (node (lf 68727060930605) (lf 1098979475557613610) (lf 68727060930605) (lf 68727060930605)) (lf 3391835)) (node (node (lf 18143619751945) (lf 105565599039546) (lf 18143619751945) (lf 18143619751945)) (node (lf 15906513093) (lf 630578717843881992) (lf 15906513093) (lf 15906513093)) (node (lf 2007157) (lf 9003056040948131495986) (lf 2007157) (lf 2007157)) (lf 1597464)) (node (node (lf 15503581351) (lf 882810539452432392) (lf 15503581351) (lf 15503581351)) (node (lf 2007189) (lf 765688905688498188) (lf 2007189) (lf 2007189)) (lf 1056879) (lf 7084369458605781860368))) (node (node (node (lf 1188959098322862084) (lf 131949717749784) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1387172460931465236) (lf 891817740988891178) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1876165) (lf 8560262109091584475156) (lf 1876165) (lf 1876165)) (lf 3506479)) (node (node (lf 114909770817673) (lf 14362001452) (lf 114909770817673) (lf 114909770817673)) (node (lf 141300197728417) (lf 1099000917242314812) (lf 141300197728417) (lf 141300197728417)) (node (lf 16175194343) (lf 882803388063301680) (lf 16175194343) (lf 16175194343)) (lf 3309923)) (node (node (lf 18143888187405) (lf 1116998268757999680) (lf 18143888187405) (lf 18143888187405)) (node (lf 43435743043599) (lf 6936741458422261956616) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130775) (lf 972891881070067792) (lf 16712130775) (lf 16712130775)) (lf 107215269396544)) (node (node (lf 32438747504683) (lf 860280996711710732) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798002144061571270) (lf 891813890684928012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1958079) (lf 8855364976076177129488)))) (node (node (node (node (lf 90119) (lf 8321728536) (lf 90119) (lf 90119)) (node (lf 59927477723149) (lf 1062954524816015372) (lf 59927477723149) (lf 59927477723149)) (node (lf 794719) (lf 9003056020057410568204) (lf 794719) (lf 794719)) (lf 3252619)) (node (node (lf 1155085) (lf 100063880069148) (lf 1155085) (lf 1155085)) (node (lf 138001394393267) (lf 114362027737136) (lf 138001394393267) (lf 138001394393267)) (node (lf 1621357445551800420) (lf 972878685722574886) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3522881)) (node (node (lf 14161240211) (lf 819750798014988334) (lf 14161240211) (lf 14161240211)) (node (lf 56630687948871) (lf 1044957722384859206) (lf 56630687948871) (lf 56630687948871)) (node (lf 111225898279995991730552880) (lf 1098981670956531760) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309941)) (node (node (lf 1237135) (lf 16107143280) (lf 1237135) (lf 1237135)) (node (lf 14027448465) (lf 7674692286165279014920) (lf 14027448465) (lf 14027448465)) (node (lf 141303956283625) (lf 8560262131081817030716) (lf 141303956283625) (lf 141303956283625)) (lf 79171279847440))) (node (node (node (lf 1409392645) (lf 95663954444312) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622097) (lf 1004421474092253204) (lf 35737416622097) (lf 35737416622097)) (node (lf 942187) (lf 936830091722620948) (lf 942187) (lf 942187)) (lf 3490065)) (node (node (lf 5301723143) (lf 131949717749788) (lf 5301723143) (lf 5301723143)) (node (lf 8389140541) (lf 1004418177570586674) (lf 8389140541) (lf 8389140541)) (node (lf 7181262891) (lf 9003074048749571244070) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 5838675991) (lf 95665833902126) (lf 5838675991) (lf 5838675991)) (node (lf 1053955576127045770) (lf 1062972121565462608) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896979) (lf 1062968266563715120) (lf 7986896979) (lf 7986896979)) (lf 3506557)) (node (node (lf 12953329809) (lf 127558314950719) (lf 12953329809) (lf 12953329809)) (node (lf 1777875) (lf 6124985642184786214924) (lf 1777875) (lf 1777875)) (node (lf 8255135803) (lf 8707908152260916215888) (lf 8255135803) (lf 8255135803)) (lf 963849490866208784))) (node (node (node (lf 10134560903) (lf 113256140750872) (lf 10134560903) (lf 10134560903)) (node (lf 133603213598867) (lf 1004418176765280294) (lf 133603213598867) (lf 133603213598867)) (node (lf 7315726437) (lf 7231970434992514236436) (lf 7315726437) (lf 7315726437)) (lf 3473695)) (node (node (lf 44533509398541) (lf 1116992771199516716) (lf 44533509398541) (lf 44533509398541)) (node (lf 516143) (lf 127556168122472) (lf 516143) (lf 516143)) (node (lf 13429788193594314407980) (lf 8560136020396645777450) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3318163)) (node (node (lf 10330573011789929414664) (lf 1116994970223067194) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15906513037) (lf 8559919828922833928200) (lf 15906513037) (lf 15906513037)) (node (lf 8389599349) (lf 972880885953790012) (lf 8389599349) (lf 8389599349)) (lf 107214061027356)) (node (node (lf 1515687) (lf 909832137216704520) (lf 1515687) (lf 1515687)) (node (lf 48934106587207) (lf 8560054939110678544396) (lf 48934106587207) (lf 48934106587207)) (lf 2105595) (lf 8855274904083629555728))) (node (node (node (lf 9731907717) (lf 105557411594268) (lf 9731907717) (lf 9731907717)) (node (lf 101717107957927) (lf 1004418177033715754) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047274535) (lf 765703199339659302) (lf 7047274535) (lf 7047274535)) (lf 3309873)) (node (node (lf 936836693155233932) (lf 16643981356) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1153027620231119008) (lf 1004413780731969604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943791) (lf 1062947375842476080) (lf 16040943791) (lf 16040943791)) (lf 3211625)) (node (node (lf 10478020867438799962132) (lf 13825163342) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 131405666967751) (lf 101164196954120) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577650871) (lf 972892980581695570) (lf 16577650871) (lf 16577650871)) (lf 16107044931)) (node (node (lf 129205167055019) (lf 1004400582834143244) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798001593970114710) (lf 1062950676525318156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067569) (lf 79171280388112)))) (node (node (node (node (lf 1138821) (lf 360472) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 1004393986301149204) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1827031) (lf 6936723450620822208532) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 80999653353768227677749252) (lf 12885426204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9224227824150620029098) (lf 127556167467056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136905372803303) (lf 7674692302657953431590) (lf 136905372803303) (lf 136905372803303)) (lf 3227973)) (node (node (lf 1677893651) (lf 8855301942174068244526) (lf 1677893651) (lf 1677893651)) (node (lf 12027736550504384708614) (lf 936859785985917002) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057856721) (lf 1044942872669356080) (lf 132507057856721) (lf 132507057856721)) (lf 3424633)) (node (node (lf 8191210140627507527822) (lf 9150666037728258162766) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 8707745983091911983112) (lf 1728595) (lf 1728595)) (node (lf 136905641238713) (lf 9003074060844199149628) (lf 136905641238713) (lf 136905641238713)) (lf 79167790219280))) (node (node (node (lf 1122437) (lf 100062001020952) (lf 1122437) (lf 1122437)) (node (lf 62126769446957) (lf 1099000914557960212) (lf 62126769446957) (lf 62126769446957)) (node (lf 106994141370981130044981282) (lf 1062930883168043028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375385)) (node (node (lf 11745239183) (lf 864786790262095916) (lf 11745239183) (lf 11745239183)) (node (lf 4094009373) (lf 1098983324385181746) (lf 4094009373) (lf 4094009373)) (node (lf 15906726059) (lf 882798990016774186) (lf 15906726059) (lf 15906726059)) (lf 3211601)) (node (node (lf 14429642899) (lf 105565330604086) (lf 14429642899) (lf 14429642899)) (node (lf 14027415693) (lf 1044957723592818776) (lf 14027415693) (lf 14027415693)) (node (lf 16846332147) (lf 1099008059235991600) (lf 16846332147) (lf 16846332147)) (lf 3408255)) (node (node (lf 1876101) (lf 1004393985495842824) (lf 1876101) (lf 1876101)) (node (lf 1728661) (lf 8559955859918876213260) (lf 1728661) (lf 1728661)) (node (lf 138004951548090) (lf 9003056061838852423768) (lf 138004951548090) (lf 138004951548090)) (lf 79173159059472))) (node (node (node (lf 13355835527) (lf 6443188248) (lf 13355835527) (lf 13355835527)) (node (lf 133053390676114) (lf 1098983323579875366) (lf 133053390676114) (lf 133053390676114)) (node (lf 7315693637) (lf 8707745989688981749780) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 82209907429036952849072140) (lf 1080966172666970156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564847) (lf 134155385372788) (lf 1564847) (lf 1564847)) (node (lf 16175177957) (lf 8707800044979138199594) (lf 16175177957) (lf 16175177957)) (lf 3473761)) (node (node (lf 1946378259) (lf 12885639232) (lf 1946378259) (lf 1946378259)) (node (lf 1941645) (lf 6936642379230459625480) (lf 1941645) (lf 1941645)) (node (lf 136355885498596) (lf 972885284000301124) (lf 136355885498596) (lf 136355885498596)) (lf 117660831105068)) (node (node (lf 15637880999) (lf 1004421473286946824) (lf 15637880999) (lf 15637880999)) (node (lf 65426781003847) (lf 882782497342357516) (lf 65426781003847) (lf 65426781003847)) (lf 2105535) (lf 8855301925681393827856))) (node (node (node (lf 2885787659) (lf 131948911886364) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 1062954526829281322) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577798375) (lf 801731996492890150) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 3422724115) (lf 117654187327532) (lf 3422724115) (lf 3422724115)) (node (lf 680003) (lf 1004421477313478724) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 108863999754288) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861)) (node (node (lf 270351) (lf 13825441870) (lf 270351) (lf 270351)) (node (lf 8191291231262545068174) (lf 972852292208689160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926621122665) (lf 1098997068683182168) (lf 70926621122665) (lf 70926621122665)) (lf 1117010363385823267)) (node (node (lf 128654538793098) (lf 1004406080392364044) (lf 128654538793098) (lf 128654538793098)) (node (lf 66526426882073) (lf 7674692288364302270476) (lf 66526426882073) (lf 66526426882073)) (lf 8658034785) (lf 1116971880478933008)))) (node (node (node (node (lf 1204359) (lf 6442811416) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 1004400583371014164) (lf 131403384971407) (lf 131403384971407)) (node (lf 12987084341976450662432) (lf 828755799856988180) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3293449)) (node (node (lf 9887652997286160605188) (lf 14362001436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1548349) (lf 129757338239024) (lf 1548349) (lf 1548349)) (node (lf 16175145189) (lf 9002857875967457067046) (lf 16175145189) (lf 16175145189)) (lf 3162439)) (node (node (lf 1677893637) (lf 131953073193006) (lf 1677893637) (lf 1677893637)) (node (lf 1035945575395639430) (lf 1044957722653294666) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153054011731837160) (lf 972888576092618800) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3187075)) (node (node (lf 4362346525) (lf 131949717749856) (lf 4362346525) (lf 4362346525)) (node (lf 12470512453668972421186) (lf 7969930263337716285448) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9445854497302812229816) (lf 8560262135479863541828) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1080943082922541072))) (node (node (node (lf 1613957) (lf 13825064984) (lf 1613957) (lf 1613957)) (node (lf 11216124826914795126800) (lf 1004400584578973734) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1876163) (lf 882806691967041556) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 13892968591) (lf 1116988373152940076) (lf 13892968591) (lf 13892968591)) (node (lf 12886450362) (lf 122608701341764) (lf 12886450362) (lf 12886450362)) (node (lf 15772246187) (lf 1098971775351783466) (lf 15772246187) (lf 15772246187)) (lf 3342675)) (node (node (lf 963870385950048390) (lf 136351656640566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1941707) (lf 1062977070374420584) (lf 1941707) (lf 1941707)) (node (lf 16846315731) (lf 1098979476094484530) (lf 16846315731) (lf 16846315731)) (lf 79167790276624)) (node (node (lf 10847144907794593103878) (lf 1004400582565707784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564237461) (lf 828753600296828940) (lf 14564237461) (lf 14564237461)) (lf 14020102025499227619388) (lf 783705506442493968))) (node (node (node (lf 1122313) (lf 131948912312344) (lf 1122313) (lf 1122313)) (node (lf 7852154901) (lf 860290894329774122) (lf 7852154901) (lf 7852154901)) (node (lf 1908965) (lf 9002920916466635718676) (lf 1908965) (lf 1908965)) (lf 3162411)) (node (node (lf 114908697059465) (lf 1080969471201902636) (lf 114908697059465) (lf 114908697059465)) (node (lf 96718788228421268288176160) (lf 1004413780195098684) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584210991) (lf 8707908131370195288106) (lf 7584210991) (lf 7584210991)) (lf 3162467)) (node (node (lf 6107127819) (lf 12885917760) (lf 6107127819) (lf 6107127819)) (node (lf 61028331806795) (lf 747672308155727880) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121147447) (lf 1062958376059502662) (lf 8121147447) (lf 8121147447)) (lf 1116999921649516590)) (node (node (lf 1908873) (lf 1062972116733624328) (lf 1908873) (lf 1908873)) (node (lf 135804250415303) (lf 8707664920497642422284) (lf 135804250415303) (lf 135804250415303)) (lf 2023663) (lf 9664462864))) (node (node (node (lf 9597722763) (lf 11677319196) (lf 9597722763) (lf 9597722763)) (node (lf 136902151184567) (lf 12819300400) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911015) (lf 891803990382477350) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 5570453523) (lf 136347495694380) (lf 5570453523) (lf 5570453523)) (node (lf 1728707) (lf 1062972120760156228) (lf 1728707) (lf 1728707)) (node (lf 70926084186217) (lf 127555697705008) (lf 70926084186217) (lf 70926084186217)) (lf 3342701)) (node (node (lf 1319067) (lf 136353804124246) (lf 1319067) (lf 1319067)) (node (lf 1712209) (lf 8560090965708674318344) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259515480) (lf 7674728343549600366652) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 783705503086870544)) (node (node (lf 26941055131661) (lf 1004411577950584844) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711885015) (lf 8560172032700990390284) (lf 16711885015) (lf 16711885015)) (lf 8657838145) (lf 1116971880747565072))))) (node (node (node (node (node (lf 90117) (lf 229400) (lf 90117) (lf 90117)) (node (lf 33538393350157) (lf 1004421473555382284) (lf 33538393350157) (lf 33538393350157)) (node (lf 12765696389844703002650) (lf 9002947933666353479692) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3187075)) (node (node (lf 11476885643) (lf 837769590141796380) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 108864469516336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 1062940778772693030) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 12013723795) (lf 7084369475098456277038) (lf 12013723795) (lf 12013723795)) (node (lf 1459221259480481796) (lf 1004418178912763974) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084153393) (lf 936852081955274800) (lf 70926084153393) (lf 70926084153393)) (lf 3482023)) (node (node (lf 1269911) (lf 16643981408) (lf 1269911) (lf 1269911)) (node (lf 1513271052884099088) (lf 972878683709308936) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 136905775554777) (lf 7969930291925018607676) (lf 136905775554777) (lf 136905775554777)) (lf 927820693310210064))) (node (node (node (lf 872488965) (lf 11677319192) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 1004413777510744084) (lf 35737416622125) (lf 35737416622125)) (node (lf 827459) (lf 846758097833033748) (lf 827459) (lf 827459)) (lf 3293453)) (node (node (lf 3154255887) (lf 131948912312348) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 882810542271004722) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 8707836071577133973542) (lf 7315742795) (lf 7315742795)) (lf 3342663)) (node (node (lf 1677910035) (lf 8855401021365870575662) (lf 1677910035) (lf 1677910035)) (node (lf 12175256455500754599946) (lf 1044949475577888848) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 1098992666072973360) (lf 1990771) (lf 1990771)) (lf 3416479)) (node (node (lf 4362346513) (lf 122606687084582) (lf 4362346513) (lf 4362346513)) (node (lf 14430134419) (lf 8707908112678497615880) (lf 14430134419) (lf 14430134419)) (node (lf 8389615707) (lf 9003074066341757288518) (lf 8389615707) (lf 8389615707)) (lf 864770297587662864))) (node (node (node (lf 4764917767) (lf 16643981336) (lf 4764917767) (lf 4764917767)) (node (lf 63225878470707) (lf 1004411579695415334) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990851) (lf 1044936278552674324) (lf 1990851) (lf 1990851)) (lf 3359007)) (node (node (lf 18143082815497) (lf 963870381587218476) (lf 18143082815497) (lf 18143082815497)) (node (lf 532543) (lf 122609640865874) (lf 532543) (lf 532543)) (node (lf 68726792429613) (lf 7231970447087142141994) (lf 68726792429613) (lf 68726792429613)) (lf 3440987)) (node (node (lf 48929945329673) (lf 12483035194) (lf 48929945329673) (lf 48929945329673)) (node (lf 14027366541) (lf 828739306377019400) (lf 14027366541) (lf 14027366541)) (node (lf 68727597867123) (lf 9003074055346641010738) (lf 68727597867123) (lf 68727597867123)) (lf 136352529055768)) (node (node (lf 12282290311) (lf 1004410478170505224) (lf 12282290311) (lf 12282290311)) (node (lf 16443285653) (lf 828755799320117260) (lf 16443285653) (lf 16443285653)) (lf 1007735) (lf 100065222246416))) (node (node (node (lf 1188963496369373188) (lf 136347764326424) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1499191) (lf 909832139498405930) (lf 1499191) (lf 1499191)) (node (lf 1892455) (lf 8707908119275567382548) (lf 1892455) (lf 1892455)) (lf 3178801)) (node (node (lf 720655664502898824) (lf 737324) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 869299194305118368) (lf 891820491177246788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194319) (lf 909824986230177840) (lf 16175194319) (lf 16175194319)) (lf 3342691)) (node (node (lf 33537050976269) (lf 105561438552128) (lf 33537050976269) (lf 33537050976269)) (node (lf 61028197556239) (lf 7969759126551875895304) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712130743) (lf 1044949475108126800) (lf 16712130743) (lf 16712130743)) (lf 14362001443)) (node (node (lf 90068884478223274941366282) (lf 1004396184787566604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8191327264458147414166) (lf 936849886958714892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445859000902036996286) (lf 9150512881256066826256)))) (node (node (node (node (lf 155655) (lf 95660598984728) (lf 155655) (lf 155655)) (node (lf 11068532865974057410572) (lf 1062972117002059788) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 778331) (lf 9003074034455920082956) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 15944059559941) (lf 12482723868) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916399583387) (lf 122609505796144) (lf 103916399583387) (lf 103916399583387)) (node (lf 1621361843598311524) (lf 1062950678270148646) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3547567)) (node (node (lf 14161436819) (lf 105564793733166) (lf 14161436819) (lf 14161436819)) (node (lf 47834057990151) (lf 1062958376529264710) (lf 47834057990151) (lf 47834057990151)) (node (lf 132507192107241) (lf 891820483057057840) (lf 132507192107241) (lf 132507192107241)) (lf 3252619)) (node (node (lf 1826967) (lf 16644014200) (lf 1826967) (lf 1826967)) (node (lf 132505178595473) (lf 8560136001704948105224) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303956283609) (lf 8707836083671761879100) (lf 141303956283609) (lf 141303956283609)) (lf 1080943082922508304))) (node (node (node (lf 4630618117) (lf 1080959575597105176) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446959) (lf 1044957719029415956) (lf 62126769446959) (lf 62126769446959)) (node (lf 876611) (lf 945837291111579668) (lf 876611) (lf 876611)) (lf 3277077)) (node (node (lf 5301985295) (lf 136347764326428) (lf 5301985295) (lf 5301985295)) (node (lf 35738221912093) (lf 1004421476105519154) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040960235) (lf 801734195516145706) (lf 16040960235) (lf 16040960235)) (lf 3359055)) (node (node (lf 5838921751) (lf 9150666020136072118318) (lf 5838921751) (lf 5838921751)) (node (lf 14027415749) (lf 1004421478253002834) (lf 14027415749) (lf 14027415749)) (node (lf 8255332435) (lf 1098997064119550000) (lf 8255332435) (lf 8255332435)) (lf 3539325)) (node (node (lf 319523) (lf 860264503768612872) (lf 319523) (lf 319523)) (node (lf 16443449555) (lf 666609713886167052) (lf 16443449555) (lf 16443449555)) (node (lf 114248065300118170422165562) (lf 9003056057440805912656) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 79171280011280))) (node (node (node (lf 11208302727) (lf 1117005965339246616) (lf 11208302727) (lf 11208302727)) (node (lf 102266796662930) (lf 1004421475300212774) (lf 102266796662930) (lf 102266796662930)) (node (lf 7852597349) (lf 8560136008302017871892) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 26940249612297) (lf 100063880069164) (lf 26940249612297) (lf 26940249612297)) (node (lf 1581247) (lf 127558315606120) (lf 1581247) (lf 1581247)) (node (lf 13429788191944845590572) (lf 8707709972986590625834) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375457)) (node (node (lf 10330573015638421454856) (lf 1116994970491748410) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1941701) (lf 8707493781512778776584) (lf 1941701) (lf 1941701)) (node (lf 13724936103172250681444) (lf 1044938479991849020) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 360483)) (node (node (lf 1368201) (lf 1004413776705437704) (lf 1368201) (lf 1368201)) (node (lf 65426915254355) (lf 8707628891700623392780) (lf 65426915254355) (lf 65426915254355)) (lf 2105591) (lf 105562780467216))) (node (node (node (lf 79174032212100) (lf 360476) (lf 79174032212100) (lf 79174032212100)) (node (lf 135801968418983) (lf 1004421475568648234) (lf 135801968418983) (lf 135801968418983)) (node (lf 6912794663) (lf 6936741474914936373286) (lf 6912794663) (lf 6912794663)) (lf 3326257)) (node (node (lf 936836693155233928) (lf 1015852) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 565315) (lf 936856487451033668) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 1098976173398310960) (lf 16040911055) (lf 16040911055)) (lf 3228009)) (node (node (lf 10478020867438799962124) (lf 13825212494) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 114912858267791) (lf 846751500763267080) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150697582724241866934) (lf 1044950574619754578) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 16107724912)) (node (node (lf 129204361715851) (lf 105015709630476) (lf 129204361715851) (lf 129204361715851)) (node (lf 1777753) (lf 1098979473544347660) (lf 1777753) (lf 1777753)) (lf 8658067553) (lf 1080943082923048976)))) (node (node (node (node (lf 1204357) (lf 113254932512792) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 1004396185324437524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1827023) (lf 8560036929110215540756) (lf 1827023) (lf 1827023)) (lf 3178761)) (node (node (lf 9887580933094851559428) (lf 105559559241756) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9224227824150620029082) (lf 127558314950704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175145191) (lf 7969840207837843128358) (lf 16175145191) (lf 16175145191)) (lf 3260741)) (node (node (lf 1946329107) (lf 9150449847353957941294) (lf 1946329107) (lf 1946329107)) (node (lf 1035945575865442498) (lf 1004418179181199434) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 141303419347153) (lf 1062957271447273520) (lf 141303419347153) (lf 141303419347153)) (lf 3449251)) (node (node (lf 1318945) (lf 117656066457686) (lf 1318945) (lf 1318945)) (node (lf 63228026216531) (lf 8707754990291166740488) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303956185305) (lf 8707773037675025088580) (lf 141303956185305) (lf 141303956185305)) (lf 783705503086903312))) (node (node (node (lf 10000375941) (lf 12482723864) (lf 10000375941) (lf 10000375941)) (node (lf 62125695672337) (lf 1004396186532397094) (lf 62125695672337) (lf 62125695672337)) (node (lf 1892581) (lf 1098959680723877908) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 13892722831) (lf 11677319212) (lf 13892722831) (lf 13892722831)) (node (lf 8389107757) (lf 1099000916571226162) (lf 8389107757) (lf 8389107757)) (node (lf 16040943787) (lf 972870983906361386) (lf 16040943787) (lf 16040943787)) (lf 3244369)) (node (node (lf 12282159239) (lf 113261912113206) (lf 12282159239) (lf 12282159239)) (node (lf 1663173) (lf 1062972122102333528) (lf 1663173) (lf 1663173)) (node (lf 16443662515) (lf 846777896961278002) (lf 16443662515) (lf 16443662515)) (lf 3506559)) (node (node (lf 1867908) (lf 860280996443275272) (lf 1867908) (lf 1867908)) (node (lf 1777861) (lf 9002677717688710758412) (lf 1777861) (lf 1777861)) (node (lf 70926889558125) (lf 9003074085033454960744) (lf 70926889558125) (lf 70926889558125)) (lf 7084333429808762830864))) (node (node (node (lf 11208417415) (lf 131948912263192) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376620322962) (lf 1099000915765919782) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852564549) (lf 9002893894868871446548) (lf 7852564549) (lf 7852564549)) (lf 3227943)) (node (node (lf 82209907429036952849072136) (lf 102262903357484) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1581121) (lf 882810542942093372) (lf 1581121) (lf 1581121)) (node (lf 131957302051044) (lf 9002947950159027896362) (lf 131957302051044) (lf 131957302051044)) (lf 3490145)) (node (node (lf 3959660571) (lf 12885688384) (lf 3959660571) (lf 3959660571)) (node (lf 1062963874826322060) (lf 8559955857719852957704) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2023543) (lf 1044942878038360132) (lf 2023543) (lf 2023543)) (lf 13087014956)) (node (node (lf 15637733513) (lf 1044940126038065160) (lf 15637733513) (lf 15637733513)) (node (lf 47834326425623) (lf 972854491231944716) (lf 47834326425623) (lf 47834326425623)) (lf 2056439) (lf 9150449830861283524624))) (node (node (node (lf 5033271307) (lf 136347495268380) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 1062972119015325738) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638257863) (lf 101166210220070) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 5570207763) (lf 1117010363385823276) (lf 5570207763) (lf 5570207763)) (node (lf 1614019) (lf 1044942878508122180) (lf 1614019) (lf 1614019)) (node (lf 1974385) (lf 111063023042608) (lf 1974385) (lf 1974385)) (lf 3195245)) (node (node (lf 221207) (lf 14362034262) (lf 221207) (lf 221207)) (node (lf 8781650092566125297806) (lf 1044909887320358920) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306077785) (lf 1062977067757174888) (lf 66528306077785) (lf 66528306077785)) (lf 1117024657037197347)) (node (node (lf 128655344099466) (lf 882810539720867852) (lf 128655344099466) (lf 128655344099466)) (node (lf 66526963769369) (lf 8560136003903971360780) (lf 66526963769369) (lf 66526963769369)) (lf 8658034753) (lf 79173159485456)))) (node (node (node (node (lf 1204363) (lf 131948911886360) (lf 1204363) (lf 1204363)) (node (lf 855780147877691534) (lf 122607895740436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12987084341976450596896) (lf 6936741465019331723284) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326217)) (node (node (lf 9731940491) (lf 786460) (lf 9731940491) (lf 9731940491)) (node (lf 4362575931) (lf 134155384815664) (lf 4362575931) (lf 4362575931)) (node (lf 16712016101) (lf 8707745999584586399782) (lf 16712016101) (lf 16712016101)) (lf 3211591)) (node (node (lf 1946329093) (lf 136351119769646) (lf 1946329093) (lf 1946329093)) (node (lf 8486466157489704943750) (lf 1062960575552520266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1085498367919587536) (lf 1044946171204288560) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3219847)) (node (node (lf 6509830173) (lf 136347764326496) (lf 6509830173) (lf 6509830173)) (node (lf 12470404365078690807826) (lf 8560226073697495678984) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9187586568371679461560) (lf 8707836088069808390212) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1116971880478375952))) (node (node (node (lf 1105927) (lf 14362001432) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678096) (lf 122607895887910) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1925351) (lf 891813891221798932) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 1187857) (lf 95665833492524) (lf 1187857) (lf 1187857)) (node (lf 12886450362) (lf 108864470450246) (lf 12886450362) (lf 12886450362)) (node (lf 1941613) (lf 846777896424407082) (lf 1941613) (lf 1941613)) (lf 3424599)) (node (node (lf 13745439023113) (lf 12214829110) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663117) (lf 1099005867393450088) (lf 1663117) (lf 1663117)) (node (lf 16846315699) (lf 9002893911361545863218) (lf 16846315699) (lf 16846315699)) (lf 79169333854224)) (node (node (lf 10847144912192639614982) (lf 105015709597704) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16443449493) (lf 6936723446222775697420) (lf 16443449493) (lf 16443449493)) (lf 14020102025499227553852) (lf 8855220860888101011472))) (node (node (node (lf 13745036271623) (lf 136347495694360) (lf 13745036271623) (lf 13745036271623)) (node (lf 7852236821) (lf 1004406082405629994) (lf 7852236821) (lf 7852236821)) (node (lf 16443613413) (lf 8560226080294565445652) (lf 16443613413) (lf 16443613413)) (lf 3309867)) (node (node (lf 88520417976457) (lf 1116998268757737516) (lf 88520417976457) (lf 88520417976457)) (node (lf 11806492703664705503264) (lf 1004418178241675324) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7449927727) (lf 9003056036550084984874) (lf 7449927727) (lf 7449927727)) (lf 3195235)) (node (node (lf 6107389979) (lf 963875879816708160) (lf 6107389979) (lf 6107389979)) (node (lf 61028331806791) (lf 6936723444023752441864) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986667575) (lf 972888582535184458) (lf 7986667575) (lf 7986667575)) (lf 12885426211)) (node (node (lf 15637880969) (lf 1099000913752653832) (lf 15637880969) (lf 15637880969)) (node (lf 119311441649815) (lf 9002812825677532119052) (lf 119311441649815) (lf 119311441649815)) (lf 2023647) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 927837185984806940) (lf 10403029131) (lf 10403029131)) (node (lf 16711622839) (lf 14966784048) (lf 16711622839) (lf 16711622839)) (node (lf 16577781959) (lf 936839987327270950) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 10134659219) (lf 8322285612) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 1099000917779185732) (lf 1613893) (lf 1613893)) (node (lf 62129722695761) (lf 129754720993328) (lf 62129722695761) (lf 62129722695761)) (lf 3285391)) (node (node (lf 1319063) (lf 786522) (lf 1319063) (lf 1319063)) (node (lf 62128917192783) (lf 8707664918298619166728) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872496543863466164312) (lf 8560172059089269456956) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 819734300642705424)) (node (node (lf 59926672416811) (lf 909832137485139980) (lf 59926672416811) (lf 59926672416811)) (node (lf 16644776150) (lf 8707745985290935238668) (lf 16644776150) (lf 16644776150)) (lf 17249018097) (lf 2953019416))))) (node (node (node (node (node (lf 286725) (lf 6442680344) (lf 286725) (lf 286725)) (node (lf 59927477755949) (lf 1044940126306500620) (lf 59927477755949) (lf 59927477755949)) (node (lf 12765696389844702937114) (lf 8707836057283482812428) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195139)) (node (node (lf 13624500363) (lf 12214255644) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 111063492804656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642343) (lf 1098969576328527910) (lf 66528037642343) (lf 66528037642343)) (lf 3473729)) (node (node (lf 14161207443) (lf 100067235512366) (lf 14161207443) (lf 14161207443)) (node (lf 1459221259480481796) (lf 1004421477447696454) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454063665) (lf 1044938474622779440) (lf 62129454063665) (lf 62129454063665)) (lf 3506545)) (node (node (lf 1269903) (lf 1015904) (lf 1269903) (lf 1269903)) (node (lf 1513271053890756624) (lf 1062950676256882696) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 136905775554745) (lf 8560226102284798001212) (lf 136905775554745) (lf 136905775554745)) (lf 963849490866044944))) (node (node (node (lf 1409359877) (lf 927837185984806936) (lf 1409359877) (lf 1409359877)) (node (lf 26941189365777) (lf 1004417076045676564) (lf 26941189365777) (lf 26941189365777)) (node (lf 876647) (lf 882786895388868628) (lf 876647) (lf 876647)) (lf 3326221)) (node (node (lf 5301739535) (lf 136347495694364) (lf 5301739535) (lf 5301739535)) (node (lf 4362575917) (lf 1004410480989077554) (lf 4362575917) (lf 4362575917)) (node (lf 7315742763) (lf 8707908129171172032550) (lf 7315742763) (lf 7315742763)) (lf 3162443)) (node (node (lf 1677910023) (lf 1080959575597514798) (lf 1677910023) (lf 1677910023)) (node (lf 12175328513094792527882) (lf 1044957723055947856) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 1062964968028782640) (lf 7852679251) (lf 7852679251)) (lf 3441021)) (node (node (lf 6509830161) (lf 122609640030271) (lf 6509830161) (lf 6509830161)) (node (lf 16309182611) (lf 9003056017858387312648) (lf 16309182611) (lf 16309182611)) (node (lf 8389615675) (lf 8560262142076933308496) (lf 8389615675) (lf 8389615675)) (lf 9664036880))) (node (node (node (lf 4765048839) (lf 1015832) (lf 4765048839) (lf 4765048839)) (node (lf 102816619585683) (lf 1004413778718703654) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089999768121016514) (lf 1062950677062189076) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3408159)) (node (node (lf 26939175837705) (lf 100062001020972) (lf 26939175837705) (lf 26939175837705)) (node (lf 516155) (lf 118760075100248) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 7305757423382114566186) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490139)) (node (node (lf 10330320810210796666888) (lf 136351925076026) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1941713) (lf 6936606350433440595976) (lf 1941713) (lf 1941713)) (node (lf 8121131123) (lf 882808893406216252) (lf 8121131123) (lf 8121131123)) (lf 8321785880)) (node (node (lf 15503646887) (lf 891817738707189768) (lf 15503646887) (lf 15503646887)) (node (lf 1098997070428668052) (lf 6936741460621285212172) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1007727) (lf 819734303461523472))) (node (node (node (lf 1188963496839159812) (lf 95660598984732) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11437512784544503578646) (lf 936853737262678058) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7986815079) (lf 9003056024455457079316) (lf 7986815079) (lf 7986815079)) (lf 3211569)) (node (node (lf 7674566190327676371080) (lf 786476) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1153027620231151800) (lf 1004411581708681284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175194287) (lf 936846584397054000) (lf 16175194287) (lf 16175194287)) (lf 3506535)) (node (node (lf 85835946946058649289785356) (lf 1080969472007602240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 100949364644900102929465358) (lf 8707628889501600137224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880279) (lf 1062963873617641552) (lf 16577880279) (lf 16577880279)) (lf 1597536)) (node (node (lf 90068884532266470469812234) (lf 105012756086796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9076798002144061571222) (lf 972878683977744396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105473) (lf 963849491537641488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182366744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1099000914021089292) (lf 1433647) (lf 1433647)) (node (lf 778327) (lf 747678905225494548) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 24740152582149) (lf 1116994970222805020) (lf 24740152582149) (lf 24740152582149)) (node (lf 138001394393259) (lf 122609640030256) (lf 138001394393259) (lf 138001394393259)) (node (lf 1621361844068098150) (lf 7231970444888118886438) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3178821)) (node (node (lf 7748434236364146507923) (lf 7896071250339426730030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12027736550504854511682) (lf 1062972120894373958) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507192074449) (lf 936856480001851440) (lf 132507192074449) (lf 132507192074449)) (lf 3375481)) (node (node (lf 1564815) (lf 9150548944137946316878) (lf 1564815) (lf 1564815)) (node (lf 16174948497) (lf 8707709954294892953608) (lf 16174948497) (lf 16174948497)) (node (lf 141303956283577) (lf 8707908141265799938108) (lf 141303956283577) (lf 141303956283577)) (lf 1116971880478343184))) (node (node (node (lf 4630683653) (lf 95665833492504) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688721) (lf 1062972117538930708) (lf 62125695688721) (lf 62125695688721)) (node (lf 942147) (lf 972858889278455828) (lf 942147) (lf 942147)) (lf 3326229)) (node (node (lf 9731956875) (lf 819750793317302316) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311917) (lf 1044957721042681906) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846266603) (lf 101166478655530) (lf 16846266603) (lf 16846266603)) (lf 3457359)) (node (node (lf 84023517546404981246148614) (lf 1080959576402952238) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1712331) (lf 1044957723190165586) (lf 1712331) (lf 1712331)) (node (lf 7718199347) (lf 1062977062656868400) (lf 7718199347) (lf 7718199347)) (lf 3359103)) (node (node (lf 352291) (lf 1004379691844468744) (lf 352291) (lf 352291)) (node (lf 1728709) (lf 828743704692031500) (lf 1728709) (lf 1728709)) (node (lf 16846315707) (lf 9003074071839315427408) (lf 16846315707) (lf 16846315707)) (lf 1080943082922672144))) (node (node (node (lf 13355786375) (lf 113258019799064) (lf 13355786375) (lf 13355786375)) (node (lf 133053390700723) (lf 1044957720237375526) (lf 133053390700723) (lf 133053390700723)) (node (lf 7047258181) (lf 8707709960891962720276) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 44533509398537) (lf 12482723884) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564859) (lf 129755191378028) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314358828) (lf 7969876238833885413418) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408225)) (node (node (lf 10330573015638421438472) (lf 113262583201856) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613965) (lf 666607514862911496) (lf 1613965) (lf 1613965)) (node (lf 16712114419) (lf 1062952878501363772) (lf 16712114419) (lf 16712114419)) (lf 548908)) (node (node (lf 1908903) (lf 936853734980976648) (lf 1908903) (lf 1908903)) (node (lf 48934106587159) (lf 101164465389580) (lf 48934106587159) (lf 48934106587159)) (lf 2105583) (lf 7896071233846752313360))) (node (node (node (lf 1138699) (lf 113254932512796) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 1044940128319766570) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 108203214782563847118569510) (lf 7969759143044550311974) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375413)) (node (node (lf 936836693155217544) (lf 1117005965339246636) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 581699) (lf 1004417079266902084) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 103366441533488) (lf 16040911023) (lf 16040911023)) (lf 3309929)) (node (node (lf 10478020867438799912972) (lf 131955220676686) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 131405666967695) (lf 882780298319101960) (lf 131405666967695) (lf 131405666967695)) (node (lf 2039929) (lf 1044953873154637912) (lf 2039929) (lf 2039929)) (lf 16644595832)) (node (node (lf 102266259726474) (lf 122607895674892) (lf 102266259726474) (lf 102266259726474)) (node (lf 66526963769431) (lf 7231970430594467725324) (lf 66526963769431) (lf 66526963769431)) (lf 8658067521) (lf 1116971880478883856)))) (node (node (node (node (lf 1597573) (lf 117653515894808) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 105013292957716) (lf 96218744414351) (lf 96218744414351)) (node (lf 70925010280529) (lf 8707610881700160389140) (lf 70925010280529) (lf 70925010280529)) (lf 3211529)) (node (node (lf 9887652990688889487364) (lf 1080969471201902620) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9224227824150619963546) (lf 129749620351024) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712016103) (lf 8560136018197622521894) (lf 16712016103) (lf 16712016103)) (lf 3293509)) (node (node (lf 15944596496389) (lf 11677679662) (lf 15944596496389) (lf 15944596496389)) (node (lf 963883583311200390) (lf 1004421477716131914) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 141303419314385) (lf 1098986069003108400) (lf 141303419314385) (lf 141303419314385)) (lf 3506553)) (node (node (lf 2214830105) (lf 136347495694426) (lf 2214830105) (lf 2214830105)) (node (lf 50033618214931) (lf 8560199052099731406856) (lf 50033618214931) (lf 50033618214931)) (node (lf 9445854497302812360920) (lf 8707800059272789360708) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9663905808))) (node (node (node (lf 1155205) (lf 12885426200) (lf 1155205) (lf 1155205)) (node (lf 62126769446929) (lf 122606686961702) (lf 62126769446929) (lf 62126769446929)) (node (lf 1925349) (lf 828760197903564820) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 11745222795) (lf 95663954444332) (lf 11745222795) (lf 11745222795)) (node (lf 8389107741) (lf 122608164470844) (lf 8389107741) (lf 8389107741)) (node (lf 16846250187) (lf 1044928579018031146) (lf 16846250187) (lf 16846250187)) (lf 3162451)) (node (node (lf 14429642887) (lf 12214599734) (lf 14429642887) (lf 14429642887)) (node (lf 15906463941) (lf 1099000919121363032) (lf 15906463941) (lf 15906463941)) (node (lf 16577880275) (lf 972878686527881266) (lf 16577880275) (lf 16577880275)) (lf 3539327)) (node (node (lf 1368103) (lf 105012487651336) (lf 1368103) (lf 1368103)) (node (lf 2007257) (lf 6272640659568023879692) (lf 2007257) (lf 2007257)) (lf 68727329366077) (lf 95667175669776))) (node (node (node (lf 13355901063) (lf 136347495645208) (lf 13355901063) (lf 13355901063)) (node (lf 4094058517) (lf 105014769352746) (lf 4094058517) (lf 4094058517)) (node (lf 15906709733) (lf 9002902902068126203924) (lf 15906709733) (lf 15906709733)) (lf 3309863)) (node (node (lf 79724190736521) (lf 12885426220) (lf 79724190736521) (lf 79724190736521)) (node (lf 11806208975238779502624) (lf 1004410481660166204) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1957999) (lf 8560262121186212380714) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 6107144219) (lf 131954281152576) (lf 6107144219) (lf 6107144219)) (node (lf 1695823) (lf 8707529810309797806088) (lf 1695823) (lf 1695823)) (node (lf 8121147507) (lf 1062957276547874884) (lf 8121147507) (lf 8121147507)) (lf 8321859619)) (node (node (lf 1515657) (lf 1044957718224109576) (lf 1515657) (lf 1515657)) (node (lf 103367511432038939215151126) (lf 1044912086343614476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056431) (lf 113259361976336))) (node (node (node (lf 2885902347) (lf 8321859612) (lf 2885902347) (lf 2885902347)) (node (lf 9076653868811560468630) (lf 1099000916034355242) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257831) (lf 846767993437683750) (lf 15638257831) (lf 15638257831)) (lf 3506487)) (node (node (lf 5570224147) (lf 136347495645228) (lf 5570224147) (lf 5570224147)) (node (lf 1630403) (lf 1044957722250641476) (lf 1630403) (lf 1630403)) (node (lf 62129856946281) (lf 114361557975088) (lf 62129856946281) (lf 62129856946281)) (lf 3244397)) (node (node (lf 221199) (lf 14362083414) (lf 221199) (lf 221199)) (node (lf 8781650092566125265038) (lf 1062924286098276360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926621024345) (lf 1099005864776204392) (lf 70926621024345) (lf 70926621024345)) (lf 79166716444688)) (node (node (lf 1053944579064422538) (lf 1004410478438940684) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1549304248486510616) (lf 8707709956493916209164) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 8657969249) (lf 9150666003643397701648)))) (node (node (node (node (lf 1597587) (lf 136347495268376) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260774) (lf 1004406080929234964) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 106390194929471083827036192) (lf 8560054943508725055508) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3178765)) (node (node (lf 9731940485) (lf 16107044892) (lf 9731940485) (lf 9731940485)) (node (lf 4094124061) (lf 105015709941810) (lf 4094124061) (lf 4094124061)) (node (lf 16712081641) (lf 8707773021182350671910) (lf 16712081641) (lf 16712081641)) (lf 3227975)) (node (node (lf 10182728842672787832836) (lf 11677958190) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1663051) (lf 1099000918181838922) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837136) (lf 945870276460675120) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3244411)) (node (node (lf 2214797329) (lf 1117024657305698416) (lf 2214797329) (lf 2214797329)) (node (lf 12470512451469747699730) (lf 8707800026287440527368) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9445854497302006923448) (lf 8707908145663846449220) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 79173158928400))) (node (node (node (lf 1006706695) (lf 737304) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161333661712) (lf 860290894061338662) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1990887) (lf 909828289731313684) (lf 1990887) (lf 1990887)) (lf 3473693)) (node (node (lf 9346855575561) (lf 864791188308672556) (lf 9346855575561) (lf 9346855575561)) (node (lf 12886450362) (lf 122608835559494) (lf 12886450362) (lf 12886450362)) (node (lf 68727060930667) (lf 972878685991010346) (lf 68727060930667) (lf 68727060930667)) (lf 3277145)) (node (node (lf 48929945346069) (lf 1080963973644025910) (lf 48929945346069) (lf 48929945346069)) (node (lf 15906463885) (lf 1099008066416705644) (lf 15906463885) (lf 15906463885)) (node (lf 16309182643) (lf 8560262125584258891826) (lf 16309182643) (lf 16309182643)) (lf 107212048171024)) (node (node (lf 12282355879) (lf 122607895642120) (lf 12282355879) (lf 12282355879)) (node (lf 2007237) (lf 8560036924712169029644) (lf 2007237) (lf 2007237)) (lf 14020102025498824900668) (lf 9150368766067990708240))) (node (node (node (lf 13745036271621) (lf 8322285592) (lf 13745036271621) (lf 13745036271621)) (node (lf 169328817618964) (lf 882810541734133802) (lf 169328817618964) (lf 169328817618964)) (node (lf 1941733) (lf 8707800032884510294036) (lf 1941733) (lf 1941733)) (lf 3457325)) (node (node (lf 114908697043081) (lf 105561438289964) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115557171361) (lf 1044957721713770556) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449731119) (lf 101167015542832) (lf 7449731119) (lf 7449731119)) (lf 3228003)) (node (node (lf 12550627475) (lf 8855401031261475225664) (lf 12550627475) (lf 12550627475)) (node (lf 44535523106831) (lf 8707610875103090622472) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712130803) (lf 1044946176573243466) (lf 16712130803) (lf 16712130803)) (lf 12885450816)) (node (node (lf 127555698213000) (lf 1004384090159480844) (lf 127555698213000) (lf 127555698213000)) (node (lf 135804116164807) (lf 846777894411141132) (lf 135804116164807) (lf 135804116164807)) (lf 2023615) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 95663954444316) (lf 11476770955) (lf 11476770955)) (node (lf 16711688377) (lf 122608163455024) (lf 16711688377) (lf 16711688377)) (node (lf 16577781927) (lf 945847186716229670) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 10403094675) (lf 1117024657037197356) (lf 10403094675) (lf 10403094675)) (node (lf 178127595151426) (lf 909835989198389318) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129722695729) (lf 134152767569968) (lf 62129722695729) (lf 62129722695729)) (lf 3375473)) (node (node (lf 1319055) (lf 16107044954) (lf 1319055) (lf 1319055)) (node (lf 53331750412305) (lf 9002812823478508863496) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070710259417176) (lf 8707746011679214305340) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 837748699420622864)) (node (node (lf 33538124898317) (lf 1004413776973873164) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033349713947) (lf 7969930265536739541004) (lf 50033349713947) (lf 50033349713947)) (lf 17249018049) (lf 95660598853656))))) (node (node (node (node (node (lf 548869) (lf 136347495137304) (lf 548869) (lf 548869)) (node (lf 59926672416781) (lf 1044957718492545036) (lf 59926672416781) (lf 59926672416781)) (node (lf 1826911) (lf 8707908114877520871436) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 7453250302387237781643) (lf 1080963973643681820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648939) (lf 122609103093808) (lf 103916399648939) (lf 103916399648939)) (node (lf 13282196226605860044900) (lf 846777896155971622) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506497)) (node (node (lf 12013756563) (lf 819750796135940142) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 1044943978019749958) (lf 1630279) (lf 1630279)) (node (lf 111225898279995991998988336) (lf 1062952873400696880) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3277173)) (node (node (lf 1826971) (lf 136355548954736) (lf 1826971) (lf 1826971)) (node (lf 16174948559) (lf 7231970428395444469768) (lf 16174948559) (lf 16174948559)) (node (lf 136905775456473) (lf 8707800054874742849596) (lf 136905775456473) (lf 136905775456473)) (lf 79170877194256))) (node (node (node (lf 4630585349) (lf 95663551791128) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688749) (lf 1004418175557320724) (lf 62125695688749) (lf 62125695688749)) (node (lf 942183) (lf 909808493555744788) (lf 942183) (lf 942183)) (lf 3457297)) (node (node (lf 5301723147) (lf 1117024657037197340) (lf 5301723147) (lf 5301723147)) (node (lf 4362575901) (lf 1004411580500721714) (lf 4362575901) (lf 4362575901)) (node (lf 8255266891) (lf 9003056034351061729318) (lf 8255266891) (lf 8255266891)) (lf 3195211)) (node (node (lf 3691192343) (lf 1116988373153349678) (lf 3691192343) (lf 3691192343)) (node (lf 12175328519691862294538) (lf 1062963874087403600) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 1044953867785797680) (lf 7852679219) (lf 7852679219)) (lf 3473789)) (node (node (lf 6510092321) (lf 122610042732607) (lf 6510092321) (lf 6510092321)) (node (lf 1089988771729391762) (lf 9003074032256896827400) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332443) (lf 8707836094666878156880) (lf 8255332443) (lf 8255332443)) (lf 927820693310373904))) (node (node (node (lf 9597689991) (lf 113255738097688) (lf 9597689991) (lf 9597689991)) (node (lf 133603213631667) (lf 1004417077253636134) (lf 133603213631667) (lf 133603213631667)) (node (lf 1876069) (lf 1098979474081218580) (lf 1876069) (lf 1876069)) (lf 3440927)) (node (node (lf 44531361882121) (lf 1080963973643681836) (lf 44531361882121) (lf 44531361882121)) (node (lf 516151) (lf 122610043519064) (lf 516151) (lf 516151)) (node (lf 13429734148749317144620) (lf 7674692304856976687146) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539291)) (node (node (lf 10330573015638421454868) (lf 12483264570) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1712269) (lf 7969624018563054534664) (lf 1712269) (lf 1712269)) (node (lf 8389566579) (lf 891816092660973628) (lf 8389566579) (lf 8389566579)) (lf 8322048024)) (node (node (lf 1035927981531652230) (lf 1004411577682149384) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1761367) (lf 7231889365801174908940) (lf 1761367) (lf 1761367)) (lf 115457138689183988937637950) (lf 8855256889685120040976))) (node (node (node (lf 9731907719) (lf 100059182366748) (lf 9731907719) (lf 9731907719)) (node (lf 11437512784544503480342) (lf 1004417077522071594) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047274567) (lf 9003074038853966594068) (lf 7047274567) (lf 7047274567)) (lf 3244337)) (node (node (lf 936828446616682632) (lf 16107044908) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1153027620231151776) (lf 909834889686761540) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943823) (lf 1044932977064558640) (lf 16040943823) (lf 16040943823)) (lf 3178857)) (node (node (lf 10477894764999764770828) (lf 117661569302606) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 100949364644900102929432590) (lf 801715503818473480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781975) (lf 1098992670636671056) (lf 16577781975) (lf 16577781975)) (lf 16107044899)) (node (node (lf 102816082649227) (lf 122604942131212) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061472918) (lf 1044936278015803404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658067577) (lf 8855401004873196158992)))) (node (node (node (node (lf 1106053) (lf 105557411594264) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 860278798225293332) (lf 26941189349415) (lf 26941189349415)) (node (lf 778319) (lf 828753600833699860) (lf 778319) (lf 778319)) (lf 3326211)) (node (node (lf 24740957921293) (lf 102262903357468) (lf 24740957921293) (lf 24740957921293)) (node (lf 7010609527555859234970) (lf 122610042732592) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1621361844068098148) (lf 7305757421183091310630) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3195205)) (node (node (lf 1220629) (lf 864786792409727022) (lf 1220629) (lf 1220629)) (node (lf 12027736546106338197510) (lf 1099000917913403462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141303419347177) (lf 972885277557686320) (lf 141303419347177) (lf 141303419347177)) (lf 3408249)) (node (node (lf 1826959) (lf 1117005965339394126) (lf 1826959) (lf 1826959)) (node (lf 131955422773392) (lf 8560172030501967134728) (lf 131955422773392) (lf 131955422773392)) (node (lf 136905641238745) (lf 9003056046445689634876) (lf 136905641238745) (lf 136905641238745)) (lf 79173158895632))) (node (node (node (lf 9463472261) (lf 12214255640) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605713) (lf 1098983322371915796) (lf 35737416605713) (lf 35737416605713)) (node (lf 942115) (lf 1044916484390125588) (lf 942115) (lf 942115)) (lf 3326231)) (node (node (lf 9731956871) (lf 837765192095219756) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311901) (lf 1062972119552196658) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906726091) (lf 846770192460939306) (lf 15906726091) (lf 15906726091)) (lf 3490127)) (node (node (lf 12282159251) (lf 1116988373421981742) (lf 12282159251) (lf 12282159251)) (node (lf 15906513099) (lf 1099000918718709842) (lf 15906513099) (lf 15906513099)) (node (lf 16577896691) (lf 1099005860212703280) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 417827) (lf 1004384089891045384) (lf 417827) (lf 417827)) (node (lf 2007251) (lf 7674512144379207122956) (lf 2007251) (lf 2007251)) (node (lf 16846250171) (lf 8707908156658962727000) (lf 16846250171) (lf 16846250171)) (lf 1116971880478507024))) (node (node (node (lf 11208351879) (lf 117656066375704) (lf 11208351879) (lf 11208351879)) (node (lf 133053122240658) (lf 1062972118746890278) (lf 133053122240658) (lf 133053122240658)) (node (lf 7852630117) (lf 8560172037099036901396) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 82208726765350394861289480) (lf 102261024309292) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1564855) (lf 129757338861676) (lf 1564855) (lf 1564855)) (node (lf 16175177963) (lf 8707746001783609655338) (lf 16175177963) (lf 16175177963)) (lf 3440993)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (node (lf 15906414733) (lf 828743704423596040) (lf 15906414733) (lf 15906414733)) (node (lf 16712114405) (lf 1098981675520393276) (lf 16712114405) (lf 16712114405)) (lf 1597484)) (node (node (lf 12416508041) (lf 1004418174752014344) (lf 12416508041) (lf 12416508041)) (node (lf 48934106488855) (lf 846753699786522636) (lf 48934106488855) (lf 48934106488855)) (lf 2105567) (lf 864770299735310352))) (node (node (node (lf 1812045835) (lf 6442811420) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925158) (lf 1044957720505810986) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040927463) (lf 8707628905994274553894) (lf 16040927463) (lf 16040927463)) (lf 3424565)) (node (node (lf 1204243) (lf 113258019799084) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 1004418178778546244) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 107764488110128) (lf 16040714415) (lf 16040714415)) (lf 3342697)) (node (node (lf 270359) (lf 136353267253326) (lf 270359) (lf 270359)) (node (lf 8781650092566125297862) (lf 936823494652854280) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528440393833) (lf 1062968271664152664) (lf 66528440393833) (lf 66528440393833)) (lf 1080977167783411747)) (node (node (lf 128655344124075) (lf 860290892316508172) (lf 128655344124075) (lf 128655344124075)) (node (lf 53332287348761) (lf 7305757406889440149516) (lf 53332287348761) (lf 53332287348761)) (lf 8658034801) (lf 1080943082923098128)))) (node (node (node (node (lf 1138823) (lf 6040158232) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 122605479002132) (lf 131403384971431) (lf 131403384971431)) (node (lf 12987084341976450662480) (lf 765693303735009300) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3227913)) (node (node (lf 9887652997285959254020) (lf 13825064988) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9224227823600260169882) (lf 129755190755376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803301) (lf 8707709970787567370278) (lf 136905372803301) (lf 136905372803301)) (lf 3342661)) (node (node (lf 1946361877) (lf 11677728814) (lf 1946361877) (lf 1946361877)) (node (lf 1035941177349128326) (lf 1044946177043005514) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445818464107210014928) (lf 972886377069330480) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3539321)) (node (node (lf 2214830097) (lf 1117024657037197408) (lf 2214830097) (lf 2214830097)) (node (lf 63228026183699) (lf 8707773004689676255240) (lf 63228026183699) (lf 63228026183699)) (node (lf 9445854497302812360888) (lf 9002947964452679057476) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 79171279880208))) (node (node (node (lf 1220741) (lf 105559559241752) (lf 1220741) (lf 1220741)) (node (lf 11215908654132681342992) (lf 860285396503117862) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1990885) (lf 846777894948012052) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 11745222791) (lf 1080959575597105196) (lf 11745222791) (lf 11745222791)) (node (lf 68723570745373) (lf 107764958822468) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250155) (lf 1062942977795948586) (lf 16846250155) (lf 16846250155)) (lf 3277139)) (node (node (lf 14429905047) (lf 131953610063926) (lf 14429905047) (lf 14429905047)) (node (lf 13624713357) (lf 1062977068226936936) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 1044936280565940274) (lf 16577880243) (lf 16577880243)) (lf 107212047581200)) (node (node (lf 56628540203047) (lf 122604673695752) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777813) (lf 747674507178983436) (lf 1777813) (lf 1777813)) (lf 114852675792889672658419772) (lf 7895990169053459496976))) (node (node (node (lf 13356032135) (lf 8322236440) (lf 13356032135) (lf 13356032135)) (node (lf 7852236851) (lf 122607895920682) (lf 7852236851) (lf 7852236851)) (node (lf 16443580645) (lf 8560199058696801173524) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 114908697059469) (lf 105559559241772) (lf 114908697059469) (lf 114908697059469)) (node (lf 11806492703664705601568) (lf 1004411581171810364) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211023) (lf 8707836073776157229098) (lf 7584211023) (lf 7584211023)) (lf 3539297)) (node (node (lf 3959644179) (lf 136352327729216) (lf 3959644179) (lf 3959644179)) (node (lf 44535523139655) (lf 9002677715489687502856) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147479) (lf 972886383511928902) (lf 8121147479) (lf 8121147479)) (lf 8322048044)) (node (node (lf 1908921) (lf 1062954524547579912) (lf 1908921) (lf 1908921)) (node (lf 103367511432038939215052822) (lf 1062926485121531916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056415) (lf 9664413712))) (node (node (node (lf 5033517067) (lf 819750793317302300) (lf 5033517067) (lf 5033517067)) (node (lf 12953526455) (lf 122607492284464) (lf 12953526455) (lf 12953526455)) (node (lf 16040911047) (lf 882796790993518630) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 3422773267) (lf 131948912312364) (lf 3422773267) (lf 3422773267)) (node (lf 1663171) (lf 1062957277017636932) (lf 1663171) (lf 1663171)) (node (lf 62129856913457) (lf 118759604551728) (lf 62129856913457) (lf 62129856913457)) (lf 3309933)) (node (node (lf 86441664369572614215221262) (lf 131955757547606) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092016033906830) (lf 1098953083654111240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515496) (lf 1099008063799459948) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 79167790186512)) (node (node (lf 33538393350187) (lf 891817738975625228) (lf 33538393350187) (lf 33538393350187)) (node (lf 1549304248956297240) (lf 7969876222341210996748) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 8657969217) (lf 1080943083728535568)))) (node (node (node (node (lf 873778601320824964) (lf 8321859608) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1071961176664260750) (lf 1004410478975811604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 843877) (lf 801722100888240148) (lf 843877) (lf 843877)) (lf 3195149)) (node (node (lf 79174300680324) (lf 16643981340) (lf 79174300680324) (lf 79174300680324)) (node (lf 8389107771) (lf 122607895986226) (lf 8389107771) (lf 8389107771)) (node (lf 1117024664621465828) (lf 8707800042780114944038) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260743)) (node (node (lf 10000416900) (lf 9150512897748741242926) (lf 10000416900) (lf 10000416900)) (node (lf 58829979639883) (lf 1004418179583852624) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153054011731804368) (lf 972891874627551280) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3375485)) (node (node (lf 4362346521) (lf 122604673818632) (lf 4362346521) (lf 4362346521)) (node (lf 12470512453668770955282) (lf 9002947931467330224136) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9445854496202495295672) (lf 9003056050843736145988) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 783705503087034384))) (node (node (node (lf 2617319431) (lf 786456) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 1004406082137194534) (lf 1466419) (lf 1466419)) (node (lf 1892547) (lf 936849887495585812) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 26939175854093) (lf 12214255660) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548474) (lf 122609103994954) (lf 1548474) (lf 1548474)) (node (lf 68726792478765) (lf 1062950678538584106) (lf 68726792478765) (lf 68726792478765)) (lf 3359067)) (node (node (lf 48929945346057) (lf 9150666024534118629430) (lf 48929945346057) (lf 48929945346057)) (node (lf 1712325) (lf 6272523563778688778248) (lf 1712325) (lf 1712325)) (node (lf 9224480056519836713138) (lf 8707908135768241799218) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 286744)) (node (node (lf 11745419399) (lf 1004406080123928584) (lf 11745419399) (lf 11745419399)) (node (lf 1613973) (lf 8707610877302113878028) (lf 1613973) (lf 1613973)) (lf 1056887) (lf 783705508321542160))) (node (node (node (lf 9739988966106397196292) (lf 1117024657037197336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 169332575797298) (lf 1004410480452206634) (lf 169332575797298) (lf 169332575797298)) (node (lf 2007269) (lf 9002947938064399990804) (lf 2007269) (lf 2007269)) (lf 3359023)) (node (node (lf 114909770817677) (lf 13825065004) (lf 114909770817677) (lf 114909770817677)) (node (lf 141300197728441) (lf 1062972120223285308) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194347) (lf 846774590507466800) (lf 16175194347) (lf 16175194347)) (lf 3260771)) (node (node (lf 12550627467) (lf 1080969471202164800) (lf 12550627467) (lf 12550627467)) (node (lf 61028197556295) (lf 765686706665242632) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 1062960575082758218) (lf 16712130791) (lf 16712130791)) (lf 13087801408)) (node (node (lf 1400875) (lf 1004393985764278284) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 882806691430170636) (lf 118211661586583) (lf 118211661586583)) (lf 1958111) (lf 9664692240))) (node (node (node (lf 13624254603) (lf 1080959575597105180) (lf 13624254603) (lf 13624254603)) (node (lf 136352328261814) (lf 107764957872176) (lf 136352328261814) (lf 136352328261814)) (node (lf 15503777959) (lf 972868784883105830) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 12013707411) (lf 131949717749804) (lf 12013707411) (lf 12013707411)) (node (lf 178125514752004) (lf 936857586962661446) (lf 178125514752004) (lf 178125514752004)) (node (lf 70926084186161) (lf 882808885621522480) (lf 70926084186161) (lf 70926084186161)) (lf 3441009)) (node (node (lf 1564833) (lf 16643981402) (lf 1564833) (lf 1564833)) (node (lf 62127843434513) (lf 846777894142705672) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710125199448) (lf 8560199080687033729084) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 864770297587499024)) (node (node (lf 59927477723179) (lf 936853735249412108) (lf 59927477723179) (lf 59927477723179)) (node (lf 67626072629275) (lf 8560226075896518934540) (lf 67626072629275) (lf 67626072629275)) (lf 17248952513) (lf 102258473926680))))))
set_option maxRecDepth 524288 in
private def p23363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39a70bcc250286343a70ac10b074d0996163826480bf009c180805f1c2710bc347460985861822705c0270601379e397865e9ae305fc0c680e482cf102420d81671ad31b346abc7230c7135261f98df29a6b06a437ac0b101d50ba616585fd04f20ba2374c2cb05d11b4e0aa84048d4b104c05c8de68cb310240d386090836193e34386158daa1b4a304c1a705b5056e2d4815b0505181e16685af09be178a301c53d0216093a2cfc0b10352038a265c46b008a0c4221fc083087e10ec0fa815d003d10be38d861486e70dcc22c8d6c885b128c6ad4373885a2e0c2308d51099610bc6ad82ef088e11746b783010d22182437a84a30b3e10b45c184611aa2132c2178d5b05de111c22e8d6f06021a3c30386e90d1a180c36c845f1ae216d46a4864f19120dcc00c80571c7e355c23385471c6d0dce223842d1706132c2178d5b08ba35bc2308d5105de0c0434786070dd20dcc21c843319ee13f424484671c5d193e0d584691c6e150c2454373885a2e0c2308d51099610bc6ad82ef088e11746b783010d1a180c35a86590946117c6b88437078e0dcc327825105021a942da8d491c2e32f403b8e3f1c420792352c42d1706132c2178d5b05de11846a8844708ba35bc18086910c121bd4251859e8c9f03bc71a810b073a35a21b9c42d170611846a884cb085e356c177844708ba35bc18086910c121bd434686030db2128c22f8d71087210cc5628ac71a6a386c0d785271c6e119c2348d571912015c0e38cf709fa131c10381fb17ca32f41a38215042e0dcc18b459f9c1613122cdc59f0b96166a265c0271c3d10be21782eb1c3d10be70f84cb0d1e181c358842f085a2e0c21c843506520ce4196833b06aa35bc6b08be5018e13ec1c144cb888e0c02217c44708c2354417e8e130d221824310868d0c061b6432c842d170611846a882eb00fe2f940118085197a38540d6806d0036117c6b884a50d4a386469a442d9c3e193c2168be500fa32f422382fd0d1a180c32c845d08be35c426585271a6a10bc214864f00da006c6b78e210d4b10dc716442d88be35c426585271a6a10bc2168429084e193c036801b088e10dc22e82fd1ade1a3430186590d4a32f41008e2d83ca383614082508d4b00ac7168e1704123522265ce130c9e111c2308d5105fa1a3430184cb1ab6021403f8cbd17ca00ac1008e0c85fb0bac17e44cb8946193c2308d5105d601b400d801708be35c422386a50db20c941aa8e411aae119c2188e3d035a38fc65e8d490b6a01f4265820917c9390621c8433062d38fe0d681af197a385c69a4e3d85d6111c37a86090d220bf271dc4310de21c6436c4e3989fa131a71bc2ef094610c271ac5250a4e35a40858d349c3b13ec620c4a3098d193e327845d1ade11846a88447086a31045f2802b1c3a389405d8e330d1e181c33281cb191233dc1038239041a083c0f88cbc9c670bac1824e31894a08042634e2f8632355a712c03100d5387622e8e0b1add31065638ac50062193c21c801f1c3a31042308d5105d611746b7845f1ae2111c7038cf70d1e13f430386e9039612242348c889c3b388c6f580d5013d193e21c800f0032193c2308d51005638945f2464f9c3a32f40258c8908c235440268d5708ce0bb401d844706021a34301864f035610d40f8820d037138b622383010d1a180c36c845d1ade10c471585270b6a34d470b8d489c570c042658e298d22389e38586f49c3b012c64484611aa211746b784a5009a355c0d582ed088e38847138be500e20c0434686030cb238740f14e278032003c21c8e259b7e027a711c0db013d38860fd8cf69c3f11846a84e1d841e33da708ce110cb138660d784470a4e10c42348e191911386e2b4813704e138660e58b8319ee031410380949c2f10dc14382509c2b0804709c45d1add384638c868c9c1b11746b784a508c2354417584591ada0c0434886090dea3832707cb83018a33da706c4c71c1713f467b4e09802e00440354e0788a600b41824e058ad204dc1f24e03833605dc20c86430e5e1b2a315c6fb0c5538060bb86c10e4619126ffc5810b12178a6fec1290aae052c2be8dfb8c6a1b5438a4df989c614726fbc17d02f608842ec82729beb13941104df3858e049c2ac82670afa19c4397870c9be301f404f44cd8b0e164c2f144c9899a108426445219bd6047a28dc51b0b9a14826f7c4a3099537b66a681c9192d37ae07e80fb032137a62458ddd9bba193a6f3c4ef06e5087e168821e9bcb104c27783769b9f001c0018dce9bc7104c1b9465788b2117c6cf46118c22195a350c6c90d411bf639786fc9bc31c6435246998c061a626efc005000211a40dc4ddd8e321b9a353c7190cb11a6e34d86a69bb716d426546b7813e006c08f460b8c161ada6ecc0070002375e233830e9bab181c3744dd38916109c2a5469b8c0e1a6a6e8c4610365373e25183248ca31c6c3284dcd88b2118422e8d9c84370b4410d4dcb8e32193a6e4c46909152fe622c846117f1371e36886278e06189a6e2c131026a007a097c133025e007a173c2cb05cd370e33b872f0e3d0b6616182d89b8303fc1274dbf80ce01a400f40cf811e033a665c20703f2332a6dec5050a0235ca6ddc533049d36e66dc850109f634126dccd070a0a3632027c04f00a6064217fc2eb05fd36de104820503fe2f026dac1a705ad) (ReplayFast.packedGroup 6 0x3b4602c8ecf836a120c0ee4ebd859a3af2766c18501d53a2e0d38e8a9d9710d40f84ec988b238f2763c03108ba06ca762c2d902d618fc3434e218bfe3882761c41d1cea053275ac4d901461b2c3688de70c4e1bec71a8eb501a11be631286f89d8315942f14ebf89ba0d9275ec5ad052614de29b85e29d7717fc1734eb989ba084275bc0371c993ad610085069d6700dc0d94eb18d0e3abe30a841c9d5b0abc2f682d89d5717ac20d428582a616941424ea9896207ba753c5ff0a3d3a9616c85bb0dca1a02751c6af0dbd3a0674085069d43107473a814a9c1717d47058e2c9d3f086c11084e903e53a7609782729d3705440b44e8f83360e04119808f1c5a3a3c36881750c4e0342314c2d90c520342124c5ad02ba092414b4e998c7618cc0a346459aae1912395c6410e553a5e09081909d2b09141364e939c16106a748c1550b461012747c19b1d1d18a631486868cbb02c410f420b85b2082c32e86849d1f38b4746cd6902d53a2e2fc82d91d13193c20d4e8782a605aa742c70905f93a0e300868c9d0339ec20e4e7f8c6a1a1a73ec41b1cf718543824e5f89de087a717c4dd042538ae313863c9c47168c2014e0b8b76380e37286cc9bfb371c0694df78d2a1922023c047009206426ebc60d0c91374e0bb86de9b6b02940694cb58bd610625afcb4116ea08045af4bcb97aa34b41008cb48e6b1bec283473389ca0872398c10b0a7a0942397c63302951cb604480e68e4716e422785ba8e431024701471d85d638aa38dc44b1ba5059e0cd816680bf0bac02f471987e237f2389c203179519661618658819f065c0674303804e0c0a385c2c91cbd1c1e1618e2e8e070bac70540ed895203b2369c40b0da51c060bf8df68dab0bb46eb46c9805e388a16dc2c305b50846164821083cb06b40f241e3835a078a20dc40908350c36176830c86230bb41884267858e099a0ddc1ab037506e60d581b884270b24109432585de0c92362c2c31b690b5e16182d685ab0b0c16a468b805a0bfa1cec2f107390c3e176830e87330bc41cc439b85e20e6a200c40b08011016205840486cb103c1b246438d16190a344c68b0d1105de36a81768c7f1b5431f46af8daa1aba33ec6d50d8918a636a86288c6b1b5431a412d8cfa04b2006c67d001919ae33e866a8c4b19f4312461b8cfa186a306c6c90c19188e36486228df71c0c38046ad8e061ab232ec7030cb919be389866e8d771c4c35d46e58e461c82360c7230d8119e639186788dbb1cbc36e460f8e5e183a35fc72f0d7d1aae39786aa8cef1cbc33b46718e5e19c2371c6fb0e0d1af637d86bc8b571c2c2d546b38e161aca354c70b0d51199e38586668c431c2c31046b18e361ac2332c71b0cc9193638c864c8c031c6430046b58e321ad22e3c7350b8d1b8639885c68dbf1ccc2e346dd8e5a171a2d5c71d0b5511b6372846c88631b7c21846db8dba10c236cc6db0861193636c84308c971b8c21846498dc210c20bbc64b02ed191e32481768c8719340bb462f8c8e05da307c64302ed04b6317812c801b183c006460d8c1a0032302c60500191806300800c8c73066c204841b0d9a1c8c31c815302d21c842d285b90d961cbc33b825905070b141414285858a0a12201c40b08050f5620683d487af10341eb4367881e0d9a191c2ef06450c9e1778326873f0bc41cf44198812106220bc409082d39a60d38e689c5b069471646098bf21822708c4a91c21385629e8e149c0f0bac7034e41809a39020adc2c502b5132e17684ca9beb0b446fa465788c2195a10ec2d104390dde209837686530bdc194437188260dc21b7c41306dd0dd6209837484df0b3c1374273859e09ca13ac2cf04e90a5e166829685230b34148428f859a0a3a1d3c2f9074d0c6617a831887d310441f443e788220f9a1f2c41107c909b6167826c84e30b3c138431b85ea0c6a18bc2f5062d0c4e17a8312862b0bd418a43e188220f821f1c41107c50b9616582e485c70b2c1714e6d85ea39b2702c4111c09386e1678e1a9cf3115c2a84e77828e39d636786338e2618ca322c64502ed39ce0168e329ce310f42a846738e2619ca737c4e50a311c2634a87089cdb015c23f831a9cd702dc05a801e9cd310242fc84189ccf066c36b81690c831a2c320441d88121072732c4e109be1112388c6cf08fb1c4c3884293859a0a4a23cc47d08f2178a731c0631cc31bb430cc6c90c311bf617a8473062d197e37e865e9cbf028c1094295859a0a5272ec4b9010a07ca72dc5e70a9216e2110c2d10441393622f81b2978b393472a4bc197822f2c5e281fb17e92f2e6db81f717952f065e08bcf03fe2f5a665c20319953966226848a9caf13b4274844487eb0f241fa4e55835a01c40f2430584020c12729c3f107de260a728cbe502862eb2181c44d0605393e0e48271038d3936353861c9c97392c5b480c71799392e06480cd168539266108b69028633da723c037023d39162e985c90b39390e16685310a660a5a180c02b060138460d6807703c90c1622884a505d606b4038802b03ca384418246958d921a5271fc45f0aa138f601a81b29c6f1a5c316c67d0c5916c621d843d0b6138d626c82c9045a028c1084e2f8bda0b5a716c4090bea0e0420d4e2183520b9a70fc2eb060311441804ddb889e376a70cc2f50826104418d40ed80ee078a073c0ed02fa)) (q (ReplayFast.packedGroup 6 0x283c0e587c7018a03244e089cd065627223e3c1c91efe1f1c54e4623941e07243118a7913cb112450784fd098e07ec1038f6113c126ce27e8207098d1bde23384491ef1188e50781c903963d9437b86f30c4637544f289b314f2112427e82071376283c7b289c514c203147bb809500e62bf24f2c44913ca27dc27e89bb88ce12224d9c6f70c46283c0e480710402025453c81c9039603144dd46d58daa1bda30bc04b0c2e3e545078f650bc206342e8817f039628f452a80e314ba29b44d98a6113c203141a0833506ea299428f8f6714c5185e0258f95141e3d940e5861715e62c1c4e98a91140a0d0419a8f7103f201c45918b171ef60d5c254861d1bc20c9230bc9ff066a0d0450781cb1ede185a4ffcf8b141d1b563118f7a8c2f06340bf80e31f2a283c7b28617135618864f289ff019a3da230bc5e11f2a174428f8a0f1eca2b247b880610c26185c34c86211ef607e45418a89150a0d5c36a4f6f941e072c0c6817f01c63d947c183351f1a0d047b74f8d935601044fb4f83938201045714f6f8bc23e542e88a0f0a3e072c7b28ac900820d2c5714ac9831a17841ba89c5136a27344e4850501920d5c3f04abb8a3e03a428280c90fc103b634d83248097283c0e582fb1f2a283c56480ed13a626d40258e330d1a1a5c34786a70c4a375424484fd0a0a275c4e68a3d065e0d244d989c9135612a403b81f9012a08b40f140ed81da283c17d8f9515921c0c3478dd50d2e186c34686991eca2aec54180410daa119c030848906fe2a2450782fb1f2a2b2438186970c361a3c6ea8f6e95773e0c5078f6503922aea7c1c0ed141e0bec7ca8ac90e061a3c6ea86970c360b44165804108ce0184244822d046a242a7b7cf6f1f0503b650782fb1f2a2b2438186911c4e1a5c30d868d0d4e3d945838a911ec229b402081ad00c203140668a0516460d241988b37162e12940fd80ed045a131a7c1ca0f1eca07247c14f6f941e0bec7ca8ac906923dbc7b281c91f193e560e68a0e9f2729747bb8ae69f23009c3e4ce331c2601823e3c2cd059e1f2412087c69f072aec53c89eb00823e0a7c7c1cb13753e365668abb08ce3de27b0c2cd059e0b440f78f6103d92b260e48ac9089a3e2e0e48ab68c5f19cc3174f8982523c7c7c3cdfb028d3e1602080629f0703140304f8188821542048c0c50c0218740484f7f859a0b3c168824d049610f47bec019038d3dee03880949ef33dd453c404b9eca0b3c168846308ce071c02589c49eef0b3416884b9010a07d27bac4fd09111b6636c848a9ee712943264eaf89520c9233aceaf0ce93dc606280c715111a7e305869e8fcb0fc41f987e49edf07245644f6d881e02ac0bb4f6b8d321b527b4c5e10ba20de428f818d06ea28144fb89fb13ca3d9e1ab85050fc13d9616782d11ec711fc02b81c69ec310ec7afc017038d3d5627d84c69deb01dc25483269d531a547194a51859a0b447aa4a3d859a0b447544a0f9dea283a51bc4491c71283e16682cb0576283c51e82cd059e096c12a8a51146e14cc1264f5b88ba38f277aceb714a20b3c1668ef5146e3d6c7aec2cd05960ae27adc25714793d660eb85189eaf01c404b4f5580fa07b2121c2430c993d4e2b6827e9ea3119c7a7c04106213d362338e5881f314b407c839c9df7136477d4f4b8ce219fa3eacf4b0faa25ac1bf87d88fab0e041bd87d49e971f6c4b6837d130114ee2fd849d0a3114de29d85369e9316942dd4ebf81563afa7a3c5cb0bb21462777c5a30bd6066c75582b51ddd3be60d280a51df210727a2c03f004e018c70982fe9de317ac7784f43815a02bc00f4f4182a63cfe2d282829e7b156c09582669e7306a4370c27d1e710a1615b81e1050919e633c86e09e77380c2de4f398bfa1ba279bc5590aed26464c889869e6b0dec44e4f3387d60fcc1f683e110753a3674684189e63049c2ac82669e5f35cc2b98d769e5b20fc795ce5312e93ca626085bc9e4f04dc1f44ea183423a82749c5a31d253c960d0814a9e473c844bc83f310753c861f683ef10853c7e2ab85789e3b049c09488c28213049c78d4105821204140c8484f90c60fb44274f1b8be206841f98ea09e33126428d4f17833e3c56154870693230dec4b747e38fc6265c3fa837d13211f8e3f1838106fe263a3f1c7f106f61f8a789c7dd1e26261a384c7090a953ba60958ee89e270e044c14f1180fa3c3a76aced51c653c3e25881f09e1b260c785c7dd06fa25ba784c0a5032e0df4783ceab1b8e0342782c12b0ab605dc33a82649e0700fc0dd4eeb89de3baa780c4b703e53bfe0b4817302893bf62d185ba9df708b42834e999d3205b2705ce0b02d13be61b28ef78d5a1b420adc24102b53bd607f824a9de704dc1f34ef188323bbe70185b89d2717ac7494eed837e0882735ce6b04413bae05c82209dd3156c1324ee78d4a397472f4ee58d96106a2e2c5c5130538ae11988e8929316942d1894881a7034c71581689dbf09dc37485cb0b9a3b72716c72b02d5382e31f867a8e6b19140b445c59dbe229c3cd8873098208cc1c085eb1c5a382c36885c50e693b7e3ee8edf130d3b8e11688b89dc3055420146d99baa1b6276fce8f11d13b760de8221031209ca76dc47f00ae0c6272fc0b91cbd3b667198ed7812a3a6e31286968cb7079401f860d0cb5044e0898e9a9dab122c769cdd50d1d) (q (ReplayFast.packedGroup 6 0x46e1f58b070822104c08d82f3077e0ef41d6834d06960ccc5158b3b10aa2cb45038b391632191c1788395079200a403984a3089e2c247368313062a2934231803b0356375a08dc3eb01522c1c4d485cf080e176c1fb8b3b10aa16542d1811b0c5617ac1f688070e8605540cd82b50d162cb41e283cd0796043c0b486370d7e183c36e836308091a2e2088e1507622ab412c8a2a8c8f10441c98527165a3854556462b87ee2cec2ed83eb0b9e165442d43f795ea02a4583854107820ebc5158b2d01e60f241e58b090c561a2c34686970d261a4431286bd1c4e0ad4323885107ee168c2f38e5b0e4a11f42bb464795ea00b420884130c8e2c64196833906762c941898b39140e10ec2288329010a29bc10084a51ef60e042634647882610447368a4d035603cc57a802d05d6191c50380730c0200ec18a4647882610447368a4d03562bd41758b070bbe173c1a38351164a145c1898b3908c61144251864d0726211c1bd88528c5700b408e862b0d261a2a2e0c3b707660ea41da8a2b15ea2cb459d802d1c0e03cc58b411b88262122054c84b145638a459c8b071352101c20988570e8a1d1c426885d101205540cd811b077a0ebc1da8af5165a2cc40168e1f01e60f241e6868d014e183c32386cb0d5a02a41b385c1083502a642e8413109a177c2e7837906f6145c43040a7814e02a4300411b90ba20240cd8857109628ac7148b39160e173c2ed8b3b089e213c2b6859507660ea457a8b2d0236387c1c98708909f2174583841110c6213c2ab8e378be21064367847d0af9212e2e784110bb60edc1e0885d16621654427484990920fb4425485590a22c1c2e785db1662165442a4e29868a2c941a8818f0302104c426885d06fa03a43c74dd988be38f26e7c41115f935c614382b8966f09d413f485587da215242dc85d0a92216a593c0ab1d712c8e071838e963716a420d4b179c6e047233cc38d0a3d16a673d850882b716a433c815a962300fc02f4b07882220ea575c56d08220fcc7954a8995d62c1c5444ae3841e06e2544cae31406281c506857315112b2620885230a4a280408083a69513113454486ed0d2a2b247194aeb95d6281a585c4f309a52bae4ee802d089a38cc3478dd50d2e186c3468dcb15d627b2583c45b1d652b8e5718a0695ff03fc7234afd85f23852575c1d50392279c4d689df08d200fc4d5c48913560182571cac9089a38cc3478dd515122b36208856d07f52b2601689dd153b11747594a97809a0c52544c44d0822104c7a689f91cda37244ef4a858bd616f2541c5ed0b463a92538c4a314db114434e48979e6a225a532c44d071e13cc531c2fd14c33b4c2444a55808a06e2005c39d00160c42507ce3b1ea92826039809480df01bc3004a0588d200fc0dc49ff80e6128c19249fb894a080472a49f788d23c0a4f5c6510c092796134824e93af15a479349d3837208e4329c6670ca51c5e2f982d70e2e15e24e6cead0c1e19fa4e4c1991d8927167b686de9383050c03149ab845a06e238bc6890e2d244672c86ed0f8f1a5417e46118c221a5a37bcea90ca91aa62348df68d3b38cc34dce29098d188e10788b28c2f119c020848900c20dfc187404b89f61222001cf95141e012c30b8003140a072c01189d28007283c0e5804b0c2e283c0018023039227aa001ca0f0096185c34e89ab03923d944e282fb000612ec7ca85e1031a17440bf80e30a3226d427e86f70dd6389c4f284a31399185e0258617004e1f1c50746178c2e000c311833b0d35188e7ca818d02fe2bcc1a180eb0c462a4234dc6170006283c7b2818d02fe1aa434d8ae3068603ac4888a828d5306340bf8ae7068603ac4888a848d37000c30b804b0c420d1c0c6817f01d62444544462186ae373c34d8dd88c2f072c50740038096283c0e580030c2e188434ec69d004e008c4f9469d938200ac4d54621941e072c7ca8f650bc217441a083351ae2147c31089d3159226aa310cf95141e3d9401186208c2f282401189d68007000c7ca8a0f1eca185c1a18337069e2c9c58d8b3716160d5c6ec869d0d520c942548f6114e1185e5078617004e1f1e0e48f8e8c2f283c7ca8f650bc206342e88ae315e62bdc19e834906ee2b9c575835713ee147c282896c8097283c0258617139227dc7c58a0f03963e542f0818d0ba205fc1a1834f0a2e2c9c0758b3713ae141406687c693ef29fc1a78a969393185c0258f95141e3d944e481cb03922a445418a7f136a0d0c19b80410dee2a2454286e706ae3daa4e4c4bb0c2e012c7ca8a0f0bc206342e8817f0a32072c48880eb1ec20d0c5798a5d09fa07ec47349118bc217447ca84bb0a32283c0e5862309fa24443e384a509463e4c1a18337162203344e446239f2a2bcc3118337162d244650781c9039617842e88f95097614647b2844909fa1f1c48884c70de637547c583430dee2bfc06689c492230b4416587e1844a08bc48846238bc2283c7b2818d063a0ddc2e88f95097614645798b0713a60d0c591850106ae03343f0461780963e545078f650bc206342e8817f0c2e072c07185190c462bcc58389d315222cdc5028041018a081c3e3850116460cac58b89e180e6025430f842f00c1188e2f085d11f2a283c28c818d02fe072c07181c9159a188c25284a313c227dc52a8f77150927de27e89cc93c327847bb89fa939b) (ReplayFast.packedGroup 6 0xac003800515d22a0440384a3040e38e4378864d072f14941e08afa81a7012c05480d3072e10ac1db8b330aaa1a6e1df8af88aab112c719868f1baa150e20884130ae639647a68469072510ae54e804a88070d5c18743fd876e16521cbc04b01a62a74193ceb716790bce22680c51db1034e02580a901a60efc1e08b1d15362bec27e820714e1034e054844900960ec41df83b705e6034c1038a81151e2a3471985730a4a1a4c34786e31baa152c260848e85e71124212842b09462a1c5748b1509fa0c042b982f30d1d034e02583bf015211241d880d316262a1c57482f109fa1a6c18040d38bb615042e7804b076e16541df85df0976146405483b10112063c0c0841305de0c9c53880d309f613f402c8b2315150c9e2248aef100e2bc454085250ae638e427e86f10ee61932069c073089238cc538868d0d2e1a4427d84fd1bc218947138a8d13fe0c9c50480971bb60ff4052819701a50e4e5868e6d149d0d6625881f28377069c2fc82db0c9e39a2025ca23009606ec5128357144a022405485df031e173c0c084131576285a0ddc1bb143e00ac054844d1c661a447138345145a128c4d98a16863f06bc326852d0a4e289c1d78a3083770cfc05485df0b9e104c5128357069628b428b84fb12d9012e51180a9144206ec18f8a1f00960d2c516404b882610447368a11080a26bc01f8023075a289c0d5807305de211c22484a306b21b9c025833f14490d6630083970c990c8e42383bd076628c451485250ae61b6218fca23005602a42268e330d2e189417d841300e6022418f8a1d064628b41a98209012a29c405d84f3071d0c8e3478dd5108e0d1451284890a0a285a18fca23005602a42268e330d1a378434a8a210376104c2088e6d142206ac03982ef108e0c7c32483250646288c0548413082228847368a110356211c015844d1c661a5417786490a461a44713868f1baa0d6426284870a8615b471f8a3086b313f450b43238b4e0a643478dd50d2e1894015844d00e6211c4d08411080e28b41a28a2506b2122c24485ef0aaa0dfc36f86dd012619f438f8155080616ec1c9837b13250c7e01580a9089a38cc0dd8a210942128c18f8a2d068a289434786b10822104c191838309e6134c21983128647031c20289ae837728840dd8a1f080a26bc04480a90bbe063c2e78181067e0d2c51280e5145a145c06384fb0fd506ee05481bb082610445108073108e11340158e330d1a1a3c6f08dd5064e12842518a2d064628c422d8313087a15442b68b0b090d0c8e0548a290b9e176c2a085730b2a25fa0ddc413082228847368a11108e26842038405135e0c8c50f81bb076a28c2191c33f0fad06ee225803f004601cc719868d0d2e1a3c6e58de10c3637540dd81b9064e0c8c030848b0912156405584d9094e031c2b88ea306cd211e208841308d2119c50888319cda28823ebc089031e06045128831144210143eb89ae9063104c1ab89688faf039406387d6801710a4212800a900f1044209846908ce1d1e5208e6d15c91d160208467089a104c53280bb1f211d0e2088413149639b458247358822104c5298e6d161d1c2622e84d28da710441fd46c78962134a361c1f9142d0bce6ea848681530bcc1da8b3101520f04515814313aa1ab622f86468d17004c7264647806206ca315c2011eae3a6c70f435f88220cce4ba837b12ed0c3e022846b061d0bce1798af506be0ecc59885db0b9e16543158333163118ae2028b0901520eb459683c90c560d5c19f8b248c5710442098aeb13190d7e4ea82f315ea02a41d983bf1662050c51542f386be2b2c01382f286bf2cec17d862b07220d7c087825b0c8e0fac1e2464796622b7420ac41103020b0437083fa8733068471b435f86be28ac59d8549015210441db8b3107e20fcc4c9435f94562cec31585250732114c71986930dc61a5c312868d0d6a0bac05489a90b9e101c2ed84130a960d7c59c85b5076e2cc42ca8e4701de03fc1ce8aad02520fbc0d7898f114a029c0ca81550e690d7e51585a30152177c2e785db09760d141af8b25032a055415a83b702d22cc42ca863f0e5216ec2f484150a3e265a1afc351068a0ce45038b25163201cc1af809287330e64315cb2d16760be434543999676114c71986930dc61a3435a80a90a4a0e641cf80f3145618ac2a583f1076e2cc2315ca2b167602a42e785db0b820edc2a485951329170609481a107de17ac73b8418880b10442098a9687ef10f412743d1807206ca1e5c0171c9d0d8e2098361810a12e4194435f81922a4a08dc991130502a658380a902362cc41db83b307520ed42e08a2b15ea2cb459d80f30a4a381c34686b5073e168c12c8acb06be2c64369833906761b0c36386bf1672281c33986890d9616cc0b08ee91e2a1064418883704f2216a1afc11b166217041d48b2d076a2cec29283b7145603cc1d98af51c0e1a3435a839f02aa02a42d18de1005a0bac58389a90822101c2098363164a0d1c1a28a071672058403985b313fe0d7c5848e6d149a0c540d5803b0c010d7e1e983d106c20d7c6e9436382362cc41db8a2b076a2cec1d48b2d01e60ecc57a802d1c0e2b2c346841306f20d8c584835710710d8e0c784110302104c7368a4d06c6281c71e80350866075470c80eb072b005c04f436383562bd417580730c0200fc179c1d513a9)))) (q (q (ReplayFast.packedGroup 6 0x3804200435b876a0c0c2088af1072e0c944e1814310760f241d78aee864b072c02143118a661542021c48300020e6c527830306b6290424183ad089a38cc34683111492010c52583b514a614941af8a451bc2177c0c78351068a277c523825b00e60d5c51f8325094212a451983a7044207ba1d3c28704b228e21cdc31114920c0c1ad8a4109060eb42268e330d1a010c52583b514a614941af8a4505da145c25182c50c9a28cc0d78a3904b628fc1c9c287057d0d7e18182ed0a2e0d8c19c8a33058a293a1adc0430766292a188c0431496104417c8e1514720eac1c9404380860d7c52040438906000424183ad089a0c0c4d182ed0a2e104420384131c661a3434b86930d321ad431686bd07a20e9c52483c9073a0e6c3b1896712ea0c4429485a7014e010c1ad8117077d0d6e08e83f50aea05540cd81770c1e1b7c365835b08350e9e20882f91c2a0ebc1d343d1882203cc0788a4915fa28e21dfc3030822120c44c83eb0b9e176c1e48e5314920ebc2ca43ad805a00021d3ca3907270964529435f86060fac2e784110bb6120c1de859506be25e41d683c914910d7e529857314950c0e181844d077e111c1e8430386060d7601c8dd08607120c000830307a60e9c12c87348697031c0494303869614cc202835f077e0bac181868f1baa145c2aa8e3e86971cd42b884830002096c1a584f90b8e0e4c22e82c1036609dc00983f706b9171e20984110ae239b41df82eb080a0d7c181868f1baa145c7ba8a348ae3290c0e4834a874f0ed42a083bf05d610141af83030d1e375434b862d090600041d380250a2e10442098743028620ec41c883f107a04741f68487108a0dec77745558ada39621c9c41108260e4a1dfc41108261d1a1d3c0f301e20e9c1df853d07a513e6208841309f10e9e20880ef01e60e9c1df4405880a0d2a00cc019049d0f4e208841307a5145e23384690696118c1ae846708d207245214405880a073c52144f995ae39b451f44f5821e0002262c6911c4e13121e9caa71cda28e21dfc411082629247368b02872f120c000435f8822104c4e38e6d13610d76208841306250d2e2088413157a39b451d43239b96184a0b3c07d03e1002e30d86a28003002c01a8e4d000228c400081670152112c423800b0bbe173c19d834d06a20d1c5118a1f145a145c51282ef094613ec1918411082606ac3b78a1106ae20c2191c7c70c91059e20885250a4e289c57e8a188003002c1a883b1001602a42ef85cf0bb6104c1db83c10b2a0d1c28b8001165e2cac58f85730235000600580010bb60f042e783b70b2a02a42ef841108260d1c28b816706260bde2198eb282cf2c045868b0f160a13ec2b989868003176c1e085cf076e165400580a90bbe00041e983c9166a2ccc1a385171642059c27d8571130d059e59989a70152177c2e784130a2e2c8427d889d12da26044be815506ba1c82000c0010bbe173c208841312f222644b3897312ea17c40aa816706f2145c1af400b800202a42e785db13ba0bdc5058449064627e475b8a0d15920edc2ca8a030ae6002c27e89e686470bdc50580a90822104c73689df08920ec450082f1077e0f044fa8a0d15920c8c34682fc864711a40d584490c9a0b1425189e306c627f218fc6990995002e23383b114020bc420883b714060f2424387710dce1a6435a800b0c990bde544834b13e90b160d684491ee5034e12782968097051c002ce7f05ad0006054800506c600041978335153a284c5128a1f089a00ac71986970c4a1b0c7bd80c9142d0006002836301520004224804b108e284c0d684a5058a28a41d483b50766289c5188a1f05e2034a162c04b0002001405482c507d60d8c50984a5035a211c22482f7063e0eb451382f106450c7e2088a1f078a0bac1808e150d1a0c7c50c42c5800a012c0548001075e289c1788363142612941008449077a287c18086911c4e3d541968a24809702a40008449000a0d8c19383b1072e1884054800500020c9c2aa804b06c63adc1628a7488cb12f424342c5889200ac719868f1baa0d8c2b9832d14ce13ec247404b81520004224802b000a0c9c2aa8e330d22389c34b86250d1a1a9c175839707d6173c20385db035a01c410084a51d6e012c4fd80950e3a3d5c263864d0b2a0b14140894902a60a8c0cb84f509f211940b486410b8d0e5e1d8844906c610a42918397005638cc34686a70d3614942968eb7156629d407f8e0d13f51a6e224802b1c661a44713836314d208047aa832d163d15561d885550d360edc595469b8a4a3adc1db8b34872f0ec41cb8aee8aab0ec422483630aaa188652f880715de06b410084a505e2283c1968aec8aab0d8c2aa82eb089206b425283b706021a34326846908ce1d0a2aac3b714d5150e7698e5881a714946fb8300809712940d6844905d638cc34686910c9a389c24284c6800302a45168001089a112c57c83c316790006054804b000a0d8c53980d3000200ac0118af913b20cac59481cb1532293c0fc80c90a0a10ae10789d281a702a40028a2d01a638cc34d432788c23aca069c68f1baa034c1958b29009612242828a9881a728b41938af90d1e3754025854309162b34599404b8822104c23484670725001e07f811e800b012c0698a9d0152008c01583b10d3600145898aef139e101419f8b030c422c7a002c3bf0892) (q (ReplayFast.packedGroup 6 0x151e2ac857c8133118422c81c903aa02641028d7b192a2e2c01f8027040a081c5f98447068e361406687c887fb384c38140998b9a0ff4426850109fe02642da8257097a09f417382771202207c47d819311960fcc093867504c9026627f850107fa173404c84bd04fa0b9c13b8901103e23ec0c988cb07e63cdc388841c897b25d446e40998cae075422c8ba5004e14046d583fd0b9a026417381a9068e3024062897281332e94154843508660ad41a38c09018a02643d1861f07121994278820d046d0ff60ea845908c217346c78b8b097a09f417381a907fa23fc2a488fc87fb14046c283fd0a8e1ec21fec5011b0a0ff42a3c0c5068e2fca25ec4591b1e17342ec84bd11fe23642d9854911fa165440d83eb11ee3c5c0cf864f083112f623084591af607545c581c9192a363c0d884470a0212f411a8d851af62e2c0138c95007e06ac1758347114a2fcc1968d7f00e6282430e860101de047a1fecd8f0b9a17642a488a507fa1eba25ec5011b0a009c0d582eb11ba12f42a385491c3e236c3468697068e09ec326866b17e622f40db80c5046d22966c78d7b189636140168e070d2e0d1c196862517e628246bf48718636117c43884591ae521c618d8871114922ee058821a90e3173422c81b11b6622ec10181f710e2301c66c823112920b9c0d48df0917711640ea8ba30362072421b88bb10aa25a24bac2a710e922ee2e682e7035222ec6f88c07018a1ec44b9c2b50f2122ee0be8179194a175410d8cd9052a083c457829f117525a646e825b04ae15246318d3f11b609ec6e048a588b2363218dc8a5063625a423081fb040a081c27e8435088e35145ee8cbb00fa07c41068217109e321a4b4c45f12d122de11488b692d313f42e684830bb2165c47f88fd109a15246a748a5914a0c6c2e682e51a9a21c4118894985662562452c31b0b9a0b946a6889991aa215615488ea8ee305e40c280e28dcf009c30bc03f140a0c8c030431b8ee2215421a844708c2117c0e481d5036222a4103820503f6229418d84690c2e2e1c661873500fa1b9c44c81f08c2f141421a84471092213c5b0820d02cd0c6e2828439086a111c21985d9191a32645ad8c6b019a15c4013807d06b61a3434b868f03e21a6430d866b1baa0834277861700c208ec2478c8f00760b4c2b685730636007c13f8c9307b6091413a48a98a0a239a42ac50510a9215e0268316909f11a44274855888e11840ea885710e22132427c4890dce1bb46e586951bbe38ca3b8c771109e21541038205088e11840e481d5068e22965f68bbb10922d1244cc20d1b96281242ac771109e111c23081c903aa215c1018871068e2fec5df8855169521c615982b11151215e6be8ded10922e32427c84f10ae13f44264863805621865308e3290af0d1c42b884e90b70e24278485788c207240ea832d10ae326c5fd8b911b260314011803f13c1215e196844710ae21245a58b97005601cc430869710b6189447f82b5012d218622386c490b71a3434b8dcb0c4a025411683cf007601145c9836986d2101a424c4691091215e5df8c9d0f8e2d7242ac03f004e15c434686971b96186c502822d00c1213e1a3884f10a713f4473484f97ea11840ea8d7d171a0cb417980731b01201e23484888faf0da472047c780e60bca3b8c435100e1f5c10287710f8e212c10b8166909b23fc15a88708faf201c0e4884b09fa23fc2da846108be07546cb8ca1173e15c423487d69097111c64f846908c207546ca8b9d1093009c423c571106300fc34686970d1e372c30d8dd51355201e2238d8708c207240ea8d7919222e2423487eb8e061f5e76987348f8f1f1c102820318011f1e5f882071b0d1dce10b81ee8ee31dc410281f719a11dc66c381fb198d0bce01582f28edf113476a476387e23e22206c40d1e091d1e0d08ec28e8b02dc776474384663ad2314c1a30c511c76228871c8e7f11247aa473588923dd2390c37d1df11c7e2f48f288c730a7c31c46df88a20bf236cc44d1ce51b160158e328d8711446f746bd88923872351c2b71d1d1a6e2f88d48880317fc37441338266100232cc2a31e8119060cc8eac8c5b066c755430185d60c02310c5f90d89010e0218a4c8b8f05e40c280e88b4f00547324571889a1c0a2aac4611c7914ae2298e328a5315a477942658ab2099227cc45903b9139e03e8079043d121e02a8314880f11dc18b440580a20642200c1c304e50fd61fa80c7019a2f4a1facb4701922dc21e9cb99018a2ff21e8c233046a23521e7c46903710efe20980b303210eb60cf8146875715b479643a7833a06843f8439b9eb6146a1cbc4e708890dfe2fc865886bf02941bf84d706cd0d6e03e81f2864305541904325833605a2190c19b02d50c3636b86890c110bb658e836314e904761de848300020c941d7811d06060d6c226802d1c661a3c6ea86970c361a3435a869908220c340a189cf079203cc1768974861b1a64016844d076a0c0c4e887450c2e2c82176c1a1060e145c20385db1e66050c1f78487139e267c186839d09ae0dec2fa85290a561b74772411d876a0c0c241835b089a00b471986970c3618b434680430b9e10442ed8413107620f441c883f0e7e0ebc08e80ef01e603c45958aa91e4214cc4f2859c823b0c2c176811d014e18040cd815506420d7c7c289d086bf101c1e783c9134a) (ReplayFast.packedGroup 6 0x67c37b40a78eaa0bcc22c845f08c217342ec8501014e165c1b684bd036203bc6ba8d531ac615241a38be706021a4471386c30af903be27f85010f5e23e440e8873022e35d46a98c430d6e047c5f380ef01fe040418080c51a6e35ac34687470a4e1ad41f7839c86db029c17985010eaa1164230836d0176129c6a98d6317ce00ac18086970c4a28242bec32d1ab9129e1a38d6286db116422f85d90b9a165c1b6884d1ae9029e17987550132129c05381d505ba14ae31884350866264a053c27704fa06c40ea845908be11842e280a7174a2e3c2808b9b086e15242958b4906021a4471386c3065a2e52295c6b70db62d4c12c8b78814f204413e82770b8a06c40e480a70a56121624287a48a5708343d2845908be031402d805d18122fe45de85490a561a346e581b9084a1c72088c6670d21032e0628790814f116422f8437086a1adc36d80cb014e059c2be81110286304c3118c1c8afb10d40b384ff08b2117c1f5857d0e2a1c3431a86710c9e08b43d081271be609940a3820f04b2336a327c64f0f3d029e22c80cb0a02117c23084d5041a13bc32b80a70221032e06581950f21195e0a18c5b18ca313c2a480270a561a4471386c30662315a088cdb118c2096469e40a785a613fc28083eb0afa1c5431a86af0c9e1cec39c87a1046e1e9c0938df30cc6051c01f8dcb004a04440dc80a708d60d9a327c57d0e2a18d438683eb00b6017445f8671088e049c6f9814704ca06ac08882590cae0bac719868d0c0201b404f457d87d615f42ac88be894f0264179875503aa0724280845908be0a643278b9b0eae1cbc2b687a304561f1c253880b033e1ec23e3c435086617644bf885a8f472e942a488dc8e5f13fc28082990b9a1764434859504f60fac3d1881107d6067c16b83650d06212c39747a38f8e203a3abc501173621c4277838e8c9f0264179875503aa07242ec87570ada1e8c327880f0456214c405464f8f4602641798755039207543ab856d09fe140414c85d911aa08ac0cf82d70d0e18fc327897f0f631bdc45a464f85320224253864f10c91e8e04c82f30eaa07243ab84ff0f6215b414c85d904fe1e8c11a819f05ae1a0c319866f1092097411f8275024204dc0a383f10f51212608b87908f470f443d1475783aa072427f850108b2117c14c875710d2212440848698bb2236c11588b910a7129c4bf484983aa072422c845f053217342ec859504f60fac3e3819f05ae0d9434186330ce6212c42481469097049c462484988be11642ec85cd0b2a212412c88c51dd20fe447848498176116422f84470cae25d465347c7917a049c3e38631032621a446b87d7822e1f2673b841c8f8f0a64044897310d11d5e2e685d906da16543ab87b1901e08d43bb475787d60f443d1819f06ca1eaa3aac85305e51bde1f983648c9f045c0b642f388b20bcc6b988e70c9e02ec22c81d517460724652803f1b9a111c7c844a7886a17641a384a68c9f11640ea8ba30392329401f81b108be373421b84470c9e301c0628f908c9f36cc32782770d6e318c36d82591a7d1b6e4b4824e8c9f21c4277838f0faa36a2318c7c90b57062407142f385e6239a2b7cd3501d602cc27844a7816222ec075835b050e05ec59b43cf9cd2193c31043658bf23ac4310431b9cc20182179c461088e1734282831b094e12f417981cb1aca23543eb80dd045635645f48d551916011401586f7079d0bce2e684a7097a0d944c684f908c2085c17944bd83521ba2253c5d90b9a14142308365094e1ba40bd84bd00b2072c139856f117e239408488108adf35546458be900561516234876e897b11841b285051aca0cb46aa8b8517d21f1c6af44a78a0a21c4277838f1ac90bce6aa8b85197e2fa403882f286db236c11a87ae86cb14141a38d648637026421a843303aa12f416e884b0636167c07380e306da13c218dc27704fa07540e4845f08c2111c18d8365090a21242a487b0890b08b445943659dc61eba18dc45f08c20834277831b0b8a15bc2b985450a921ec424285030a0a135421b84470eae1d5447788cb103e234c20780a5058e049c0ce828110ea045c0a386310d56183c36e836502aa129c2d586da8b8b0a642e248d391960934469824116f603145ec45c58b8a24024c9c98f09e202cc1a380ea931f0d1c69a49698036027a25ec09903aa072422f84610bb2212c25e8969131a25fe45d80b101c609fc0bd8d7104e925a6438820d063625a411a884d0f5d25a646d884d8a92213225ec1d50392116422f84610b9a176413d8595097a02ec4c783b712fe25a24c7c0bb07d6140c2828299041a02c40718193076e263c16b86830d0e18cc30a841d10de20644628117024e0eb24c7c5030a0a08dc45e880f10d2235c3318127022e3a846e58a05182912f62308871041a13bc25e498d916625fe11588d492eb00fc7c848499b4232a44248ba692e7045c0ca8e9892d32194405811716aa31443738c1490e321c4116822b0f4521c645882350f3d212e0e48505068e212a426c8dd046a1ec225ec505071e365464f8b9d07a21b9a18dcda11952302c5d380c50dcd026618d8871013212f4102884c897b0c6c43880990979229609b81bd04e512f62e682e5109a12f422f8459109a16d46ba484d88b2352a04cc45f01311f2621a84330bc21dc407183bf016213c22d9c0c50f49))) (q (ReplayFast.packedGroup 6 0x19cc1ea457f85f20bd43a983e107de1d4229fcdc507cd0f561ea8ee9072208fc29f457b8afe16fc2bd471f87420f82357c6af0446282a357c90b044a1f2a20bc8b304521e921b3ca21044a243a133c4d10e1d05c62a485f1082d05be2f885590af21c5438686150d5e19c420e817102de0d9c38f826694171ed4117890a882f105c2e1c6cf0d9a11f437285790b86396a497c08103e11c3e1c6851a84bb24a449786c31211026612e809909a23c622dbc5490b6d097612e838d01310976387825d01321e942728a0a94431f3c3dcc2230f71285e3bc82230efd282e3e582230f691c3e12e809909ca1c3c46a822911651c3e11782251215097604c8499141609722dec70f0b79284e7c385788c730a1c0f7425d8c721e0431c8099093209743ee845f13c509762e685d9142609dc17286e9032605ec13887d9047e0a6450786cf0cde097408b879494271f64508c6c30f8518e604c8499141618e20b6c11702d918e631c82250132139441180990c7208942728917013218e4272819d044a21e4047811702da2472507c3f30be2107231cc099093218e4505c37909a2146a31cc81110d623944758117056a18e2503c13704e905b615a816c940717c42a48a028a570ac42954a038c5a0ad479d452b8a9214aa30bc6170f91053614c81550fe605340b4474787e61b0c3d0886702cb068420e86cd1aae045c3e4874702e603140b2415b858e056a20dce670835280631888fc8fdf1fbc47b49fd84f2165a005c0411ea2002c03045b78b6e170c2bc49fb8dca2a123f7c7ef044a24924fcc799044a21fa4f1c5cd0bb209f42cb49e1844e08cc3de4485890a277e11382330f6922d64ef8233045a22d24efc7b9044e1eaa4eec1270bde042479285050c6b18d438a854693b317842ef8905126a13bc05881b1126606441bd81211e35275671587dc93a70abc1e749b391ca26c61bd898d09de237a4d5c1271d4126a609382648543066c1508e86934f17e47448620916f17c433a470f8dca1c3a33ac1a10ce91eb62fa841c8133117404c46759e620fcc33a47558eaa21c43d688b711b126963ab89a3931a239a4d0c80f101608ac40d4995826a071a4c9c5491311263e118883492ff010418d89ba9257027409748f187e6255a3f0c23106f61f84277894c8fc7107436786cb0ce61aac1b387e311d900160cf8117054e00140a448d391ae08ac45a48b9878e0fea43ac8d5109b239479c8277102223a436188be8fef0fcc2f8814b1bf615e23fac13704e51f8e79888c08f7703343d24773857e0b921e8c6f707a11c7e2358a5487a30f44473464f8c9e188a383c32314091b060cc86b7855e1c1a31dc6c10d010f2e0aa8e2d1df9051608b8144829b15242f4863b0c7e11f43948e5b0b7a170c1e54149829a05bc0a44639832e18b40b686cf0d9a03143198d571dfd15de0b981688a5718b4701871e82db18b46b4816c879713f42bb40a78bd618e204cc0a70a56026435b85cd097a10d4230845f08b2072c3fa87f707963824426838e87971fdc21a885b07961dcc43485d90b9a165c223820d09de1f8c3dd80c917ce2f7c4278bb8909b13bc0f847f58b9a12f4426457d88d601142be81b88ee707c404283528db70fec1d483e887972f8c1038d64857305746df40998a56029c04c85cd0db60ae4374817b09f20f2c3fb4631925608943fa43cb886a10cc2f085d9042e0f2c3b942b989f210d421985e10bb222e4318817b057221d43fb83cb850e0f2c0f848b98eaa21d610b87f78fee2fa40fc8cbe90d32fac1038d768fef081c0fd8bc28db714ac05380990d6e11641a385cd097a17142ec845f0b2e1b6c434872f117208943fb87f510ea1e6245cc92b125a21fc43ac549022e311a434c233044e199c432c793022e1de236dc5cd0dd212f401a8df109f205e421b85d5037a1b6c3d9c297057d1d563aa82310466089c3d9485b9b7a359427e8d628a570754295473b925a08943fb46f78e761bda429c07b013d2136704802f013d212e0d08e929093245c48d88230d8624123abc7570fc308c4113890a80cb384c03247d190821f1e4c383f313011eee2a487f68f6311a450287a79bba122216bc5f3033e0b5a39dc23304621f2a0d8c1850362086a397c78b044a20aa2b7c7db044a2462295c52b0132029c21a84330e5e15bc35b82dd0e751e8e1f989868f231b0c49b456f8132029c295872f0d6e0b742b7475792aa088c48c46c383421b0a3aac7e10fa2088c3dd472f8dee09dc13e87db044a246427787d5130e260449b8841034a1b0e1f98559024e17c436146f78fb608bc4aa46c3883a1b3c350c6330ce611f43504617804a185a350c265028e09642bc46678d42199a295c099014e1b0c37b82dd0a561cba39dc85b131e18c2397c45f044e08cc3da84ef071e1f5439747399b4a13f46d3472f84661f743ef84c10a9236b237bc6c30132029c113823304621f2c48581c90bb2214a361c27d0d6f0b0404c46a18a0a1404631466798ba13f462d46578be206841f9841c872b003c1ca465390320fb440a464f87e60fc44784623903a23e41f788f28b8b00cc35b456f886a10cc2b7457d8caa1a8426544ff8372194c11b44a7822e21aa1b2c1a706c90f461e887a485e70bcc46d436d80ae1bf216bcf311e960b5a179c22b117106c614580831d3d029e05388e681df) (q (ReplayFast.packedGroup 6 0x5be01e8231029a029404c84e50cb217644b088930ec2258c2f782b71cae1304449819512c6258416081170a9231343b18d4d1b22256c13f83bb0615053604c814d0b9a08dc25e414d89ca05bc0a6884082df05340b742379c7a07542cf414d814a260c05284e5130205342f780a5013213b427785d90eca24d444d89851cae15640938195022e152450983eb046e0eaa0a6c5cd09d602941af814c82b716f42bc414d807a08cc04c873d1cae17bc01e82330b9a17643e28797032a045c0ad83eb0fca0e841f2817b05ce05343f4415b8f9215243f940a5814a1394420815b014a0bd64c7803c82b7029442180a509ca210405284ef02b606c61bd883882b7026405282f509da13bc2ec87411cae056c1f58f21046e20ea0adc7411cae0d7c41785f10b9a06a41738299097a02c42f085df0fae01a40e788bb036206440ad883b07ae1b3c401862d1089056e41785590e8217c420484d51b8a079c419815b10790bd627280a5108202940b7c03d04661e02052c0a509ca261c052803d0462255c052835f0bea1394277899109da02642ec89390eda049c72b816f00b2215c75083eb1e421c7c4bc416f82de02643eb416f93aa029601e80a50dee05bc272893707aa25520b7c4e50d42026423785d902de1d7c0ea82f48ebf026427280a50ed6395a37bc6a101620fcc2f881a10bc2177c2e681a9097a0b9c37b8d3500b2073c0d8819102420ffc792416f837a077403481b2814b00f43f187e104621a8405d820d014a05bc49840a5813200f435087e30fc21d7c11884e909da13bc2ec82f5014a016478d8129129d1d7e118875f1cad1f8e35083f3041a17340d484bd05ce0d7c37b8d3500b2073c4ee89d88def173435081a905ce12f4058809906f21bdc3ebce3d0b3d1bde2f085df00b2073c78d81b11d2d1a86272803d0d421bda3a7c0351be11a8627784e50d420d7c3ea87908d4313bc27287d5007a08cc1af8a108c43188410281f7197d188665d81fb1a9911f66658bc082df068450786cf08fa0fcc2fa816e8b6f1b3437286cf08fa0acc26085b687ab0fcc0d085f106120a9434186208613049c2ac86a0807b239404c85c3007a127427084df0b9a176418487d70b2d0c2601e84e109c6170c04c849d0fc609ec3a783090bb217342a6859507d623542a688bf11c20f543678e688e9f138426f874e8fc7127427084df13c61f5e2a6874f8e9e111220bc41711a913c621e844109e11cae0aa85a302d21cac72d47c9824e1564509403d807a239a3a9c6cf08310f3e1f983ce8b8720442e188e88e8f17ac2bb45c38b862392390c18901d5170e47583f30be206842e1886a8e2306240744701871a039a33ac1a1141e1c4433a46bb915e1a2614d88b08ceb0fcc2f888748c6b0e841f2461786fa1b0a179c5e705e500f601e881085e7066c2e1403d807a0bcc4c643ff9cea1062179c2f31e720ffa2bbc1170aed151e0ca811714250bce01e85470c2e0bcc33a88d313621b0a0a3c3f30342049c2f786c3022e141431a81468ceb22b411588bc8c2f23a42a3861711c9198e019811e8cb312ac269461787fe06a432c83f30bde185c46589dd05f201641bc837b01d602cc477465987e6219c4ee86c300b20de41bd80eb016621b230bc3f3034217bc2e1457b8e2215ea2e1c2b50b7d15de0ca84190d9e1b343198d570aee051a2dfc5490aff170c20c455b8cb20a8c0a98e0a8a8f151c01e898c88df11bc24f454787fe13fe2e684eb84ee12f21cbc4eb072d1216123827087ff00f424243098bb20c2201ec03d09ca239a025c19f00950f5e23e83d50a823c7a185c1bd026e381429e827486130fe411b42f9824e06843eb40a5837a0bd409b885704ea02944eb403d807a2392025c117054e012a17ac0b1037a38f40d980e3002205ec74f824704e900f640882f5025600f217ac4e909da13bc04c85d9007a0fac2bf8445046f0e8409ac3e507c204d418b403d807a26cc0d087ad0dae1a2446a8f1711d5064e17c82f507c105be09389dd0cea185c2a341659c7a039a052c2f90a7a111201ec4ef0ea2064c01e88e50bea2044052812b87de2382052cf390f4a173413e82e505320594435403d91ca064c277875106be0b4c10684d5081217d401e88f3103a23b431188c902520684163855b083a1b3c36586bb0ce61b741eb830b0612029427f8f3c814b102426a80a50e42183c1ff88f4807b17d40c984ef0ea20d7c169820d09aa04ac05d82370cc619a46e58619007a204c406881507da05bc2a4881e807b193c0d08f1d1d421f240128061007a010401f87e2825717d40c984ef0ea20d7c2df840909aa204c4068777102a0b1c0958559034a02941f6841d0e421b2c36e860f07fe205a2dfc19309de1d44327835f0d8617d40d08f1d0f921074367847d11863c7c12d874686bf09dc76f81bd0e01064e277875109da02642ec85bf06be3ce4370819302f6230447285f50ea5230618b88a5801e06ca3a9c40907ce0fac20e88df102222fc3d2886b0d960b1c09380a50c1e0554471435f91d213bc1af875191ca0dec46f435f91ca1d4c2ec85bf0b9a0b4c27788110ea20fcc2f781a1083a1b2c355835e90eb19d40848ed10a8d0d7e36187a106be23023a9c8e5078e08342be85ef0bb216fc4088675117d1d4643a84bc8b7f09dc45243d58ab604ac2ea85d90d76) (ReplayFast.packedGroup 6 0x216601180609093069c4d3483d859e158c2f1483b89ca1f9a417c057105d125e24b8491088920e62b08596809f013c0e3482f88fe0c5a416c8eb0a9223a2415c56707cd20a61468f0083a307446fa45398a7214d42f148278aca178c29c83e8904b1bf423982a100ae37d2410c3850d671acc348452f8a6214bc2f1416b832e0adc047816a903b02ac7174325855e0c9240bcac7158a064240ac455093d204e2af855d088920362fe84bc900339fc3cd441d8bea06941c0841c87bf0f7c02a83188ffb15841f3465f88f6178a2dbcedb044213bc2db421389b2141c32f82128ff322643fbc2a512911fd6219843b09a50146189831900a2378a3f9c197056e023c1e547f1895a134a3f7c5d50b9214623f6cdb91a051fa608e80a88fcf12743f2c5fb0a3d1f8e200817d1be91f862fa819b16351f5e2fa85eb12c91f4e0128e328f9b113436246358aca18d237bc5ef0ded194e2b487f48c9f0fa41fd46238c46193c329414b82960b5673f82d4863f0c7c34647c98b5609ca3e2c0b101c51efe2fa8e7d0a0d1d463a888e6836306c442047bd80ee3aba3dbc0f11d051e8e10786e68f3b151c0a680eb077e0a82032c703004e019239bc041007e31e214dc29b0e6e22423baccaf0402341a0fec1fd1b6e32da27fc77509fd186677b8ebe89ff186427f432582aa0c923c9c9530f2625523cdc5f705b51e661f3853e8f2f17dc283479386f625323c6c5f51d011e2e1f989528f07026c49540e582f60624072477d8f8e217a3bdc89b07e6200a3bcc8e507e620423bac619033e0664402476587460fea141c5a31dc109961f5876482e709940b982828ee70df44a6476d97c603145c047318e62275a3b5c5e707e610623b2c1930a7d1d8e2be8ca88ec3358c2b98d668ebf069c20e475987022102331c0ff0cc51d4e017806a88df0bcc4c442358a1611ba114c2290ea61eda114c235045a08a44ae4235921a08d449147538f9a08ac3f34749853e222a3a0c6e902f609ca1e9c3f507a51cf6282869a8e730e341a941b1836220fa39bc29d12811cae4d5893e8573057c15c472183aa072c13947119b0e13f46c2470d8e1a141427e8b9c8e1b2e6c2808ba28def17c42f9895e8d4335bc27e8d6c80a7014c111467b87460f92334c7390a0a14046d74619834e066c0d088008c2f328c1078cd68b7f14a429f45bd803609422dbc477062516ae0bd85aa8b4f095469c457f9a9e30dc12c8d3289ab1354448453f9e463cb20c9c1930a7d0a6e14d82a70552223a2a3c17b0e4113fe41b819511250eee4a983bb1301135644e822b10f1103e07f840e88df1154237440f881e3d0a221c4511f21103e221824e844717842ea85df0b9a088a1ddc22b122d0c862998e3e80f701ec03c81908543014418b4285896607c2124c0830321088e23c81c6823322940e340a5807a04640528223044e208a111c119050a21020a6c1791d990466142803d014a1d5c2e6822303520b9c14c8285029a04644ce88a7132e1e8c3a3401d803a0924732428584460e341118099036638f403480e684bb05ec38842238642088c01e82250f1e1dd43c48223007a0c84112878d0bce089c3c584e30f06103c04c87371cca0b2405283a709aa17640cd82850efa09743bd82f30ab20fac1f6878507420f943c3812102aa168c4e24285850a13fc33d82070c7e0a82190c0a5044620a401e8779046620ac41687fd09c620941be82b7011e18b43668d570642209a1d3ca17044a08bc4104223814a088c08c803d077608943cd80a50446046401e83bb044a1fe40a68a01007a08943f884e31e160e9a27fc2b7050a370c7a443a7807a0adc11287f1074e1fb40b682071d250eee052814d0446046450087bd014a138c04c87591cca247c493837d07762122111c03d09fe089411187ca89ff282c01e4485802e0c5a1ebc44d1f210eae1d587bd045e244a1d5c22504461f4a17ac117032a179c2a487c882df06842f883f30755046617a811902de0f5c71089850532226c0ca81170e5625ea1ebc03d044a1f621ddc5cd04ee09743b942f582de053405285cd0fde13ac49e814d133215242f388a3032a045c3e387c882df05bc08c814d05ea0eec710829911420fcc0d085490be215fa1ddc03d044a1e741f985f103420acc2df42f58b9a0bd41f985f1034213ac44383ab86121d4a17ac03d044a1e6212ec5cd0bb209dc12386e902f609c20b7c03d07e617c41588576823302940b7887d014a053412e816f01760b4c17a823b0cd2186448e80bb0a920fcc2f881a110ee156409387c90af21fdc08c870d00c219c401f8f3085eb13fc12e416f8b9a09740d482e70532029448b85f102dd09760a680a50756097443f887d0f26138c43b861710f509761d582f5122e0fcc12e82f30f7d0976271823712420df412e43ab875621fc04c85cd0bb21d2473282770dd20b940bd8485057d0eae17a80990b9a176413b86e905ca05ec15f8271048e0c2e2d381b285eb2494496823787e60bca118c1fb179105be1f98576829b029401e8227123613cc052803d0eae00f4113814d07e6245a0a6c5cd029a17bc01e822702de24a427589070ab2049c2a4854710f905be2e6814d09d600f4113816f1212051c440416f834217bc01e85b7083105364ef803c814b1394052816f10b205bc0a682f482df05bc05284e51301))))) (q (q (q (ReplayFast.packedGroup 6 0xf4205fc0bf04ae095408e8161938e3adc50d411d946226bc27a40bf938a09640c7818b0302061c05f8ad1023a02a42c7881702c2073451d4161875e2b0c43e83c91579047612c8ad1023a117c3238ece817f07544e281d70fd60ed40c0818f1bb2038c4e2810f0fd20ebc054851701e206bc1de869f0fa6108c4e889c3133e273c4d6844d0a5a38cc346868f0d6a3754371839f0916140c24483cd07e20fb428284fd09ee1d7c42e878902c202fa211c03f0dde108c226844913ea2bc457c85750672184c4e68ae88ddf00fc28b841113aa27d457880c5028615d43c487850c360fb4377848a93ab145c42347d3815226dc5408a8f007e11343e989c19c2615d23f5c1d70152096411f89db0392294c54d87eb1c7a28344e0835d15f5270606287428fd7145c223845d08c227043f58afa938b271450d89c783ae00024d7c1d715a1226618a89c68da737644f4468b8d16093a34fc69f005a009c4d7469f943e00944e1458f8b1e1b4a1e4c3c911321a7c07c471d83ae13d2214c4290e3927360398600939300fc2ba49c59d66116427a49c1955e096459e4303807e0104181490995de373c552471b899e134422246e381e60e721f1c90902620f8a2c8c4570b220c42349c57305fa1a4c34786e31baa1c6a2d0c5a1052d26ce0478f06936318747ab49a79b9637544fb8263133103460d280d093333d4c245498f9aae05aa314c45509a5101602a84048973023c1178628810b021425c81f0931b0aac74546c182aa388c31d86c092130f842948565049d0e7e079839e8e631cc441786528cbf17642e68596891f11d4492448d891e107c2464575804a2702281c5030aea123a23bc4770cbd005600a8908925700544954491802a12424bcc0151cd5126e00a849a910300544404471802a11c2129c01504a521fe00a887e902700544094965802a3a7224bc015092d1e0e00a87828573005415c4397802a0e5a4b1c0151e85257e00a8e56825f0054097495b802a371249fc0151b7d007e00a801e888b0054222463193c218c2492c0151bfe12dc440405f88a2017a0a5c19f029523460cd895a91630abc45848a787f22492443c4e511a1069e0d388a68faf17e43eb481d87e627723a3c2b50e8d05b60ca816c881b0b1c206476b832a1daa3cbc0b31bc509be26b837b0f2d09b6137826d0b96221a147c28f02f224fc14845838b06162c2f1442b83f610aa262c425098911960d5846908ca1932400c5d90b9a16523afc02d01e62c5c7194137826e15a436d8528875b067c40083ac861b17e4186437786ee0e3a394c5fb093a165a390c5630e411c9e161815513991916051864502d50ff601383fc861b0c343af46bb834a1aea2ddc1a51bf9141e05888d0879706d440e40bf82aa168c20583cb0b761ca439381770df602fc283455b832e156a4aec22f011e27224adc5eb1d19253e2fe82e483cb0794346494988a21c0a1fec3fd00c525062a48d2a927f1724173443989ae1e3200ac439002a06ca174c0b91bc909e613c856304e205ec1744491886610f4248825291e323c441a44079dd6101c110493d83520ba2359c6b3070524e62e584bc8837066c20d41f5896e0a340fa46b78d6e0abc4fd8680925b12ac25685e29257395c22284b1043d24a621a8f80924f20a416f85e2924b158433d492382fa087a388cdb90e2124861d183c4894312840f8491f83e207b425b829292270bf42348a60921f3adc2cd490d8ac20f92484c5fb10fd241e04c8658884312c421048f39912083c65e484f889a213a477c02b11db11342348860812f080c04b442186b207bc040822083c703240158071012a187431286a70d2e078c2108e328e2702c411041fd85322f0438981fc91c300f428c48d98ad2281a2a1c5430ae1234e21e8437093d23460de82208c5f049c31789a88e631cc470d48c988223b02461c6350a7d230609b8569037a09d211ac1d3046a0882321c2c7024e190a458c5ed02aa2722457c4e3070e147a438c5ff05c91d0e01f83d682e70a7c0b9424983da020412445a9845a13642fa841d070216a235dc5f5083a0e043a1449b892a126c222468988a211342298db28ba310ec21a849e84c30aa42a4826084a7399428c424393d606e2120c0c50129025e0148163012d05fe55b81d7048229fc0bf822b059a0b4434481ef08820b3c0f6801b04a62a8c35d8af714a227cc1038e5d15ce0bbc2508003035617842e88af30a3211a451b8449118e234412186f082ff29fc35d8af70d1229444f98207031a05fc16882cb115e13f44388af303b6038a457c2cb14fe1aec57b868914a227cc10385e10ba23d6446c424185a229fc35d8af70d1229444f98207059e22b416681ef088207b400d82531546090445746898d762bdc53f8a5d116207ec46082d1059a22bc16586888d7729fc16682d10596230451e8a5d116207dc35d48c19eba2b4a458c003041e2972453c19f03461e22451c4591d6522661e484ca90fb1044209887c91273b5c38145a581e614941cf4173848216942a481730cda097a447c5ff0a3105ce338867702e5221e0bd86e89103153c2a6844490ff399428f487d88e60c4a43dce2d0b7121de0d482e286e30dbc1b885d903120fa243ac0b306e91026205840912f511c62388565088921b601a809e83cb1a647a841578d4e01d40f281570c01) (q (ReplayFast.packedGroup 6 0x175e10380c5171909461288e4e8b9f03345f84385840616445d684b1070a096c5f545978b2e08141018be88b73113403245918b2207dc1018bc28b2f2f741038d4c8b232f740fc8cba8b1f06d400180cb025e013a2c1c3f91db5158e2e985c90b2d14f601685208a7301344178406879f1f7c1198988870b116c269423b889a031428286c500ca1a5c347866b1baa1ac411d848d079e0e1229bc31b04661b9a297c7cb0fba1f0c16b87808a5b1414427452388ce148220fc03f004e0184309861b1b961a5c0dc841f0e0514862268860863700fc2348027089a0c6a28bc44d10c50c6e3d88489044a0c6a281c1a901d1125e285849689ef17f440a4497892611542878187088900561c684d1099e125c00a44f582aa168c43d44eb978a3dea266c7a511be0df447244b5813624fa247c09b003d122e25a832888f31f0c1be893288ef1dcc3e544238fbe25c41be898482bf057c20dc15d003d09060118240882b2e846948daf1946185c37344138c3218b2208c5fb093a39ba148c2c105211036275827709f2172c71e87c8880b09f424e872913c6157c2ae871b0a750fc6085853d13c90fb629286e28793112c6e4439f9ec609ec70d43638106032a188c56313f905160cc8144860709f443840018002123a178c00108ed0bbe000892485db00042c14269800224b212fc001124d095600084cc8493000412442438002209a03dc00100f508a6000853883230004297404f8002013a0c7c0011079062e0008536820b0004082418780023af2023c001008d0606000847882c700043034161800214820acc0011bd5047600085e2819700040c840bf90261662054c001080a0c5a04bc2af109102466ea89ba8087055420d400d82ce10d471e4001823a075c08e80010392010a000c411017e024453b8afd0002047438e800d06ba0f12048c09106ba000408e871d007e271c00680bf012e062c0548575078a186c1c886970ae2242204bc11d138e0094000800d166a2bc422989d503ae02a2048c35d023a0754000811d0e3a003405f841113722bf41e2404590361b0c4634001882a000201dc1590819003608e800d0b2202a428b87e9077a05841e083b5075e07546ec83210d3e15b401d876f138500ee0c0818f01c606ac05487d308461bbc079844d15dd00362a080bf00020a6412f866f0e4a058408e83b5031e060455586d303aa37644dc8a7701c6050c062878f0f0e1e242d185eb0b71000605f800d00020ebc6e78ab28003003408e80bf00022acc0ea89b9031602a43f4803b06ba2a9201dc517023a1c7405f8a19004a11342b8883114ed000608e81d70bae061c01d8295001a02441ae800100520c440548045165e29d44ed8afb05e203cc0d6807106063a0c2b84091823a07542eb818700760a54006835d0152145c08e8045165e283453a89db15f60bc47ad857103922cf43468a531b960b14781852304c60932022c11d0a6609a201dc229001a047412a818b0152000428b809103aa1fa401d89e7135a00941ae89f5089a211a01dc7e9031e04740c081d504aa038c0d5800106c6104420980290196273c4e589b705e203cc03980970c3a180401d80451131032e3f480a90a2e00041b183030196090c54340cb8002058c10180ca848701cc1778029035614cc54680f30c0a194478182630d15024612a81df023a0bb4506809103aa276a048c163005201cc59780f305e2047418181c914a62a6c0d58203012108a6006811d0e3a2b6c50e8ae105e203cc2c8839f04aa27c41b18ad900e6047438e8a1d001a2b840ea89bf004a02fc12f866d0ce214cc2ef818f0b9e10440c080a90fd2145c18181ab0486183410686551e06098c774824f00363c3c28c8a7d05ce038c114439f801a2b84299811d0bae061c14a8269849a09ec71f400d8316000412d826913e2095452d81ad0019095601a811d0bbe063c0d98435039208840b3400d8822047438e825515fa062c000825b04d227c47ad8adf15b603cc29282f10152112c28b839f058a192c3468311137e00941818571001a2b5403b833715b10c460ea811c84d3104408e871d04aa2bf40c5800104b62b6c079852505e202a42258517005209a452d81ad00e20e7c324860d06060c421cfc4a509522b7c19c8ad884d3062c000825b04d20d7456a4269823a062c000825b06c62b6403980290152112c7398269062307544df4269831602a4181868f1baa1a34208811d0e3a095457e818b0002096c56d80f305e202a422585170b9e060430081ab008609a4173899884ab02fc550825b1431062e0eb811d823a2b440c58ab504b6286c45180008317062c05f8a9f0bbe063c22c8255050e06cc0e68011044207b212ac18b08b238f452b89ed03b226f42ef818f0302073451d822114f6038c10781f9018a1e7a0c5c411017e2a7c57e8ac3023a2b4429282f10152145c225818b1c7a27b412a8a57035a0c445678339157e0d742548ab90c9a1a343624311823a2b4428b8411017e2a7c57e8ac30a4a0bc41628201094a1a34378873f06022b0419f8ab884ab173c0c082870dd20aea0c5c0a9000211742308acf1572145c20880bf153e2bf4561811d15a214941788e070d1a0b141c98a56823b02fc54f85330bb6062c08e87e9036a09cc345411d817e2a7c22b8311031e06042e781d91bb212743748a7b01c6) (ReplayFast.packedGroup 6 0x366a207c037081d159e7be824e8a772f941038d6e8513174c144827085230aec12382908a27139416885fb10260472256c3eb0b7d0f8e30183e2892f12b41eac5ad08890e2e4c2838b13150e96464856708890e2e42286c312750186030853709ca3a9c1a2888e85c30e2c1178e4b05c10e2e3ec87810f961f741ea87c2863705cc4c142e58f2a1f7c3c082370fb90b86498895312ae22dc41a41e783421dfa05ac2d103ce0a3400f811d021a0e8c1d2856a80c301841c5804b0a6e125c05a86e102f205f410f80990cbe257c72182be816b024402580a5043e06140be80b50dd221b42e482bf052e0c8429d40918cba173425e406185ca02440ee8061016202dc71240918a6e0b941c581cb06361d3c0488eb70429024629b82e503960c6c3a7838b012208561ac84e8812314dc17281cb06361d3c10b821506ba0e2c168804b1d66111c17085cb0a7620e476d8513040e35646aa8b85012235ca29dc1f710d10c6e69a83470b3d0b8601b8e4702c2006c170882902390b9629b82d100960b7c13e80a505ca064471f42e58a6e012c168827d014a072411080b504be20a4389874f0e8a3bac16f81d506ba0d7c1c5820d0b1a081c1c2835906363acc21984370ad607dc1e382e4863714ec2c28b55063631422c6c53704fa02940e487130e9e3bac1c787d503ee300a276cb5718aa314c2768c648b0b2ec41038c628a772ea41038c1480c300c40e58061036514de160804a8a5b14dc103852c8a6f39445a1447d90d214dc103847c8a6f2f942b98be68a272f7c5f38b4317c213b6344809089d32eb41038c4488fb3cbc6b7438b88fa0e2a24bc1c904fa029410e447d809611740d985db00260d7c32c84d30fe2087c2208185049e1eca21fcbeb03f23302210ccbd03f22f9220fcbad03f230621c5c5db120e19741e8438585e20c5a1acc2d7022e2274119879485cb1d8c6d142d78f0208cc42041f783ee15241e74091808215c47c8868f04660242142c4ed09d2220440042518bde17c44c0423b8b0a163408e42058842087209cc01b027107de3ee8233130d020e145808306b106fe14580ca830f1cf445b406181320882025c18700c2012c23e808506ba06fc0eb81f710e21ce435741f78096061c23e8061037e11640d9801103e210ec14281d70eae127c43b81f684070f6408e41bf80c2012c0c3847d010a0d740df803103aa06cc21a81f104061abc39c8756840721dc70441bf830e012c0df81c90b2d06fe0c3804b06ba107a0c3c18703ae11740d9803100c2012c0df851110e2039c35741bf8eae10fc172418780c211740d980111e1e00c4025835d030e1a2c30286710636184c0e481bf09e621c435780bb01ce0e2c328866c837f061c025806108ba06cc0088f0f06ba1a2c33880310c0a0c6c30981c90da6004c007875705c60b943f884d30fea05e40bd85cb052a1104128418780c211740d980111e1e00c4025835d040607242c840618096061c03081d70b2d01860c3804b0b2e061c0df820d00960d740e481d500c2185a0c3c45d036600440c381cd092e08ea0c3c04b040a1644025845d03660044018820503ba070411d818709ca13cc0df82d106ba12c41ac84450b5a2f7416b851311923b6c6a38d4b16fe3514062865085af21c40ee81bd036a20ec2ef87dd0f961f0c16b85b884770814483864d08ba0e140d9420588ba06cc0188021037e0834025835d03ae07241a2823a837f012c0df82050b2d125e3998df509620d640c28496870b00c402583d106b70d14073418789ca197405880e70ee20d644958513030d081610281bf10e21fda102c1bf153a012c1c241bf80960d740eb81c903aa14dc0e481bf1bea05f475d87f6837f0d7402581d7039207542ed8202809738f47ad84350096059c0df862083ef14ec4a78754837f38f421a804b02ce11647ad835d039207540fb82050bae186418d86488097012c71e809909ce21b2025ce3d0132139c22c80350e2606d40e481bd037e007c37182671c7a10d404c865d06b6057443b80b105a211646ec8f5b0dce166c1f5804b01be032c08185630525012e3888955126e21044c0889d0bf2049c02546e79a9a352c27e8955126e261c16b88408dc738f404c8713039221dc3fb44f7920608943e0443f8fea13da0c6c0eb031a1e721edc31510ae0f6c21f80ca8da727bc0fc8a588d3f24fc4b180868cdb20bc336468b97da07e4661467197e607e4664466d97de07e4662466b87f614fc5b18cd518da0c6c6664651804e11344bf464f8eca193a2dccd4b16fe351406285b88c9b0b8c2ed89228c970334221452d988a2e140a18d6e883f14dc20f86170a5a081c6c6831b1af9081666481fb1b1907de0fb820518de33645b2831b199d19265c681fb16c1175e66181fb1af9173e11089790312020474a81f280c3107c03085d70a59107e5c6820716890186030841f00462fb2296cbf306362fb2101c1f704062ed45e48b3f06362f1a11dc23b0a5a173c030461d8bbe2fc2030c03f083e01843838d7a8a5b2e2c5c3852d171108ee5ad8bbb1922325411d8c8c8a6f08141018b4b180e2efc5fd831b8a6e089c18d461998d607ec64b46179776081c64b453d88d214f22e7c5df0b9d184e63581f91775181e04f801b00f60f6c09c460596c207e45a245e38cbe14ea2efc0c9018a2e222edc45d0d8d))) (q (ReplayFast.packedGroup 6 0x58c01c85da808f12bc6f14039802a075c00a816308aa012c2878039099e142c24e83fb092611c403082be807300540b1850f00721ba40bd8493093a11540e984451186011c03d8420808f058c00a850b007200bc22a84b100960b2c023808303a20204414825f08e2144c03d851103b60fec29f83d30389011e01c8083080200540b1817d1bea11d40bd84550962111400a8df508ea06d401c82cb00f6058c285850f0a2200bc241849d06be08d4023824307f614fc1e987810fba1f0c34d87d88107058c7878163002a004422a81b28073058c54e81bf002a00e40e687328073012c00a8163037e0464287850b05a2115424984b1088a062c041849d03ae073401c82051bea173c0c480b70169011e168850b0a1e144422a882501723b9c02385b68233005424981bf05a2058c285845500960734102873303d211140e181bf05a2058c00a850b0a1e04620e1c50b0a1e12741fd81c31191074e2678162838b0b943ec4163802a075c0b1802f002a11640ec81cd1d6605b410a4163802a076400a81d7038a058c00a81cd0fc5058e00a81d703a6071400a849d014a0fec0b185691db9058e00a849d03a60fec1e38163038a0834249802f039a37d477582a105c215f46ac820717c1074e00a81d702c6005424c81d31d6614b20e9c02f106a08bc3c041c5802a075c24c8eb302c613a401781c5022e21e41128794838b00bc3c082251045070e24c84930ba6018415e41bf805e1aba0c7c1d901cd034e22a80da805f063c00a85371e7201ec052802f0b3e074c389402f8a6e012c15f84bd0b920054017807b1e7217440d4845903b207340d9849f0ee2038c2068013087a24bc069402f80f600ba0c7c1d7002905b627c8e3c82c700540a3c4991c7904660c88229078904262d685af093501ee764801480c30b3408e816307a9011e24b88c8805f1c040ec8014803b06fc12440158232007400a802f0a360de40ea81cb006239342f180a5111e14642e580610756051c00e805900c2012c14c8e09074e2594077810909ed0056017804b002a17fc1604015805e00540528678802b00bc00e806903aa39342f187290aba0052017c047005e018403d40db84d2134a03dcf390ead00be017804780c2277c06d402f808e0074034802f023216140e58647086a117c0e1807b0a7611f43be407b897a172c030804b044e05b41bc818f0ca609b429f863900f613f460281f919ad070e00e86470866072c0238119005e01a42c284bd0b96179402c83eb07f6194c0e18379038a07dc4cb872b10bd07de00e864708be264c43441c5803a072c02383fb0ca600bc0348585097a172c323843303860de4113818f80c2063c41141c387f606a416585c704ba140c1df896310ae1d941f4416d84ba140c33489630cf614fa0b2c4b702d9036e030856e805f036c017404783aa0072017c01d005e01843aa88531c121d4c16586c9008d036e02582bf003a07542c284bd0b920b2c0b280d501b6019c01782b9052e032c081848e831f007402c8061082a2414084891a82cb0184006415d8136256a08ccec70039026622d892909a501e60ae80cb02060a5a00ec07902320074030804b02ca17ec28c8099031e0c2c26f85d50cbe14cc0d981dd001e004411181f104f20a420c7c27d0d5d0596030801d00f20464052888f0d5d04e600b8138823301e40b28061068a04620b6c28d03dd046626885ff10fe147c21e80a504fa101408c853304f10596030801d0d5d051e1b3822f0f7104064a1831b1269007603c870f00f21c0403c853700c23c4402582bf03520e34133809b013a3a9c075801d015e007a07ec38d04ce059207dc147038501e608080610b0a063c13b816d00960afc03c8215006e3acc57f811f086a006c07d80fd03e20a2414b41c38e5e045c4fc418f80c2040403c8585038609f40c783f7082a0f3c16b83590e8e13a41f5890e83870184080863107ee10541e7823705ad063e3fa811882db161413b8079120e117454e85db09a61fc40b685fd031d05b603086311252107c0a3873b0a9210fa0a3c233044e219208cc1dd08ba0462080c1010b0a24f403c80e706f201841fb8415028e089c48e852b1235051e4c38841046e2622080c07901ce16141bc80611e720fdc20a8101130e1e444204101844e208c4828147123501ee03d8231180d01ee0fc820719b101e62c2807b1bb204041a38078820317f4188407982020184318886d00f201fc71e80991bc600d46f88dd90faa0fdc20a83cf03ee280c0fd8cd2820316140d4807b00c2012c04d809d0f0609dc20681c50202070c2c7841b057d040625e85cb04e20afc122896280f7155403081010b0a38f4219807b04fa05b40ee407b80c2012c71e8433020217147ad8dd9006a1614165886d002e071c0ee82dd00f613b41ef8607078913b60fb835909d905b67af886c820304041bc80610b0a3ce404483f7071610540b688430a56210220ac917044e2602080c061009638f421a81670866161479c82bf1eb606a401a82cb0a8e0534075879d009e258c1fb8101082a1f4420a8989126e261c17a8840882b01841138667022e208a080c09b0176198c08082970ba609941f4866b07f607ec20a43f790f2089c44e4019803206cc007801307ee0c5a00cc433086e006418b458d801e005c76581b28b0b01843ab4415882a) (q (ReplayFast.packedGroup 6 0xbf224cc7371f21125e00a8ee311f9079e0d281e6838f3214606825918e104460888e32830306040e34493818a2eba18fc015063d0866259821887b701341ed449180d21a7a0cbc2c9032d08be27e822e84170054105448f804e1482244c489103d06be6128c1f181a305c6138c2f05d6114c0d785708913240446586c311f509362578628820f093c083824c84e3021c138448788961a4a10cc219125d12164af821e872b172c1ca44818ec2358223ecced19fa095c66e447799da33f412d8c208497032c125447584fe381429f44719a0a15cc684446588d2118e2268910853f118c14f87ff0d86220a17fce1716d9088e17f822288c720243618888816f02dc44f4397872e22ac14f888c887f14143ed428980120a22215cedb1c0a3d8a210cc1b1892312c5a887a318210ffe6828b6b19fe0ffc63a441b8c2227da20bcb4d16ce09645bb429d853a1d24450429d856a0a744a3441592aa2624157889c86ef09442f585f51339015602a8634840b172c102432f865e0dda102c5d30bb208120d7c1af09521aa21cac5d30bb217741024363807e11a4215431f834a26ca021c8910086254217fc61d019203345a24231802a105a111cbcf1a06031c5b5408181020d8a101c01312d10076497801c8387383c5f24017802e07720b6c55f0835005e24e8016810b00540424165840232c207ecbab018e30a2042cc31182e08045d5401783ba005c2888ec9062601843d2801519de2da46398bcd004e00fc17f86970c36216200bc1dd002e1054042837901fa0a640e180fd010a143428a816d082a005467b8cef14f231cc67d8bcd07f605941e38eeb104a0c0418f8cf081fb05b407e808506f21054279820307f6194c111420381fa2e0c67b8be5018a0cb4118408582da120c0308313010a00546778b6918e633ec076c03f088502163d787770f5603b42ab85590f52194c3d0401783ba105400b808507f6194c28683790bfe1ba40be8df510e20b2c0b6822302cb0f1c00a803902ca080c6778b6918e633ec678831f129102162ff86e902fa37d45c18cf7002a0184279824917ca0314118879f010a23ca124c3731c79005e2ff841500c214746fc842109be0fec1e3803d19de2da46398cfb004e387c3468699099633c437e8017072a092221ec47712a5021e0c480868873095c12d8c34885b38cc2628520882b105424e81dc882b077420a845507d6074400a8cef16d231cc7598e491e8910560ee849d03a213e400a8eb319de2da467d8c731842114420a8e33007e2702215ce630911108667b8b83191200fc6a88d6f0c963582139c82f04e5107e065824e81fb005407e43139c961db467a42738ca60c4c243847b04e5106e2b08318882b009c0168b4e881b21042608844881713042f487f28807067c3cd43ff88d2150a1fbc4d90f190f7e00a8cf6820f041c14a402f91e200ba1cbc29d056a252a1b7c39706dd0bc622082f087ab226c4bd86c113090f4e6c58d8909f6360a1e7c37b08710e9e1d38cf8875710cc73841039846342412c8cde8197040c06543a789f633ea1d2c71b09c21202142c2850e250e6e22d80da873313f46cd438d985e34bc12c8ce686cf308467e825919b90d8622f859a832313c40c84029805200b40158baa86b32f446898cb1094a13aa1abc14903420ffa1a9c7fd02550ca600a88e683eb047438981f48637174c2e485948623258c281430d86c20d4a185c89711350bc621b84d285cb33dc67c857319f90b864af822080532f440148c2484f30aac25c4199833209e216bc01517950b1e00a88e0857b00ac3154291802a28da067c015019d08f600a823c8473005411c419b833632d2098c131114d07ce1438437086a16f40f94181836a0602145c44908c9065e0cb86448513009c449427988161c9a136c2c70c5d055e0d6815684cf0aac4ae425f83361ada01ec015007909261948352825f04bc1384247906a045c448424387f61d944eb4231846210b46b7423587d61e62065c107019508ce50486f9188108c66a88be51ade356c228802b098e1be4504422f807e11a4215417382e6227a114c85d100a1b04428410182022612113c95b07c905ce44588a102e62212112c98b113e029c4a2422390222394474821d8cea22fa10dc0e101b2032a10acec703b9081e46a8855038508161d2811c83fb17ec24841fb9032203c40f89d30ff507e640888e9117e1b0c47241f7902222fc4d588e483df239418688d483b70b0467641d38daa38c2095c811025623920e8c77911d106060018180838723541b288e4810f060c043812e8297049c0a541bf9c36111412382ba8317256c0c9882b0aca1c6a03bcd171a3e31fc65980771a31056623487a713ed04160ac81050789058e41086c4826f04dc1fd41478d66387a076c3f3073101de254807706ae03b420141198a7e12b441788d8816b059405a82cd05e202d414580a881fb2f3467d820919d903ee0fe80150eea2f0205ac1ef03da10ec2424061816a018407e40b78d862212030c14700c102d603080dd03b20e6a030c7011d8e01843804083889a1124689407b802a2d7a030c1d90e1d012e231846908ce0c5c63c4039802a32b467d8201179900be41b878b12c100560258015039a075c017821d043617340be86e90a6d00be0258163153a00540eb8039005e01ec07d841e8097) (ReplayFast.packedGroup 6 0x142c069421980c21034408420599c2309412c8d148273164c2c380d2810304e404041fb86ba005a0fac20507c1063601f80bb0885059e22d87f10cb208ec04c4165808221620b0cd3902c233ac0ea8b7d1eb62f6c0628015156203e43d2416182ca350c0eb8d4103aa2df4013816082cb0d7469d416199d6047e27e8449002a123c212869c82330054454410d80c2239a07cc1d5000d037e21c85a7188d035e32b83f30af5005e0eb8016816b17fc737403380b200540e880b504ee0744019806106ee20440d083570832045c36788730612219a05ac1cf007a1c4c00a805900c207ec1dd87d7045e0d5a054c4ff00c2005401e81fb0e260eec3eb84190d9e18cc7928127115a22f411588c6800b01843c981b102360c2c37b8004802f07340ec801680f71f74047889e8087239c3d2838111c900860108b72806f1dec44f4021828630ba003c021153a075c01b80e7000e008403d80371e720de40e48aff0ee216ac1db833f050a0434123829b0085026e4b58b27122d01ee00380779e720b0201bc0071e72008406f82c10ff2075c2b6806109e20724193832907fd00ce10c88fa800f075c003401d8666259a003c021153a001c01981a90b3e038c05687710042007401b8aff123d00de2d581a905ce172c07180b3006e08d42e480e706f21dc413b829500ed00de17b82a0803b001c01981a90b3e008401b85ab003a10d475940378066001c0d480e3016602b43b88277004202ec04d801505ae01ec0e48037081e0c9c0d9808308660afc0548281052e02d42e9849900460edc1328bf6813700cc00380e706f207d203bc17302020e6c1c54033804209fc0e48007064e00dc0d9844701ce0e241bc80bb15fe046416084ea800f0084019809b01f206a40b0811f000e062405880d7036610cc21a816700ee0b9c14785cb00c20634132864f053a0f4c2374077804203e401981a902c202c404d811f000e06140c480d7036610d40b38433039202cc13b82bf031a059400a82970ba6122c132864f00ed03e6010803300c202ec12b8547000e09fc0e4832704ea176438982c10ff213b4278801509aa03e41dd88fd046e23fa12bc02101bf00cc06b80df02c107c625b81f0845f018426a811701f10866437881911f20bd4462402183ae00820c3c433086e159a0a6c06113220fcc0d84111913a25f44588988820f0dfc1ea40b7802a018445f88e911ca20440c388e680cb0cfc1e2402180163d6c032800b006a072405d80b705a606a4370827705ce17242e6871306ba06cc21a843702ce041c1478021053a0442010c0bb06f208640108015029900860108488843302ec276801507120592088c4ed0e221084117823d005a1a24088414d8996095c2638743097102de032800b006a072405d835d036610d405b81670e2600f410c40b7817622ec10c87f900c203e405d8421022e1352032c00b1c7a10d422384330aaa00d404481c906760b040d486e104ee0d1c0a685471a6a03ac00e83bf12c60194490818d02ca14fc00a807680cb0a641f58165002a02dc03080bb00ca11ba05bc061061602da0b2c0610ea207e2032c165185234340328b6e82cb059427d8c2f16e601946884165883e30c45ba813b12e5002e1ae800b0ee2072405d816509da0a1c0d4827705ce172415183c50c060a7a151c00b050e06a417385c90b9609dc37081c902ca039c1c480bb09da16ac3b886db00320a7e149829c850f002c0b282478176072410cc7f909d905960738379002a21340b241f584ee07e205bc803016e226a0b2c0e706f2072401e87f90e26010a086c2930ba60c6c59b404380c20eec42487d7048e010a07cc01500c22682010c2a3072e0ad414f400b81ce0d141ae81c9058209dc16f800b03521b841e2860301c602bc05687710b560efc0738379017603e423d8385062e0c541b481f50b620e8c14089630042140c08681f902ca071a07cc1a90dc20f1430180e30b3e039c1bc80bb057e0a040fc8015005202d410c83c7082d02d600a82d700f60434041849880170b0416f8277039206a437080e3015e1dc42d583bf0b3e039c1bc80bb07520fec15f83c70502002c18b80b5003210cc0d980210a0604343448e330d1a1ad407c81f902cb0b5c3a1807a821b2f44689816506b1002e1e380e706f216ac05d83e90aca04341278287002606cc0fc8447002a01ec01484990015043607180e706f216ac3b880bb021a258c0108503082f002c3448499082d002e6888b6d0016342a281c01503f1019608b806488f70f7423d85350ad513de143824a843302b40f88219087611042b581f489e31c443f642579a5e095c673444f80ae007a225c6890896367c2278d9c88971124225422f845e35f2225c44b1b410e661cc8d9889db2dac63a803f19fe2dac1eb8d04845f35ec5c38c8d045e330a275c207002a1fdc67f8b6b12ea31d2055c95312d6245c44d897b01562612237c987113a11bc4c0441f9a26320c5888b7487370bcc11241998ba617241cd40ab815606620f3c44b0ae6152a083c41f125e041a0d3c1a703cd13160d384c5033a1f3a274cd3109a333a412c8c308997345412b8ce0898f31c412b8c84898b069c0f38836854721bc47d82a3119d12e65b58b7704ae2d9a07ccc7101f231f2113c01b0746089a1f1c52907c512ce0de8eea892f125c3d7449d889a)))) (q (q (ReplayFast.packedGroup 6 0x22dc47240fb9c7a03ea14acdc70839065e204819684db1024136428f8812190a0bbc40902ed0a2e204860e84f301340ee426f88ba24aa135c4e5015109a627d8027025108be234822e81d30fac1a981d08167039c07480b3000905be0b7877684cf2ffc27e8c0084bb00f40854255899a01843a8425184f205d4133424b9c0a154413f83ab0a6217fc09a84e30239052e106814a848b0e4414140a5814a02a2121c0151319020667282591851000e00180808273000c09c40f9800603e20fac00303e9001e00180068463000c27b422b8006092a113c00305dd041600181048197000c06540db8006036a0ccc0030331064600181908437000c10d421780060e12104c00307b507fe00182ec83e7000c13441e3800609520c2c003077d05fe0018e4e823b000c08e40018006085c000412f825e239a0b3c01511661e9411688e6825f023c44e410b8bfe02a207fc013048a04ba042cc2f010a002a06acedb0262113a058c0150a02239a057c01503c502b60018166809f000c06a8dd9000e000c6ec80ff006a258c05680af016206240be818500c2155471e817f0866013c08582270006393c2e586e9134503fe00180d501fe3adc00340ff9d6e07cc0be80ff05c602c408d40ff800602c401a896301fe02bc0c48eb302fe10cc16089391c9d07ce0f98eb702fd07ce058803512c603fc057818902fa3adc0018e3d0866393c2e586e9058211f2056c0b1015a005401a896303e607240ff8dd9041215540858663058224e4097410b84560d9c085824504d6090c11883c484873ce415d42318312193a115c0b31cda386c113c245057d0826001817d030a013c2198e3c83ff07cc00a81ff039233b20ffc1f3039202c4006801519f607fc65641f3806a39340bfc0d51c7a116400180f903b9000e1ae820914f20754104800303e611a40bf82cf059626d47a9854283e70b44165811b03e62a42104c2d10596046a0f9c1d714f1079e05d838306aa00120f2c03f0aea15cc73083c882cb03140f2832302c90796020846b15c507863fc828f0539077e2268912836301843d241af8a0229b20d3c37b0cad068615a886a832b068426083ce82bf07442b0812a82bb2da46778cf119f207942b8408588c230942238e8508ba30c4616857308c230940af8085032a07cc0ae8c17057e0cec1408c270dbe1a3434786a71baa3844260848c832b057c616844708ba30c42b98541184616d42a58477084e1494615860307e2098c606822b03aa2d32042c45d186230b42b98461184a111c5d58029010a308c2da82090852152a042c461184a11746188bab06021a5c312802902be08fc0f9815d182e021418282bd0ab63dea0afc461184a30b422e8c310ae615041758c1f0a4e079c1b3815f17560c04346868f1baa0a2c0e48c0c82bf307c2938541090628540ea81c901f21d3c19d81af169905762308c25090e30b203cc2cd00f10536009822682970b4c08d4149834e13120a2c3eb08e904a6224842c823708c403089a4815307ec28f409b8bde17a44c540339d8e3d6c1ad401d839e01640198f3904f602a2002c1d506ba007403081b106f2076402c80050ada158440680690f26057404d83e707d61d4400a8cf919de04a4678844d0d063d3431986ed02921a54739409b80ce0532002c01d06f2016404d82730a5212b41218069032a001204dc06102360d740ec805902be1e4c37b809b0396051204dc06102be1e4c3a8801502361bdc0348067003a026c14a829a813701840d8819f05860b6c67b86830cfe19cc04d414580c206c40cf83eb0ea2005418582db19f233bc63982ab0d0a1134489814b0df613ec0a2415f86f20074034815d00ce12f40ca85cb029a006c3278192829b0c5c2198646828b051449a409b9bce018408d81b1081207440a687c7122e026c26c893503c2077c2ac89a912861b7411f815f0b4105760ae825c832b12d4188414584de24ca00ec061061601840ca879300b200743a84129880618244c0401d836200740948015028906560308f39023600740d8825100b20c2c0ca87190232075414f4145833e0a9c16a8144853f0fec29f8cf685370f1c0ea820d19e215f40e58c72852b02c403381cb080d0a1e41f87590f01095e12b85f10be6254a12bc9830bf2255a00bce2503b9002e12b800b18ce30cc14d8c65002e0a52005cf5b188e0a1c5ab8c33002a28bc5d980c503ae002c3d24289889a0a2200bc29b002e095e1438b56802f30cc12b8bb3002e033414f401798ca095c5d9834f18ce13f400a810d002e1f6a14fc34318bd095e6328089018a095c633834100b2005c62f80e7087d095e27e8449018a008c044801500b2005c1198c590656039c3ed401789e60a1c5ab825718ce30cc00a80171766008c062829b18ca146c224811f18a60cac1198c5885130a247c8429b83ae311a0e9c45103a5005e1a6825718ce005c62c84a3186600541438b5709e6314c0138a6c852b047c629401784ae005c198851a802f0cdc00b4257986600541438b5700c2095c3dd8c5e84af095c1a48bb284af0a1c5ab806104ad0a1e0ea8c46850b0cb41744257986600542d94247818e25d211dc45b00ae11fc18c83d9062e3d942c58269088a14c429988c909de0e7a117c68d134e1a3a08fc027023d08ae6f489f6827311543fa8139093d034e2f085cd0bb2) (q (ReplayFast.packedGroup 6 0x240444782a911b5021605b809d002a033413f81bd110e062404b88fb0f56206446b854905523c5c341866f010a08fc2538260810b230413a86230aa6021204bc015019a03544358097046e203a06ac0cd002a237440f87f901dd033613b8502816f027400a80b704fa09dc02181f8808b23dc02288fc816f0f4404ec09d007a1c4c0da8507016d027604e80cd0f8a0d1c37a409d81aa033404e817b007a1c4c79c8015071220bc08640d5819a02740bd8f39007a1c4c07384e7002a00d406a810d81d2081a04ec03d0e2600541bc80e709ce0de4030875110ea027406a40cd819a07540ec8033002a216c08640cd807a1c4c0ea81d900b23ce40e0865d0a0e00541bc80e1021a033449f8131025623542fb81f6819b000c0f583f9019903ee00388768023376407c400783aa09dc13e80f9000e117c6ec81b301ce1dc42cf801100260de46dd8165123e03ec0fc416583aa03e46ec80e70712167c13e806105be064471f414d9066251c11b89448297029c1c5414791a639e2003c00700c202b2040c98b1306227c35189868077020469183bd007502060a58c290102347c0a38b6f19ea075c0e48d2103ca31ea0a5c3270077051c01d4081828e0ecc01dc03b0296348201dc03b18522dbc67a80810782348a040cc291a1a15c43478dd5076e347c2b983c9029900ee087803b010233d201dcb6f19ea34342b886970c3600ec1da8d1f0392272463d403b8076348a0a6c1c918f502066148b6f010205340a181651a3d05366868b6f03923d1463d403b8ae21a5c30d868d0d6a372c01382eb047e07240c58c7b1a3a06ac0a6803f140a03cc2d283ed07ae180403180a3033a00ea0c5c6030392098c4fb8c7a82cb0ed4691414d883615c20a5c1d719e9051e0ea8cf4823f0cbc1ba41198fbe1e543ec87cb0fba152412f410988aa0322076c7f903b50336440859a80fb01f45c183730c8d01f612483df01da35845f280c7019a01f46b640ed81da0d146b740ed80b2070c1ae8d51019a35b40e680ed1911033606683790212120c67b86a1007a0054473888f040d03366b080cd19ed042667b81091ac20336066801503620462084c05919ee00541a08d5106922f940e182888003115c000854d090903ae21d84350191013e02780ea819307ec24f40af8212078a02fc1fb09ca1f942fd83451cdd01060208c3f00be0cfc61c405f80be31140208345187d017e0208c3f00be0d1c5d6405f984202bc6218041187e00541968c3d0946017a057c1d9169e07346108c0f018a03b202fc02b09fa29b2020c0411872017c1a68bac80bf010461c837900be0534610405f80be07645a7405f808230e4057833500be310c1bc8089031e30840638c450a020de40a287da815f30f4610801500e6090430f842f00be310c06381cd181e00fc42c405f808230e41bc848302963082020c04100be310c2828c2080bf017c6228f5b0316017c6228ec7169e2eb4063837900fb063c3d2405f80821404610404180be2d3c0208c4505f607640e5807d1885017e0208c451842033408f80ed0346310a020c0411eb62eb2020c0c9169e031c0c98c43005630840208c3b015e306402f8c45028e03b41aa836d181d02be057820f034501060c98c4318420104622816500be30620b2c0c9169e30840c98c4302ca068e0e68c0e80bf07ec2ed404181922d3c0208015018e00ac2288e1f035e017c0b1868d0d22109434c8e271e9e170426440c98056022417d83791d8e311461080150192074c60c814706aa0c320c9c1a31d8e064c62241a3969e031c61080150511064e0c98b4f023e30820c9c7cd09761a3c358848303ce0de4610851b032501f661c84fb181e11a403e8517175901f66078469187213ec6108735109e1bac106820f1c4e3064148807d0941062e00a8c20829b052c5a78c43187e14140a6818b0a36068c19b81931759068e6228449187e141400a8c3d0d7a1bcc6ea88070396303a0c9c0c90fb5062e6218c3f0a0a00541a78bad019206c43ed414d9886018408c8c3e8297310c61f814b0a3604620a5cc43187e03342828015069e0cd45d68c3d00e6090430f86650472052c11e4149802a204207ec0fd169905160fd851a826b04247224107850a0e3a042c1a30e2d01562a7825280a714fc2568995046900be29f83eb03f60154219845f08ba07447a3851b002a0de41c381350722014c01782a5020e02147458037022e08a2083c05508660fac0fd845d1e8e14fc28d8387076204d2029c05508660fac0fd845d1e8e14fc28d8387026a05340e8801506ba117c27980b5111e051425683e307ce014c083414588ba07ec28d838708be10dc2798e41105e13e413b824f020f0ec4102838d03be071a02ac53f07d607ec0c581490fde146c1c381070bfe085c02a8252820f062c0fd81490a360e1c4178017020e051200bc1fb00c209e400b4107829200bc0fd851b06f20e440e88015020d05261ae853f07d6018425d81d1032600bc0a487f704ae082c01b808f0389064e26783950bfe064c1f2817b0dd22a7412583c4832717fc0fd83a1068a21fa0c5c53f07d607ec256818b039209fc2ff8193099e0e540fa83a10749064e7a3871f04a5062e1f581fb06ba14fc0c583c703a200540ae418b80c23824018818b1e8e064a0b7c16f0f4103f607e80cd09250a6e40888e9117e) (ReplayFast.packedGroup 6 0x5401e816711ce204477580370966397c45f804311ca02dc01c85f50bfa21ac17c83eb02be0352033c0e70007019c08680670ff2019c076800300ce0b041ae80bb03ae0724276406781f6019c003800303ba12f42e581a9068e16ac3b881851e720d74417823500d201f445c815c80d30a641bc8015013200541a3800700ce000c0ee81b500d23ce41bc8061034220b447280d711d101a60a484bd0bca06a400180e30142167c1bc80611082208c10c821280cf3ce422c8003000e04c406485cb08e638f42d5823500b31b6c03e4039836a00540b381bd0535007613e82770911000e00183eb0d5a076400e800300ee074200ec0f90b35000e35680f9003a1ab40ec859b076e007419680e101b23ce435681d90ac60164065800301ba00e4248822b03061c8202cc6ad0582037a00fc2251305007600e8389000601a406e80e106f20164030801f002a0274473811b102223a445988e511be0b8c098809b103a195c14c85cb0b9222fc36586770d563afc18e803904e2021c466823f0436053c79f40398006037406c80e1057201e4248401f803a000c00f809107121ab41bc81d900c2019c17283fb00722464420896d1302195c33a86cb012624da01cc01d0006037404a803911c902561c4801d0006007c04886ad03b2019c17283fb06f201dc40888b311be069c33a86cb117e024e6f383cb0ca501de00e800301ba00e2033c06111d2261c421896f130606544c5401f81ba000c00e8379007207ba00ec6ad01f1000e1ae8003003a0754677401d800607640198061002a0274473801d073202a40e8401d83b20fac001803300c200746a981a11aa9000e05281d901c2036403480670d5a00cc22580bb0056000c00a809d012638cc34b8625012a01b400f81ed03e2032c15c82930436256c03b83fa8127000c05281d901c2036403480670d5a00cc2258015005602ec71986970c4a02540368105003d000e052802b03b21ab4196803308960de405d8e330d1a1a5c6f08625000602b46938d2d1a3601cc4ff8a0901260754172859b0326135c26087e1133502b6052800300560e24356806703b207540e582e500961dba001c0e101b201a41c480030a720822001c6ad07520edc001813713ae067479c82c108ed000e07080d900d2019c35683b7000602b400382e304620d9a056c27f01d9000e79c83f90006007c06587f90582040a054cf39023502960ea80dd179a076406e803300c207545f381a117d101fe03f886c81030d5409540458b4617b40cf8155055e062c4588a83022a05a201bc1c11dd5004e1a2801303f6018427984bb06ba020402282c10ff2029413d817319fe34145e7802b023223b401b40a5814a17ec13f40a583f613cc054826b007a33fc6828bcf00561484476846718ea3d8c68040458026018425d827d04ee17fc08580a509c600ec786842304aa01142a482b30bce00bc2ac83eb02b502060b78012806f31d40e78222802702b400982c106ba07540eb8033068a004c1e8803b00861fdc6848cff1a0a2dac2298571045e072463a401380260b7c01980810faa09f401b83fb068a02fc06dc1af0e1102fe1ec81908027176c019827d04ee07541a2845d03663d6c00982f1038a093c0f0822281030d14019814d007500de13e803680af11c41ff404588f224d2017c05704fa0d1401b825d007600dc02b800703aa3d6c0e2802f07e900de02b80ad068a2a7402b8045002a00ec00381d51eb600dc07e81c4806f0a1c00a81c50102045c0778037128101160038043007609dc02240579d8e015a04cc8e511d6204442588e280af015c2ff80bf08ba1fd4269810901320d141a880e7036206ec0a380b902cd02fe2fe80578dd205f425e845d00ae02fc06d84ab099e07cc19788a502d9015e374817d097a11740e1843b088212ac26780eb03e606ec495832f03ba015c18c83dd0855070e1a2845d09a609740178cf6837712bc25584cf01d6378c04c814681b71ba40be84bd08ba02fc21d8441095e12ac267892b1bc6059c09540bf831e036c05f418f8bfa063a05fc5fd017d06c62cd803b05ca3c4a0a3c12b0faa005424088e881b7115c0fd81470b02162406d4115822a1c8c119418b83161902062c70d018a099a04dc0fb0ada01844c4809b053226142bb88a081df26141f981c30fbe06c40dd898507e603ba0e1c98507e6070c475801501dd070e4c283f3038e26240e1807c838f26141f981c703a609dc03e41d38ada0e2a0e3c37906fa042c2718970838726142b6838104ee0e2a0ddc01511d506c6003807c835f10d422084af06dd068e2fe8838834313f4194419d84f60fea0c9c0610fa1037e06f857e8323117406d418f902616720c5c63b1d2105d6385865b04210116042804482e700f43f3809682df3d6c0fd83470a3502ce1bc80b281ff009c476401b803603fa055c11b015505962268a62829b02dc0b3414b863e18b40ba898f0d9904c600384bc82570e3c3ea803a820305cc080814b0299043604e811a808b04ac00a8045021a22d2095c015092d043600a816f045a202c36188ac81df26140dd895881ab047472282270b31033667987bd195900e61a28038812f00542e14085812e0054042809d1202068425d801511f21ebc0d28e9311e9025e00a808511f202dc0fd803d111e236c04b81d106c9025e00a81fb007a))) (q (ReplayFast.packedGroup 6 0x5c7ad8e4b0035012e0018013006a20bc1a2845d008f00ac2698659008d000e0158003002a00cc1a280da800700ac01488e7097600dc00288e50066069400187bf09b222ca022c037006500d600b81dc800713bc05c800280430bfc0108d2708ca31fa010c02108c611a45ac81431819000e00180348087000c1434033800604aa018c003020d00a60018042803f000c2e2401b80060712008c0030fbd00163d2800380060014073801106ba00cc02c8061003607340488037000a31cc67d818d16d1006e027801b00c2239c43b805900ce00140498ced056e0ab444a401b80b2018403383a6802f00140ea8017006e04ac1aa803100d601340ec81cb19f231cc678830f0d321a341ae849d19dd001e0078006803313ec003400f83f601a41bc800f006e0dfc44d800f008a0b4c12b80610fb20944472400f801e01140fd806912a60de44ac87f912ae23c40b8400f808a07ec034837900360e2c00f8061038a00ac44784e3016a13cc01b800f03aa072400c8ebb03f200b41ae80290106012c63b8bd116da01ec046808f06c60564361889a809700ac279803703be05946418bb7009608042c68c68805300dc5ea8c811a222dcc03d808f1e8a152406b889a8033007c00d800f008a07ec034802b111e138c7a387ef02f205ec16e82930c062bfc190806500321b6a007c1fb00561fbc2ff80b50802005c0bc81dd0302003c2c681b3030e0a5a00dc01f03f617fc015888f09c2138c7a380b5008a13cc01b827704e6006c43884010e82014c723817b06ba00b4014401f83f600ac44784e109c601a41bc8f470bfe02d40228037003e015413b81330e6210043a083fb02f60b94190817e80ab01140fd806906f20402022c06d005610442fd81fb006e22bc022805504f6017c1bf8935107e049c0554055805607ec2f181fb0bf600ac2a68054808b07ec2fd88af00da018421e895300da07ec2fd88af129a2244030806d0f96069402284dd014625643ae875b006e104c3168f090296029c03986cb0d9a1b440458de71aae189c5938db5095205d43fc8112808b13cc003802b082207ec0348379122e011448a406d83f600ac13e888f03fa197c26f8880808b001c030802b08221ed40d285fb03f621e4022890b0606101413e8299123a15047a3859d0b460fac7784045800e00ac20882431165001e4c48841000e01144aa400792fa001c0aa889c800f01b403b800701f60a640434007800e20340c94077810a01b64be889d02aa01b44c087db034a26242f587670ed201dc3ea88e7025e0adc0b587f309ea234431b863d0c7e130c25f83eb0d7e189c7488283063a0e4429286a51232028c0cb80cf024203d41e6807f027e0e744bb86b90c160dc448683e5025a10c418389870aa606dc26d857308d901fe092884080db26043ed81a512fa26241bc8eab0d9a22746ab815502d6239a022c045033e17b401b82d3082a0b64343889d0c2a18b44c0404586f2067c2f6803705a6105416c86870cfa185444e806d0112011404787db000a03944c0876b0336261c1f583ef12ee2434122897c80db00dc08840459302067c2f6803705a6105416c86810dca1a1c44e897d0c2a066c31f819f058605541928045027a03040bb40358056047a016c04f001605bc14c88a111d626243ef8e8f1309002e0278ec91c7a020401b82c104ee10dc2e28dd9001634bc617825919ce080c127400b81020b0413b8095006e07240ea8e3d086e3d6c7648dd906ba112c02785c5006a025c04f820300fe0afc036824f0502002c0168c2504b23382016c2eb05fa1a343538de109a200b42938259181a305c23482c4805b2d9c6718cab18e225d407f8e1108163bd2005c00b1a2a2ddc65c8c8502c200b436c82eb007e06b43db409781020b0413b80371c7a10dc7ad8dd9009e17140b7820310d6093c27484c111390256027874e81033b247ad816f01020054473834710b5020602785c500820d747ad816f006a33ec677802d1be201fc70f868d1bc20204066409380ce024467c8cfb04d22da2048cd55016233ba027c04f0581019e00a8dbd11cd013e0198005000606a40278066810f260444e88d11311021600180050e59019e033800583aa0164043800503b2021400184bd0b9a1e5c1ae803703960cf46778cf918e633ec27d81de810f00dc0764085835202ca02cc00300ed012601b8d04802f021400b402980521b6c68b8d0f0a46349a00bc06103f600ac7a38e090062072c00b826500d6012402c4085805607ec35685e280d300ac28d405f86f20514015c16f06ba07ec034803709e6004c5e68cef0056017a03cc34500ef00dc01d406983f601a4009882f042901a603b81cb00d101de00981fb03ba11747598387002601dc76d81fb09c61f9403c8e1b064200dc23b40799ec60ce4352407782de117476d847f036a07ec271806100260a6426783871d4e06fc3f283130a5d01a600981fb0429017e6788cf90a4633ba01cc123024a183201bc037021a00544358037002a204400388e5101a23a411b88ea806f00e401b83d0807300dc08d805f012d00de01b809706060a642ff81fb002a05cc16383790976026201bc037002a239201bc039006e1f5400a8167102223a4042835f043900e6370817d02f600dc3ea8015007a059c473881110d60d7c11085f5117e20bc07482f8806f) (q (ReplayFast.packedGroup 5 0xa6014801e80730d7c00f40358442007a019c1e9003d00c610f801e805f13bc00f402d804a07e200ac8bf002a049c408401183a20042013c381083a1854005401f801a22ca00cc07d076e010200ac00f11aa0eb44084011804a07ba005c22d09b21984382870b00161422006c003002a003400884c1000d00464c28011114100062cc859d0a9a153c00082e08027397c0114011800e004447582b11d1d002e24181b5006900260ee803b0026003400c800906ba3442004c013001a0fac01d84510012002c0e480308017376400f8d2f185e096c0168048801300ec009800d09f607240048dd9003e002c5ac853d1699002e01380ff0252321400585b518e9002601d84fb08a200cc2b8802701fe1a5c3478129176e18946ea80c7091a3e440b1800905e600ba019cb5911de2d02018cb7317aa091c640400f801e239a014c00f0061009600780288033003c00c4023801e00ca006c00d002e2dd2006c00d007e011c01c400d804600340128d2d1a6215cc67d8d290772072401cc0251906003400f8bd71a5a344c041803912e9008e67d835d1a26003400f8bd70046009469681c90a8a320a01fc3c3001900960eb8cfa801b33ec00681d71a590036022835d0106005c68982eb19f630c45ba80251ce61a346e5804b0392320c0d5803f0a8a27dc50280391e8a098c10680a317ae0504021800d04da180403a8cb6809730c402582591a61012e2a0835d0106005c6898c311ce61a5c30d868d1b9601141758b75004a2a540238c83035600fc2a280ff13ee281401c857500c617bc1318559041a028c5eb813b0282010c2bc800d0c021c5465b807502ed011e0e48cfa808b33ec0e4835d0106005c6898b7512ea320a021c0f301e233a43018d24807311a405e80c3018e008c01f81ab152a020c68982eb0ede1c0c47683fd0bde1a346e589f70372049c77d86ff0e0a19cc0bb89a901ee01ba015c4950abe167200dc4d901460b240d287ad00361aec1fb85a900561b2c36b805b00ba379c71a870b094a01c401c8157008626c201cc28f051627dc01c86548087028c0a9815102e900be011834a80570e0414a80d080370e042dd841c800700ac3fa801b027209340178033000601e41bc8455008e062408480d300a22434021801307620764724402f8056006c31484b1027200bc4d28e5f0089006e01582f10fea004c001801b009600d44178edb009a068c4d280b904dd0136417802b08b608ec363802f1cbe2692025c017003600ac025845b0cb206640ff80330d8e397c001801303ba0ebc215404b802e004c00d859b0006160c0ee401b8006012c01587f505420dac00980370076) (ReplayFast.packedGroup 4 0x34002800d0002207c0038009001a002c1c08001003a00340058003001e00040088900801f001c0068009000217f413e86e102fa002c1c080130056005401e822d006200e406a881f001a21ac0af8007001a003a00ac00d0002207c004827d002a004e0038009001a002c1c085f504fa21ac00083eb004e00e440f8007001a0fac007c5f505f2232a005c00d11f60006004800d001e0034001800103a201f2000c009000e003400185e90bfa253c370886b057e05f409a8001070218b430a800b002600f4018811d0066157424d8361031d004e00180170026003440840018012003400186e102fa21ac2fe8819022e006c000815f0031006e003800d1032000c1168015802e004e72488a3121d000e00680090006003e13b827d0059000e0068009001e00e40168009000e0edc00780150702005c001894f0dc20afc040817d002600f40578035018a160c01440138012253c15f8009129e0edc0118013005e0e4c14681ff06cd00560068819094e0102007c3eb000e0034116800e80230fcc03e400f801e0094472874b0e9a006c4084009806e03b40eb800d002203b41ae8009002e003440881c90ada09ec00f810f1d6e00543fc82c100ad007e1ae801703920082004c0ed002e0724004837907d6003410340018002007a009c013003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23363 : (runProg 6 (evenMask 217) (s23363,get4 s23363 0) p23363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h36 h76 h82 h84 h86 h88 h90 h100 h102 h106 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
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
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s23363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4910 u76 76) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1086,Z6080,Z1086,Z1086⟩,⟨(R Z2317 u46 46),Z7020,(R Z2317 u46 46),(R Z2317 u46 46)⟩,Z3317⟩,⟨⟨(R u65 Z232 65),(R (R Z5101 u78 78) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,(R Z6364 u88 88),Z1447,Z1447⟩,⟨Z2645,(R Z7317 u88 88),Z2645,Z2645⟩,Z3615⟩,⟨⟨(R u65 Z441 65),(R (R Z5417 u86 86) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6576,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2875,(R Z7513 u88 88),Z2875,Z2875⟩,Z3829⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2050,(R Z6822 u28 28),Z2050,Z2050⟩,⟨Z3099,Z7710,Z3099,Z3099⟩,(R (R (R Z4741 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4955 u76 76),Z35,Z35⟩,⟨(R Z1180 u88 88),Z6136,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2510 49),(R (R Z7083 u28 28) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3375⟩,⟨⟨Z300,(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),Z300,Z300⟩,⟨Z1508,Z6408,Z1508,Z1508⟩,⟨Z2700,Z7382,Z2700,Z2700⟩,Z3649⟩,⟨⟨Z512,(R Z5487 u126 126),Z512,Z512⟩,⟨Z1886,Z6636,Z1886,Z1886⟩,⟨(R Z2911 u88 88),(R Z7549 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3874⟩,⟨⟨(R u15 Z765 15),Z5882,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2112 106),Z6876,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3124,Z7768,Z3124,Z3124⟩,(R Z4786 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1236 26),Z6256,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2534 113),(R Z7113 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨Z357,(R Z5344 u86 86),Z357,Z357⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),(R Z6468 u28 28),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u126 126)⟩,⟨Z2768,(R Z7433 u28 28),Z2768,Z2768⟩,Z3735⟩,⟨⟨Z576,(R (R Z5653 u36 36) u100 100),Z576,Z576⟩,⟨(R u102 Z1962 102),(R Z6717 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2965,Z7631,Z2965,Z2965⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u84 Z950 84),Z5990,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6932 u88 88),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,(R u63 Z3234 63),Z4827⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5055 u76 76) u126 126),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u26 Z1311 26) u28 28),Z6314,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7164,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3542⟩,⟨⟨Z397,(R (R (R Z5376 u36 36) u86 86) u100 100),Z397,Z397⟩,⟨Z1648,Z6532,Z1648,Z1648⟩,⟨(R u127 Z2837 127),(R Z7491 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩,⟨⟨Z682,(R Z5748 u112 112),Z682,Z682⟩,⟨Z1990,Z6782,Z1990,Z1990⟩,⟨(R u127 Z3050 127),(R Z7668 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4540 u112 112)⟩,⟨⟨Z1025,Z6042,Z1025,Z1025⟩,⟨Z2236,(R Z6973 u28 28),Z2236,Z2236⟩,(R u127 Z3261 127),Z4880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,Z6094,Z1096,Z1096⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7035,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3322⟩,⟨⟨Z247,(R (R Z5126 u78 78) u126 126),Z247,Z247⟩,⟨Z1480,(R Z6374 u88 88),Z1480,Z1480⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7338 u28 28),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3619⟩,⟨⟨(R u65 Z450 65),(R Z5442 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1782,Z6592,Z1782,Z1782⟩,⟨Z2884,(R Z7521 u88 88),Z2884,Z2884⟩,Z3848⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5787 u36 36) u100 100) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z2060 102),Z6832,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3108,Z7724,Z3108,Z3108⟩,(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4962 u76 76) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1190,Z6152,Z1190,Z1190⟩,⟨(R u49 Z2518 49),(R Z7088 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3397⟩,⟨⟨(R u15 Z318 15),(R (R Z5191 u78 78) u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1513 26),Z6428,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2719 49),Z7397,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩,⟨⟨(R u15 Z519 15),(R (R Z5505 u112 112) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1923 u109 109),Z6648,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u49 Z2926 49),(R Z7559 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3878⟩,⟨⟨(R u79 Z792 79),Z5942,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6885,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u63 Z3140 63),Z7830,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4793 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5032 u76 76) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1280,Z6272,Z1280,Z1280⟩,⟨(R u49 Z2542 49),Z7118,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3464⟩,⟨⟨Z369,(R Z5350 u86 86),Z369,Z369⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6482 u28 28),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2777 u38 38),Z7441,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3756⟩,⟨⟨(R Z589 u28 28),(R Z5700 u109 109),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u102 Z1966 102),Z6728,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u26 Z2978 26),(R Z7638 u28 28),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4132 u78 78)⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z5998,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2191,Z6943,Z2191,Z2191⟩,(R u127 Z3248 127),Z4846⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5077 u78 78) u86 86),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1369,Z6328,Z1369,Z1369⟩,⟨(R u49 Z2598 49),(R Z7293 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3550⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1657 u88 88),Z6540,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2847 127),(R Z7499 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3794⟩,⟨⟨(R Z694 u46 46),(R (R (R Z5763 u36 36) u100 100) u109 109),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z2009,(R (R Z6794 u28 28) u88 88),Z2009,Z2009⟩,⟨(R u127 Z3063 127),(R Z7673 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4579 u36 36) u100 100)⟩,⟨⟨Z1064,Z6052,Z1064,Z1064⟩,⟨Z2241,(R Z6980 u28 28),Z2241,Z2241⟩,(R u63 Z3266 63),(R (R Z4894 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1153,Z6108,Z1153,Z1153⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7057,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3328⟩,⟨⟨Z268,(R (R (R Z5138 u36 36) u78 78) u100 100),Z268,Z268⟩,⟨Z1495,(R Z6390 u88 88),Z1495,Z1495⟩,⟨Z2678,Z7346,Z2678,Z2678⟩,Z3635⟩,⟨⟨(R u26 Z462 26),Z5461,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R Z1789 u36 36),Z6602,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2897,(R Z7528 u88 88),Z2897,Z2897⟩,Z3860⟩,⟨⟨(R u79 Z757 79),Z5835,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,Z6846,Z2083,Z2083⟩,⟨Z3112,Z7732,Z3112,Z3112⟩,(R (R Z4752 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4987 u76 76) u112 112),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1197,Z6168,Z1197,Z1197⟩,⟨(R u49 Z2524 49),(R Z7093 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩,⟨⟨(R u79 Z334 79),(R Z5316 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1517 26),Z6446,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2733 113),(R Z7401 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3690⟩,⟨⟨(R u79 Z551 79),(R (R Z5598 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1954 102),Z6680,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2943 113),(R Z7566 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3882⟩,⟨⟨(R u84 (R u82 Z906 82) 84),Z5968,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6898,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R (R Z3175 u109 109) u126 126),Z7847,(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩,(R (R Z4798 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5047 u76 76) u109 109) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6290,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2547 49),Z7135,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3500⟩,⟨⟨Z377,(R Z5360 u86 86),Z377,Z377⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6492 u28 28),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2791 102),Z7472,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3761⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5712 u36 36) u100 100) u109 109),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6737,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z7647 u28 28),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,(R Z4292 u86 86)⟩,⟨⟨(R u84 Z1005 84),Z6012,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2203,(R Z6949 u88 88),Z2203,Z2203⟩,(R u127 Z3252 127),Z4856⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5085 u78 78) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1390,Z6342,Z1390,Z1390⟩,⟨(R u113 Z2622 113),(R Z7307 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩,⟨⟨(R u1 Z414 1),(R (R Z5404 u86 86) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6552,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2855,(R (R Z7503 u28 28) u88 88),Z2855,Z2855⟩,Z3810⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5767 u36 36) u100 100) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2025,(R Z6801 u88 88),Z2025,Z2025⟩,⟨Z3082,(R Z7681 u28 28),Z3082,Z3082⟩,Z4685⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6060,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2252,Z6985,Z2252,Z2252⟩,(R u63 Z3270 63),(R Z4899 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1171,Z6120,Z1171,Z1171⟩,⟨(R Z2477 u46 46),(R Z7070 u28 28),(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3357⟩,⟨⟨(R Z273 u38 38),(R (R (R Z5151 u36 36) u78 78) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1500,(R Z6396 u88 88),Z1500,Z1500⟩,⟨(R u84 Z2686 84),Z7352,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3642⟩,⟨⟨(R u26 Z473 26),(R (R Z5470 u36 36) u100 100),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1815 u100 100),Z6620,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2907 u88 88),(R Z7541 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3866⟩,⟨⟨(R u15 Z761 15),(R (R Z5870 u112 112) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2104 u42 42),Z6864,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3120,Z7760,Z3120,Z3120⟩,(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1205 u20 20),Z6244,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u113 Z2528 113),(R Z7108 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨(R u79 Z346 79),(R Z5325 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R Z6456 u28 28),(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2745 113),(R Z7410 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3706⟩,⟨⟨(R Z562 u76 76),(R (R Z5615 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6704,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u113 Z2955 113),(R Z7577 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3985 u86 86)⟩,⟨⟨(R Z940 u20 20),Z5980,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2177 106),(R Z6920 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3200 u46 46),(R Z4809 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5051 u76 76) u112 112),Z141,Z141⟩,⟨(R u26 Z1298 26),Z6306,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7151,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3517⟩,⟨⟨Z386,(R Z5370 u86 86),Z386,Z386⟩,⟨Z1630,Z6504,Z1630,Z1630⟩,⟨(R u63 Z2815 63),Z7486,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5716 u36 36) u100 100) u126 126),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1980,(R Z6765 u88 88),Z1980,Z1980⟩,⟨(R u63 Z3025 63),(R Z7658 u28 28),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4364⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),Z6024,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2223,Z6969,Z2223,Z2223⟩,(R u127 Z3257 127),(R (R (R Z4864 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5092 u36 36) u78 78) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1427,(R (R Z6354 u28 28) u88 88),Z1427,Z1427⟩,⟨(R u113 Z2633 113),(R Z7311 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩,⟨⟨(R u1 Z426 1),(R (R Z5413 u86 86) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6564,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2870,(R (R Z7509 u28 28) u88 88),Z2870,Z2870⟩,Z3817⟩,⟨⟨(R u79 Z742 79),(R (R Z5777 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2030,Z6815,Z2030,Z2030⟩,⟨(R Z3094 u28 28),Z7690,(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R Z4736 u76 76)⟩,⟨⟨Z1079,Z6068,Z1079,Z1079⟩,⟨(R u106 Z2271 106),Z6998,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u63 Z3274 63),(R Z4903 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1090,Z6084,Z1090,Z1090⟩,⟨(R Z2318 u46 46),Z7021,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3318⟩,⟨⟨(R u65 Z237 65),(R Z5115 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1470,(R Z6366 u88 88),Z1470,Z1470⟩,⟨Z2647,(R Z7318 u88 88),Z2647,Z2647⟩,Z3616⟩,⟨⟨(R u65 Z446 65),Z5432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6580,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2877,(R Z7515 u88 88),Z2877,Z2877⟩,Z3830⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6824 u28 28),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3100,Z7713,Z3100,Z3100⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,Z6140,Z1184,Z1184⟩,⟨(R u49 Z2512 49),(R Z7084 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3378⟩,⟨⟨(R u15 Z308 15),(R (R Z5187 u78 78) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,Z6410,Z1510,Z1510⟩,⟨(R u49 Z2706 49),Z7390,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3651⟩,⟨⟨(R u15 Z513 15),Z5496,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1893 u38 38),Z6642,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R Z7551 u88 88),Z2912,Z2912⟩,Z3875⟩,⟨⟨(R u15 Z766 15),Z5890,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2113 106),Z6881,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3127 63),Z7796,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1248,Z6260,Z1248,Z1248⟩,⟨(R u113 Z2537 113),(R Z7115 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3460⟩,⟨⟨Z364,(R Z5346 u86 86),Z364,Z364⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6472 u28 28),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2771,Z7434,Z2771,Z2771⟩,Z3737⟩,⟨⟨Z580,(R (R (R Z5668 u36 36) u100 100) u112 112),Z580,Z580⟩,⟨(R u102 Z1963 102),(R Z6719 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2966,Z7632,Z2966,Z2966⟩,(R Z4116 u76 76)⟩,⟨⟨(R u84 Z951 84),Z5992,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 Z2182 106),(R Z6934 u28 28),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3237 63),(R (R Z4828 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5056 u76 76) u126 126),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1341,Z6318,Z1341,Z1341⟩,⟨Z2594,Z7170,Z2594,Z2594⟩,Z3545⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5377 u36 36) u86 86) u100 100) u109 109),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1653 u88 88),Z6534,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2840 127),(R Z7493 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩,⟨⟨Z688,(R (R Z5749 u112 112) u126 126),Z688,Z688⟩,⟨Z1993,Z6788,Z1993,Z1993⟩,⟨(R u127 Z3051 127),(R Z7670 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4565 u36 36) u100 100)⟩,⟨⟨Z1046,Z6044,Z1046,Z1046⟩,⟨Z2237,(R Z6975 u28 28),Z2237,Z2237⟩,(R u127 Z3263 127),Z4881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4937 u76 76) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1102 u18 18),Z6096,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7036,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨Z258,(R (R (R Z5128 u36 36) u78 78) u100 100),Z258,Z258⟩,⟨Z1481,(R Z6376 u88 88),Z1481,Z1481⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7341 u28 28),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3620⟩,⟨⟨(R u65 Z452 65),(R (R Z5454 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1783,Z6594,Z1783,Z1783⟩,⟨Z2886,(R Z7522 u88 88),Z2886,Z2886⟩,Z3854⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5788 u36 36) u100 100) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2066,Z6836,Z2066,Z2066⟩,⟨Z3109,Z7725,Z3109,Z3109⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4963 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1191,Z6160,Z1191,Z1191⟩,⟨(R u49 Z2519 49),(R Z7089 u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3417⟩,⟨⟨(R u15 Z320 15),(R (R Z5192 u78 78) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1514,Z6432,Z1514,Z1514⟩,⟨(R u113 Z2727 113),(R Z7398 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3680⟩,⟨⟨(R u15 Z531 15),Z5506,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1951 102),Z6656,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2929 49),(R Z7560 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5954,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2165 106),(R Z6887 u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3149,Z7831,Z3149,Z3149⟩,(R (R Z4795 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5034 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6276,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2543 49),Z7125,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨Z370,(R (R Z5351 u86 86) u126 126),Z370,Z370⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6484 u28 28),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2778 u38 38),Z7442,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3758⟩,⟨⟨(R Z590 u28 28),(R Z5707 u126 126),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6729,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R Z2986 u42 42),(R Z7640 u28 28),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R (R Z4273 u36 36) u86 86) u100 100)⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z6000,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2192,Z6944,Z2192,Z2192⟩,(R u127 Z3249 127),(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R (R Z5078 u36 36) u78 78) u86 86) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1382,Z6332,Z1382,Z1382⟩,⟨(R u49 Z2610 49),Z7296,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3551⟩,⟨⟨(R Z404 u88 88),(R (R (R (R Z5381 u36 36) u86 86) u100 100) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6542,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),(R Z7500 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3795⟩,⟨⟨(R Z695 u46 46),(R (R (R Z5764 u36 36) u100 100) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z2010,(R Z6795 u88 88),Z2010,Z2010⟩,⟨Z3068,(R Z7675 u28 28),Z3068,Z3068⟩,(R (R Z4580 u36 36) u100 100)⟩,⟨⟨Z1065,(R Z6054 u28 28),Z1065,Z1065⟩,⟨Z2242,(R Z6981 u28 28),Z2242,Z2242⟩,(R u63 Z3267 63),(R Z4895 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4944 u76 76) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,Z6112,Z1154,Z1154⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7065,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3351⟩,⟨⟨(R Z269 u38 38),(R (R Z5144 u78 78) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1496,(R Z6392 u88 88),Z1496,Z1496⟩,⟨(R u84 Z2680 84),Z7348,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3637⟩,⟨⟨(R u26 Z465 26),Z5462,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1812 u100 100),Z6608,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2899,(R Z7529 u88 88),Z2899,Z2899⟩,Z3861⟩,⟨⟨Z758,(R (R Z5859 u112 112) u126 126),Z758,Z758⟩,⟨Z2095,Z6854,Z2095,Z2095⟩,⟨Z3114,Z7746,Z3114,Z3114⟩,(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,Z6236,Z1198,Z1198⟩,⟨(R u113 Z2525 113),(R Z7094 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1518 26),Z6448,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2739 113),(R Z7406 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3691⟩,⟨⟨(R u79 Z555 79),(R (R Z5609 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6684,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u113 Z2947 113),(R Z7567 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5970,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6900,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3188,Z7852,Z3188,Z3188⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5048 u76 76) u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1287 u81 81),Z6292,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2549 49),Z7136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3501⟩,⟨⟨Z378,(R (R Z5362 u86 86) u126 126),Z378,Z378⟩,⟨Z1606,Z6494,Z1606,Z1606⟩,⟨(R (R Z2801 u86 86) u126 126),Z7473,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3762⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1973 102),Z6745,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z3018,(R Z7649 u28 28),Z3018,Z3018⟩,(R (R Z4300 u86 86) u112 112)⟩,⟨⟨(R u84 Z1006 84),Z6018,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2204,(R Z6954 u88 88),Z2204,Z2204⟩,(R u127 Z3253 127),Z4857⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5086 u78 78) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1392,Z6344,Z1392,Z1392⟩,⟨(R u113 Z2623 113),(R (R Z7308 u28 28) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩,⟨⟨(R u1 Z415 1),(R Z5406 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2859,(R (R Z7504 u28 28) u88 88),Z2859,Z2859⟩,Z3811⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5774 u36 36) u100 100) u109 109),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2027,(R Z6803 u88 88),Z2027,Z2027⟩,⟨Z3085,(R Z7685 u28 28),Z3085,Z3085⟩,Z4721⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6062,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2261,Z6989,Z2261,Z2261⟩,(R u63 Z3271 63),(R (R Z4900 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4949 u76 76) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1176 u88 88),(R Z6124 u28 28),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2478 u46 46),Z7071,(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3359⟩,⟨⟨(R u102 Z277 102),(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1501 26),(R Z6400 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u84 Z2688 84),Z7360,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3644⟩,⟨⟨(R u26 Z476 26),(R (R Z5471 u36 36) u100 100),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1817,Z6622,Z1817,Z1817⟩,⟨(R Z2908 u88 88),(R Z7543 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3868⟩,⟨⟨(R u15 Z762 15),(R (R Z5871 u112 112) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2105 u42 42),Z6866,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3121,Z7761,Z3121,Z3121⟩,(R Z4766 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5015 u36 36) u76 76) u100 100),Z88,Z88⟩,⟨(R Z1207 u20 20),(R Z6248 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u113 Z2530 113),(R Z7109 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3454⟩,⟨⟨Z353,(R (R Z5326 u86 86) u126 126),Z353,Z353⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z6458 u28 28),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨Z2753,(R Z7423 u28 28),Z2753,Z2753⟩,Z3719⟩,⟨⟨Z567,(R (R (R Z5616 u36 36) u100 100) u126 126),Z567,Z567⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6708,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u113 Z2956 113),Z7596,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3987 u86 86)⟩,⟨⟨(R Z941 u20 20),(R Z5982 u28 28),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2178 106),Z6921,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3201 u46 46),Z4810⟩⟩,⟨⟨⟨Z146,(R (R Z5052 u76 76) u112 112),Z146,Z146⟩,⟨(R u26 Z1307 26),Z6308,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2572 113),Z7155,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3524⟩,⟨⟨Z390,(R Z5371 u86 86),Z390,Z390⟩,⟨(R Z1631 u28 28),Z6512,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u63 Z2824 63),Z7487,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3767⟩,⟨⟨(R u15 Z634 15),(R Z5739 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1983,Z6768,Z1983,Z1983⟩,⟨(R u63 Z3037 63),(R Z7662 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4513 u36 36) u100 100)⟩,⟨⟨(R u84 Z1016 84),Z6028,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2224,Z6970,Z2224,Z2224⟩,(R u127 Z3258 127),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5094 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1429 84),(R (R Z6356 u28 28) u88 88),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2634 113),(R Z7313 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3595⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5414 u86 86) u112 112) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,Z6568,Z1712,Z1712⟩,⟨Z2871,(R (R Z7510 u28 28) u88 88),Z2871,Z2871⟩,Z3823⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5779 u36 36) u100 100) u109 109) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2038,Z6816,Z2038,Z2038⟩,⟨(R Z3095 u28 28),Z7694,(R Z3095 u28 28),(R Z3095 u28 28)⟩,(R Z4738 u76 76)⟩,⟨⟨Z1080,Z6070,Z1080,Z1080⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6999,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,(R u127 Z3295 127),(R (R (R Z4905 u76 76) u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1091,Z6090,Z1091,Z1091⟩,⟨(R Z2319 u46 46),Z7029,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3319⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5117 u36 36) u78 78) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,(R Z6370 u88 88),Z1471,Z1471⟩,⟨Z2652,(R Z7319 u88 88),Z2652,Z2652⟩,Z3617⟩,⟨⟨(R u65 Z447 65),(R (R Z5433 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6584,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2878,(R Z7519 u88 88),Z2878,Z2878⟩,Z3831⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6827 u28 28),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3101,Z7715,Z3101,Z3101⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4958 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1185,Z6144,Z1185,Z1185⟩,⟨(R u49 Z2514 49),(R Z7085 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3380⟩,⟨⟨(R u15 Z309 15),(R (R Z5188 u78 78) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1511 26),Z6412,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2707 49),Z7395,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩,⟨⟨(R u15 Z517 15),(R Z5503 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1894 u38 38),Z6644,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),(R Z7555 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3876⟩,⟨⟨(R u15 Z767 15),Z5930,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2119 106),Z6882,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3128 63),Z7824,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4789 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1273,Z6264,Z1273,Z1273⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7116 u28 28),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3462⟩,⟨⟨Z365,(R (R Z5348 u86 86) u112 112),Z365,Z365⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6474 u28 28),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2774 u38 38),Z7435,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3739⟩,⟨⟨(R Z586 u28 28),(R (R Z5670 u36 36) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6720,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u26 Z2969 26),(R Z7633 u28 28),(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R (R Z4117 u76 76) u126 126)⟩,⟨⟨(R u84 Z952 84),Z5994,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z2186 106),Z6935,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u63 Z3238 63),(R Z4834 u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5073 u78 78) u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1364 u28 28),Z6322,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2596 49),Z7171,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3546⟩,⟨⟨Z401,(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),Z401,Z401⟩,⟨(R Z1654 u88 88),Z6536,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2841 127),(R Z7494 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3791⟩,⟨⟨Z692,(R Z5751 u126 126),Z692,Z692⟩,⟨Z2001,Z6791,Z2001,Z2001⟩,⟨(R u127 Z3056 127),(R Z7671 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4576 u36 36) u100 100) u112 112)⟩,⟨⟨Z1048,(R Z6046 u88 88),Z1048,Z1048⟩,⟨Z2238,(R Z6977 u28 28),Z2238,Z2238⟩,Z3264,(R Z4890 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4939 u76 76) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,Z6100,Z1129,Z1129⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7054 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨Z259,(R Z5136 u78 78),Z259,Z259⟩,⟨Z1482,(R Z6380 u88 88),Z1482,Z1482⟩,⟨(R (R Z2672 u20 20) u36 36),Z7343,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3632⟩,⟨⟨Z455,Z5458,Z455,Z455⟩,⟨(R Z1786 u36 36),Z6596,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2891,(R Z7524 u88 88),Z2891,Z2891⟩,Z3858⟩,⟨⟨(R u79 Z754 79),Z5826,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z2072 102),Z6837,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3110,Z7730,Z3110,Z3110⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4965 u76 76) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1192,Z6164,Z1192,Z1192⟩,⟨(R u49 Z2521 49),(R Z7090 u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3420⟩,⟨⟨(R u79 Z328 79),(R Z5314 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1515,Z6440,Z1515,Z1515⟩,⟨(R u113 Z2731 113),(R (R Z7399 u28 28) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3684⟩,⟨⟨Z536,(R Z5507 u126 126),Z536,Z536⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6664,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u49 Z2932 49),(R Z7564 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5956,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6889 u28 28),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u127 Z3163 127),Z7832,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4796 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5035 u76 76) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6284,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2544 49),Z7126,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨Z372,(R (R (R Z5353 u36 36) u86 86) u100 100),Z372,Z372⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6486 u28 28),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2779 u38 38),Z7448,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3759⟩,⟨⟨(R Z591 u28 28),(R (R Z5709 u36 36) u100 100),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z6734 u88 88),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u106 Z2994 106),(R Z7641 u28 28),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R (R (R Z4275 u36 36) u86 86) u100 100)⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z6002,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2193,(R (R Z6947 u28 28) u88 88),Z2193,Z2193⟩,(R u127 Z3250 127),Z4853⟩⟩,⟨⟨⟨Z194,(R (R Z5080 u78 78) u86 86),Z194,Z194⟩,⟨Z1388,Z6338,Z1388,Z1388⟩,⟨Z2619,Z7302,Z2619,Z2619⟩,Z3563⟩,⟨⟨(R Z405 u88 88),(R Z5395 u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6544,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),(R (R Z7501 u28 28) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩,⟨⟨(R Z697 u46 46),(R (R Z5765 u36 36) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z2013,(R Z6796 u88 88),Z2013,Z2013⟩,⟨Z3071,(R Z7679 u28 28),Z3071,Z3071⟩,(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6056 u28 28),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2248,Z6982,Z2248,Z2248⟩,(R u63 Z3268 63),(R Z4896 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4946 u76 76) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R Z6114 u88 88),Z1167,Z1167⟩,⟨Z2471,Z7066,Z2471,Z2471⟩,Z3352⟩,⟨⟨(R Z270 u38 38),(R Z5145 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1497,(R Z6393 u88 88),Z1497,Z1497⟩,⟨(R u84 Z2682 84),Z7350,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3639⟩,⟨⟨Z470,(R (R (R Z5468 u36 36) u100 100) u109 109),Z470,Z470⟩,⟨(R Z1813 u100 100),Z6612,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2902,(R Z7530 u88 88),Z2902,Z2902⟩,Z3863⟩,⟨⟨(R u15 Z759 15),(R (R Z5864 u109 109) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2096,Z6860,Z2096,Z2096⟩,⟨Z3118,Z7752,Z3118,Z3118⟩,(R (R (R Z4758 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1202,(R Z6240 u88 88),Z1202,Z1202⟩,⟨(R u113 Z2526 113),(R Z7095 u28 28),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨(R u79 Z340 79),(R (R Z5323 u86 86) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1519 26),(R Z6452 u28 28),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2743 113),(R Z7408 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3697⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1956 102),Z6688,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2952 113),(R Z7573 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩,⟨⟨Z917,(R Z5974 u88 88),Z917,Z917⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6917,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,Z3195,(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5049 u76 76) u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1294 26),(R Z6294 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2568 113),Z7144,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3505⟩,⟨⟨Z380,(R (R (R Z5363 u36 36) u86 86) u100 100),Z380,Z380⟩,⟨(R Z1627 u28 28),Z6496,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2806,Z7480,Z2806,Z2806⟩,Z3763⟩,⟨⟨(R u15 Z622 15),(R (R Z5714 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1977,Z6746,Z1977,Z1977⟩,⟨(R u63 Z3019 63),(R Z7650 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4309 u86 86) u126 126)⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),Z6020,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2212,(R Z6956 u88 88),Z2212,Z2212⟩,(R u127 Z3254 127),(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5087 u78 78) u86 86) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1393,Z6348,Z1393,Z1393⟩,⟨(R u113 Z2624 113),(R Z7309 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3578⟩,⟨⟨(R u1 Z421 1),(R (R Z5410 u86 86) u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6560,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2860,(R (R Z7505 u28 28) u88 88),Z2860,Z2860⟩,Z3813⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5775 u36 36) u100 100) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2028,(R Z6804 u88 88),Z2028,Z2028⟩,⟨Z3088,(R Z7686 u28 28),Z3088,Z3088⟩,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R Z1075 u81 81),Z6064,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6990,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u63 Z3272 63),Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4950 u76 76) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1177 u88 88),Z6128,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2479,Z7079,Z2479,Z2479⟩,Z3372⟩,⟨⟨(R u102 Z286 102),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1506 26),(R Z6402 u28 28),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u84 Z2691 84),Z7375,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3645⟩,⟨⟨(R Z481 u42 42),(R (R (R Z5472 u36 36) u100 100) u126 126),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1871,Z6628,Z1871,Z1871⟩,⟨(R Z2909 u88 88),(R Z7546 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3869⟩,⟨⟨(R u15 Z763 15),(R Z5872 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2107 u42 42),Z6867,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3122,Z7766,Z3122,Z3122⟩,(R (R Z4767 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5016 u36 36) u76 76) u100 100) u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1208 u20 20),Z6250,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u113 Z2531 113),(R Z7110 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3455⟩,⟨⟨Z354,(R Z5341 u86 86),Z354,Z354⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R Z6460 u28 28),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨Z2755,(R Z7429 u28 28),Z2755,Z2755⟩,Z3729⟩,⟨⟨Z569,(R Z5647 u112 112),Z569,Z569⟩,⟨(R u102 Z1960 102),Z6712,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2958 113),Z7624,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4036 u112 112)⟩,⟨⟨(R u84 Z948 84),(R Z5984 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6929,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,(R Z3203 u46 46),Z4811⟩⟩,⟨⟨⟨Z152,(R (R (R Z5053 u76 76) u112 112) u126 126),Z152,Z152⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),Z6310,(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7156,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3531⟩,⟨⟨Z392,(R (R Z5372 u86 86) u126 126),Z392,Z392⟩,⟨Z1644,Z6524,Z1644,Z1644⟩,⟨(R u63 Z2826 63),(R (R Z7489 u28 28) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3769⟩,⟨⟨(R u79 Z656 79),Z5740,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1984,Z6777,Z1984,Z1984⟩,⟨(R u127 Z3045 127),(R Z7664 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4515 u36 36) u100 100)⟩,⟨⟨(R (R u84 Z1021 84) u88 88),Z6032,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2229,(R Z6971 u28 28),Z2229,Z2229⟩,(R u127 Z3259 127),(R (R Z4866 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5098 u78 78) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1438 84),(R Z6360 u88 88),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2635 113),(R Z7314 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩,⟨⟨(R u65 Z437 65),(R Z5415 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6570,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2872,(R (R Z7511 u28 28) u88 88),Z2872,Z2872⟩,Z3826⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5780 u36 36) u100 100) u109 109),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2039,Z6817,Z2039,Z2039⟩,⟨(R Z3096 u28 28),Z7695,(R Z3096 u28 28),(R Z3096 u28 28)⟩,(R Z4739 u76 76)⟩,⟨⟨Z1084,Z6072,Z1084,Z1084⟩,⟨Z2313,Z7017,Z2313,Z2313⟩,(R u127 Z3297 127),(R (R Z4906 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4919 u76 76) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1092,Z6092,Z1092,Z1092⟩,⟨Z2401,Z7034,Z2401,Z2401⟩,Z3320⟩,⟨⟨Z244,(R Z5124 u78 78),Z244,Z244⟩,⟨Z1478,(R Z6372 u88 88),Z1478,Z1478⟩,⟨(R Z2668 u36 36),(R Z7332 u28 28),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3618⟩,⟨⟨(R u65 Z449 65),(R Z5439 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,Z6590,Z1765,Z1765⟩,⟨Z2883,(R Z7520 u88 88),Z2883,Z2883⟩,Z3847⟩,⟨⟨(R u79 Z750 79),(R (R Z5786 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z2059 102),Z6829,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3105,Z7716,Z3105,Z3105⟩,(R (R Z4746 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4961 u76 76) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1186,Z6148,Z1186,Z1186⟩,⟨(R u49 Z2515 49),(R Z7087 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3395⟩,⟨⟨(R u15 Z315 15),(R Z5190 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1512 26),Z6416,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2717 49),Z7396,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3663⟩,⟨⟨(R u15 Z518 15),(R Z5504 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1896 u38 38),Z6646,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R Z7558 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3877⟩,⟨⟨(R u15 Z768 15),Z5934,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2135 u109 109),Z6883,(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨(R u63 Z3136 63),Z7825,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5031 u76 76) u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1274,Z6268,Z1274,Z1274⟩,⟨Z2541,(R Z7117 u28 28),Z2541,Z2541⟩,Z3463⟩,⟨⟨Z366,(R Z5349 u86 86),Z366,Z366⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6476 u28 28),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2776 u38 38),Z7437,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3741⟩,⟨⟨(R Z588 u28 28),(R (R (R Z5671 u36 36) u100 100) u126 126),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6726,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u26 Z2972 26),(R Z7634 u28 28),(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R (R Z4119 u76 76) u126 126)⟩,⟨⟨(R Z969 u81 81),Z5996,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2189,Z6936,Z2189,Z2189⟩,(R u63 Z3247 63),Z4835⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5075 u78 78) u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1366 u28 28),Z6324,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2597 49),Z7172,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3547⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1656 u88 88),Z6538,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2846 127),(R Z7498 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3793⟩,⟨⟨(R Z693 u46 46),(R (R Z5762 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z2002,(R Z6793 u88 88),Z2002,Z2002⟩,⟨(R u127 Z3061 127),(R Z7672 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4577 u36 36) u100 100)⟩,⟨⟨Z1063,(R Z6048 u88 88),Z1063,Z1063⟩,⟨Z2240,(R Z6979 u28 28),Z2240,Z2240⟩,(R u63 Z3265 63),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4941 u76 76) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1130,Z6106,Z1130,Z1130⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7056 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3327⟩,⟨⟨Z261,(R (R Z5137 u78 78) u126 126),Z261,Z261⟩,⟨Z1494,(R Z6384 u88 88),Z1494,Z1494⟩,⟨(R (R Z2673 u20 20) u36 36),Z7344,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3633⟩,⟨⟨Z459,(R Z5460 u112 112),Z459,Z459⟩,⟨(R Z1788 u36 36),Z6600,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2896,(R Z7526 u88 88),Z2896,Z2896⟩,Z3859⟩,⟨⟨(R u79 Z755 79),(R Z5833 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6845,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3111,Z7731,Z3111,Z3111⟩,(R (R Z4750 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1196,Z6166,Z1196,Z1196⟩,⟨(R u49 Z2522 49),(R Z7092 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3430⟩,⟨⟨(R u79 Z331 79),(R Z5315 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1516,Z6444,Z1516,Z1516⟩,⟨(R u113 Z2732 113),(R Z7400 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3686⟩,⟨⟨(R u79 Z550 79),(R Z5508 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1953 102),Z6672,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2940 113),(R Z7565 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5960,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6894,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3165 127),Z7846,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5046 u76 76) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6288,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2546 49),Z7134,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨Z374,(R (R Z5359 u86 86) u112 112),Z374,Z374⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6488 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2782 102),Z7451,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3760⟩,⟨⟨Z618,(R (R Z5711 u36 36) u100 100),Z618,Z618⟩,⟨(R u102 Z1969 102),(R Z6736 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u106 Z3005 106),(R Z7642 u28 28),(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R (R (R Z4276 u36 36) u86 86) u100 100)⟩,⟨⟨(R u84 Z1004 84),Z6008,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2198,(R Z6948 u88 88),Z2198,Z2198⟩,(R u127 Z3251 127),(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z5084 u78 78) u86 86) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1389,Z6340,Z1389,Z1389⟩,⟨(R u113 Z2621 113),Z7305,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3566⟩,⟨⟨Z406,(R (R Z5396 u86 86) u126 126),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6548,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),(R (R Z7502 u28 28) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩,⟨⟨(R u15 Z727 15),(R (R Z5766 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2024,(R Z6799 u88 88),Z2024,Z2024⟩,⟨Z3073,(R Z7680 u28 28),Z3073,Z3073⟩,Z4637⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z6058,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2249,Z6983,Z2249,Z2249⟩,(R u63 Z3269 63),(R Z4898 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4947 u76 76) u86 86) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,(R Z6116 u88 88),Z1168,Z1168⟩,⟨(R Z2475 u46 46),(R Z7068 u88 88),(R Z2475 u46 46),(R Z2475 u46 46)⟩,Z3353⟩,⟨⟨(R Z272 u38 38),(R (R (R Z5149 u36 36) u78 78) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1499,(R Z6394 u88 88),Z1499,Z1499⟩,⟨Z2684,Z7351,Z2684,Z2684⟩,Z3641⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1814 u100 100),Z6618,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2906,(R Z7534 u88 88),Z2906,Z2906⟩,Z3864⟩,⟨⟨(R u15 Z760 15),(R Z5869 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2102,Z6861,Z2102,Z2102⟩,⟨Z3119,Z7753,Z3119,Z3119⟩,(R (R Z4764 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5008 u76 76) u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1203 u20 20),Z6242,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u113 Z2527 113),(R Z7107 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨(R u79 Z343 79),(R Z5324 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1520,(R Z6454 u28 28),Z1520,Z1520⟩,⟨(R u113 Z2744 113),(R Z7409 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩,⟨⟨(R u79 Z557 79),(R (R Z5614 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1957 102),Z6702,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2953 113),(R Z7575 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3976 u76 76)⟩,⟨⟨Z935,(R Z5976 u88 88),Z935,Z935⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z6918 u88 88),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3199,Z4807⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5050 u76 76) u109 109) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1295 26),(R Z6304 u28 28),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u113 Z2569 113),Z7149,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3506⟩,⟨⟨Z383,(R (R Z5369 u86 86) u112 112),Z383,Z383⟩,⟨(R Z1629 u28 28),Z6500,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 Z2814 63),Z7481,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩,⟨⟨(R u15 Z630 15),(R (R Z5715 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1978,Z6747,Z1978,Z1978⟩,⟨(R u63 Z3024 63),(R Z7655 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4311 u86 86) u126 126)⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),Z6022,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2214,(R Z6957 u88 88),Z2214,Z2214⟩,(R u127 Z3255 127),(R (R (R Z4863 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5089 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1425 84),(R Z6352 u88 88),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2632 113),(R Z7310 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨(R u1 Z423 1),(R (R Z5412 u86 86) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6562,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2866,(R (R Z7507 u28 28) u88 88),Z2866,Z2866⟩,Z3816⟩,⟨⟨(R u15 Z741 15),(R (R Z5776 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2029,(R Z6805 u88 88),Z2029,Z2029⟩,⟨(R Z3093 u28 28),(R Z7687 u28 28),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R (R Z4735 u76 76) u86 86)⟩,⟨⟨Z1078,Z6066,Z1078,Z1078⟩,⟨(R (R Z2268 u36 36) u42 42),Z6996,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,(R u63 Z3273 63),(R Z4902 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z4951 u76 76) u86 86) u126 126),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1179 u88 88),Z6132,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2509 49),(R Z7082 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3373⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z5155 u36 36) u78 78) u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u26 Z1507 26),(R Z6404 u28 28),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2694 u100 100),Z7381,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3647⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z5486,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1885,Z6632,Z1885,Z1885⟩,⟨(R Z2910 u88 88),(R Z7547 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3873⟩,⟨⟨(R u15 Z764 15),Z5874,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2108 u42 42),Z6868,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3123,Z7767,Z3123,Z3123⟩,(R Z4784 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,Z6252,Z1235,Z1235⟩,⟨(R u113 Z2532 113),(R Z7111 u28 28),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3456⟩,⟨⟨Z356,(R (R (R Z5342 u36 36) u86 86) u100 100),Z356,Z356⟩,⟨(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R Z6464 u28 28),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126)⟩,⟨Z2762,(R Z7432 u28 28),Z2762,Z2762⟩,Z3733⟩,⟨⟨Z574,Z5650,Z574,Z574⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6716,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2961,Z7630,Z2961,Z2961⟩,(R (R (R Z4081 u36 36) u76 76) u100 100)⟩,⟨⟨(R u84 Z949 84),Z5988,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6930,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,(R u63 Z3233 63),(R Z4812 u126 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5054 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),Z6312,(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7157,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3536⟩,⟨⟨Z394,(R (R (R Z5374 u36 36) u86 86) u100 100),Z394,Z394⟩,⟨Z1645,Z6528,Z1645,Z1645⟩,⟨(R u127 Z2834 127),(R Z7490 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩,⟨⟨(R u79 Z658 79),(R Z5747 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1989,(R Z6779 u88 88),Z1989,Z1989⟩,⟨(R u127 Z3049 127),(R Z7665 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4516 u36 36) u100 100)⟩,⟨⟨Z1023,Z6040,Z1023,Z1023⟩,⟨Z2230,(R Z6972 u28 28),Z2230,Z2230⟩,(R u127 Z3260 127),(R (R (R Z4867 u36 36) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5099 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6362 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2636 113),(R Z7315 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩,⟨⟨(R u65 Z440 65),(R (R Z5416 u86 86) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6574,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2874,(R Z7512 u88 88),Z2874,Z2874⟩,Z3828⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5781 u36 36) u100 100) u109 109),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2040,(R Z6818 u28 28),Z2040,Z2040⟩,⟨(R Z3097 u28 28),Z7709,(R Z3097 u28 28),(R Z3097 u28 28)⟩,(R Z4740 u76 76)⟩,⟨⟨Z1085,Z6074,Z1085,Z1085⟩,⟨Z2315,Z7019,Z2315,Z2315⟩,(R u127 Z3299 127),(R (R Z4909 u76 76) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23363 ok23363)
