import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s37947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105535) (lf 990868890009763852) (lf 57349)) (node (lf 10805813393) (lf 119859854442586) (lf 945864778902454320) (lf 10805813393)) (node (lf 139101174472891) (lf 954855487496159272) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605909) (lf 108856349286436) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 92368641532036) (lf 3309863) (lf 945837291111481364) (lf 92368641532036)) (node (lf 3288686629) (lf 9150449830861283524624) (lf 9003074065242245660740) (lf 3288686629)) (node (lf 5436383241) (lf 113256140750900) (lf 5436383241) (lf 5436383241)) (node (lf 16443613413) (lf 122609103093808) (lf 16443613413) (lf 16443613413))) (node (node (lf 5570207763) (lf 3178845) (lf 97859890708516) (lf 5570207763)) (node (lf 102816619585683) (lf 7516618776) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 113257214640206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986913395) (lf 1099000917779185732) (lf 7986913395) (lf 7986913395))) (node (node (lf 51129237069837) (lf 102265520603160) (lf 936839987327270950) (lf 51129237069837)) (node (lf 66524816023605) (lf 954848888547082268) (lf 66524816023605) (lf 66524816023605)) (node (lf 134705007206549) (lf 122604942131212) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284664) (lf 1062924286098178056) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1335435) (lf 8658067521) (lf 828739301008605196) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 864770297587499024) (lf 9002839868166017318962) (lf 88858040197222780681601030)) (node (lf 1564847) (lf 927837185984856110) (lf 1564847) (lf 1564847)) (node (lf 139103053766813) (lf 134155384815652) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 1946296333) (lf 3309875) (lf 945837291111579668) (lf 1946296333)) (node (lf 4093943821) (lf 79172354179088) (lf 4093943821) (lf 4093943821)) (node (lf 129207314800843) (lf 837769592691966006) (lf 129207314800843) (lf 129207314800843)) (node (lf 16711983273) (lf 882810542271004722) (lf 16711983273) (lf 16711983273))) (node (node (lf 46732801155093) (lf 3309923) (lf 990889780730806308) (lf 46732801155093)) (node (lf 29140480991253) (lf 927847081589604376) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 9298276022413756923988) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 1098989367538212938) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 103914654638229) (lf 864780749122306076) (lf 891806189405732906) (lf 103914654638229)) (node (lf 136351858475176) (lf 927827291588378652) (lf 136351858475176) (lf 136351858475176)) (node (lf 999917328870719638) (lf 1098983321835044876) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732084845) (lf 882780298319101960) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 7231970430594467725324) (lf 13221568645)) (node (lf 1384489) (lf 756683905725431824) (lf 8707755016679445807160) (lf 1384489)) (node (lf 1153027620231119008) (lf 927837187193028654) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 843877) (lf 1062954526560845862) (lf 843877) (lf 843877))) (node (node (lf 9731956871) (lf 3375425) (lf 8707709960891962720276) (lf 9731956871)) (node (lf 131403384971431) (lf 1116978477548142616) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832771213) (lf 7822347331036307374138) (lf 14832771213) (lf 14832771213)) (node (lf 16040943819) (lf 1004417078461595704) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838675991) (lf 3424633) (lf 1098981670956531748) (lf 5838675991)) (node (lf 30239992635415) (lf 116555749425176) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 860268901815189512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 1099008066416705644) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 778273) (lf 119857706909748) (lf 8707755008982864412714) (lf 778273)) (node (lf 138001394393259) (lf 7084333443002902364200) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510256153) (lf 860290892853379092) (lf 6510256153) (lf 6510256153)) (node (lf 139105067245757) (lf 7305757404690416893960) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 7305658333200028598407) (lf 3391773) (lf 8117504218126684389388) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 864770297587728400) (lf 8707755018878469062716) (lf 11342766217)) (node (lf 5839118407) (lf 954863182198259764) (lf 5839118407) (lf 5839118407)) (node (lf 1990891) (lf 1004423674591936554) (lf 1990891) (lf 1990891))) (node (node (lf 82209907429036952849055752) (lf 3342667) (lf 91262686642212) (lf 82209907429036952849055752)) (node (lf 62125695688721) (lf 837765192095219736) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929465414) (lf 963875880890449984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 1098983325056270396) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 89619861536784) (lf 945870276460675108) (lf 1269787)) (node (lf 9076653869361651925142) (lf 138546787516440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820693) (lf 891817738707189768) (lf 6241820693) (lf 6241820693)) (node (lf 16577880279) (lf 6789068426640514777096) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564823) (lf 1135009371618508858) (lf 990893079265738800) (lf 1564823)) (node (lf 4094124085) (lf 7896026211044618059816) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 122606686879780) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 6789068428839538032652) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155655) (lf 2056383) (lf 6936723446222775697420) (lf 155655)) (node (lf 319523) (lf 136350381572192) (lf 1062960569982206000) (lf 319523)) (node (lf 138551351550138) (lf 963862685677174824) (lf 138551351550138) (lf 138551351550138)) (node (lf 53332555767837) (lf 122609103093796) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 9597722763) (lf 3522857) (lf 747678905225494548) (lf 9597722763)) (node (lf 4093992997) (lf 927820694518611984) (lf 8707800060372300988486) (lf 4093992997)) (node (lf 58829979639883) (lf 116554675683380) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798631) (lf 122609640030256) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403094675) (lf 3342685) (lf 108856349163556) (lf 10403094675)) (node (lf 837769598262853778) (lf 927841584031383576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465169) (lf 8043744303011894837332) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 945864786217418822) (lf 16577896691) (lf 16577896691))) (node (node (lf 51131384569877) (lf 116561319460888) (lf 7674674288259443916838) (lf 51131384569877)) (node (lf 35737953443865) (lf 7084369465202851627036) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098999269653364884) (lf 1004403881369075724) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8255135803) (lf 7231871349203642138632) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 872488965) (lf 8657838145) (lf 909804095509233676) (lf 872488965)) (node (lf 100617059377319) (lf 79172353589264) (lf 9002893911361545863218) (lf 100617059377319)) (node (lf 70922862534689) (lf 1135002771930906670) (lf 70922862534689) (lf 70922862534689)) (node (lf 16980353181) (lf 1004400584578973734) (lf 16980353181) (lf 16980353181))) (node (node (lf 10537246859) (lf 3424567) (lf 6789203541226405904404) (lf 10537246859)) (node (lf 11068316686594471133196) (lf 1134986279256981520) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 15906513099) (lf 864791191529979958) (lf 15906513099) (lf 15906513099)) (node (lf 136354878750888) (lf 1004417078058942514) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 882806686598234148) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 105559559241752) (lf 33538930286613) (lf 33538930286613)) (node (lf 102158438020455122562727954) (lf 117655261151318) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389300) (lf 1062972121565462608) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 121506572181645) (lf 89620667564060) (lf 1098971775351783466) (lf 121506572181645)) (node (lf 33539064487979) (lf 954848889352650780) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510272597) (lf 122605478903828) (lf 6510272597) (lf 6510272597)) (node (lf 70926889558109) (lf 1062924286098276360) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1105927) (lf 3326221) (lf 8707709956493916209164) (lf 1105927)) (node (lf 31339370061863) (lf 756683908678221840) (lf 7748569360841078079544) (lf 31339370061863)) (node (lf 680003) (lf 954858786031042606) (lf 680003) (lf 680003)) (node (lf 942183) (lf 105014769352746) (lf 942183) (lf 942183))) (node (node (lf 13892706443) (lf 3506497) (lf 8707745989688981749780) (lf 13892706443)) (node (lf 1071961176664260774) (lf 819747494782369816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15906414733) (lf 1135009369001033786) (lf 15906414733) (lf 15906414733)) (node (lf 15772246187) (lf 1098979471933562936) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159251) (lf 3375485) (lf 1098986069003108388) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 117654187327512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820755) (lf 122604673597448) (lf 6241820755) (lf 6241820755)) (node (lf 1135041812513980628) (lf 630578717843881992) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 188431) (lf 837769597188259894) (lf 828760191729549360) (lf 188431)) (node (lf 138001260109979) (lf 783718701655769128) (lf 138001260109979) (lf 138001260109979)) (node (lf 991329) (lf 891817739512496148) (lf 991329) (lf 991329)) (node (lf 141304224719085) (lf 7305793433487435923464) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 22541666230281) (lf 3359007) (lf 8707854071681992327180) (lf 22541666230281)) (node (lf 3959808043) (lf 79171280076816) (lf 8117504244514963456060) (lf 3959808043)) (node (lf 1035945575865442498) (lf 1116992771199516724) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990819) (lf 105015306240048) (lf 1990819) (lf 1990819))) (node (node (lf 88520417976457) (lf 3539279) (lf 891803990382395428) (lf 88520417976457)) (node (lf 4362477585) (lf 963865983540641816) (lf 4362477585) (lf 4362477585)) (node (lf 114912858300615) (lf 105560633245760) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 1004411581708681284) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107389979) (lf 819744752043212816) (lf 1062964968028782628) (lf 6107389979)) (node (lf 35737953558581) (lf 7822176177757792567324) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327672045637) (lf 1004417075240370184) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 747672307484622856) (lf 16577650871) (lf 16577650871))) (node (node (lf 8191210140627507527822) (lf 1135012670153392192) (lf 891816085010481200) (lf 8191210140627507527822)) (node (lf 8389107771) (lf 7600923341861002149928) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 14965669924) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 8707529812508821061644) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1106053) (lf 1958111) (lf 6789167508031340363788) (lf 1106053)) (node (lf 1466531) (lf 136350381572208) (lf 1098992666072973360) (lf 1466531)) (node (lf 138551351550108) (lf 9298140890235679752232) (lf 138551351550108) (lf 138551351550108)) (node (lf 12839366271999406669852) (lf 115461539381284) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 11476787339) (lf 3359023) (lf 8707628896098669903892) (lf 11476787339)) (node (lf 7315365931) (lf 8043735258429244735504) (lf 9003074066341757288518) (lf 7315365931)) (node (lf 12175328513094792527882) (lf 117655261069364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1892551) (lf 129757338239024) (lf 1892551) (lf 1892551))) (node (node (lf 14161207443) (lf 3440993) (lf 120952453464100) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 100063074762776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7584096337) (lf 981901273442500692) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 1062972120894373958) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663781805736280076) (lf 13087014936) (lf 8707745999584586399782) (lf 85837127663781805736280076)) (node (lf 94300641405253634983526424) (lf 7822257242551085383708) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5839151175) (lf 891817738975625228) (lf 5839151175) (lf 5839151175)) (node (lf 16980598971) (lf 765686706665242632) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 1062926485121531916) (lf 1409392645)) (node (lf 100617059360903) (lf 6420169578360718196752) (lf 9003001997752602951730) (lf 100617059360903)) (node (lf 96718788228421268019740704) (lf 7822257252446690033710) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 778331) (lf 882810541465698342) (lf 778331) (lf 778331))) (node (node (lf 10537246853) (lf 3277113) (lf 7674647256766074994708) (lf 10537246853)) (node (lf 1433647) (lf 819740897712504856) (lf 1433647) (lf 1433647)) (node (lf 13624713357) (lf 9150539923744552026166) (lf 13624713357) (lf 13624713357)) (node (lf 7315742795) (lf 1098983324385181746) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108525670533) (lf 3506545) (lf 1062950674377408548) (lf 117108525670533)) (node (lf 64325255864341) (lf 954876376337989656) (lf 64325255864341) (lf 64325255864341)) (node (lf 133605361361107) (lf 1117012562409160794) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187076642734132) (lf 1062972121699680338) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 8117288054694580748428) (lf 819747502097350696) (lf 7231970447087142141994) (lf 8117288054694580748428)) (node (lf 94902964506261946789871642) (lf 963856088607408156) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794711) (lf 1004396185324437524) (lf 794711) (lf 794711)) (node (lf 68726792364093) (lf 7305712368694143107080) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10134560903) (lf 3490065) (lf 7674737324360576057356) (lf 10134560903)) (node (lf 26940786647049) (lf 6715398548333900709904) (lf 8707854095871248138296) (lf 26940786647049)) (node (lf 1728707) (lf 95665028595758) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 860288695306485802) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3260741) (lf 9002902902068126203924) (lf 1187857)) (node (lf 3288719401) (lf 963862685005709336) (lf 3288719401) (lf 3288719401)) (node (lf 1062963874826322060) (lf 9150512907644345892928) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8389533805) (lf 1004411581171810364) (lf 8389533805) (lf 8389533805))) (node (node (lf 14429905047) (lf 3473789) (lf 990900775847247908) (lf 14429905047)) (node (lf 101717107957911) (lf 119853210615832) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995625029) (lf 74773166424072) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 7748263089678137262088) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319055) (lf 100066497790006) (lf 936846584397054000) (lf 1319055)) (node (lf 9224227824150620029082) (lf 927833887449972776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900407449786155032) (lf 1004418175557320724) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 141304224653501) (lf 7674737322161552801800) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 81367081975828) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 7822239221555506102288) (lf 9003074060844199149628) (lf 129205167055019)) (node (lf 8486466157489704943750) (lf 927847081589604404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 105015977410608) (lf 7315693637) (lf 7315693637))) (node (node (lf 720655664502898824) (lf 3195219) (lf 93461709930532) (lf 720655664502898824)) (node (lf 62126769446953) (lf 1135002771930857496) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405532717255) (lf 1135012667536048192) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722499121) (lf 1004418178778546244) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14698127515) (lf 963859940119330832) (lf 765703199339659302) (lf 14698127515)) (node (lf 35737953558569) (lf 756690506821730332) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330785989) (lf 1098983321566609416) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259515448) (lf 828737101985251336) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 4362346525) (lf 113260637323342) (lf 1098981670956531760) (lf 4362346525)) (node (lf 4362575901) (lf 864783494948585512) (lf 4362575901) (lf 4362575901)) (node (lf 8191345281055680184474) (lf 122607894986788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 76969035464716) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 7674611223571009454092) (lf 1138823)) (node (lf 30239724216359) (lf 756683904919994384) (lf 1062970465587003440) (lf 30239724216359)) (node (lf 516143) (lf 1134999473396514856) (lf 516143) (lf 516143)) (node (lf 139103053766869) (lf 129755190755364) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 7453250302387237781643) (lf 3506479) (lf 882786895388868628) (lf 7453250302387237781643)) (node (lf 7315267621) (lf 963849491537641488) (lf 8707809073069113884752) (lf 7315267621)) (node (lf 13893197963) (lf 136347495694388) (lf 13893197963) (lf 13893197963)) (node (lf 16577781959) (lf 860288695843356722) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 846774590507466788) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 954865381221548056) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716473473078771728) (lf 116555749523540) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16309182643) (lf 1004417079669555274) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386186389) (lf 138549404860440) (lf 8707854085975643488294) (lf 103914386186389)) (node (lf 136902151184553) (lf 9150449837458353291292) (lf 136902151184553) (lf 136902151184553)) (node (lf 135804116164807) (lf 945860934504169484) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 8707628889501600137224) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 6936804511016068513804) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 702640713149677584) (lf 9002857885863061717048) (lf 8486322024707362447522)) (node (lf 869299194305118368) (lf 864786792409727022) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1827031) (lf 936853736994242598) (lf 1827031) (lf 1827031))) (node (node (lf 5301739535) (lf 3473723) (lf 7674674278363839266836) (lf 5301739535)) (node (lf 91277957943850287122169894) (lf 963856087935844376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832771269) (lf 1116992771199860790) (lf 14832771269) (lf 14832771269)) (node (lf 16040960235) (lf 882806688410271800) (lf 16040960235) (lf 16040960235))) (node (node (lf 954848892909928580) (lf 3309941) (lf 909830483788398628) (lf 954848892909928580)) (node (lf 64324987297813) (lf 1117005965339246616) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605092909203) (lf 138546787516512) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 1062972122370768988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117414157133615890572) (lf 92369916395560) (lf 8707709972986590625834) (lf 8117414157133615890572)) (node (lf 103916399648939) (lf 85769423945756) (lf 103916399648939) (lf 103916399648939)) (node (lf 712729) (lf 1004400583371014164) (lf 712729) (lf 712729)) (node (lf 114852565098911132447113276) (lf 8117396129536604045320) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 9002902897670079692812) (lf 13355835527)) (node (lf 10920724719606218145828) (lf 783705507516235792) (lf 7674728343549600366652) (lf 10920724719606218145828)) (node (lf 14295801989) (lf 1135002771931398190) (lf 14295801989) (lf 14295801989)) (node (lf 1925351) (lf 1004410480452206634) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398537) (lf 3195211) (lf 8117513229723985657876) (lf 44533509398537)) (node (lf 35737416622121) (lf 1116985074618007576) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 954868681635692608) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 1004418178241675324) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3825410069) (lf 3383707) (lf 945866977925742628) (lf 3825410069)) (node (lf 100617327796375) (lf 7516979224) (lf 100617327796375) (lf 100617327796375)) (node (lf 46734814781461) (lf 1004406080123928584) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 666607514057605128) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269903) (lf 981886984287633466) (lf 846777889042399280) (lf 1269903)) (node (lf 35738222026805) (lf 1134999473396023336) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398212635) (lf 1098983322371915796) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104664395965) (lf 8707854069482969071624) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 79174032212100) (lf 3326245) (lf 882786895388770324) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 837748703044780048) (lf 8707800059272789360708) (lf 1053944579064422562)) (node (lf 663623) (lf 105560632983604) (lf 663623) (lf 663623)) (node (lf 6778560549) (lf 107758515421232) (lf 6778560549) (lf 6778560549))) (node (node (lf 936836693155233928) (lf 3342675) (lf 891806189405683748) (lf 936836693155233928)) (node (lf 1466419) (lf 116553870114840) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 9298113889528636407886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 1062957271447494724) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14698111115) (lf 89620666875928) (lf 828753594659766310) (lf 14698111115)) (node (lf 66524279136297) (lf 783712104586002460) (lf 66524279136297) (lf 66524279136297)) (node (lf 117112149942421) (lf 122604942032908) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018101) (lf 909801896485879816) (lf 17249018101) (lf 17249018101))) (node (node (lf 6509830169) (lf 117660831187030) (lf 990899676335603760) (lf 6509830169)) (node (lf 8389107765) (lf 927833889731887144) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 122608163455012) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 891789696731217932) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 90117) (lf 2056439) (lf 1062926485121433612) (lf 90117)) (node (lf 12953329821) (lf 119857707090010) (lf 1062958370958917680) (lf 12953329821)) (node (lf 139100906021021) (lf 9150539916047970631720) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398294557) (lf 108864469516324) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 1138699) (lf 3326247) (lf 990873288056274964) (lf 1138699)) (node (lf 4094042155) (lf 9298023783451228373008) (lf 7748542346939895201862) (lf 4094042155)) (node (lf 565257) (lf 113257214492724) (lf 565257) (lf 565257)) (node (lf 15906676933) (lf 114362027737136) (lf 15906676933) (lf 15906676933))) (node (node (lf 5570256915) (lf 3244381) (lf 101158828245028) (lf 5570256915)) (node (lf 133603213631667) (lf 136347495333912) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 1117005965339394126) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 1004413780866187334) (lf 7852679251) (lf 7852679251))) (node (node (lf 51129505521677) (lf 105564055535640) (lf 990883183661023270) (lf 51129505521677)) (node (lf 31339638497305) (lf 85768349843484) (lf 31339638497305) (lf 31339638497305)) (node (lf 134704470204565) (lf 860285394758287372) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 1098953083654012936) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 8658034801) (lf 846753699786522636) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 954842291477086224) (lf 8117414167024857743410) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 954858784151732270) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 105014500917286) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887580933094851559428) (lf 3326259) (lf 990873288056373268) (lf 9887580933094851559428)) (node (lf 7315365925) (lf 1116971880478933008) (lf 7315365925) (lf 7315365925)) (node (lf 129206509461643) (lf 7600923349557583544374) (lf 129206509461643) (lf 129206509461643)) (node (lf 16644882660) (lf 1004410480989077554) (lf 16644882660) (lf 16644882660))) (node (node (lf 46732801187861) (lf 3260781) (lf 1062947375842476068) (lf 46732801187861)) (node (lf 64324987412517) (lf 954868679756480536) (lf 64324987412517) (lf 64324987412517)) (node (lf 102158438020456222141603906) (lf 981902372954128470) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329300533) (lf 1099000918181838922) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 103914654638221) (lf 927831143905607708) (lf 936842186350526506) (lf 103914654638221)) (node (lf 1116998273120780456) (lf 927827292662120476) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1108007568553951382) (lf 1098955282677751820) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084829) (lf 891787497708060680) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 7305757406889440149516) (lf 10000375941)) (node (lf 26940786663461) (lf 7084306408210998558736) (lf 9002902921859335503928) (lf 26940786663461)) (node (lf 565315) (lf 927837188266770478) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1062972118746890278) (lf 876645) (lf 876645))) (node (node (lf 11745239183) (lf 3408193) (lf 9002857866071852417044) (lf 11745239183)) (node (lf 131403384971407) (lf 1134992876326060056) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906513037) (lf 8043735281518988918842) (lf 15906513037) (lf 15906513037)) (node (lf 16040943787) (lf 1004418177973239864) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838659603) (lf 3449251) (lf 891820483057057828) (lf 5838659603)) (node (lf 65424633258023) (lf 1117009263874179096) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206032956583854226) (lf 1004384089891045384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863588) (lf 5460866824533992112136) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 221207) (lf 10939531316) (lf 8707800044979138199594) (lf 221207)) (node (lf 138001394393243) (lf 7600842277067709333544) (lf 138001394393243) (lf 138001394393243)) (node (lf 991317) (lf 1004406080929234964) (lf 991317) (lf 991317)) (node (lf 139105067180253) (lf 7674692286165279014920) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1122313) (lf 3440925) (lf 8707800028486463782924) (lf 1122313)) (node (lf 12416524425) (lf 927820693310439440) (lf 7674755365147364638780) (lf 12416524425)) (node (lf 56630687948871) (lf 963870381587218484) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 1062954526829281322) (lf 1925315) (lf 1925315))) (node (node (lf 79724190736521) (lf 3359055) (lf 828753594659684388) (lf 79724190736521)) (node (lf 4362477609) (lf 864786790262095896) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 9150548936441364922432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 1099000917242314812) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959660571) (lf 734172510832263184) (lf 990906273405468708) (lf 3959660571)) (node (lf 9076653869361651826838) (lf 1135043453861691416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852433477) (lf 891787499385962504) (lf 7852433477) (lf 7852433477)) (node (lf 16577880247) (lf 7674512142180183867400) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826967) (lf 981890282822516800) (lf 1062950674377408560) (lf 1826967)) (node (lf 33539064504349) (lf 819747497601056808) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003542139083) (lf 105014769303588) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 6936642381429482881036) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 155659) (lf 2023663) (lf 8707610877302113878028) (lf 155659)) (node (lf 417827) (lf 136352529055840) (lf 945870276460675120) (lf 417827)) (node (lf 1135012671898730652) (lf 963862686750916648) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725987057693) (lf 114362027737124) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 10403029131) (lf 3375405) (lf 7674593213570546450452) (lf 10403029131)) (node (lf 2885984269) (lf 927820695592353808) (lf 8117513257211776352326) (lf 2885984269)) (node (lf 50033081278475) (lf 116555749425204) (lf 50033081278475) (lf 50033081278475)) (node (lf 6912794663) (lf 120959097602096) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3318163) (lf 111055640854564) (lf 12013707411)) (node (lf 1089973376620322978) (lf 954863182198259736) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192783) (lf 963886874932985940) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 1004418178912763974) (lf 16846332147) (lf 16846332147))) (node (node (lf 51131384569869) (lf 117658683621400) (lf 8707691956389057855526) (lf 51131384569869)) (node (lf 66524816023593) (lf 7822239228152575868956) (lf 66524816023593) (lf 66524816023593)) (node (lf 1098995421161226388) (lf 860290892316508172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599027) (lf 7674593206973476683784) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409359877) (lf 17249050873) (lf 936825693676109836) (lf 1409359877)) (node (lf 96218610196615) (lf 1116971880478343184) (lf 9002902918560800620594) (lf 96218610196615)) (node (lf 96716463925156082222497824) (lf 7084369475098456277038) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1135028616763703452) (lf 860288695038050342) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 86321394720901) (lf 3473719) (lf 6936777493816350752788) (lf 86321394720901)) (node (lf 11068532865974057386020) (lf 756690501989793816) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 14027415693) (lf 9150449851752004452406) (lf 14027415693) (lf 14027415693)) (node (lf 16644882600) (lf 1004418177570586674) (lf 16644882600) (lf 16644882600))) (node (node (lf 83418980840616371454885892) (lf 3441009) (lf 891813885987192868) (lf 83418980840616371454885892)) (node (lf 64325524332597) (lf 105560632983576) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410953392339) (lf 1117010363385905238) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582258228) (lf 1099000918584492112) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 121508719730837) (lf 1116982328255512604) (lf 7674647268860702900266) (lf 121508719730837)) (node (lf 32439015923739) (lf 954848890426392604) (lf 32439015923739) (lf 32439015923739)) (node (lf 712789) (lf 860278798225293332) (lf 712789) (lf 712789)) (node (lf 68727329366109) (lf 1098953083654111240) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2617319431) (lf 3211535) (lf 9002857861673805905932) (lf 2617319431)) (node (lf 26940786663433) (lf 756683909751963664) (lf 8117504242315940200504) (lf 26940786663433)) (node (lf 1614019) (lf 9150539919346505515054) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 122606955397162) (lf 942187) (lf 942187))) (node (node (lf 11745222791) (lf 3522881) (lf 9002893894868871446548) (lf 11745222791)) (node (lf 1071961176664260750) (lf 864783491727163416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906611341) (lf 7822347334334842257472) (lf 15906611341) (lf 15906611341)) (node (lf 9224444023324234301610) (lf 1099000916973879352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14429642899) (lf 3391869) (lf 909835981346619428) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 117655261069336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704933445) (lf 860278797419986952) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982748884) (lf 6936606350433440595976) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 86441664369572614215221262) (lf 864791194952532022) (lf 846774590507466800) (lf 86441664369572614215221262)) (node (lf 138001260044443) (lf 9297942731852075089960) (lf 138001260044443) (lf 138001260044443)) (node (lf 794649) (lf 1004411578487455764) (lf 794649) (lf 794649)) (node (lf 141304224719069) (lf 7674728314962298044424) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1677860873) (lf 3408159) (lf 9003074034455920082956) (lf 1677860873)) (node (lf 3959775243) (lf 79172353818640) (lf 8707800054874742849596) (lf 3959775243)) (node (lf 963883583311200390) (lf 864793387331960884) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8929278100447367282850) (lf 122607492284464) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697043081) (lf 3211601) (lf 936839987327189028) (lf 114908697043081)) (node (lf 7583834161) (lf 95663954444312) (lf 7583834161) (lf 7583834161)) (node (lf 131405666967751) (lf 1116998268757999680) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537361555) (lf 837759150552727568) (lf 1062970465587003428) (lf 10537361555)) (node (lf 31339772813353) (lf 7895963154052764991516) (lf 31339772813353) (lf 31339772813353)) (node (lf 51132995510293) (lf 945860934235734024) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 765686706262540296) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1318945) (lf 981897979403911246) (lf 936852081955274800) (lf 1318945)) (node (lf 68723570860061) (lf 7822284270745919422504) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855771) (lf 105015306240036) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 9002677717688710758412) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1138821) (lf 1958079) (lf 6936741460621285212172) (lf 1138821)) (node (lf 3557105701) (lf 138549404860528) (lf 990907372917112880) (lf 3557105701)) (node (lf 532543) (lf 92366493712424) (lf 532543) (lf 532543)) (node (lf 12839492372788973043740) (lf 122609640030244) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 13624270987) (lf 3408175) (lf 801722100888240148) (lf 13624270987)) (node (lf 7315218445) (lf 954842292282884112) (lf 8707800062571324244042) (lf 7315218445)) (node (lf 12175328519691862294538) (lf 119853210615860) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1892519) (lf 134153237332016) (lf 1892519) (lf 1892519))) (node (node (lf 12013756563) (lf 3473761) (lf 129749620228132) (lf 12013756563)) (node (lf 33538930286643) (lf 1116992771199516696) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510223377) (lf 981901274516242516) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 1098987173548294214) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 10939662360) (lf 7674737338654227218470) (lf 85837127663780156267462668)) (node (lf 106115288719529) (lf 837755299040804892) (lf 106115288719529) (lf 106115288719529)) (node (lf 7986667603) (lf 1004411577950584844) (lf 7986667603) (lf 7986667603)) (node (lf 16846315739) (lf 6789167505832317108232) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 1098955282677366796) (lf 2483134469)) (node (lf 127005875364007) (lf 702640710196887568) (lf 9003074055346641010738) (lf 127005875364007)) (node (lf 106115557171361) (lf 837765194645454894) (lf 106115557171361) (lf 106115557171361)) (node (lf 778327) (lf 1004410480183771174) (lf 778327) (lf 778327))) (node (node (lf 702640716170477700) (lf 3359035) (lf 8707664924895688933396) (lf 702640716170477700)) (node (lf 26941189349415) (lf 837755296490422296) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906611403) (lf 9298113876334496874550) (lf 15906611403) (lf 15906611403)) (node (lf 7315742763) (lf 1099000916571226162) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771907383428) (lf 3539313) (lf 1098979471933243428) (lf 85771907383428)) (node (lf 33538661720085) (lf 963883575726948376) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410819158163) (lf 1135026961187078234) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 1098993770618060882) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8117414157133615939732) (lf 837761900606865448) (lf 7305757423382114566186) (lf 8117414157133615939732)) (node (lf 94905178124558541550665770) (lf 981870487116922908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120967255) (lf 105013292957716) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672658419772) (lf 8707664918298619166728) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208302727) (lf 3522833) (lf 7748524300655548481548) (lf 11208302727)) (node (lf 31338833158153) (lf 6862972500923845558288) (lf 9003002001051137835064) (lf 31338833158153)) (node (lf 1613893) (lf 1116988373153349678) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1004403883382341674) (lf 1990885) (lf 1990885))) (node (node (lf 26939175837705) (lf 3293509) (lf 8117504222524730900500) (lf 26939175837705)) (node (lf 4362477615) (lf 981877083783626776) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472298791052) (lf 7896161332227578953792) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13429788193594314408036) (lf 1004413780195098684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 963870385950048390) (lf 3506557) (lf 1062958370958917668) (lf 963870385950048390)) (node (lf 135802102669491) (lf 119854284357656) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045651) (lf 1004400582565707784) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896951) (lf 8117197971152999383048) (lf 7986896951) (lf 7986896951))) (node (node (lf 1564833) (lf 864793393975787578) (lf 990889780730806320) (lf 1564833)) (node (lf 9224227824150619963546) (lf 954855485616848936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 990896931314827284) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 8707754990291166740488) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 92918464454791) (lf 3195173) (lf 801722100888141844) (lf 92918464454791)) (node (lf 129204361715851) (lf 819734304535265296) (lf 7674737355146901635140) (lf 129204361715851)) (node (lf 5436399685) (lf 954868679756480564) (lf 5436399685) (lf 5436399685)) (node (lf 7315693605) (lf 103360468844592) (lf 7315693605) (lf 7315693605))) (node (node (lf 7674566190327676371080) (lf 3227987) (lf 828755793682972708) (lf 7674566190327676371080)) (node (lf 62125695639569) (lf 100059182432280) (lf 62125695639569) (lf 62125695639569)) (node (lf 113813078204559) (lf 8043735292514105196622) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242064) (lf 990899682979577924) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12550627475) (lf 89619862126608) (lf 6936741474914936373286) (lf 12550627475)) (node (lf 35737953558553) (lf 9297915703657241051164) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206611) (lf 1098953083654496264) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130805) (lf 846751500763168776) (lf 16712130805) (lf 16712130805))) (node (node (lf 6509830173) (lf 1135020366734786638) (lf 891820483057057840) (lf 6509830173)) (node (lf 8389140541) (lf 9150449844055423057960) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956933029675162) (lf 103358321360932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 828739301008506892) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1204359) (lf 8658067577) (lf 8117333081340843999244) (lf 1204359)) (node (lf 30239321546759) (lf 783705503086870544) (lf 1098999263142838320) (lf 30239321546759)) (node (lf 1581247) (lf 819750793317351470) (lf 1581247) (lf 1581247)) (node (lf 121510733455517) (lf 129757338239012) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 1155085) (lf 3244337) (lf 891794094777827348) (lf 1155085)) (node (lf 4094042125) (lf 9150548910053085855760) (lf 9003002014245277368400) (lf 4094042125)) (node (lf 15772377291) (lf 138546787385396) (lf 15772377291) (lf 15772377291)) (node (lf 16577781927) (lf 1004403883919212594) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3162467) (lf 882803388063301668) (lf 1220629)) (node (lf 33538661834789) (lf 102261024309272) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 1117009263874277460) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 1004418179181199434) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572230805) (lf 89620667072540) (lf 828755793683021866) (lf 121506572230805)) (node (lf 105565532897448) (lf 9298023790048298139676) (lf 105565532897448) (lf 105565532897448)) (node (lf 118211661586583) (lf 1004418175020449804) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 801715503818473480) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 7305739392490930634764) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 702640714223419408) (lf 8117450199120411656248) (lf 8486285992611741450374)) (node (lf 1153027620231151800) (lf 864786793483468846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827023) (lf 1004417077253636134) (lf 1827023) (lf 1827023))) (node (node (lf 5301985295) (lf 3506491) (lf 8707691946493453205524) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 981870486713761816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906513093) (lf 1116992771199991862) (lf 15906513093) (lf 15906513093)) (node (lf 16846266603) (lf 1004410481391730744) (lf 16846266603) (lf 16846266603))) (node (node (lf 116558702747780) (lf 3342709) (lf 936852081955274788) (lf 116558702747780)) (node (lf 93091568025198314593337380) (lf 963886874261880856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 133605361344659) (lf 1135043453861691488) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028053) (lf 1098999268176199772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270363) (lf 95668451147822) (lf 7674728333653995716650) (lf 270363)) (node (lf 103916399648923) (lf 1134992876326617116) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120885273) (lf 860288693830090772) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792886373586534460) (lf 8707691939896383438856) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11208417415) (lf 3293461) (lf 7674755338759085572108) (lf 11208417415)) (node (lf 10920724719606218129416) (lf 9150368766067990708240) (lf 8707746011679214305340) (lf 10920724719606218129416)) (node (lf 15369543813) (lf 837769590141796404) (lf 15369543813) (lf 15369543813)) (node (lf 1990887) (lf 1004411579963850794) (lf 1990887) (lf 1990887))) (node (node (lf 82209907429028706310520840) (lf 3244363) (lf 9002956945263654748180) (lf 82209907429028706310520840)) (node (lf 62125695688745) (lf 1134999473395925016) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523139655) (lf 9150539929242110165056) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 990896933999181884) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 3473791) (lf 990902974870536228) (lf 3825475609)) (node (lf 135801968418983) (lf 136347495694360) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135158293) (lf 882810539452432392) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 6272559592575707807752) (lf 16712130791) (lf 16712130791))) (node (node (lf 1564827) (lf 102265520914490) (lf 882806686598234160) (lf 1564827)) (node (lf 4362575931) (lf 7084369471799921393704) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608357357961242) (lf 1098959680724262932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 9003074032256896827400) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 756683911430455428) (lf 3162407) (lf 891794094777729044) (lf 756683911430455428)) (node (lf 1053937981793255562) (lf 7822284257551779889168) (lf 8117513256112264724548) (lf 1053937981793255562)) (node (lf 5436399625) (lf 1116998268757737524) (lf 5436399625) (lf 5436399625)) (node (lf 1941733) (lf 122608700391472) (lf 1941733) (lf 1941733))) (node (node (lf 936836693155217544) (lf 3211609) (lf 936842186350477348) (lf 936836693155217544)) (node (lf 32439284441139) (lf 117653515960344) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 963883576398102606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 1062972120760156228) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14698373275) (lf 92369915805720) (lf 846767993437683750) (lf 14698373275)) (node (lf 66524279136281) (lf 819740897712701468) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704470319253) (lf 860280996711710732) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283577) (lf 936823494652755976) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 4362346513) (lf 117658683834454) (lf 1062957271447273520) (lf 4362346513)) (node (lf 68723570810909) (lf 7896161319033439420456) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817045) (lf 107764957872164) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 909804095509135372) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 155653) (lf 2056431) (lf 1098955282677268492) (lf 155653)) (node (lf 12953329809) (lf 1135026963804553306) (lf 1098987168514752560) (lf 12953329809)) (node (lf 139101174472861) (lf 9298113868637915480104) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718605853) (lf 122608834625572) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 5033271307) (lf 3375401) (lf 1062930883167944724) (lf 5033271307)) (node (lf 3288686605) (lf 7822347307946563190800) (lf 8707773038774536716358) (lf 3288686605)) (node (lf 663561) (lf 963886874261880884) (lf 663561) (lf 663561)) (node (lf 16443547845) (lf 122609505796144) (lf 16443547845) (lf 16443547845))) (node (node (lf 5570453523) (lf 3277149) (lf 103358119936036) (lf 5570453523)) (node (lf 133602945163411) (lf 138546787024920) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223439) (lf 1135020364117311566) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 936857586962661446) (lf 7852679219) (lf 7852679219))) (node (node (lf 33537050976269) (lf 116559171977240) (lf 1062940778772693030) (lf 33537050976269)) (node (lf 66524279119913) (lf 85769423585308) (lf 66524279119913) (lf 66524279119913)) (node (lf 1098999269653364932) (lf 1004400582834143244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615707) (lf 747672308155727880) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 7158066364012550996100) (lf 8657969249) (lf 882782497342357516) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 963849490866044944) (lf 9002857882564526833714) (lf 88859811084653856798556166)) (node (lf 35738222010417) (lf 95663954493486) (lf 35738222010417) (lf 35738222010417)) (node (lf 14832803997) (lf 122606686961702) (lf 14832803997) (lf 14832803997))) (node (node (lf 86321394720907) (lf 3424565) (lf 1062930883168043028) (lf 86321394720907)) (node (lf 7315169293) (lf 1134986279256850448) (lf 7315169293) (lf 7315169293)) (node (lf 8634058124478159274122) (lf 7822284278442500816950) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136354878750888) (lf 1004411580500721714) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 1098976173398310948) (lf 83418980732527781374738436)) (node (lf 64324987412501) (lf 963875879145439256) (lf 64324987412501) (lf 64324987412501)) (node (lf 102157552558725185994768402) (lf 9150566962934502342742) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329169461) (lf 1004418179583852624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121508719763613) (lf 981874339434151964) (lf 990885382684278826) (lf 121508719763613)) (node (lf 136352328261800) (lf 7896161312436369653788) (lf 136352328261800) (lf 136352328261800)) (node (lf 1108007568553853078) (lf 1099000914021089292) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732019293) (lf 936823494652854280) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13221601413) (lf 3260685) (lf 7674692288364302270476) (lf 13221601413)) (node (lf 31338833174565) (lf 7600815242275805528080) (lf 7674755362948341383224) (lf 31338833174565)) (node (lf 581699) (lf 8043735274921919152174) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1098983323579875366) (lf 942181) (lf 942181))) (node (node (lf 13892722831) (lf 3440961) (lf 7748515297854340235284) (lf 13892722831)) (node (lf 131403384938639) (lf 783718697226534936) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611397) (lf 954865382027067450) (lf 15906611397) (lf 15906611397)) (node (lf 16846250187) (lf 1062972119954849848) (lf 16846250187) (lf 16846250187))) (node (node (lf 5838659591) (lf 3187075) (lf 936856480001851428) (lf 5838659591)) (node (lf 93694038668630720082395158) (lf 1135023662652096536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929206034056095482002) (lf 105012487553032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863572) (lf 630578717038575624) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 221199) (lf 10939662388) (lf 8707854088174666743850) (lf 221199)) (node (lf 102816351084699) (lf 7822203205952626606120) (lf 102816351084699) (lf 102816351084699)) (node (lf 696345) (lf 882810540257738772) (lf 696345) (lf 696345)) (node (lf 139105067180221) (lf 8707709954294892953608) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 22541129293831) (lf 3490077) (lf 9002947933666353479692) (lf 22541129293831)) (node (lf 101166412513416) (lf 954842291477315600) (lf 8707773033276978577468) (lf 101166412513416)) (node (lf 127008023109831) (lf 100062001020980) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 1098983323848310826) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059469) (lf 3457359) (lf 846767993437601828) (lf 114908697059469)) (node (lf 3288670225) (lf 927837185984806936) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 981890278326222912) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 891820491177246788) (lf 16040943791) (lf 16040943791))) (node (node (lf 6107144219) (lf 756694357259911184) (lf 1062963868517138468) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 756690502795198492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704818709) (lf 1004411577682149384) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 8707529810309797806088) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564815) (lf 105564055797824) (lf 1098979471933243440) (lf 1564815)) (node (lf 68723570860085) (lf 9150404808059149271080) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003542139035) (lf 122606955348004) (lf 138003542139035) (lf 138003542139035)) (node (lf 9335178535360133824700) (lf 7305577262904345001996) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 286739) (lf 2023647) (lf 9002758782482003574796) (lf 286739)) (node (lf 1368227) (lf 138549404860512) (lf 990906273405468720) (lf 1368227)) (node (lf 1135012671898730652) (lf 9298122875837170237480) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725718556701) (lf 114355585286180) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11476770955) (lf 3440941) (lf 765693303735009300) (lf 11476770955)) (node (lf 7315218469) (lf 9298086833846011674640) (lf 8707809067571555745862) (lf 7315218469)) (node (lf 12175328519692063694914) (lf 1135023662652096564) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1958119) (lf 122610311200816) (lf 1958119) (lf 1958119))) (node (node (lf 14161191059) (lf 3375457) (lf 114354578391076) (lf 14161191059)) (node (lf 1089971177395601554) (lf 963870381587218456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412305) (lf 963886876006727764) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 990900782491205702) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127537679366701088780) (lf 117660831105048) (lf 8117414160427787976742) (lf 85837127537679366701088780)) (node (lf 66524816023577) (lf 9150404801462079504412) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002017000365523092) (lf 1004406080392364044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 8117315064743311228936) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483101701) (lf 17249050817) (lf 945832893065068556) (lf 2483101701)) (node (lf 127005338443943) (lf 1134986279256260624) (lf 8707800049377184710706) (lf 127005338443943)) (node (lf 96718788228421268288241696) (lf 7822239238048180518958) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1826911) (lf 1004403883113906214) (lf 1826911) (lf 1826911))) (node (node (lf 9731940485) (lf 3506487) (lf 7231925398996240449556) (lf 9731940485)) (node (lf 11068532865973654683660) (lf 783712100156669976) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 14832722117) (lf 7896161326730020814902) (lf 14832722117) (lf 14832722117)) (node (lf 16644866216) (lf 1062954527366152242) (lf 16644866216) (lf 16644866216))) (node (node (lf 83418980840616371656237060) (lf 3457393) (lf 936849882931986468) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 1116998268757737496) (lf 31339638464533) (lf 31339638464533)) (node (lf 133605092925651) (lf 1135024762163822678) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434528969722038816768052) (lf 990907379560972370) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121508719730829) (lf 1134996726765027356) (lf 6936804527508742930474) (lf 121508719730829)) (node (lf 67623924949035) (lf 9150539909450900865052) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120885333) (lf 1004393986301149204) (lf 8120885333) (lf 8120885333)) (node (lf 68727329366077) (lf 6936777487219280986120) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 8707745985290935238668) (lf 4765048839)) (node (lf 31338833174537) (lf 9297915697060171284496) (lf 8707800052675719594040) (lf 31338833174537)) (node (lf 1630403) (lf 963865984212058158) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 860285396771553322) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13892706439) (lf 3547567) (lf 7674737328758622568468) (lf 13892706439)) (node (lf 1071961176664227982) (lf 927833887449874456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472298791108) (lf 927847082797678656) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1941613) (lf 882810542942093372) (lf 1941613) (lf 1941613))) (node (node (lf 12282159239) (lf 3416479) (lf 936857579513495588) (lf 12282159239)) (node (lf 93696104730988573316399126) (lf 1117010363385823256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852433491) (lf 1004393985495842824) (lf 7852433491) (lf 7852433491)) (node (lf 2023543) (lf 7231754255613330292744) (lf 2023543) (lf 2023543))) (node (node (lf 1319067) (lf 927841589735833654) (lf 882803388063301680) (lf 1319067)) (node (lf 7010609527555859234970) (lf 819747494782468136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120967193) (lf 1004413777510744084) (lf 8120967193) (lf 8120967193)) (node (lf 141304224719037) (lf 8707745983091911983112) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2751602697) (lf 3440927) (lf 747678904554389524) (lf 2751602697)) (node (lf 7181131819) (lf 1134986279256490000) (lf 8707854098070271393852) (lf 7181131819)) (node (lf 1035941177349128326) (lf 954865381221548084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876069) (lf 105015708942384) (lf 1876069) (lf 1876069))) (node (node (lf 114909770817677) (lf 3260753) (lf 990883183660941348) (lf 114909770817677)) (node (lf 7583703057) (lf 95665028186136) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 1135012667535917120) (lf 114912858267791) (lf 114912858267791)) (node (lf 1076488969238724782) (lf 1004417079266902084) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10537361547) (lf 864780748316999696) (lf 1098999263142838308) (lf 10537361547)) (node (lf 31339772813337) (lf 8043537106642709839900) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327672045589) (lf 990896930509520904) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 74770012209160) (lf 2039929) (lf 2039929))) (node (node (lf 2214830105) (lf 113260637192270) (lf 990895278289027120) (lf 2214830105)) (node (lf 4362575925) (lf 7896071247040891846696) (lf 4362575925) (lf 4362575925)) (node (lf 138003407790235) (lf 122607492284452) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 747674506507878412) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1204357) (lf 1827007) (lf 7231889365801174908940) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1135043456478969976) (lf 1062964968028782640) (lf 88255274414891845003001860)) (node (lf 516155) (lf 1116985074618466344) (lf 516155) (lf 516155)) (node (lf 12839492374438441811996) (lf 120959097602084) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 11476885643) (lf 3440943) (lf 828743699055116308) (lf 11476885643)) (node (lf 4094042149) (lf 954842293356625936) (lf 9002947967751213940810) (lf 4094042149)) (node (lf 14698537163) (lf 1135026961187029044) (lf 14698537163) (lf 14698537163)) (node (lf 16040911047) (lf 134148203995184) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161240211) (lf 3490145) (lf 134148203610148) (lf 14161240211)) (node (lf 31339638579237) (lf 1135007169977434136) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 9150566961834990714964) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 1098987168514957382) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736230924) (lf 136350381572120) (lf 8707755006783841157158) (lf 85837127663781805736230924)) (node (lf 136902151184567) (lf 7822284264148849655836) (lf 136902151184567) (lf 136902151184567)) (node (lf 5839151127) (lf 1004413776973873164) (lf 5839151127) (lf 5839151127)) (node (lf 16846315707) (lf 6936741458422261956616) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 6936777489418304241676) (lf 4630618117)) (node (lf 127005338427527) (lf 7822122127965194256400) (lf 7674692312553558081592) (lf 127005338427527)) (node (lf 141300197728441) (lf 837765195719196718) (lf 141300197728441) (lf 141300197728441)) (node (lf 778319) (lf 891817740720455718) (lf 778319) (lf 778319))) (node (node (lf 1171471) (lf 3391803) (lf 9002812830075578630164) (lf 1171471)) (node (lf 61026049810471) (lf 864776894657298456) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832722061) (lf 963870382258569270) (lf 14832722061) (lf 14832722061)) (node (lf 8255266891) (lf 1004406083345154104) (lf 8255266891) (lf 8255266891))) (node (node (lf 116558702747794) (lf 3178869) (lf 882808885621522468) (lf 116558702747794)) (node (lf 64325524299813) (lf 113256140750872) (lf 64325524299813) (lf 64325524299813)) (node (lf 133605361377491) (lf 1135026961187209306) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 1098993765584724050) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8117414157133615939724) (lf 864783498371137576) (lf 7674692304856976687146) (lf 8117414157133615939724)) (node (lf 94905178124558541550665754) (lf 981870488190664732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510272537) (lf 122605479002132) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792889672658288700) (lf 9002812823478508863496) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 8117459182130410602508) (lf 13355786375)) (node (lf 31339370061833) (lf 7084333429808762830864) (lf 9003074058645175894072) (lf 31339370061833)) (node (lf 11953940565910645915652) (lf 1135002771931267118) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 860290894329774122) (lf 1876163) (lf 1876163))) (node (node (lf 44531361882121) (lf 3342661) (lf 8707800032884510294036) (lf 44531361882121)) (node (lf 3288719377) (lf 92365419511832) (lf 3288719377) (lf 3288719377)) (node (lf 1062970471896088716) (lf 8043735284817523802176) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484331) (lf 1004417078730031164) (lf 16980484331) (lf 16980484331))) (node (node (lf 31337759285257) (lf 3539325) (lf 1098987168514752548) (lf 31337759285257)) (node (lf 101717107859607) (lf 1117012562409111576) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995624981) (lf 860288693024784392) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 8707493781512778776584) (lf 7986798647) (lf 7986798647))) (node (node (lf 1826977) (lf 927843788759089210) (lf 1062947375842476080) (lf 1826977)) (node (lf 9224227823600260169882) (lf 92365419610152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398278219) (lf 1062954525352886292) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 9002902895471056437256) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 92918464454789) (lf 3260709) (lf 828743699055018004) (lf 92918464454789)) (node (lf 129205167022219) (lf 9150404794865009737744) (lf 8707755023276515573828) (lf 129205167022219)) (node (lf 581701) (lf 963875879145439284) (lf 581701) (lf 581701)) (node (lf 7852564549) (lf 122608163455024) (lf 7852564549) (lf 7852564549))) (node (node (lf 936828446616682632) (lf 3277139) (lf 846770192460890148) (lf 936828446616682632)) (node (lf 62126769446929) (lf 105557411659800) (lf 62126769446929) (lf 62126769446929)) (node (lf 131405532717199) (lf 954876377143345230) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242032) (lf 1004423676336767044) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14698111123) (lf 89619862257680) (lf 8707628905994274553894) (lf 14698111123)) (node (lf 66524816023607) (lf 783712100559470620) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510330785941) (lf 860268902083624972) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554745) (lf 882780298319003656) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 2214797329) (lf 116559172075604) (lf 936856480001851440) (lf 2214797329)) (node (lf 68723839311901) (lf 9298023796645367906344) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029609626) (lf 105015977410596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 846753699786424332) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1335431) (lf 8658067569) (lf 8707628891700623392780) (lf 1335431)) (node (lf 56628540153895) (lf 79168327057424) (lf 1099008059235991600) (lf 56628540153895)) (node (lf 1564859) (lf 837765192095268910) (lf 1564859) (lf 1564859)) (node (lf 16980353243) (lf 134153237332004) (lf 16980353243) (lf 16980353243))) (node (node (lf 15944059559941) (lf 3162419) (lf 909808493555744788) (lf 15944059559941)) (node (lf 7315365937) (lf 981863890047156240) (lf 9003074071839315427408) (lf 7315365937)) (node (lf 14698504331) (lf 138546787516468) (lf 14698504331) (lf 14698504331)) (node (lf 15503777959) (lf 860290894866645042) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3228003) (lf 891810587452260388) (lf 29139004497941)) (node (lf 33538661834773) (lf 102262098051096) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027440272) (lf 1135023662652194900) (lf 14027440272) (lf 14027440272)) (node (lf 2007157) (lf 1062960575552520266) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186381) (lf 819744752848519196) (lf 846770192460939306) (lf 103914386186381)) (node (lf 1116998273120780456) (lf 7822347314543632957468) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 135804116066455) (lf 1004423672578670604) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 828737101985349640) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 7674674273965792755724) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 9297861653864642740240) (lf 9002893914660080746552) (lf 8486322021408760414342)) (node (lf 9445602264933595545760) (lf 9150449847353957941294) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510321745) (lf 945860936248999974) (lf 6510321745) (lf 6510321745))) (node (node (lf 81605370723237347941498886) (lf 3522875) (lf 7231970434992514236436) (lf 81605370723237347941498886)) (node (lf 91277957943850287122137102) (lf 85768349646872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027366541) (lf 7822284280641524072506) (lf 14027366541) (lf 14027366541)) (node (lf 15906726091) (lf 891817741928415288) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3252619) (lf 990895278289027108) (lf 1237015)) (node (lf 1499191) (lf 981901273039798296) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 105013293342740) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 1098999263142862940) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 270359) (lf 102265520603188) (lf 8707746001783609655338) (lf 270359)) (node (lf 138001394393267) (lf 1134992876326748188) (lf 138001394393267) (lf 138001394393267)) (node (lf 794709) (lf 828743701672427540) (lf 794709) (lf 794709)) (node (lf 139105067245805) (lf 9002839845076273135624) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355901063) (lf 3326229) (lf 8707773006888699510796) (lf 13355901063)) (node (lf 101716168335497) (lf 9297942718657935556624) (lf 9002893916859104002108) (lf 101716168335497)) (node (lf 1026937276495052932) (lf 864791188308672564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 1004413778987139114) (lf 1892547) (lf 1892547))) (node (node (lf 82209907429036952849072140) (lf 3260747) (lf 9003074038853966594068) (lf 82209907429036952849072140)) (node (lf 35737416622097) (lf 95661001654296) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028331806795) (lf 9298113881832055013440) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211023) (lf 1062954528037240892) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410057) (lf 3506559) (lf 1062960569982205988) (lf 3825410057)) (node (lf 7010591510958326464662) (lf 138546787385368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820741) (lf 882780300131205128) (lf 6241820741) (lf 6241820741)) (node (lf 16712130775) (lf 666607514862911496) (lf 16712130775) (lf 16712130775))) (node (node (lf 1826971) (lf 102265521045562) (lf 891813885987192880) (lf 1826971)) (node (lf 35738222026781) (lf 7600878305864728363048) (lf 35738222026781) (lf 35738222026781)) (node (lf 104576584825608357357895706) (lf 1099000914557960212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 666609713080860684) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 92368171745412) (lf 3211559) (lf 909808493555646484) (lf 92368171745412)) (node (lf 1053944578863022218) (lf 864770299735310352) (lf 9002956971651933814852) (lf 1053944578863022218)) (node (lf 581641) (lf 1135012667535654964) (lf 581641) (lf 581641)) (node (lf 2007269) (lf 108864469516336) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 3391835) (lf 990885382684229668) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 119852807651352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297806) (lf 981897974907617358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132188794928) (lf 1098986074036666436) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 8043618171440365453450) (lf 95668450738200) (lf 882796790993518630) (lf 8043618171440365453450)) (node (lf 35737953542185) (lf 837755296490618908) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007206597) (lf 1004396184787566604) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114361) (lf 945830694041714696) (lf 16712114361) (lf 16712114361))) (node (node (lf 6509830161) (lf 1135024762163740739) (lf 1098986069003108400) (lf 6509830161)) (node (lf 8389107741) (lf 8043735271623384268840) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057755) (lf 107758515421220) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 936825693676011532) (lf 2105583) (lf 2105583)))))) (node (node (node (node (node (lf 286725) (lf 2056415) (lf 747674507178983436) (lf 286725)) (node (lf 303139) (lf 10939662432) (lf 936859778536783920) (lf 303139)) (node (lf 105565801365660) (lf 8043744278822639026216) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725987057749) (lf 111063492804644) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 5033517067) (lf 3424553) (lf 1098959680723779604) (lf 5033517067)) (node (lf 7315267627) (lf 8043708236831480463376) (lf 9002920943954426413126) (lf 7315267627)) (node (lf 1663051) (lf 981901273039798324) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 115461539381296) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3293533) (lf 107756703318052) (lf 10134659219)) (node (lf 133603213598867) (lf 864791188308672536) (lf 133603213598867) (lf 133603213598867)) (node (lf 7583965263) (lf 1135020364117442638) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 1004417079401119814) (lf 7718199347) (lf 7718199347))) (node (node (lf 51129237020685) (lf 116553870237720) (lf 1098969576328527910) (lf 51129237020685)) (node (lf 66524279119897) (lf 1134992876326256668) (lf 66524279119897) (lf 66524279119897)) (node (lf 990909030104334484) (lf 860288693293219852) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615675) (lf 6789149491433807593480) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1089541) (lf 8657969217) (lf 891789696731316236) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 79171279847440) (lf 7305793456577180106802) (lf 88859811120682653817520134)) (node (lf 35737953509409) (lf 95665028235310) (lf 35737953509409) (lf 35737953509409)) (node (lf 139103053717661) (lf 860285396503117862) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 9731940491) (lf 3359031) (lf 1098959680723877908) (lf 9731940491)) (node (lf 7315365901) (lf 1116971880479064080) (lf 7315365901) (lf 7315365901)) (node (lf 14027415749) (lf 864791190456238134) (lf 14027415749) (lf 14027415749)) (node (lf 15436906664) (lf 1004413779524010034) (lf 15436906664) (lf 15436906664))) (node (node (lf 83418980840616371656237074) (lf 3375473) (lf 846777889042399268) (lf 83418980840616371656237074)) (node (lf 33538930286629) (lf 981890277923356696) (lf 33538930286629) (lf 33538930286629)) (node (lf 102158438002440724053245970) (lf 9298140915524447191126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 1004423677142073424) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914386137229) (lf 89620667432988) (lf 1062942977795948586) (lf 103914386137229)) (node (lf 1531963) (lf 8043735265026314502172) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 105013292859412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889558125) (lf 990866690986606600) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 8117414146134136815628) (lf 13221666949)) (node (lf 22542605918217) (lf 7822176171160722800656) (lf 8707773031077955321912) (lf 22542605918217)) (node (lf 614467) (lf 954858784957300782) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1099000915765919782) (lf 876647) (lf 876647))) (node (node (lf 11745222795) (lf 3473729) (lf 8117450179329202356244) (lf 11745222795)) (node (lf 855780147877691534) (lf 92362466721816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832672909) (lf 981886979791339578) (lf 14832672909) (lf 14832672909)) (node (lf 16846250155) (lf 1098983324787834936) (lf 16846250155) (lf 16846250155))) (node (node (lf 5838921751) (lf 3219847) (lf 1062957271447273508) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 981902372551442456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 74773166325768) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 6272523563778688778248) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 778267) (lf 138549404860468) (lf 9003074050948594499626) (lf 778267)) (node (lf 138001260109995) (lf 783718700582027304) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120868889) (lf 1004410478975811604) (lf 8120868889) (lf 8120868889)) (node (lf 139105067049149) (lf 9002857859474782650376) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1677795333) (lf 3522845) (lf 8707809035685718540300) (lf 1677795333)) (node (lf 1400875) (lf 963849490866274320) (lf 7748569363040101335100) (lf 1400875)) (node (lf 118211393151111) (lf 100063074762804) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 1099000916034355242) (lf 1990851) (lf 1990851))) (node (node (lf 114908697059465) (lf 3490127) (lf 882796790993436708) (lf 114908697059465)) (node (lf 7583703081) (lf 954858784151683096) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644899552838074382) (lf 9298140903429819285568) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 891820484734795844) (lf 16040911055) (lf 16040911055))) (node (node (lf 3959644179) (lf 89619861766160) (lf 1098992666072973348) (lf 3959644179)) (node (lf 1515577) (lf 7084306414808068325404) (lf 1515577) (lf 1515577)) (node (lf 7852433429) (lf 936853734980976648) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826959) (lf 105564055928896) (lf 882808885621522480) (lf 1826959)) (node (lf 4094124061) (lf 837761896110571560) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855819) (lf 12818186276) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 7674512144379207122956) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023615) (lf 765688905688498188) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 138546787385411) (lf 1062963868517138480) (lf 1400995)) (node (lf 138551150198940) (lf 981877084186689576) (lf 138551150198940) (lf 138551150198940)) (node (lf 12839492374438441861204) (lf 122609505796132) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 13624254603) (lf 3457325) (lf 6789167512429386874900) (lf 13624254603)) (node (lf 4093992973) (lf 7896161305839299887120) (lf 8707854103567829532742) (lf 4093992973)) (node (lf 12175256455500754599946) (lf 117654187327540) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023655) (lf 129755190755376) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 3408225) (lf 115454224236580) (lf 12013723795)) (node (lf 1089973376418857106) (lf 100062001020952) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434513) (lf 9298122900026426048596) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 1004423676470984774) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663781805736280084) (lf 10939531288) (lf 8707709970787567370278) (lf 85837127663781805736280084)) (node (lf 66524279021593) (lf 7084387479601361141788) (lf 66524279021593) (lf 66524279021593)) (node (lf 1098999269653250196) (lf 882810539720867852) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599003) (lf 8707610875103090622472) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630585349) (lf 17249018049) (lf 990868890009862156) (lf 4630585349)) (node (lf 100616656707719) (lf 6198808649475800924176) (lf 9002947954557074407474) (lf 100616656707719)) (node (lf 96718788228421268288176160) (lf 819750797209681966) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 794719) (lf 860290894061338662) (lf 794719) (lf 794719))) (node (node (lf 10537279629) (lf 3522871) (lf 7305712375291212873748) (lf 10537279629)) (node (lf 11068532865974057336844) (lf 85765396856856) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 15906463941) (lf 954863183003811894) (lf 15906463941) (lf 15906463941)) (node (lf 1925227) (lf 1062972119552196658) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670547) (lf 3482023) (lf 990893079265738788) (lf 117108525670547)) (node (lf 64325255864357) (lf 1135012667535654936) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211795902611) (lf 119854284406874) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676543674628493180980) (lf 1062964973599031378) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6936696433977169445004) (lf 92369915904040) (lf 8707691958588081111082) (lf 6936696433977169445004)) (node (lf 67623924883483) (lf 9298113862040845713436) (lf 67623924883483) (lf 67623924883483)) (node (lf 5839167513) (lf 860280997248581652) (lf 5839167513) (lf 5839167513)) (node (lf 68727329235005) (lf 7231925392399170682888) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 7453376395475658784780) (lf 9597689991)) (node (lf 31339370061861) (lf 783705503489703952) (lf 9002947957855609290808) (lf 31339370061861)) (node (lf 1663171) (lf 981880382721572910) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1004400584847409194) (lf 1892581) (lf 1892581))) (node (node (lf 13892968591) (lf 3178821) (lf 8707754996888236507156) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 954855485616750616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990906280788394124) (lf 927847083871420480) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8389501035) (lf 1004410481660166204) (lf 8389501035) (lf 8389501035))) (node (node (lf 14429642887) (lf 3441021) (lf 945864778902454308) (lf 14429642887)) (node (lf 101717107957927) (lf 1135024762163740696) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933397) (lf 105012487651336) (lf 5704933397) (lf 5704933397)) (node (lf 8121147479) (lf 7453115184498247565320) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319063) (lf 100066497658934) (lf 891810587452260400) (lf 1319063)) (node (lf 9224227824150620029098) (lf 864783491727261736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 991257) (lf 1004417076045676564) (lf 991257) (lf 991257)) (node (lf 141304224653533) (lf 9002893888271801679880) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2751668233) (lf 3490079) (lf 765693303332306964) (lf 2751668233)) (node (lf 102816082649227) (lf 7084369458605781860368) (lf 9003002003250161090620) (lf 102816082649227)) (node (lf 1035945575395639430) (lf 102261024309300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 122607894986800) (lf 7852630117) (lf 7852630117))) (node (node (lf 114909770817673) (lf 3162451) (lf 1062940778772611108) (lf 114909770817673)) (node (lf 35737416572945) (lf 1116988373152940056) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405666967695) (lf 1116998268758130752) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856716849) (lf 945863686705791044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550643867) (lf 927831143100301328) (lf 1099008059235991588) (lf 12550643867)) (node (lf 66524279136309) (lf 756690505747988508) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327135043605) (lf 1062924286098661384) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131065) (lf 801715503818375176) (lf 8121131065) (lf 8121131065))) (node (node (lf 2214830097) (lf 113262784675918) (lf 1062952873400696880) (lf 2214830097)) (node (lf 35738221977629) (lf 864783493874843688) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675210) (lf 105015708942372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 765688905285795852) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335429) (lf 9445859000902036996286) (lf 7305676342096147333132) (lf 1335429)) (node (lf 1368103) (lf 702640708586242064) (lf 1098993765584617520) (lf 1368103)) (node (lf 516151) (lf 1134999473396383784) (lf 516151) (lf 516151)) (node (lf 14832853205) (lf 122610311200804) (lf 14832853205) (lf 14832853205))) (node (node (lf 13624500363) (lf 3457327) (lf 846758097833033748) (lf 13624500363)) (node (lf 3288637453) (lf 9298113855443775946768) (lf 9003074068540780544074) (lf 3288637453)) (node (lf 15772278987) (lf 7516979252) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 134155384815664) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161436819) (lf 3514795) (lf 828760191729549348) (lf 14161436819)) (node (lf 31339638579221) (lf 864793387331960856) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192721) (lf 9298140914424935563348) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 1099000917913403462) (lf 16846315699) (lf 16846315699))) (node (node (lf 86322065875085) (lf 136352529055768) (lf 8707800042780114944038) (lf 86322065875085)) (node (lf 136901614297257) (lf 864776896805077020) (lf 136901614297257) (lf 136901614297257)) (node (lf 7986667591) (lf 1004417075508805644) (lf 7986667591) (lf 7986667591)) (node (lf 16846250203) (lf 7674611221371986198536) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 8707664920497642422284) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 8043483056850111528976) (lf 8707709980683172020280) (lf 6715398561535624495238)) (node (lf 141300197728417) (lf 7822284274044454305838) (lf 141300197728417) (lf 141300197728417)) (node (lf 1827035) (lf 1004411579695415334) (lf 1827035) (lf 1827035))) (node (node (lf 3154255887) (lf 3440955) (lf 7305739396888977145876) (lf 3154255887)) (node (lf 91276186993368266130636814) (lf 954848888546885656) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906463885) (lf 981884780768084022) (lf 15906463885) (lf 15906463885)) (node (lf 7181262891) (lf 882810542673657912) (lf 7181262891) (lf 7181262891))) (node (node (lf 116558232961156) (lf 3277173) (lf 891816085010481188) (lf 116558232961156)) (node (lf 64325524299797) (lf 113257214492696) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410953375891) (lf 136347495825504) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 1099000918718709842) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117414155484147122316) (lf 92369916264488) (lf 8117414162626811232298) (lf 8117414155484147122316)) (node (lf 94905178124558541550600218) (lf 9298140883638609985564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 991319) (lf 860285395295158292) (lf 991319) (lf 991319)) (node (lf 114852675792889672121417788) (lf 7674674271766769500168) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3227925) (lf 8707754992490189996044) (lf 11208351879)) (node (lf 89462576903014139050622984) (lf 783705506442493968) (lf 7305793462074738245692) (lf 89462576903014139050622984)) (node (lf 15369674949) (lf 1116988373153480750) (lf 15369674949) (lf 15369674949)) (node (lf 1876131) (lf 882810541734133802) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398541) (lf 3162443) (lf 9002947938064399990804) (lf 44533509398541)) (node (lf 7583703087) (lf 92366493253656) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472298741900) (lf 954868680561950784) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980484325) (lf 945860937725395004) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677893641) (lf 3359103) (lf 936859778536783908) (lf 1677893641)) (node (lf 135802102669479) (lf 1135026961187029016) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 1004403881100640264) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 9002641686692668473352) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269911) (lf 954865386523361338) (lf 1098976173398310960) (lf 1269911)) (node (lf 1548349) (lf 92366493351976) (lf 1548349) (lf 1548349)) (node (lf 67626206978123) (lf 1062972117538930708) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664527037) (lf 8707800026287440527368) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 756683911430455428) (lf 3309861) (lf 846758097832935444) (lf 756683911430455428)) (node (lf 837765199679471754) (lf 7822257235954015617040) (lf 9002902928456405270596) (lf 837765199679471754)) (node (lf 4765294601) (lf 105559559241780) (lf 4765294601) (lf 4765294601)) (node (lf 7852564517) (lf 107764957872176) (lf 7852564517) (lf 7852564517))) (node (node (lf 936836693155233932) (lf 3293523) (lf 882798990016725028) (lf 936836693155233932)) (node (lf 91882494649641645491159056) (lf 113254932578328) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 131405532684431) (lf 954876378217087054) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510795824) (lf 1062957277017636932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550627467) (lf 1116982327450206224) (lf 801731996492890150) (lf 12550627467)) (node (lf 31339772715033) (lf 7822203199355556839452) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470319301) (lf 105012755988492) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130745) (lf 891787497707962376) (lf 16712130745) (lf 16712130745))) (node (node (lf 4362346521) (lf 117658683703382) (lf 945863679390810160) (lf 4362346521)) (node (lf 4094074909) (lf 927833888658145320) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956382669815962) (lf 103360468844580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 882782497342259212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1204363) (lf 8658067553) (lf 801717702841729036) (lf 1204363)) (node (lf 30239724199943) (lf 819734300642705424) (lf 6936804531906789441586) (lf 30239724199943)) (node (lf 1564855) (lf 864786790262145070) (lf 1564855) (lf 1564855)) (node (lf 14832853149) (lf 134148203995172) (lf 14832853149) (lf 14832853149))) (node (node (lf 1140957189) (lf 3195187) (lf 936830091722620948) (lf 1140957189)) (node (lf 7315267597) (lf 9298140877041540218896) (lf 9003002015344788996178) (lf 7315267597)) (node (lf 15772246155) (lf 7822257256844736544822) (lf 15772246155) (lf 15772246155)) (node (lf 16711999657) (lf 1004406082942500914) (lf 16711999657) (lf 16711999657))) (node (node (lf 46731190542357) (lf 3260771) (lf 936846584397053988) (lf 46731190542357)) (node (lf 64325524299827) (lf 1116994970222805016) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728595) (lf 1117009263874408532) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 1062972121162809418) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88521223348365) (lf 837759151358033948) (lf 882798990016774186) (lf 88521223348365)) (node (lf 136352328261814) (lf 8043708243428550230044) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568553951430) (lf 1062954524816015372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 846751500763267080) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 8707691942095406694412) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 6420223621556246741008) (lf 7674737348549831868472) (lf 8486322024707295297670)) (node (lf 1153027620231151776) (lf 9298023799943902789678) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 106390194929471084095471648) (lf 990896932522786854) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 9731956875) (lf 3350935) (lf 7674692292762348781588) (lf 9731956875)) (node (lf 96218744414351) (lf 85769423388696) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611409) (lf 864793389479493690) (lf 15906611409) (lf 15906611409)) (node (lf 15906726059) (lf 1004411580903374904) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691192343) (lf 3375481) (lf 1062952873400696868) (lf 3691192343)) (node (lf 31339772796967) (lf 116554675683352) (lf 31339772796967) (lf 31339772796967)) (node (lf 8043744303020015894674) (lf 630578720997998600) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461525) (lf 1099008059235991647) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 270351) (lf 105564055535668) (lf 7674737340853250474026) (lf 270351)) (node (lf 103916399583387) (lf 783718697629237288) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120967253) (lf 1004403881905946644) (lf 8120967253) (lf 8120967253)) (node (lf 139105067245789) (lf 7231970428395444469768) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 7748569336651822268428) (lf 13356032135)) (node (lf 12416524455) (lf 819734300642934800) (lf 7674737350748855124028) (lf 12416524455)) (node (lf 1630279) (lf 927841584031383604) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1004418177033715754) (lf 1892515) (lf 1892515))) (node (node (lf 82209907429036952849072136) (lf 3293515) (lf 765703198936973348) (lf 82209907429036952849072136)) (node (lf 62126769446959) (lf 819750793317302296) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523139599) (lf 963875879816708160) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584210991) (lf 1062972120223285308) (lf 7584210991) (lf 7584210991))) (node (node (lf 84626873552489231146975240) (lf 3539327) (lf 1098989367538040868) (lf 84626873552489231146975240)) (node (lf 9076653869361651925158) (lf 136347495825432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852499029) (lf 1004410478170505224) (lf 7852499029) (lf 7852499029)) (node (lf 16712130743) (lf 6567707497755597504520) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237135) (lf 1116994973108994106) (lf 936849882931986480) (lf 1237135)) (node (lf 68723839311931) (lf 7822239234749645635624) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139091) (lf 105014500835364) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131196) (lf 666609713886167052) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 92368641532038) (lf 3227943) (lf 936830091722522644) (lf 92368641532038)) (node (lf 8633913991695749628042) (lf 864770300809052176) (lf 9003002007648207601732) (lf 8633913991695749628042)) (node (lf 663621) (lf 954876376337989684) (lf 663621) (lf 663621)) (node (lf 1876165) (lf 122608834625584) (lf 1876165) (lf 1876165))) (node (node (lf 3422724115) (lf 3490139) (lf 1062942977795899428) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 6442876952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125265038) (lf 9298140911126400680014) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990771) (lf 1098986069003329604) (lf 1990771) (lf 1990771))) (node (node (lf 1286173) (lf 10939170840) (lf 891803990382477350) (lf 1286173)) (node (lf 35737953542169) (lf 864776894657495068) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510330671253) (lf 105012756086796) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018041) (lf 990866690986508296) (lf 17249018041) (lf 17249018041))) (node (node (lf 6510092321) (lf 119857706958938) (lf 936857579513495600) (lf 6510092321)) (node (lf 106115557187741) (lf 954855486422417448) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555816989) (lf 122608700391460) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 945832893064970252) (lf 2105567) (lf 2105567)))))))
set_option maxRecDepth 524288 in
private def p37947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d9e1019366a5f718e497d531d84224c72983c41f260d4f8e33e8742a7c344542b79106a7bf02bc9b453dd81fe0bf49ac812aa7b724d4396485f9286217a165c237047a1a5c16553d98da23eea435c86b03954f5e32d8742910f250c44353d5808e04ca454c94311514f4e39688d3127122169a38884a7a3080c21f53cf90b624e29e6c17902754f2e02f869d08e14f2606580c700494f1e17282e714fd4f162a685670ac643122a0c4510a814f0e0f98919031e219e4668866831b063c153818ca7830ba41758a4aa77f1e441e7445d808211729dec5c70b7e16b45a44941928625021c5c38b277a2b2c1ba8ac8a77b0e341bd8bda87170e3c1bc838b160d4eee34986a4a773432c2a7927ca7671fec40187dc8a831c642a04bf397e64eca9dbd1fd214e156490b4541822e15029dac44f0d9219aa1e8c41d07a132ae029807697e72fcc1c4837317c92fce5f9837719554ece5898ad906e22cb29d8c10d0a854ebe70b85491c254eb6029823ca75718dc31c853c85fb082c17e53a9853a0a9c7f853a788a204342a053a58f220f429d1c82d08794e862288540907f242c41f539f86c6053403e539d889a1a4423652e3841a1a4c11c4891a5c622429cdc0b705794e6610084030c524e521e9c41d07a54e5e20e879107a54e560b781b4a7271b2404b827ca723206c39087b4859b1084166538f8836080c21c538da71a4074809828720914076952828320394e368079023052240c29c5c2c927131ba4372866aa11f05740ab8fe09f2742540ab8f9c98f73e4c0ab908e98d34b149c48c7b18ba0e346344c7b86e60dec63d5389a58a2c0c579837515e94e1e20e870b0e1e0f529c2c03527014e0e3a2870d0b0d4e06338845491a7242c469485b9216216a9bfc38f0e594df646a885d917e21729bdc6590cb61e72966c69d25994de6091818ea6ef19ec349933ea6eb20b43f14ad38bfa2b4a9b9c517104a1b7c9b8c91326df24bc49686faa6db1b7c20c82e1016e0aea9b5c94b129a24a29b4c0c301ed4d9e2029365905a10fa9b1c82108594d8631788250a2e18fa9afc205087d4d7633d9146a6b7441c3789144a6b303ec42a5357a67e20ac40b5355889a18ec31c8470a6a71ddc3bf8816913b055c2b3812881f7251444e40f581f6074407a535182ae42629a7c0c501e54d369a686770ce64a029a6d1470cde4522873c2510496439a8bed107048e45f29a5c1170a890d2620b8348a693113402c80cf08e10c1601292d1060a0d82998c63925a600940b581e8a657104c412932b266223049a3c95911214d160ab9071048e42229a1c90f10c325344305341a5c6238a99fc78d0f1619aa99ec2052677030c07c5339a21a46041238fa4a66f1b04376423b841a08ea966c20d2599110620d882f072a110299ac41b08814cce33e877d0d4917760b285dca6631b7c10c82bc89fb18ec06784fca65f1e4c29885f2a64f18bc0ff93270c7e4cb64648915922e2452995c41706e24c9a994c20501f14c9e0ff8430a64b105c10c86df057a07241a5532380864ba401253218f1205a41da531f8e761f8298ec719022e0c320dcc0c3040a03c20dbc1b7039a06e298dc3250ade03fc095487390e620ee4a3883aa633010c0d38132a62f1954327846ca62b1eac2b6872ea62702cc0cb819f03d14c46028804f00224c34987c3bf03d14c360d180e901654c2e19a93098f5a1cba419c833126e1cba983c76902a20d82982c019002601e2981c019002603ac03c53018cea00e42b78454a5ff1c5c3cd830ea5fb156c080812aa5f71da40a885a2a5f304ac97bc87510b3249442c52f58ee61de440b52f383a2073c166880b06c504ee3c785f2826b04ec00a8134a5e34bc414c82971ea94bc67a2829f1f01020604680b280ff0204008807ea5df4ba409952ed82ba1dbc51552eb8cd61bb43858816a5d3042408381e8a5cf22744a2893489fb1bac27e52e588420b2a3f3c63b0dd614023f2c7e50ff21f9a95bc211256d220e31d84fc907320e444152e392b2249a970c93511af251446b52df899212f48b252dd816623d600f813291bf20cc47a489f91b624f4479487d90fa251c44f42c788420b1a41bc83711bd4b6e33f8ff690f7251443d52d98896117296bc0e125ab244c427c92f109d4b4e0a5814f00494b460a68149004910fe20d843ea59f1e3c0b885f2a59b017c11e52cb87fe080c21f52c9916625644a4442f882610ba963c10b06191d2e039807500491d163a586530e894b1696292c7070e0dbc58352c7a58a32ac1b68b2ca58b0e041b4837f16254b0e960900f054a469a960c299052e0a0480e52bf9fe2444c14990f0a57b45bc88a829f20094aee2e085bf0b522d3295cc3e119794ade085870f06194ad60e781d703694ace0e881d903694abe1a7839ea443083432d8303047d487e910921f255e450418a9224a44348841958313064e449291cd23906560c9c88a52b190021fe40b783d0a55f0c641979118a55b441419191caa43f487c910d221063e0cd488b5221a2660c6c9105239a2060cd48f2521fa24e487c1919238a557015c02d81e89a4b34942df85ad1a45349669885a91a494aa60218138a54f152c2ae90d89e874a9c7a18029005a3f727a1d2a71eb200cc7a152a7805600c401b8f44a54b0a9c14e8291201d4a8e148829d054643c2950c1ff0859) (ReplayFast.packedGroup 6 0x4d3aa38c03f26560092a37c1d901f151b63648882a7f31e3c9fc546b8b064b629edc1ff27b551a601f9467821604daa32c6510cc21d1aa05c27b04ee1b24a055463885e064443288c8a8c302e406e545f8dba02e4992545da3d640ac150910ca8b708c41808024a8b305ac0b6874aa66302ac998543782c650daa2bc16b02da0092a1bc3eb286d51561029364a8a701b437b931f01c1514649386f8a89f05bc9cb544d82d604bc0d9544b8ff6200c3f1544984d24672a23c761102d1c4e3898816a88b015403c54438d8e09faa20c79907a550fe1fa8821085d50f6305881f0c7d4dce1709372a87720141e9543982c650de3c383b6a86b1afc13c5019852e4062a19c821286310bca17c7b7285b2494461542b82e24fe2a14c7f90ffa17d42f993930a664f249725427816204c40d85377904a4ddc9b05425890e138aa0fc0a1283d508e16382cd0dca09f2a10c87911a9507e17680b704d203749b6884da68e2132a0ec0bb09c9506e305884ea7bf1e6c2fb484f83e6145c17680a126c24f7c48981c5109e0372a0cc51705ea4f6a9e6c6dd2799505e7fe9019050240aaa0ac0150619504e16e80b7282310bc9f680dca81b1e54a06540f818203e2a06c173060e0f52a05c17b0be921ae430886aa8131edc4aac86712a9501e0b48789076d5016029823aa2e30a348b85403a6ee18faa00c69304754ffe9f6842ea7fb1a4427c53fb82e217d29fcc4950be94f7e0f993dea7ef126404c53f582f61e6c2fa47eb823e063a37ec80b0b491bde37e87eb0ded4fce0f9863ea7e307c49f7c827085d4fb642888c8a7d7030c97253e9905210ba9f3c6d70e7e1f729efd361268606429edc829085e4cb6996863ea79b02e427153c782c606429dcc6dd08c21392499c8cb12654ea601e932b00f54e7e31f891512614e6e37592e4857b1b8415e4c998d264eb2444c88912652c0e58185cb19314e2e46f88d0a70323bc9ed45db8f0a176a9bbc7b7124a243a9b1c8d310d14cae027805103d1003e0078868a64f19ec35252d78a2e4b5c9b0491d83962472992c0dd0df24c7e429893280ef006403b531b9242193298ad1070cea4452989c55721314c4649686f8a61b045c38c830ea617010c9894305883e0c12979c01926210b2e10682caa543107c9cf517d88424e2a873c2db264940769e293b897e70a6c80e495fa1ce45f244ec02b11392576178932a92b719bc98a49598cee4c2a4abc413264d253610193de92970b8c9e3494785464ea24a2c41927350e2e1c58bf2928708349bb493d88264d8a49bc4432701177631885dc925f074c9794917807a4c32485c039263523fe415931e8863104c21842bb88320aea31fc62f0c7d0d2e20b834a844f082411342238412088a112c209044908861048220857b106415e42b788320ada248c44709210d3620b834c868f105c1a34345882e0d121d9c41507650ae620c82b8842b081c10a42ff84160bfa466c413254110b6209842c8857104c215445588861152293c4490a4d148e22485228a4b112429244e38c6a138a465c8cd119522f646688bc915f23344574889919a2222429c8cd10a5072e48b81ca90cb245c43248e7922e239a45fc91711fd214648b885090f322fc43c4849917e2122451c8bf1145003e485800e920f242c48348479216211a47bc90b11ed24b6497892c91cb24bc4724897925e225a447c92f111d22964a188a4924b25344a548fd929a23f245ac94d1169246e4ac891a906b256441a48e392b2238a459c9591165229e4ac88a69243249449b4905924a2412458c9251161240e49e890291b724f446d489b927a226a421c93d108502f64a380bc91f7251c47d48eb928e23aa436c94510d920c64a2883091df251447747f792b61fda48fc95f0fed24764ae87f69237255c3fb464d923e1932437c91d0c9921b648d864c90d3248432641cb90de072a425c86d039520d643481ca817b212c05e400f906a003a418c831001d0ec620a83b0876b10541da43b7882a0eda2edc6310bb5139e31a84e689c318d427044e58c6a1392247c447091d124e2238492891b111c2464529889214a2953c565254d4efe31b93cc88bb10749df444b8896117209dc63702754e8e20d93a2a75b08349d653b5841e4ed29d2c41d27494e660579398a76311449d8535d8cfe4d729b0c1fd26c14f961029368a6971c649a5530188864c0298bc055262d4bfe10892fea6431054990532f8c6e4cba967c621259d0b2621082c8859f108416745018c76140213bc20f04ed09ee107827a84f3083c13c45ef8c6e17ba252c44f09494b1e10892c689f718ec27d44f98c7613e227fc63b09fd0d7e20f835e86c7107c1b14365883e0d9229ec4510a790f5620e83d4879f10741e743cd883a0f3211ec20d047908e61068238847f083411f427d841e09f2184c21106110c36108830c8a8b11442a2453f88a214fa11bc20d046d11be226846e8b4f18e42d345a58c7216922d1c6390b450d7620f835c86c3107c1b052cb883a4b2a188c21106210c2e108830a861f0844187427f841e09fa238c44d08e111b6226846c88d31134234446b889a11aa2a1c4510a85167e31c859e8b4318e42d0443b883610ea21ec41b087910e620d84388bef18dc2fb45f38c6e17ca2f8c6370be117d631b85f4a79711349e553ab88a24eaa9c9c20f2725)) (q (ReplayFast.packedGroup 6 0x56463b686a2ab1f01c423b958d9cfa034c6c84e5185023944ab6c41d083e108413c956d04ed212e454884aab1703aca605547aa8e2f32ac4c6610e85561e386810d0af64e82ac2c011003604daac1c41d083e1084ac0c30b0612196c00d823eaaff107420f8efd1c563a82abec08d04fd124635b8490aaf700b40158da6aaf320c44388214aaef19dc1918214954716ec2e68a9895372a6c51585b515454bb606992ecaaeb287c1ba8a20aae720240ed85770afa17caab8c41f084255be34e805f047d55b632c8019047d55ae02a846eaad3021c35b8492aa9b1f6caa1c1ad081954f646984548e5321d44908728aa77107420f946b822e1c64188537f99de0dec6544e45883a1084aa74e41883a1084a1a4e3d8e0a03fc71e82fd114203ec42d893526fe04a271ec37706f2377e09493cf0e59352e6a58dde9c63069c2034e2b8e1e0c2a713c01f026d352e71e8e271a960c541918e2b1c8a1df47184e35883a106caa181349c6338f47138d4b062a38bc7154dab808e51aa6a5ce352a76098c6a5802d1c7a389c1208dab1c621db43be8e450cee1c14aad82149c6338d4717c41f08360e7a711c67f25b136aeab48e311c6a54ec1318d4b005a388c12085471b5621dc10a86770ce60a547228e411c5e1df43eb87449b57151c33f885b2aae54ec1318d4b083e106c6d5954d113a54f41cf55699c6a54ec13184831a95559e33e8746aacb06a495455638e1a1f543a4554f811a09daaa0c03702524bdc10a4e3f8d2211ba71cc707020a149a71ace2b2a7609040f0841f101e106c63495412a9e1a7c71c8e310cf2120c23a82151a9638d443b805508de216c2d18e3f1b56558601f857b2abf043409b4e3faa9a05642b281289c7319f4aaf954b25b2352c023815d090a36ac57c8e390ac212e471f555f883e106c634880903b6160c39d857d0aee36ac71f85f302b2557657f8afd95fa17f4582554f804e00ec01b8e3128d636aaaa0c41f083638ac634953f9002203c3c04e3daa76090420e841f08360c2c98e94b30e1e38f46d58e450ab60ce401b8677042a21d4490954f0eda0e7c6348e2aaa775504713953b2a7d556e3969545924221d2aa0cddf083e106caa0953f883e551420d8c5d179a1084a9f55598f3e05fc2055557808e4b62a9fd53f1835551620f841b07365512aaac6850895554e382872caaa31f5c204554f883a107c18586ff0e1e1cb4722554d883a107c07e80ff0612389aaa2d5450836551c715554b8cfe112aaa4c70d2761551eaa3837106ee2bd2aa3cac706e62f3aaa2cddf2a76389c20f841b2a830c54aa055438e76102aaa0c39b1c5554fe16c8e22aa77107420f953aaa7b1df4722553b861652cc3878dab1c8a0ce46ef5539882a1e1c48d5537904e07ec17a9410aa6b083c10682c8aa6714e42d347138e2e1c4aa98c7870f6d54be39b873f271154b60eb85f6aa5702bc10081b490e721cc10a552982f61e6c2f9552790561cec3c05525817e03040125523a7da10c2a90c76706c951860fe850d28c1547e3ab814706955476102951187325442a8dc2cd28461ff4965543987fa09a4a1c55198c160642a8bc8a9116d545689f8fc504a247baa89c60b180954464179334a6ef0fac9bb5323811a083c991550f8c0a180c68e4ba38a2214145d1550daa022d6aa85d50b20420a647f9550b854a0a7c8815509a07e0a5c89855078b76171c6855505aa022d6ca81c5b7169154062dc85cf1a5553fe2e485bd168553e62e594f8a9fb16c456854fb8da21eea561c5fd158553e62e485b11699045608a811103d153de020807ca9eb0a7c8b554f38a56167aa78c013003201f2a77c25f0d5153b620e816f03d153ae0b783d2a9d305c424d85f4a9cf2d8c2fe8b54a9cb1894a13816b0049538e41286d10f0a17f43db546d84f61b8ca3654e18dd6033c27f54df8516379a9fbc16d01924fdaa6ed10520460a2c8ce54a3828e528aa6dc1a125d153661db842f29af22d446154d5811a534e35f827aa89f100ca2753e983fe4fa2a2fc6290fc551460b793a4a81752740bd940b07a550263c494088d5b246ca2846ab8d56193c35652d5a5aa0372456c82503fa517a0e5c1470eae072c45683488463032c11882cca9a300f405954cf8a56168aa53c6eb294d533616381df06c9532e363827ca993070c1db54c7823a07b40c754c58f0a1edaa61c3231f55530601f8078a97f05241ae54bd858e09bc96854bba65601e2a5cc301279105ae0b5812f036152de17d9320a96b0bec1da54b382160c22a58c1510b49347e69b8b5f0b82347aa57cfa908ee480aa01c81f280552b69e482cca943528429588030be552ae228844f0be152a617d91caa94f033c166540984d24db4a0483b6a94b084c88154a38eae0d22a50c52b0be2168c24e92d2a93f13f49c9939aa93b12740bc85f4a93700fc03c9499803604caa49c4952925525e0a38757123952560ba81e8a9271fe43fe94918bea523e0ec8882a91b0e4c99a948b8ff61ff4a3e548992aa0642a04c8b511254dde0b1878728120642988c6d105da145c40f936126ee244c3f89310a90f010c040548592aa1ed2a41c0430165520617c8360a8ff07642fa547b84520b24163880b28f551f611482cd28f7077c1b154798d3a017c23754778a5611ba9cdc0cf273551d6375851ca8d719f4a355473815e) (q (ReplayFast.packedGroup 6 0x3112703c41d083639142048de30fae38641438de6921700e420e841b10b6234c4858e1d08121f5c49b8e189217107420d890b02fe101a622c6750072107420d872f0f3e10340bf812b10b2234422a40499aee01246f589591bea0c4c41e833f083e106c62e84251bcd256620e841b0aba38540d684068e8319843a040499bd620f419f8d77009219c433a8e191c3a31144ac4d918baa14a262dc0ff007204a49ac82fc988b0c5c6228da692b335b46f1841d083625641d495511be9256620e841f18b501266f5883d067e35dc20f80491b4e31146308deb009235dc6d38c4512b20d9c400841f101e106c6c8883d067e15ec7088707020a0bf445088f71c0716e42934c45883a106c1898e311be9256641e833f083e2bca024cdeb1aee25640244adf90722352024cd77107a0cfc703803d1bce01246228ade8093381c41e8de7049200e402480551c061a2c113953d11012b7e20f842108362c1c56f82dd143d381e41e8de704920d9c10b841f1a8a099470349599bd620f419f8367042e107c4ac80eb1bce351413282491c0f05545644cc38446192417e49599bce382c6f58317107a0cfc20f89591c321bc463349599bd60c5c41e833f083e10846b68de30566306a40ac959102a35da622c15500f23512614c83110a92056a9d841d083e108420d830929660c2c00f86610e1e09fc6f18c29081238446fd8da70ab2202420e88151002108420d8407035a4b3c70a858d0fba12dc70385d5198609a46224c29883a1984210827f1bc638747088dfb1b4e156441e8df5066e30a46ccc2b31bcd30a620e84210836308c60e8c1f0b1a0f7c1ee8c290c4e2dd24acc2f912b219e433b957e92b33c3478989592b1a3c4c78689591aea54ec6cc803b2a1a20f46b5c2431afd256674c89590eda00eca9d883d1ad615bc19c930111aa234443c8921042a1cb412187031d0d35ae01d883d0aca115446788d511a223bc42e8879120a4c246b582431d2535aea9d8f332b1e107420f841b042a0ccc1858ee1080e1bfc204817f035a149c3cf81251e7616d430a4959aa7625642ac856f26123cca4acc03b12b235acabe8d6b0076394420e841f065a3b1a6b5cebd107925664ac93091d260a047228e6492b3107420f89590dfe0c2a4acc41f08360e7419c803b2a76107420d824104c60854a8688751ad6248439784770f3e3c24348957b1e5e25644ad8ed72a863cb274cc41d083e0c2c6d986611d320a046d7558f81fa5672ac6d3091b4155f619c821510ee234c9804ec79c563b1aa86c3392a1a0852abdc67b0d454c2620e841f1c553c4e786953b05f220f47778dc5006e4c24789950d042a55c61218e76aa1b1c0c2ad810110e221dc43a88ef10b6248429381290b761cb2984c3392afd4bb62ad870326113c4e17c957e9e1b107420f94b29dcb085475ec243048a39b274cc41d084255f2728c2151b9354f443b4dbb9cae35c61598e769adb107421086bf2af9358604285d50925356e14c828d1c91352e0ac81289a8339dc2648e8e92bb0b541748c3a907f02ec4ae483d9a9655c420f842125c61a4c130825f048208fc00880491ada20fc7018d451bde369cabd81552b2e56646a0883d10b204a46ad959b1bf5356e2a38e229a8301c423b847b2b2637ec25e8e0a907f35b46a5841f08424b8c12f8d41107e19e43398d4b2ada356c73b8e8f1c9213241458d7e9ab7352cab68297050256846bd84c91cc53506ac18d411b760c8474c4d41865a567a41fc41f1a96108497182611ada3504120883f0429350601b957b1a8120fe7288d6d1a96107c2108693047e0044971825f04c255c443b885b107e35846a080371ae219f46a08d5508ea356c96c85470aee35ac0ac8f12907f21dc469883f1ada352c20f84210d2608fc02492e3048255c4abd8ebd1dca115423b95a91b9205542b5958f09823c32772cd4b1ada21dc75e841f08424b8cabd8693047e0124120957125da11f477252ed907e56bc0ae847d097a56340384f13820204a275ec41f1d7939469768e51083e352c75ec42125c6097cab8847d1d79394638e841f1a961084971825f1002203c20d8d918f0231a26b6c41f1a961084971824104be0984ab88f132b4a19dc6c88e511ab635846aa8d4f2b4e0cbc10a887711a6115423985691ace35b425f84c125e1394678995a50cee107c6a5842125c6090412f802d2a1a08541978e511cd95436ad2802d1b223c4c33b8d4b083e1084349823f0036004443b88d32a1a568c22a550dab56352a6c8cf131b224bb6400880f083e352c21092e304be1c743c081e104c255c42d28d550ede53e4a864d91ab622004407841f1a961084971825f1e261c743c081d304c255c40f284bd01e211f475e8e7d25da3642ad8cd4b2ae256be23e84851e0956b620d8c68ab4b352c20f842125c60984ab88e0308fa3512789c41f1a96108497182610d2608fcad295712b5a35c423e8f12ab5b006c0088583026d5696ad28d4b1bf656aead08e76ab4b120cad255a988ee120478255a5ab4a352aad3c03b005e3512ad2c41f08424b8c130957108ea3582ad1c547026d5686140956d1cad5676080959cab3f0c54ac18db6ab3b107420f953b06221c3c799559b883e108497182612ae2380c23b8d44ab330c5cac18deaab2f03fc0808deb2a763842acac76d0e59564e6f380d31aed) (ReplayFast.packedGroup 6 0x564e2bd8dc0ab1f014ca7b558d869e0c2aabfc6370c76023c252557d835604d296bc1fd25ad55e678f85d51e6134d669a8bbcaae315cc6e2486790ce247aab1c7ab0e4d557600f8138aab31c0c39655518a4233d269acd350bfe34e2aa6c10b0265550e25c8f06aa7b3c34702462b835618dc2c0862aaa1b1afc13e55078aea3702a31cde127963812703c70f0b02381a41bcd151a3617fc5d6400d8baa111c6b088dd106e237c434800d0a5150c62ec85d7123950b601f825d1ba54f3e31c863b1c8e4f2c78b537d8c7218dc6e45371808e4dbe34192d8a6ab1afc36c534b8d0a555a421c84301453d7e2ea8dea9e9b1c3c79dc10b061d35ae3878d6a9e67172c5d84f2f8b9a541a796c7031d324bf278ec53f2756006c32d93549e271ac447988df11b623442498003126d3c3631c863b1b5d20ce41988d09e13142c6894efd8af23702779c637175e345c2ff8d1c9ddf18dc31d8e11812e1b24252462b8fb218aa2acc70f061d112601881010892156470893849dcb00640594ee18b622bfa76bd42d0f653b1e1dc84089d7b18dcaae4e658c6e399275bc6390c6e36ea758c6390c6e18ec234846b0cb200642524ead8772101a750c365073d3a760948e99a79e1cba5abc50d03fa02e4174941095772aec74c8b510c162d5a74cc5ff0c0a2d72732cb3d167e17fc55b4e63a66a4b1272ac6391675394626187dc9c9b4dc431f4e1d8c7218dc2fe86071a11385631c86371a1e17ec6934e11a6fa0492705cdd90861380e412851726e24d826ecd36f118d37563b686390b9a54026e9c05300f9372608685449b8318e431b8dc09b8b1c349d54dc1821a14fa6ddc451269536de19c82149b5f01542354da1975e367e2fe8ba69b171e6c0bd83d2962f0fd41f58b16958720843c2943095772aec5618abc954715dc2254a9b95462a6a6c3c3a704f9360e42d88f7025216ec2934d77809a08926bac28b1f3135c66b88323064a3d626b8cf5f06723dba325c64b0a5135b61dc93929ad70ee41874d5b8ba6148a661c7910fbd30761a7830c913700cc0168f4c90ff226c43f46418efa2c0a205c87711a60e7601d867908a9087e0248815043e19041ce840b1986307418d83211b81307633c803b0a8e30746e48d9e983b19e401d85471839330e33c803b0a8e36dc74e8333183b37246bb490b905218fa205cc1d1b150e76320821f009220541ce840b1986356a205c6790076107420d840b1c8a356caa8890a9ab719e401d85471b9219e401d8ee51079102e2a3883d1b0635d46c380ff0642091410a887710b6352a1cec0490c8219e401d821f0a8e20546ad8d831aea03fc1908d6b1b42102c97b839c9ad71c1419080ff107a35ac6ec4d5b8092087c6ad8e1d0b1e107420d954c9ab7356c7228e111cc5356e7228d5a998738546db83391d61242e4858dd506423ab2485c90b051a36ba485c321051a39321cec41d083e106c10a824108121cec1ce440b8a8e107420f841b025605fc2054641843e151c02488151d42363c6e286411c8a395c485828d1ded102e205873b073d242e07f8321107a387477e87052ae23762320cea1107a3714320833f1d6e0c8401b8ecd121635dc3398ef71ada0a2472b490b9d9a3a846e280ff064200dc2a3841f083621c443b887511de216c490812b02520624779890b1dfa0e7c33b87052b29242e07f85470ae63bbc3838e028c8320f4ab88037064203fc41e8dbb0c81087e024890b043e35c243ec6770e0a085417e80fb10e119066618871042a191432082fd10fa088a661c87b01f6330a6ddce451b7535c66c788151d42371419084211ba6308c7228e571ae220f26ecc0370cee394410a4dd39b8a159c2b08efd1c163bca10fc90b0092205410f8d750aca20546c183210cf200ec41e8dc91ad6085241ac8351181087e10f855d043e15946e98e0b0ac6376264fc1f128c5087e722821f1b5e39147268321193d394620e841b10ee21d442d8921025655643974c9f8842106c6398c2305a6392210fcc9f107a087c6db8eb10672108473482b31845327e10f8e511c2a327c10f82811d25327e07f86790076110c41e8209083a10843828dc9042a327c10d821d043230c4135826d001d39461408db29c2b0c8c1908dd8843f107420d8e15043e0a3420487d71ba9087e043883d08420a34728832101fe327c61186790076110c1048219043e55e264fc41d083e108464f82691859394620e841b2aa23ab270ace151c3a0a3478e4e1d883a106caa84e15851a12dc708c2811d1d37ae0828dea9c17107420d81ad0fb2102a6f5c7070a51242e024890b1b1637ac7228e549bd737ac1468edc9c0f1f546fdc6810e9137ae6b68e55050239c26cfc83d042a090c738490b8092242c60ec289054635ec7208d9e9217012440a890b183936667228e56983b2054750831b107a10742108d991cae0ea46b88c1c9b3335b41518ef69aef20f410a824305123914724490b883a35dc6cc8db7063631b41d4890a9b33107420d833318da0f6c6394d77851215944854c458d02558a485ce451b5d012640a8dfb0092242c6f78deb188a37d418f8e1d083e106c3be839e988b10744858df5102a37ac6bb8e451bc60ea441e84211b3230724acc9211245242e40a8deb1bf635dc20e841b121638c46d3490b9aee256407f890b1272381c70e8705064a)))) (q (q (ReplayFast.packedGroup 6 0x1042380c1150a89110e32888050ffa244c221829d050e584c89390f50cfa02343ef914104f60b0487282490e021e843d386a12c551e9e14e828721ea1944b09808d04f60b0487282490dd619fc89a867d228220143fe87df18322fe43d5913d096a130489c913b09b644dc9ce848100aa3dca3d0c7fd08762fc435096268e030a7421d86f105d60bb43688a4d22762a0c0758264888719f422146cf8ca2193c409962101e2263406186ec88870a7440287fd0fbe0d9c8a0867f226a584cb1884428d13120489d4443850e43d4328808d04f60b0487287fd149a110c21f93d1040a53447b9824b1832292c3d580d9227a130489d44438ffa29342218c1905c633c2221c7fd149a0a1c87a8651011a09ec16090e504121bac14f867f226a110c6fb8df30cda1b6c36787a70f561e8489e84b5227258dc17193c116e207c421688c91182219448d81950e021a249b19300ac6f2fc4667824b09823dcc89d84db226e58d602a939cac670ba41728bf0949b0bac17686d105ce29349af8bf4ac63098ca0a562d88ee44daa0ac4831ee52ef610080af01e128be07e81329227194440287fd227e19f43ef8a2f087644c48b784250656244c141961321fe023413d86eb058209946388bbd05da298428380eb22c9244e89f867d145e44c421287fd087620143ef828321fe5834877824912262fc2517d13f0ca6194440287fd0fbe28bc141961321fe0234ae594152c5a0bac5de5415900a1ff421f93d10726073410280b3282a0f42b16d13f0ffa2ef489f961305da58b2b17c0c3058d58b6b168c7d15060fdc0578b9aac5b0ff41fc8b7f015e2982517c8050ffa1f7c89f8bbd1227584c3fe82e7278228ba379c913125a1bcab14d6292c5758ac1c0837f16bd58ae581838d160158a66778c79070e2caab13ccf119de1c8463c4c3f983e0fe461f562585d60b5c61e5623985204aab10c1cd03b203c2b0fc10f0619587610081aeac37015423642ff81f60bfab0cc70501fe0bfa5decbbd07f20fcc1fe8b8527a231e25decc9d07ee0fb45de93d119e1585e27595e2ac2b4c5c8a95613ac260a7414d9002ac273fd414f913ea62f13ac98b560d8ca2193cb064a2f85d60bb4b08843f040a29341fe8a2eac232fd41fe8b66ac1f080407855c181fe5702b06c2c10476582e00c827aac130b0413c5603a2ca0a7489d53c1815e4f049e88bf12bd30bb45214e3d866238f20e5c6330395516e108945aa8a70bcca29541183f65042182c6670609558e3379562a5db0cdc976487d864621f2a7dc81d29f522b628788acaa3307cca8c540b8f36502aa09c1fb2825576e16a9602ab9f1a34af453bd8226576a95dd3bd25754b560fe92d4ab8b17fcae255b5806e56d26c8c5551b21387601a84549c2b387470a550f8bfe543aa13c625284d4f9e31193e6a8370ff4a0d53b98a0e4ee2a0cc1fd283131162b98c44a4ef053493b554987e2573aa39c51b28e52a8e3428aa2913700ec44d55338ec254caa74c61f29d150fe0f8943ea87b07cca1e53f98c3a4fe2a15c61f28554e162219384919b20a4466457b8af65522967c637259d581e0e681d901ed46d614a82812369581606b80d91e8926d616982d11369580e1688964ac03084410795ff881210440b783d49e5b156c79655fd811a013c02992f32bf7508c13b4139a5d204e2afcc499019213eaafbc03f026d52c63b494b0abe31a3434788168c37186caf855f58ea20d22af9c08d01124b92af8c52b2bdf05c42f94a87950e144c2848cfc950f2a742828a8695171e4c54555ed83ae073c0d84a8b82e214d430f85f295132a2c54485090a2a3402544ca8b1512141c55055eb8d821292af4c6b90cf619aa545c5130a22141454555e784c601faaf2c6250c3e150aaf1c69508d95786409880b0c72053c2d295df80b207a293bc22f06c548be2de85cb144548ae9158d1d0b8a2d72915c5bd0b962d1286bc201018207a2868c0ff25f142c68588321067248ba858d0d7064642c2857d0af06460c8486850afa15e0ce49155227a4ee0c8c91355dd907a091c1218d4eabb707740ed95d98e260c3a4c6c63b018a07a24c5c98b131a19aaa81c76d2a02540aaebc1ff03ee2d6a695c62f0c6634aaaead5d52bae31cc08e8b22abaf048c08f8af4abab2ad45bf812117294aee95d8b5b257616bc695529ba1a6458c19c929aaba71b8c3355361900a220a96ac2e1016e145c96a936092af20a44ab55d18da2207437c55cf85d64fc2ae6c0b90a1e1b7427255cb811a09f2ae4c7fd100a1f72a4ac637292951ce1009472ab8f080c21e55c582ca07cc0c855c386ea0dcc5ad4f2d806e0ce47964e679e463bbc73355c18e0a0bf2adfc339064a37b26c8c1011b2156f62c88e38ab7718e431b870d0a8956e63878742a5f300dc97c82149b4336845d455b787720d82adac32d042956cead98ded06663a7aad9c321063a37e267bccf71a32143454a464b8baa192c6b04f1d8c7218dc78e54638c7218eca3155b188061f82ad7c10b027156ae00892d8ab53141464b55a785323892ad2c1a72905352e080854f1a95568e2ad872c9b0f03ec105886d05fe1abc6c355a1982614145fc559faa8a0852acec5b51909566e39d8410ab3300dc0944d4d8c7218ec6b293cb1a99565e046827aab2b565418a83271d3d565675a831b1d3533fe679860719fd) (q (ReplayFast.packedGroup 6 0x4b6c33f96750ca2193cb248a450dd611b42399632a6bb0bfc1c5895d0dd658d4b1992db08e64d8a96dd2db26b9291613d809709a10bfeb29838b10fe110c01e960501c603a433e867f0d42098417f96252c622912b02c44329760e2aafec2eb05da29eaa5cc2eb05da2a0262dc28721e5315e0b9874a948b31a432a8651297251ea17fc03d0caa19444098811226244cc894828721e6572c04695fd074e0ee40129323222e03f483a870526020c9417f88ce871721fc22186510c9e1ff44058c5b07164cd40e78a4504ca59d4160960904f60ee400c8361047d297e62b82d5154d287eb028a5f143a0dbc50f4a5f86f60e1c52f560594ea2c0c1b68a2a948b0e2c3fe8a4d14b21bac978964b04aa2914525851d2c09291612a82ed1492291428593638a3a59221c5c64f26c60e2c132867f25e25904b19847725b658ea1c5c94b17921b3cb3a960d125e592cb22838aac97542c89856458cfa59429b1c0f51296257413282c12ce9316e43f84430ca2193c3fe964b149a316c132867f26c659c428e96410dd659e29b1ca890dd6565cb224a319462286c08e8a4ea28b45145818c6706f62c028a2d145070e0dbc588514599760db45af4c5b8ffa293452c86eb0a3a19fc33e87fd266a293452c86eb03a21944b3182c726c6572c02183b9151244b47bd9167228a43ac83f911f066205542b7833f0e0a316ab31c7fd149a29643758651151259c2b25c87f0ca2193cb2982650cfe592cb2096632cf3565cb3d56638c9e590433f82c12cf5592e33f86512ce2598cb25895cacc70b04b22d679090259124aec95d05d60bb416b8a54ac4b5894b489662ac4b0bac16b9624ad235a44169838118ad5a46595838719dd5896b128ae3070e307ab46cbe90a162fbab41c05b0479594e43f9652acf759e4b2284772d193da633e9654950709541248f6890ff110c541887f08665a0caf38cf12c2b4c5cb0a5675acea59eab41c443150600f4131867f1026204403f807d01d60154afe966f2c8a11ccb46487f950621fc1318bc90dd658d4b0ad6332c2a11d496dc29f25b521fe54182631792252c43f8442a97352e4ae5487f84c65a0a17bc87f05ed33c6328864f27ca33c407b5501a9f254045ac568fa2aa41ec192911cac8b59148a3568da1f20a1c8a94c5998b20b54554564d81165932b45d5cb07fe0202b44d689228d52ee982803d2c9a4c144098811007a245ca5d5689853e3fdab19cff92bd30a7c8a94a5994b20bb416b82e7147d252eb19894b05d657a2b43cb410b963462b42c03d2d03030c2199680ad07030c074803d2d03374cb1f5649a2ca0a7c7fe4a838ca2193cb248a830dda146cb25c67f0ca203d4acb96792cde592c2409645850e43da541c4432c925914541535b8c3a1f72541d35b04be1a84328880b01ea4cf4541567facfe121423f8f74acff45142418f7aac974d747c0848122c92f265e482eb05ae0b9c5e0535b8cfe1944327935b2c964d6cb22c67f0c9e59148a1829f2c8257840769682a6b7194407a935b2b2e59e4242966ea6b74cf49ad8d1f05c633a4b35c5cb1655347e60985cb15ad30eeb358d1e97e305ec1ea4bc998762fc41698bc8acbf017c11d4ccf999e1414674564988865924b2f96810d4259fab36c6eb2cda5782b40d6810885597e33f96492d021a8412f96850866193cb2f86eb2bc22a2428e963cad0b19fc327895d0dd659148a1829f273a578400893632d074bc424192daad0319fcb24864f2c66296421986ab22860e5496695e0acff2a9cb3ec5cf1451592616b82ed05d61944327967d26b619fc12f967f0866592437695e1228559fea3a8a54a6b74d6c3789644acfb0b9c16b82ed147e1bac52285070a3a4d6e7bd9165090619fc9ad567ba1fe0a1480153c1818e4f02b3ccf812cef0a1c7b55675853e0a1c7f756739ae23e0ab38d1652cde0a7c16095971ff959be8b2828721f558f67bd963d228959b69ce801126c559aeb358b590b7e2d02b35c5cd0b8e3462b18c1d92c620b1ab34c17b02e2103a52cd66914960b4452c566985aa0b945e4566794520b545764c2794d60b5461354bd87760c3aa5cd4b903be52f2a5cc8131022202c0f494b906c953fe2e594feaccb33a41698c50acc731e41698c26acc3325c2e58b00acbf0b5462b8a7f95da1734628495d92ba29fc1698a5898770b8c1688c3aac6758cc4a58a4aacbb185c2958584aa074aeca7c95031a35578637595e0acb71d4409f891cacb3014c0288364ac0b58147fe80d31ef53b960088ee4acaf12f407c56558f021aaab29c67d0d5659463fe880b0f01593e1dc95caac9b067405949138086244a6f9c6510c9e37cab25c6ed2c9313ac8a155e1abc611a400c80cb2bc2508c1df82c6ac7f01f4409881100324cacb1f962eac8f57242085615ac2a4d728a1d1431eea11d47bb514388fa120c8a15645a6ba590e2418f80ac8313ac02f846cac7f0efca11563d88ee4532b1dd14704ca3e0423b848122a64594b1cc4eb2c6f017c9ce561588fe11d4b0a9164ac630efc04a9422ac570efc13e562790262044186830b0776043c0f453c1811a0b1a9b1c1d10346020416352dd834e04d2750c8131022069c97746cf8d9e37de0ef80f09be74cf407c8cf1818a1bb2541c0c32c5e03e4ae583b9039e3a82526c2052669244e0d392dc8f4f007c05947a1815e) (ReplayFast.packedGroup 6 0x22ea521c5cd160528fe5e08a3f05c60b4452a4a3f978228fc1698a4297830b9417482d517814f1e0a88364a78717245755391a782508a5c2d3c327222e129e1c11d023e322a9c8c12117554d8e9e1863e949f0b5c1768a4ea6930b94550534396f6047c63050b18b9a2ea2808d0b122ce41fc192911e9ae335c4b394b7996f23fcc140901096f30a5c14290f2947728ec16a8b7894b70b5c1768a5a94a30b5c1768a50a65b0b8c59541398cf604e298dcb2b05d228a265dc38d06e632ea98bc14b0a8546568ca8b289be7172c6f951bf83ae0d92859c13f2be942be0f983e7278d3a862fa85ef02ea4e82678c829265a2332522d0af2d1d0bfe98d872e8273195c52291bf0ffa0bfc09c826314991b3e36782d705d62b8a367cb2b05a62bb217fc6cf0cae0bfc1408299148a04e467880c3237e0814a8e81b90ca21ff421f8ea10cfa42cc581922d8b922bfa8e3d63103d121ce4398070a37f195c09c86cf0d4246fc5ac85c916bd46fe32b81390d9e1a841758b291be717245964d0d8b6a343269bc03b08a91b3e32b81390d9e1a842e585cf1a6d33c6328864f0dda195c52282ff052e0a0414c867f0ca233c4acb80f51eaa46fc8264cf19f3233c48de8477238613ac8e046cf8cae04e4350922d0cae0bfc1408299148a04e48e387fd040a10fc328867d04c61b3c6f980e5262e42cc750c0431d414c5e2e78b02999b141c66652db815a4b4293ac3c503d148b632b81390d421ff432b8a45149a471e17585cb232b173c675503785d60b5c61c4fd1822607a26bbc4751fa1291617f8a45245a19443fe8d770dd60a64960829712ba471c13c827b25960ee4009801f206e309c09991949aef0bfc5228299052e193c33f904d1aee1204978961b08e6415a919c15106c548b617682d7238e19f491686eb2466293a916c29705322a246bb51bf89d611dc82b51bb807608528cbd5f71f2f006c03c4d778a3a418a5b3c02d00663d52522c2ff16ce19443278d77052a0a641408a450dda565c7cc8cf1238613ac9164a458dd614743758a451aef1ff4a5d930527a25342678c481232d21fe43f8fd696e3100c3f14b6785fe0a5414c828112ba2dc43758a8916cd2dc61408299052a2574375851d12ba1bac522ca8914892d9e32894bb24d64b6c8dc4a458c9e3f5c93591c3058219fcb36887fa4f211dc944466d8d1635da17bc229073d08968dd91bf08ee3e5a09cc2ff10fe04e45b3866d052e0a64960960d2016090c1028cf10d9e4c5c82b804d0d161ff421f83d70a06108c0688651044a0ac413c840107fe0ee46098c1916e22f5c81b81f306422912112c2f7044919b614b8299258258348058243040a33c4367931720ae013434580e705ae089443d88710d5658343fe8205087e293432986510cda0e54b13903724ea01f4b1f960aa4eb009c01f8215232b0c847f45191822652f28bac1f107ea24f25b3c13905fe4d0c5b348fd91fa230a5b3cd1f05d6250656581958b962fba09cc87f05fe0a6414081950272090c1289195128219443279597280a45d209cc19510fe0bfc140829923221ff4102843f0ca2193c05780ad16ce1bb4acb80c50a36470c328881310222f5c23f91bd0d0a115c09c90b2a45b470423b91978cfe46f28c8c2d710fe065417f8281053219443278b670dda565c5e3851b0a22470a5b3c7fd040a10fc52696850ffa081421f864f1be612f45b395e11ecd3f4e0b2948929893d9e7b38fd308ea3f327b3c48308fa49d25b3c67f269106565e482ff10fe06545b38f6723220b8c1098c78a32b3e64b068f8ea3230bfc43f8bc9032a2d9c7b38d1e9817302c2da8ad69ecf1bac140829905d60b9c7b38bef245a030c32a88131022029c0569191042e58c40f492d317db2b2c2da8beca323464407591c32c1a465a8c8c0c30c9e03e425e93491f1e57848c8847723294d26327960d2c823e648de8477238148b6328880b039e03b48e1960d2b960ee48cb8365245a2f6c19f839b24992d9e5e486eb05020a6414a91b92c1a463c1218b6718262dc49a488050ffa1f8c936860b18314d2626095a124d52d9e1758f6717de2d9c93584c1100a1ff43f1926d0c162fd27b3c2eb2d1935c66b88f6706423ed24a0c0ad0ffa081421f9681149923d6b3485f4832b02bc43f4193832606ec0ca48638e42207443188651282254c9c887ef0ee1219e31788672a3121fe17f88f510fe4d0e121829925820a5cb06900a90ff19f48e3887f24670a64960829724660ee48358323206d48ce329865105324b0414b827d20d6007c191830f206d21fe43f8bd6a38f0a5414c8297209123d617f88f526920b9c47ac67d11ea244c3289233238e2f5a919c8f5122621fc47a8651238f0a6414090b3a1660ce419091c72c9e48ca859d0dd21220c8cae583b921652916305943d2686065247ac94b0ffa10fc9e881cf03a223d433e8a4505ce4d2610982e514d529169a48a4517ad4d26522887e91eb204c408930b008623d2522c295053249c419c90c090ff0bb45204443a7964d24163438b88da032c16342ff8ffa202c221887f0716594c17f9335149a073c52296752c964d8c1b186a1143d4d8e328864f1016014c16096092b6e08fa96dd30525b614729aecc8314d6143464b52db8dd609ea50fca1f05da4512522c7fd149a52ea17fc38b2ca60bfc9ae80732c2a))) (q (ReplayFast.packedGroup 6 0x5dce2dd8ceaa73f20949cf86f8978f2f1c5f75725ae4a5ca2bb8c5af18111bce41286f30c7d5dbe0378b2aaedb5dbc898976d1f015dbebb7976d048a3e3abb7cfbb048e462abb6c253049a43babb5d2bf051a4b0abb4c293054e43d27a3cf4705260a947b557678b1e53fabb2c4bf0fc15c8e4999722aec72fbc1f88b6eaec35c949f755a1ab42141c2888bf6ae4b24ccb924491810e124286cc54f0ac24a7a026c5670abe153486c400f809a003abafcbc517d60b7c6004f8584a63e12baec4c70fb95d6e33b921caeb31a5c11d5315a62a19dc33c91fcaeaf166c2fb57558e0a1cbaba9d1fd0ace4262ba8c8cf11ae124aba7d3b70ab615bc8fb574d8e061cba5e1c2d317855d2e7d497499eda0a347c85735ae6a47d4ba48fa0ae6b5cd4ba484731f455cd6b9a8fa4ae9311ec24091f2ae8f5d1c242847f1f415d1e7d2848323e95d16907828d23455d0e34697418cf61a9a61ccce905b630e25e3cc1305be2f1ab82c3dd2e0939364128e4cae7f07c4b904c15982a17242e58ad8982b305456a4f479e8e0a347a24d759eaa35d47c0573d85825b6299bc4f1266d55d61089574ae773fdc23b8ff895031c6454057398ce60852b9bc67126995cd623b91feae67476c8ee84771f3952bea5791faac93592414c9063052e5922b98d10d2e5f0a9481551a7a34e5cba951d19f051a441a8d0d109051a46828d3d2a3234e0a24889571b851e4a948d356e5ae365b92b97d19d23de0a34882572d904e37649f8570582c6327a5c6d70517195b96b7896e4ae5741248dc828b227d5c161c69704ab87202c34a966d2dcd333e0ff81f7131d32e6ae18cb9071a2c3a666cccf0a223332a7fd4ff2d6e2cfc2e18b5aae53209c21845bb99be16ec59457278b4a53e2b92c8270df14c4e98990a0ae47209c37a5721904e1bd4b8fc93327dd5b56b6a8b3ea5b7029c96d569d88ba5a749d2571d839e077c079571bade207dc0f88abcae335c641ef83f517255c6666483dd17752e365c68373158132e6ae18cb8ae2f006c0be48bd882a1d441b782fb123e22bc45e95f5abea070c1da57158c321f72b89c50917415c4602682268fd718343f552c9a59250dab87c89711555c36b1294f8ae170b846235575ae020092550c10b2d192a0608b854294eb00f403c4a5794ae55d41c6837b14dd295e5408a2b06e629d216eca5705ba0bd4b854a5794ae2a8216ecce905ba3142b85c2e118715c2630b85450b15295e52b82df14f95ac60868584a6875ac49a15707a66a073c1b155e1900a202caf05705956a0dd455857038a22141c59a5701902620440878fd0adff0544a7c4c5782ee315ab7ec21102261d2a1f5cb97197e0fac67656fb826a0462b7cc2df188d11c634a8470adef1c3c18656f5818a13ea030c0c100c14dfe5888375165532ee65d937eade714bc2d156f183fe07cc0fc8ab4adc3146cb7056ef8d8609fab76d4b129f15bae33e9678add319fcb3c56e78d2a11a26fbc1cf1bed5b7e32796deaa0b007400c8011045e4b4403054f9a9f25412182d27706095896b319624ad37073cb4d56e5965207b45cb56cf8e1e5b3a954c10b25515b8e33d9678adc3204c40288110ffa57c4b3c96df8ca21bb2045c08b011207a2b61c0450165471e409881105820b0c8e3530f90262044b619609261d5b7608983bb06115b6e02c846ca97b52f47c056d98d8609eab6bc09503d15b562d98b3aada72af40918afea8df0734a3756d18b0a043409956cfac8a162ab5bc5cf0b965ada8dad1b522760a0c87d56cd83b20f52b65c6170bdd5a660e796989177182ca1c96cb11760a7c43290aea913522416a82e915c55b2e1fe943925934b24a98532f82f64cbab64c09b2c415b1e30b952898370dec60d56c5a0de0a1c84256c38d8609e2b60c0190196508ab5fcce905d22a82b5ec1392cf15aee1768a26ad7301440a956b78b8a346a7f4c299052e3fa2b5ad0872d670a6486e56b1823a04845c556af823e2f4a997c617265d5ab614390f4aa13542ca8456ab900a1ff43ef84cb0fc1424614c828121215aa604d81b8a99b083c106821129995a9e3eb87489f173e2c12890eaad4b1a3435356a3841a0992b50c5350e355a7e32d86610dd95a760bb827aad37077c07c416b815e189407a80f72c0e05ac0d8803f2a495a660ef80f6ad275a4c1b256978a5a168ab4ac1cd087d04ee0eb813aa8bf20143fe945ea6f3058c1f19378ad27075c1ea569184020314057851b01ed5a3e29884950bdd5a360218132ad0b1ae436c5681841a08441af567b8d86565ab3cc68d0d4559d61c98a4caba71b9cae95673872e0992b38c70d0f0159be296966d8b46167c0a7846cacc71144226859eaca70be41e856458422114438c866aac830e4ca46963f845224bab1dc03d00f958ce38c858aac4f083c106962eac4b4b4c2d256158e1a1d1ab06c7d90e892dd65ba966ea32745341219192983f307c16a8a60ac1718742fa53178b4a4c5c2cf5609812209eab02c5cf1a6157862fb81d70b4d470e0908b6896eb0a648e149558242047c5ba471f8e3e1c8457c418f8f0a05943da8955031d470e8e1828122c930562e78c14958b2b1417182d115c52b1656282d3159556de13d809101e152f61408f98a97709e4960d2c12ce9522650d82d31441188631093faa80b0ee413c4bc19436173452b4a5590a2) (q (ReplayFast.packedGroup 6 0x18bc50089ff0c66348c31a8cfd08ca18b40f0859d26ae313a6a8c5a10b3e077c40584fe829f1234318862f1a665f840a78f149a6318c43178c4f9a62173c5a8414fafba18c431786331a461d742d189ff0c6a33f45008485029e313c6a884ad0b113546023849925a5313e318862f0c66348c31a8cfd2fba1d742cf84650b46077c2928503110613f43fe8c4f0f0234bc74a86a719ca098c16f8d50829f18bc318847f090a5f743198d230eba2d442d1814f25f632dc2c58d5d007e01e403e951d04c633941b98eb8afc318c431797e0a85f50bc21657dd8c6a18c43178cfd2fba5f960628a9d0a2a34babeec6350c6218bc67e85032fca220c3198d232fba119423389ff08a2149424b84990cd614e4012862f0c62140c69786a70a2a2a74056862f0c6227fc3a580f4afcb18c431786331a4627fc31a8cfd08a21494bf257e78b8a2d42beec62f0c6227fc31a8cfd0c66348c22885250a065f7427f97e5aba614b4bf0cb512fbf171468857dd8c5e18c44ff863519fa18cc69185250a06077ca6585a510161d8427c95e1892e19aaaaec50327be18cc317861d1a592a66b7a8a990a2a34a2a3fc4f909f62014a3f53df8bde17c4402948e9e7f05ec9ef4f159e2a34c279ec61713e93cd6319862f13ee18d467d86311a4627e440295d30a625b2a790d5e109f11e4e3c987970cd53c563908c929dff031427f4e958c5e18c431a8cfd0a0634bc28a8a9d018a547435396a51d293be631886330c5e348a764d6790d463a5634884fe9c3f004caae4dfd8d1e1d843354ddb808251126d1c0470af24b626b9c03f28892a8602292d8945f23dc49c45258cfe1492480c1a7154123b60d494828a4b11fc6fe867b1df20a6473c408f8f56183a044c089011e220a246c48d08fe3bfa246cd730a4a368c5178ddb0082240479f86350c6218bc23c8f152fc212c479086b1091a238446c887911d61464068976b0482098c7648e1f0ce656d2292d54b145e376c29288ed145e376c02089011e7e18d431797de8a4b151c318862f11be24142928f350ae23cf40c386108a4b18c431981010a49240631a86310c5e1a0c26492d91b46131425785471e7a3c840c380850c22123c46b8900945f11fc77f8a2f1e7e13246d18e95052e387a517c47f1dfe19fcbee8f21008e4b6431a86310d62123446e88df2fca240402386330c5e151c2bf85791e7a3cd4308852502fe28babf2c6350c62235c246848f0d62021479f84c91b455f8e0868024afbb11fc77f97dd1e7e12c46d182a51c3d5f7ebf097df0a315f863788e94afbf035c74a57dd88fe12bc77f4d73890a35ca383c70705f95f6e416843aafb31ac42494cf183fe33c2bebc7330e72574abeac41f0ebe205abdec2e92f794aae2cd898ca15b4aac11f5079a0f20ce419190acafa701bc0368a1ca9971d942d2511b8782532a83cd079064a446abe3d7c705915f4632c86510d515f3e389830aaf9b11d47d157cba0e20c9488047118e2a1c4440b57c98ec2205c38a85a6af8f031c13e57c58d2608f2be1c70b0e12205abe0c25f277558363be960cad1f1e4cb4757bf8f220f52bdec1fb07e610babddc1fb05d20f6c21742bd81760af23adc75b0eb219aabdcc6dd0a1e1be2a91c1fb2a46037abdbc2f52e515ed64178a4caf6720ac3ee561d840258743ed81b0af63166c02e846eaf5f1d742d257ad808a388abd5d21b0aba47f2bd4c6bd09495e9e34c8816af4b57c435157a3af261aaabd0c69304c95e7e269936f099d5e768f091e30f564792bcdd479059a1bacb73535daa6a00949e4805305990b3e10682ce94c74d7428a850714c55e66a9180dcaf2f19f4351865b2acd1d0634087410db15e0ebc184f8af2b1c3429e579384ca5e4634986a2abfb5e4417495fcaf235e4453d4aa785d22a9a95cd2b907da0f6c63652b9a57231cabc8c2eb152957f6afe8cd8af1f52e4677578d8cc24b1a9ffd3ff01c15e2e32d96daaef35de48fc921b0ade428abc4c64f0cb21b62bc3c07b009e015427f55378a1e54dabc2c4692f0711bc02c8882aed7015403d54d98d761b629f7c2f10dba141c37d42bb8c461f92096c2d307b609a441386df025a0aec0df81c529b104b64499347116a23041db81bb27dd049e0968005024d5cde34886a68d4b19ec32c86bb26a61a92b95c44d2e555c661c48371161d0faeb8c83eaad2f34bc69c8605177130e660b860516dd2f1e61c8bc69e5b19dc79652ed8cde4bb295fd2c1257d597e3669736a83b1d84b4b50b386f642ca370c6e1283918863c78620a4671da491955338d3a597aa74c14b2a6552ae3cb94e8a8a3100ca285429a95650a2a18c6312861360e0808d82a94352aca50572b8d2a19aab6ac015003601f2797cf2f2da94b0e952972aa57f4afcbb592c3051640c2bc0c68d2eff19fc3535753aea6158c2b290a6a02b4054152829321ed405680a828d1fed4a9695297691fea0a348095769854a5da29e2c017003a01f2444c88904b5436e34686eca03b40749e285650a96436a686cd0d1a315df666b8b950bfe3352bbdd393099d5d3e34a84f12c354ede0c3812b0016028a989d74f26264edabbcd779214e15a484c57798ada15ac8fe4c4985b20bc46245777818603c234bc69704715c8eb91972899c316d46704d0d9a1a2d04bbac5a9169534362e08d0c987330e416c82f118a1) (ReplayFast.packedGroup 6 0x3ce414c8e8c8e1704042ad86338e0614a22cec36f05f61d443c3881b0e42167449f87708b3b229c45995f48b3354cc06796368a6b51440b793950366010ca33452588024e92228c75d0b3d113639e87350cd5070621086e9102d05e63488468829f05e40a74059889a0704228852500b24b64008939c80b318bc0e086350a4a27bc4f6863319f618c467e80590afa14ac22c853529421d940eb94ce88a3149431a862f038227bc4f6863319f618c467e8059089a358c2258aa30afa39e4a79444d83823574b1a8d468383149428181c108a2113402c94930f96185c3a444a1840a10e2246c67d0d4511460e08ef9089a1ff4318862f0a0628044ff8d2f0a4a145454e80c51dce5784441444d889a0164318862f16a2114439a960488a318c431797de889b016438681c10ffa1fe4281849509f2167444141c180b2140c0e0870b089a1c343848451091a3c542d1448d80b218c43178d110e6a34c2228c059089a1c34385862d0a0635bc2788d50889f0474644444d8a4a140c38587f3089a12340e0862d0c5e3cf4250444d88a2113c2268f208943574c6818d3f0f2619ac250888303ca166440b47f3891a1c2c0e080590c6218b43178503140234444ff85731aa2119429295d30cd61fcc401880f0eba5e923f9c5a303be078444186c5102d123638580590c6218b431787f3140227fc4fa848d08ca13c46b785252bc1123638580590a0612343868d50891b1c2c3f986310c5e14944fa89ff1402140cae984ff03be125c24649f58fe618c40e0862f1a2201644fa8735189d27d63f989f70c5e18c44ff8a012ba627d24fbc0590a061a144fb49f58c5e1fcc31885032fca220a3f9c70b038201643178503092a4f7ca3f84510e1a14ac23289f50fe652443cb87931e6a27de34084cc8fe70164371867d2e551fb624a94908e171c2c0e0862f0c66342c4fb89f90c62348c02c85030fda5a3c24a93df0aee133434095d3291e1faa3f6c6310c5e18cc69184950c6218bc3198d230a061a44a3f47eb8f2619ac25085f48e1718cc31781c11a1618c430b8d228bc3125426644f78e161c34af741c183821db42a380590e8a18c4317863309ee348c02c85030c3a18c431786331a461e3c2a384951d421c349ef41c189ee18cc3178b4909ee34ac318862f0c66348c02c81c11762323c09085e11a5a4b3cac38d3d1b7917863cf86330c5e13dc02c8d2b03822ec43188d230a8e14943a4870b28550706319862f191e18cc31785e119be106c08f817f0a8e1c743f981c703821fb409a8dbd1a5a0fec3f54dbd8c6618bc4fb89f90c62348c316878f2fae5f5440b8cb50eea0db46de45e1823e05fc319862f13ee27e43188d230a8e1fcc31681c703821fb421185e11a5a1e3cbeb8c8f026a0dfc69e8dbd0eea205a2f0c71d0fd60fec1fa8c748bbf1a44ab544f789ee1784318862f2fc9166640185990b3913de2a394ff09ee140c24a84f908ca11342f081e50c5a0164be180cd018a077c2a3875d102e1e5c79a85a30bbe133c53a8d5c89ef17840ef880b09ee16923f5c60d290a1faa79ac68525b2005c3354ee78dce119427f45e18c6218bcbf385030bc23a526b7d7c30e1a1c240f085a28bc3149402c85031ade1c3440596630dc61b9c2f0866a9adf202c6a885a309e23c522f0c8050a0617840eb84952eae13ea2f0c0170dd61b8c40988051016151c02c862f0a0616942d184f125b250ac50389bb134e14544b98d6f131a17840bd84cd13b61b641f382d70fae39ca6b7c6690a8e01640e693f90e91340e32d865f08ca34fa0a7c175004901660a785250c6a18cc317805919f627b44f78d031a8e35bc6b1844b0c2e14ac73cc7650a6b1e4c29a866b093617ba6b1c479090a358a6b7c62f0c6a0164681863319f6053ca798cf50b8a2cd229ac5351cf1340e317863500b218cc67d86911ade340c73cc7612cd9340e317863500b227bc4f6863319f6053c29287930cd635bcb36875d1a0639e424d96ca9cf318bc31a85c319e935be23680112c36053c292852b25b2357269fd5d309f213fc25081df091b532c3354059891a053c02c85350a56114429285031a7e351c96c8495002e574c27c4d4788f211fc7734d3f829e125402c8465091a053c29a852b08a214942818e7908964b6400b80452ba61e4c44181d90bea13142428d3f1a8e0a946b74e798a0613f402c8465091a1664292862f08fe357475c888303a2031435186a71cf2544416e4eb98ffa5a94b3c8a9984c61e0202cc14f092a2a6402c86912ad6357254cc6330c5e140c54c4059829e125424685250a0611e4242805928fe358c2b8844a80b3053c24a85250a061a44237801100b24b6479a8882891b053c24a848c9abb121423f8d5c891b18cc3178eb9029e149424685032aba4d842fb81d911063cd46858725191d4d86281814f0c6618bc75c89f713f2149440293fd0f253c560eb81df26c217da75cc14f0a06354475c880b100a13c4a9685a29d73140c0a78eb903be3a5275cc5031aa2053c2d188030b3a3a5624a88828b3b076427985f6829f18d4318862f19fa1674bf2814e8b3b18bc31885032fba18cc691863519fa3544232852510161ff469885a30f0234bc353851504c65a6c54e414f8c5e18c428197dd0c66348c31a8cfd1aa211940a789ff14021494441859d0b461d84af0459d8c62))))) (q (q (q (ReplayFast.packedGroup 6 0x42bc0b1937905260a940c68b4307620c94311952f22d90b2e36688050ffa1f8c30e862316aa2d0c0b2818d02462c0a15ccb5b0dd62ce45af850b100a1b6c414862f2bae104c9f493db2ec2232446085f911ce0ae45b194e70c161e943038ac112360af65a193fb0c36121c5a6859709c10ae636685f9132e2654ae4952f29fd0ade38181011bbd05d60ba85330be10abe974813685530984b7182cc84db32ec5af40e1807e5f8a06dc0db037e0382135c5610abe429a12bc83d1a8a092c6f3409f817254da007cb41013e288c0078ab70142095c5738b3f2836145c96a8b450e0e09aa12bc09f1446003c55b8257168a506c59f4257967e095c5a1882f001e2adc20d8985131209b42fc85ff167a18dc3c782a90fba1ce43999389102e1d743ad82ab89363a82154c00f156e09b42ff8b3d0f1e18dc04f8a2305da028412b8b43105e106c4c289890d9a1b5436b88ad0eb62cc4375881684db027c511800f156e213c1fb8af884d72c642fc85ff0802502c59e42598f224dd212bc76d29fd027e04f94fe847358dca5841c5864a44520c8d789264d027ea8e8acf013e099c102841b15f207145a2821316820b9c11c80c32c5e1104a2a82cb1616100400d81910612440211cd51d159e2be40e28b450426003c55b83f7013e099c1028ae704d22c64200939708ba4e8c0b98395061a2c2c32d8219047243920e2cb412a3a2b3c57c8213001e2adc1fd809f04ce081420d86d105ce5ed41b38395161607144a8888f055e026c12b8ae7018658bc0dc80530595095e10c8256838b2c2c1b38acf05ce1b4440e8af9001e2adc1fd81c5013e099c102841b2a621edca628b190fde1e0c59e863702f60f5417c931d1b7a3cfc5738219068e22ac44b82bd092a2cc212bc6df05ce1b444a7894912a2221c9a3888f125a095c15e82af2ba2018c598809b0a064d3a04fc09f040a1104a7f41679b5256fc710409f9682059c5a28b0b001e2adca7f951d15f22b3c1fb836b05ce084c0c8809f0fea0964573945508022c640b183b1116e22e4443888f04b60aa403196a884b3086415c888504b10646416820515f20bec0c88b18813f059c5a2800f156e027c0b1826b1631027e0b38b4529fe547456782e71616081457c836b001e2adc1fb841b04da2b9c061945508022c641d888b711520d241a3809f042e58c2136c6df0432367415c426b905a08140c8c401087d059e0e28b41103a2c2c102800f156e106c4c2898907fa1b440b382e705ae2b3c573951d01862d0cb5e8af90ea20dbc44a8721059a2c6410b88630f76253c454834b037a070c04f819118ae5b220e2c00f04d62ada0b3caf916162d040e28acf0da2003c55b83fd103a08141b5821305562234445888f11524d1c4598951286e2c640b3882f04d61edc3f790e715ce10fc0078ab707fa2074368826b298a2cf431b8205026a2b3c109879f083609b4b348dbd07725f2a136c00f156e0ff4a7d826b8c162cfa0b3c167168507160078ab707fa1e7ca8e8b43038a04d457c87450e3e22548f890a723522c6419083b923ad07165a18af902cf1e7c39087452229027e09e81471caa07a2007c2030dea2d0ca888acf001e0b9c5a0400fa6ce2d1437a8b4304065444567882f266a0d9c2208b0b25962c649e883d715f20bec15b8ae70f0e084c20d83b304ce09ac136939b166222d41da94b7038a070c0dd816102ce2cf431b8dbd14462d0431a82fb130e207436886dd10365ee4992892b1262249c04f88a51152239ca9c833b068a57343a987550e46003a6dec0c32c5e4b940f486e92d0522d69b38b450dea2d0c1019511159e20bc99a836708822c2c9658b1927a20f5c57c82fb056e2b9c1d9826727362cc410988b9111e24b45a0881d0da21b74bdc82af2ba2288c04d850326d10ece9b38b450dea2d0c1019511159e20bc2208b0b25962c649e883d715f20bec3c38213076622e444782ab0da22d0215bc78705a2086413482b707661fd445c88970571206e28b8b3e8deb1db49b38b4504062be43a2871f07f21bd45858895163205bc1ff8b410da249c48f882ed05ae288c573952b015e12fc9b446f5916a4d9c5a28af907f21c7c3b687451036080c21c83ff16322d043c386d10f6625444968dbd159e590457386df05ae1bd26dec38505ce479245ad367168a2be438f876d0e8a0e4c567821316820b9c88a489587ca167215bc3e90f0e09a415b81c503920edca8b834a912709dc04896d6856f0fa41348787056e225444988a9116a53241a54d9dae1e0d1a426c0b70dbe251442680de9b3309141238f9c9b1f3e148bc470783de507a082c1050e0d27be16c89ee9adf1a7c350866a9ac7133cbd484d69abb197c32b86a29aa341e491483212195351e32c86510d450b3e10782ce9a7f52c4a9992329a7b107c0a48fd11a631d7c1b04d2b900a0f42681d015237a451c145904c9403280477b8e77053e0a1c6cc8d8e940339dc5008e410506395a627c01f002604ca500cecd140239dc72082851cad280620e841b1b1e38c410f49f7a5d257da4fac1f703f6289a4f7c371043245e249fc1e703aa18ec07b8a888ee31dc470b400f8412003a453c6390c7605e23f9c2612b1d1dc63b88e6105023a323b8c81103ce18e431d87711d1a0a5c6ce94d5059a132426193cb1dea3c9c2398f0e8f9719dcacf974c8ee3) (ReplayFast.packedGroup 6 0x10840a8835919b24cb42e5894e99b3336468f4359931a0d641e5935306c13366077894f0a225922661ccc3066a0eca661ccc3210e0c7c8394cc3863a0cdc8924ca997aa172c5634c67a94e578c1664bf3902e179c5f94c498f9e1f0c40b4c378b9e48b260cc51b2c6d3006102844096472c8c03f4bf58b9232225f9c7110a852f6e1b18bcf8d321da4ab54bcb83e617fc9b14b639be64652591cb230a3658d25afc60b03e6500a5aac6990eba55aa5a6c05529ed2ce62f3858c964701545e4841b040a58ecb039699131a58d2383d0790e0d2c7e1bf836d17b52c4630b94a095832f2c60c82df17e92a9e35c86bb102d0bce1798bc890a7214c21f42f392965af43db42ef85e631e41778a6a85e72a9c53082f3179d2a9e17882f514812a561788a7a93134e2433586bf25c90d661ac9274930f2e1455f8123160126163fc871a92a712cc2c749518d721afc9f5494f929a33a41738bee929b0b8c1758c12928f1944ac4492ba23610d440b48e396563384674427384e61b949f548a99152238c1b9836d18f124a62e08d289233052c44549118e1a150a487c75d2de5128e06484a2921b1ccc39c866a91d3056455d48e396020da459542ef85de2f5a465d78f29722a9a45bca95116e300245cc8b9217a158c86148b98aca159c92e48b785de336245ac2f305ea2faa455c82d198522a66338b1106fe32a2452c5650ac64372447c6230b1d22363af836491171d742d14885989230dc16d8cd890c70b3409c968490c31604abe47f58d7e1fd2429c1d10599213eb84858e9097003c591481b8a9e360a3fad50d04f2024416644a38946220a3f7d31d23a11ede06182cc8f6b07cc2ff863e8f4b1afcae547558b962bd23a9c3d7271a2fccb8d474d87ae1d3414a96128e9b251c88982a120611c8e3b493c68e3f475c19090a68e0f35448a446f587ca0beca5b95172945186e32d86530d45165e11e92e300ae4b92299c05304c201f2298c6850e911386004812489370c8c19a833921550ece1d98321066648921d9d0c3063642d21d8c22905990d360fd83f101424ffa06dd3ed01b50d2e09f884b21650d263028fd2868f1454a2942cb8ca219843a441c385ea29920ded3830e8506362b48e1c81bb2324473850f0dba02e4a1280b90a1e23244638851125a0374bdc809b0d9a134a09ecb5f068e0d245af813d031a51540de418d831a030c9728267059a085c5af813d08420f5c1738ad904522c4c0e19367149a10041658ac116060d9c12e8b1f02c60bec0dc83b12be622dc88d88a9102e547c31c8b4c86932d7c09e882d03790d1e1768a2a85970f5c0c680c325ca099c166813d26ce29342008ac116062c7c0b182ca868b18e4a2342cb86ce085c3a6835716260bec1d89517068d0ab632d86530d5104f609e81c3965a0bac5af41bd85d62cb20ddc0c304c20b3209ecb6316b606342108997132a0d2451580c3040a0b34972813d03761e0c3c38785163e2d54137863702f607a402d81bd158250f428180f701f200f401292d3022a4aeca948617168506f602d8205018610841ff843907a20d5408783a102a6097499881b88377063406192e504ce2c0c166820516c62d6c4ca83f9069a070c56083b3129e252445488b3129a140c0dd82cb280506ee10b81bd03760edc58f83ff259610e43ff92b106ce53b417c8359068a2c4a0e1c3f9031a030c9728267059a085c40f8421132e2654305943d0f6e140c4a7895312a203dc07c88a910ca223c04d95f3007a014ca8c95c503260ab401281c316aa0c841968345292a4b44589413d869228ac5ad8b631222243c454892506962b0409e83b39606063406182cd040a2d8c40f899507f20d343db85f90c0e539c5a18171015e509ca9581b903620ffca169429149904f63c18787163e05bc1ff965302790d2e4878925121a22cc48888a9031a0d2451580c325ca099c5818b6316b6207c305943707f62c7c1a694c50f6e2d540bd834b02790d363688b5e827b063406182cd042e081421087ef0f0a2d5431b81e9027a0d34589948d15b20b9c5af434b96c60d245158b0307f62d6c30581f3121e218440f834b0fe20ecc0c9809b053e4f9428186f316bd0ece4878925064a53ec5af434b87f6249443087b70f6a0a7c192819286930bb45af42cb8bf2181ca738b4302e2509ca5094f8857b14acb63418d831a2d6a15cc547026a5de20c6cb5f0dd62ce440286db104a142cb5e818d16c60af416585f90c16539c560817127f654ac2438a2b0172138c47488e310a6249ca3086f901361ec40da82b904062cb215ec18d16c65af45af86eb1672142c4128635100a1b6c1eb82b9165a57443688931124e24a448a88e7124a50f4a718ac116aa0ffc58f95312a7217e430382bc859706345b196bd16be1bac59c850b0ffa1b6c165833b8da24e7a165c1f303fe2b049e88b2c831b5af45af86eb1672142c36d82cb06760634366939f03fa07fc5159455165906360c68ac10596517a19dc2cb031a2b0440287fd132e26542fc87e30fc21a04a979389168613dc2fd8b548597063456096bd07ae101415c8b2c831b20143fe8997132a06342fc86090bfe2d0c5aa93e72a5e4e243ee85310bde12bc2c2418d83e65af45af86eb1672142c41286db132e26549cf863f121a243c48c88b310c2232caa48b2d05960f5c2008b1f1606)) (q (ReplayFast.packedGroup 6 0x25bc4ce86570042199410780170db202cc1fe92c2827f04fc0e3813f0cd2084432b921f1c621d0a0e3c9c3087620bc1a0413f8c5e138c06e8419073204fc36f881d075a259c581897f016e1d440fa849b0b3a26f43c38631038e1fdc48f8897115e4db41d590b28c63037436f80b703ea0b8420c8e732cb5167606e84190422083c0bd83cf079a18d44e0449b8c5e126c1fe899a89370844107849a875b138c1cc86570cd21d0c1088023041e005c1d68cc30266126e5bc8146875b138c31783990cae19a43a1813f01ba0eb41708211041e0ecc5bc849b0e4247c224dc2112952277a1d9c2110046005c09983b30e42126c4d58995023a41da1d6c2110046083c00b83ad12ee1674390896b07662de4099413f938a25d406e80b70422083c4c98a1103ea22544ee817b16f20f3450189a902c218c430283fb027d18be31784e292df0844106839306be0d743fd88b7839e10f2317c9990c5e28542e68a0c8c6b1e0c0b086312cb518be1cc8e3089c7037432b8665041e576c36c91a687cb267c050896a875f195c32f86a6875b0844107896707ca0fec4b58b7912c50d2e1238f9e81bb22dc106820f2c5e0372167c2cf07c20fdc4cf42cf937a0f9c4cd4147828e26f41f489c6828f0fe41f089e081bb22dc865851d116e0d2c06e962712de0eb4286897481bb0d2c8ca88b701ba0844106820f2c4e54d416389650db620144ba81d903a20f540a3951112c217344bb414792d6083c4b681ff05d60f6c8d1910d051a5d8206ed195116e0844106820f2a6a0b1c405880503b253341ea80dd137226cc4d88147135d037645b80dd2a6a202ca66820f041a0b1c0e8880510221ff42108657059e272ca8897a4859f22dc1a580dd059e0ea62e58982859f0844a9a8805041e083416381d907aa0744a8882cf0683290c4bf42cf84220b3c508814713bd0b3e10885cd132626040a3c2fb05da474206ec34b03fa034431788b7219608341078829059e051c17a83a9224a4fa406e9535058e202c36d80b5299a0d044e643a9916e0d2c167814705ea084410791d10752468a0a3c3a708460eb486e80b903fa08341079535058e202c36d880503b2077ca6689d1028e0dcc4c941479052104c4668cf1119217e447384e509c6117c24385a50bea27ec5018757028e50c2167c8b706960b3c108820d041e54d416388052d9a27721d6d0cb13e10b3e41481fd2196084417a82cf27b64fa406e89d502f627ac2ff85fd134651444f940dd8bf20bd406e42cfa1960f5c16789d5041e0eb44568291054643ea1d6c20f051e0a8487d434b916e432c4f69195136e281c36e86350422083410796272a6a0b1c4b9896f10161ff440280b503b20744a6683d5139e276c20b834113ca10fca8883d7131e28244e181f5104622f417d91ab075e0d2a1a0c4170422083410782f5104e07ec8e891a323020eac1d68341068624728ded7bf080d46ee41097bca32b195c32f82410d4d25be45b90cb232a25bc4b95195916e432c28b850f13d9452636e9724a24b50649ed896f8a1625ba873c3db07e2267a4f4c9e907d2274a86ec9e707b62772167c211041e0f341e781d9100a0b3a865c0cf0dd60b3a862c6cd257d430e13186a6a17b05ec20650b5ad5a44fa6a8c20f1aa23674809cff5050a43d26cec281052e404a6a8c20f29b926ee108897da4de44f41919222916f26ec2e5897c8f67207436887b28fd320746ce47bb879a07346a883ce876708441d9914082f705ec45b47b98f761fa43dc50af8d2609849d650ab87a20f3483cc6c72b2d405658086d116093f4eac580eb26060144027930a9fa3322428b8a649f9309ac8514d779f923f4423f8d769f974ab48f84fc99fa23f2423c8fca9fa311f4242848324e53e162b1854d24f53d1e2af855d0a9249f279fc6030c1a18246994a95a08a49a40c390be916f0844107879b07a922d645b88b5152a291a705c8271c153cf611580609e7302dc16a80de9e6b09843534f278a0214726eccdd9085d363e6cc8d8e9aeb3d1c6ba4f21900a1f8278ac62311fd3c3e3af83629df30ffcae34ef790061f8277ac2e928c13b9e28b82ed0df13b36313858c993320b45264b7987fe39824cbcb79132d282e8cd9103051a478a4fcc383071e2c0a4cbd19b22060a2c81043b181860ec24c8c5ff03e6207c0c7498b8a9e49ea45fc5492189199e23086e08cc7209c16f86fa8cab198c45f86548cc716c432ac6551932198c2e585cf1415198e64c89910b92265a32ac65513f1197641793d08cab199c32a86630cba172c4c548bf8b7226422eec915117e1772750c75f0f013a360ee88169cf319e48dd4e778ebe0d7a730c16f0799395e417935e9cab4bfc2f74e31905e10ea70bc7d90e9137ce40187f90f012b7e3459710810f021c35b97508f6b2b7c336434d85d20d322eec5dd0fd21ed26efc4c301f136f624d83b290d7080ca88413f827e105c43594c69b3b1b44a984d838a3a13326a8c7f9087d33868e9921b0646444266cc82d08025a549d24c998eba598a591c0cf0fcd253e1ca875f06c2073c22047158e2a14f21acc07f0d561a44ab58b232c6a529c64c8b55019e4e6c375973729e2194413e81510cf610847868055180258ec1ac8cd905ce2c8cb9b867b0d561a44ab59635294e32645aa80cf27361baca78865104fa01547868c012c76) (q (ReplayFast.packedGroup 6 0x25c364827a93ab4504192911891fb0334012461d8c6e187497a93b3102d04ee29594cf0c3204ea2edc1650bb623f48ba49d3aa66274627e96368ec3167ca5887610619000600080090251273e0308024939b2ad45cb85cd1731272e2ba93a69393011c0868579026d271e349820d0cfa1de497a97c30d8e19aa4e2c6931e69262634a97a68cab19544c4490d8caa24324e0c6552959038632a80e0937f19546b7444d8caa11323f5c6550fd51e4e32a8792937b19546fe414f8caa053a4ddc65526b926e632a9330936f1954a2b475b8caa1d6a4dac6552fad26ce32a95749363195496d49af8caa315a4d6c65528b126ae32a950493531954b7e49a78caa574a0b5c65502d5269632a95ce93471954a9749a18caa54924cfc65529c9267632a9322933719549c449998caa516a4cac65528e1260632a917c928719544a149798caa4d5a4bbc655267d25be32a92ea92d7195496849678caa4b4a3a5c6550e95009632a80248cd71954335496394b6297a4a4c949050240624a4d0fb050a3ff245dc8bb2579249632a92f50d8e113248fc2c12581230e14b8299209922ee14b829920d507160e29100915f3fb414990de838f071c4d68a050bfe283244bd2ab273922460ed8e8c911b0844106888c87d3194c1f448678abe3e123f4c0731e7917762ff85dc8cc71b7c33147b987ae330a3c3c2431b3119a63c79714879b471c1e643058cd20c121d9c75907651d46b00812c84af577412b46358f1e582a0c6c675031918c60ff89f48c5f07ecbdb44a38c2e5a3a24dc9b501b91176046911a88871b8c251405980b2383220cc655056203749e4441780624eda1f4c65b2d9d063e302818e87cb108c5c643cd8d864c3a182c76306090ece32d966e875b207c45d41cb882e072a1d5ce4525e50d0e2b390d886834e6c22142d39b1e4384881824d1ed905861078147ae8a443209fc6710da504b60a3812d068204fa096c13f025a4d9c0b042cf82d250220b0c161028e0374107817b289105860a38211041e04b422e80dd059e25ac4ee816113a63544413809b0a2a504a167c13f015e051c6a84269818a220a0c9d00f05123fc20a3c13f025a4d9c0a34161825a4d9c09f4147828e0844107812d08ba05841f689bc82c30f6c0a3c211041e04b422e89d307c226fa09fc147027e0844107812d08ba037413489db0422083c096845d01ba09a4167820f234e0844096845d1aa2130c4ee851123d5051e09f8283050218ba09fc211041e04b422e814702c204fc4e941618422083c096845d01ba008400b8193016625ac1f282d5201d051e096814728aa03740b082b585a60b5c4f34161841e05841f3919c8327515409641618422083c096845d059e03744d482d7041e46720a3c20f01ba008400b80b3254a051c4d3896313521b7c412936d11223b9a0a3c3e71aa104fe108820f025a117406e82d321ce4672096c147025a05841d5813f01ba0ad41a1826903250d0e4cf860b13b50ad64d0860b13c9064e31880dd041e0b4c8ce41478c620d0406e814704d2083c318813f233a05ee06e82d305aa25b20a3c13f02c2274c1d58821025a17e431889db093605c4a95896b1aa2037404d863d282504b60b0813f01ba083c0a389d305a60fa406e813f02c2051c4e982d3025a18c41d591ed0c3e276c4ec81ff1585051e31880dd041e09a48db814702f646e20a3c20f0c62037413490f505320fa2096c1610c6204fc06e820f025a26844cf82d3289104b60b08631075604fc06e812d13a650e445989490fd2279a096c12d02c218c41d580dd041e0b4ca1f88c9118221944599439028e0ad414992a5051a064c89e8617098e275c2b29134856b037416983ab287e230446188b32872249415a863107561ee438e8161137626f215ac0dd05a6083c8d3863102f7132c6a841478c62195c332820f028e1b648dc414782c20eac36889dc825b058431883ab027e0374107812d056a04fc1d5863102c204b406e820f02f6274c1348147236e18d42658342825b03744d089a5133e1e1409689a8856b278c4ec882105a609a49649705054a43d20bdc1650c620eac06e820f10420b4c0f88c9f2ed22b0a0b0c211041e0f340b7817b075605840e3c1c707590586108820f079a05bc31a809b01ba0ad416983ab104205841e787830c62327c1d983e98d9a469a1d9d43303ee25e21d6c3e913490ad61078631041a18d415a83ad068718c4107834321ea46e414c91a68687037410782b3234d0ad6108820f079a05bc04d813f13420eac0bd89e30c0a0ecc4e58161079e1e0c31880dd083208342659223236e46344f28343056a207c43346359aa218c61d5813f0422083c1f983fd13d239844d0462f81ba0834107910521ea0acc872459d842208341cb8e7689c7333c4f281f91305126e4f085fd13b10fa62fe89a6838f182c30289fe827f04fc32b86650db2071a09fc13f0cae199436c80dd041e26e416891a687670844106820f079e0f3440191be875b45cc872828d231d051e06e820d041e09a41f49172827f195c332813f0db208143348211041e547421f87f90e860f3c0a383ab0682071c1d989c48757195c33286d9038e284a1a0c0af1aa1071e06e820f05ae469a09fc0dd0422195c332820f09c625bc317813f13a2071c5bc89c90db21b441f482692371071e317813f09c6) (ReplayFast.packedGroup 6 0x331437a8caf07260c149d58ec288c71e7c2fc81dd03aa139c0d880af013614241eb86370c7617f440f8b391c2a321c6798a91042602e42d98bfd0a42277ca888cd4841717e40ee81d509ce06c405786370c761e141058dd11b52118c6e685d51a2233cc548850d0a3a373a231ceef096e36c41468dd685ff0f5c31b863b19e62a4468b80b90a1a101466a882913bd082e3c285f903ba075427381b10c7218dc31d8eb72f2a14f478e8db91bba1bfc3308dcb041655fc2228dcd14b636a46428c89190e31fc33b85fd08c6122417f478589ce18e431b85491ba25e542af8ddc8a4318dc29047258cea4f4c69b45ad8c723cba290cd1b1a2a17f469044e789ce14842d685a91c29148628481a709ce14843c287250fee14843c281e70ffe075440686590d7e0b2c41a88e501e255ec54c86a691cb18ec28e483583ce075407b8b3912923a123fbc509034e1b643c2c5f9257e3bbcaab84d48e4b1424202840309ce37040d383d70c6e18ec366872519e633545c68a431a251c9640881e703aa1c94afe80f101ee271425487f515660a5c1408d7c8e4b3a246f48d810baa0a2c7408eef1c9514862fc867b0cfe135477792be89cf148464485210a12139c66b83ff198a1c9468e86391a1618dc68887ff03aa4cd41b386f5195e1104a8144e78c6e148468885091b821c9468e87850c72342c31d8cf507ae20842738d188827104c05c91bb03f620d2273c4130c5a1b7417584e68e4b18e42908d0b0c6e344431d8cf51b8214241eb862d080610146628cd7082a1e2468c86dd05d6209c273ce890baa16442c9891b0fee2304472842f037e139a290c5210b5b15246e08509034e366c2af8f370fae3cc41528e128a4337043928521193616b47618c9f1b8227ac709870f062a3aaa5a8c5691de11c966e085090c6e1804649872516a20ffc6638cc3192a333c1ca8399296632dc60782fb042637b2661cdc11986152479b4cc39b8217e47a693af062a15247554b518c6e18046498ce516a218dc3008cc31925333e2a48ec2993f157c79b45ad8c7234b42d6855f193e34ea5a8c37f16a1330e3928dc1192a15247618c9f8efa3cda64ac6390c6e349262bc639173316c46844b799d56164475248ad9b4a0c8c6c2450983ba17e40ea81b5036602c4456850916f22e6462b86070bf61ffc0ea8637192a0fb421f8ce698af07742fc81d5036a06cc05888ad0a122de45cc87ff18ae17f464683ed087e337262bc6371a2e0fe46434b999b823b6476a84bd0956130c7678ed31dbe15442ea8f131bd6519c74f4b798a1207742fc81d5036a18dc5cc8c571daa12f42558ecf16f23b4a62bc8ad173214841fc8c570c02322262bc63719252e6628488ad0bf207540ee81b31b8206d476c8f25193e12ac26195790546384a284c8ad0bf207540ee81b31b8254ac59c8b991db2327c2848c571a39327e31b8d3307f2324a284c63b0c0234142848aa4973307742fc952b115a2ce431c86370c762e6467e955119f52e6645681dd0bf254ac59c8b990a122a4a62bc3f919112e6659c85210c6e18ec3008a868a4318e431b8d2d1a66148468e4b398c762ce42fd85fd19f2143454b4b398c6e18ec59c850d19fd2ce65488607153d22b62fc81d503ba06cc6e081b5013654ac40387ff0c761f8c36684c3096e132459c8a8911592e3631b863b1e1233ca456c6370c763b5478c8eed1e4a383c2ea855119e6344c548829511592ce60ee85f903aa06d440387ff0fc6132425b84c30366370431b8b391e323bb47928b798baa15446884b3983ba17e4a95863b15112c5e7698ea7034e0c846e64ab39c12175470941678c7218dc6e08eb72f2a059a52fcf370672384a52dca151bba36a41918db894871b744f1c1ff13c52856adf8eb306423882508c58f26fa1612506c6230e764eca2f1c5e316710f7e58b8ab307be2ad24ffc99b138122de41788b71a61270e36a86d70eb5260e286850f1a3125fe4bf8ae70b9a312a4bfc5bf0b822bba4bdd533296125d6346867f2dce11b4a0e95aa92e70cc40aa82b692e30c649c08e38906719d42b487ab106624da3b0c761029616824b6c67d0efa56e24b4cb830c0a324a0bdc17b1386172c4bf4965867242a24b0c78f26b50b6e3ae878082f735744bd8975141a0374108820d12c225b473b896906da28540bd82db142225924b6c97b12c225d450680dd042208344b6896505b6260c10c89690e4625c42da897292db0d9c4bd896101ba25d436f839902f625b40fb89ff1c1525ee4bd8d5c93eb474490883232219263e7f8901f064640ca4c1c211041a27d24bdca4302f6283400e801700f203741068a5b131e01ac4c9897b13061b7c13281fb06ce1454705498f80d2263a52dc21113f5263e06e899313061b7c0fd837d1c16145c4c74a4394220eba50ac2111427479488183232391283650683ae941308345044a11803a005c1cc80792d45283632b865f0d460074106801700f228263be8264940b4a9c8634a03904a1bea2edc6050bb527fe4ff89750a26281a4ffc5150a2225ca4fdcf6d29863e6a4fad17721c20c8c8c349f385be4fa4463892d0cc527c68539093064641c24f6c6812d4d27ae33e874893d319ec36c405d80ba577a4f3c82527e5278e175976093c316f460449df85d250424eec9950361276e10080af0c4a27664db81b093af)))) (q (q (ReplayFast.packedGroup 6 0x2a2474240b9824a2ea204fc40b1cf1021e05c8637027e021c3ff81d505fe4cd4bbe81cb0286059c31c863b0d3e027c234820b06fe3aec0a0c4751d7d02e60a095670171050609f80b902821ccc2d6813f010e18dc41b42ff81721df418241cb8396085c120813f0172021c40881e70ffe075431b86ab0efa027c99a82cd05fd10163be86aa85ff5df4442837d1cdd072e12080b90cfa0bfc0e583b7938a38b46f0824f1c490bfe05c8087026a0bfc10543058c72540a0e5c0b90efa19f43a380b90efa0ab20b3c1670396082c05c82ff8c72540c3be82cb1b7e05746a142cb82ae05646ab420b827e021c73241cbaaaa02e20a1c13f010e18dc0a14169930633d20b3d34b0171050e5b48bff0bfe2ff209fc54901723714043813f1de215ac09a8dd0827f02e46e286850ac2555c6e840b9828217e440387ff0c7218dc31d87dd027e5ea4257801f0a7e02e40a18f370aa23c020a1c55316a102e63ff88070bf205043ee813f095218ec25b84870d9a079c0ea8637028634446798d13017203dc5484143810e1ffc40385f902821f7409f84870c7612dc254814303ce07542ff8cf502d2260c0b3416983ce07546cb80a102cf03dc54941438d9a079c0ea863b17522e745d580b901ee28d20a0c0870286050477941438c6e3cfc0a185fb0c022eea0a1c6371e7e2edc3038bb2827f021c31b813f028605a40b381cb04161824697420b8c6e14145d941cb8bf6180c5dc416782ce180c31b863b173e182467e4169827e050c31b863b02d2180c304850719f905a609f8143010e141c0b3c6370c762e842fd8b9e828705a40a18dc10abe3774795856b02cd05a62a985511e56059e25d8f0082873cdc792856909763bc209fc6cd010e17e440387ff03aa18dc31d81411de61f841eb813f02862ea45ce8ba71756175c2ec850b0dba278cbbe84011722059c1738b692a22212c8588bac82cf105431d8b9d0dba2ea428588250c722e940f1862d101a1be435689270e9e1d5c4598bad17160ed41ca94808287050c2ff863718ad050e31c863b19ea342c23086cd010e050477988070ffe17e43f08d190c6e34442eb809f0c7633d436e85d507ae050cbbe8401198a059c0b48a9313060bb4ae693410ded05a631d8cf50dba1ffc316951d2cea346c65788231179059e5ff821302ce384a0a1c2eb2e7d050604386370282367c5d441418c6e182c3028d10827f021c791809f0282365409f8ba9030e04d46e641419c120ce41918dcd25523a9a09fc6390c6e04fc2ff8b98827f021c31c81258b622e9205cc6dd0a1620949e693411dcd027e04386371912321c2ff8b80810f17e440387ff03aa077431b863b09ce06c4057808701720c1404f81251912321c63f8a650bfa14346468e511e31049604380b9013e3c8c10583391c11027e05c8305010e082c2fc81dd03aa139c0d8817f1dde12dcabf84b10cc24eac092809f027e040472f828d1e61027e2fc81dd03aa139c0d880b90ffe201c25b87dd09560c140578e1b1c1e38843d58b39013d04fe01c86791a6e235442e812b0672399c1468f40824b3c047788efb1bfe1eac79640b9810e082c2fc81dd03aa139c0d88dc5017215542b58f1b09623bc205cc5f903ba075427381b10a12021c05783d70172130c25b87d71bf63c64704870f16722c5c64440b98bf207740ea84e7036214246e28087041602bc058809b0c7602e404f82ff024a050c09f95792afe12ac1658f29080a29ec2868cca827f026c17f863b051a0a6409f82cb19ba55fcb458e5c827f0f5c2018405197a29ec665878902d20edc52a9460824b17e40ee81d509ce06c405c809f010e3824255863d1c1d027e043820b0bf207740ea84e7036202bc04d850907ae05fc31b863b152633d46888d1d0c2a100c2028905198a335c491878902d2027c0a08e091c3655fc25886af027e37fa05cc5f903ba075427381b10a12021c1eb879f059655fc7048f1f08c60a346448e5d2c9e2c5a043c20b0bf207740ea84e7036202bc058809b0a120f5c31b863b024a0c142098489039633cc54882ff017214343cf881f1c1e0b2c4ef84bd098633546ff8e1b2d1600e43388455010e3792244c413024a0c142fc81dd03aa139c0d880af100e1ffc31b863b0912059c6438c7f14ca17f42868c8d1ca2383a244c413024a0c1424385f903ba075427381b1015e026c28486370c7638845598cf315220bfc28687ab1c1e130c70d4413824a0c141058637191234442ea81cb02ce297a182c5610415072e09284871b8a2aca0a2c461191d049610585610bf207740ea84e7036202bc04d85090c6e04940a282ff1a210516092820b0bf207740ea84e7036202bc04d85090c7218ec2ea85d70bb205040a18145080a323468782130b663014a888520828b18e431d8cd3199631cc53d8339065a0c8410981fd0172072c5f585b3194a336c1cb8ecb1b8a3b0a0a1c3d71052050c63f8b5714c9050e1eb832d0642233446488c110a222cc99081431dea2a5c2018a76828733e42018cc082830f5c5498c891a3a0cb41908403080a331466b83b505d207eca6b842a824b082c01b8207088e17e40ee81d509ce06c405780b1015214240bf86390c5a18dc31d84631526322467a8d111a160cb410985d5091617645ff830519ae104c0a08145028630a409243058c72342c31b8d1107fe) (q (ReplayFast.packedGroup 6 0x16dc2058583076d1ab6057895c881718dc20543b7810620340f18363010e17e42c392b7076d16de04386372b2656ec011801b00f2276c20543b7876e139c70243b7810620340f18363010e151c35641dd810e203404187ff0f0209040ea933503c60d8c2a38639076e16dc35981dd2b0e4adc356c6ad1dd218b475246ad8c7211d47198ea31de20cfc18a859118c50776043880d0106549c2fc81d503ba18dc35646f58cf20cb410546b3810e203404187ff0f02549c0ea93350bf2077431b85830d5b06c4205cabb02b2372c31b8abb0816172c1bf868786da329a2dbc087101a020ca9387ff0f0217e40ea81dd0c6e381423a8dff0b0606c44748da8876f020c6f882971b110b2e09f85d903ce204416687ff03aa020c99a88a70b6e021c406863b0d561e04a9382cb0a3a03ac3018687076e09241218df08d0f2f1c31c8637158217f42d88c068c07020c40681e306c6021c2a38e6f1c4a37a412286030b064adc73d8e6b0c5b19e418a820a8c07020c73785f903aa077431b81b111d236d2165c7ff03aa020c99a8bc91cfe11e4742413f8bb2079c40882cd0ffe07540419335114e021c406863b04ca1aac3c09527059603e409f42cb8ffe0754041933517920b2c73f45d9914e16dc041808703ce1ffc40686370c76085c349860304c21764351851d0f02549c5de8abb05963afc0ae8d4c8c071a4c2db86a68597020c0ea80870bf2077431b85d70b0612f40d88abb08fa0b2c6a145b78cfa16da2ecc8a7042e087478384851a99148601f8132888b1114771831b1d65020e04185210d26097c2db86a68baf11f423a8d5e8b6f021c2fc86530cfe28422d6c5cb191d102e31b8ebd0816172c4b4453f8d261a9a205c6390c6e2aec20585cb1a5914f623e8d488a431a4c33e877d29dd1426a318d4908ee37fa273c4751bfd122e23a8e048107020c231c77d05ff18e4a7c41cb8bfa2db20b3c6bf0fae1b62041c08303960bfc0b3867b010e17e42c28a11021a196c2318043015e04ca231c1e703aa430c078444586460cd474f41678396021c2a385f90c76147454495e702ce3cac7768e0f1c76161412386751d6e082c1918ea31d5212046a942ff839617e42c78086843718dc31c8a5b1b76297c6e841cb8436020c25d81cb043b11f423c8d688437020c25d84c903ce075407b95e68397020c10d88a7099212bc25d8f171c0a38dc7818f070c7a072c4538f0703ce075431b863b043a0ce46e58efd1e1617546078a8704c603ca10ecd93006619dc31b821510ee216c423821d1dfa3c2c2ea8c92843b364c04385470bf207540ee863b1b9606c40c39713082d086e4538e051c6e3c5c33b8ee9010e151c69b88d510f200ec2fc85851d6e3a94abb81cb848639fa041c6390c76086c04181791e2d020e10d81cb01061ffc40385f90fba021c2a3867705fe11144538dcb1e223bf43d58f0b0e060874393893511ae23bc2318f030baa002ebec800b0c65118e77784b11cb60a4c6c944458c7218ec0bc8ee885ff086c31c863b05fe1eac0bc8f1085ff072c33b80870a8e34dc468892108a6086c2fc82ff0b0a18e431d8eb702f23a9217fc67706465d5210dc1cb0106118c24584e7088a021c2fc85851422147c75b86ff04361a2c7218e331c5200ec1918832843719dc10380870a8e086c69b8efb1d460c8c397893510da1ac43598eeb1dde396210dc677040e233c468886d12421cbc19182ff0d621acc10d8eef1c9d139e04181cb08c6111410380870a8e17e47238f411e021a2cb2f8d37119e284437f84e68917020c0e58463088a081c04385470bf2284437f848b2cbe1eac7238f010d1634dc46784e790da1ac43598e668917020c23184751df5118e2318dd71dfa3cc42c8848b2af2129c23c8f2888c71ffc40385f90fba118c6ee8efd1e6e164424585d51e4611e42538f2a891718e431b84899a46172c5a344638f5618e420584139a5a172c5a7440b8c7616c42308d04843b172431c85b71a59072e04187ff100e17e43ee86390c6e388470d8da90f56072c4538e0508ea37fc77e8e131566164469341cb9c363bbc6f282871bd1020e0418e211bc2386c3378209043a072c2058e091dde37947588e05088a1a2c43488d305264c046bc84b11bfd102e71081cb0412386c209840a83971c0c38281cb1c25104e31c863b0d0e1a2c2348e048817111c10e8e210cde21a443688f7126a36444ad8e131d6e285210ec6b10d6638247778de48107020c33986771e81020e0418f4105323a5a041c11b010e17e4041851f0b11020e04195a71c85020e08d80870bf2163c19c87ff100e17e43ee80870a8e102c12082431d221eac04187310eda1aaa041c2430236021c2fc80830b123adc735421b8c7218dc7538dbb1e35020e19c8037051a24e442d893501f61eac10380870a8e03fc38295c12b32087410d84631062020c20944638c7227f42da8a0e882718dc31d886d1b0e1abc35884a51cb9102e0438457067200dc2a3821510ea248420584130f560bfc07f87052a8210566ea872c8827021c2a3881103ce1cbc39887050eda0bfc14c828d0d4619641668e751cd65014725440b823617e40ea81dd07ae06243d781b3170d0bfe31c86371d5e36ec798420b9a6e508473c41cb9d6e37b20b3c1e703aa18ec07c8a891ad1050e51e8a370bfa28e209fca3f024b) (ReplayFast.packedGroup 6 0xc1632d86530d4d079e0f380830ee255c47788145010e18e431d96351dd216442d68afa83cf020c3b881e70289087604184c10ee10516182821d0289105608087030a8e021c47c88ef10ba24d420a8128843b229c189821d1ac905960b28bca860b020c3b8847d090a0c144539542843716a457d41458bae0c1209fc0870c7218ec0a28c80810f118c04388a71c09021e0438463114e04fc6e583391e2d021e10d8463010e020c3b8957d0afe0c12231c21b01061dc410e84b90bad0c4e04184b90ee10c164538d6509063ba210dc4e708c60c4c09f8305043637742a685090b16122a284c63b2c6a372c0418771097211e46e74305810e0c1404187710c7218ec0d5803f2afa55342bf8ea308ea36bc75244e78626021c18280830ee218ec27381ab007e5534b1a8b7889cf118c09f863b04361644b1a8dca88c70c4c09f863b0236297cb1a84630b16139c2c88f1706723812273c13f0626297c2a7848b8c72342c2e58b3a88c718ecb1a80830ee212e42318479027e3c5c19c953c88c704fc79583391c1d04fe231813e876f189420841e78afa55520eac68102cd021e09f8463010e388477182951d2d021e04383051d3e37e419c8dc30216020c3b8863b03aa00fcb1a8ed1026e15fc23a8ece83ab0edc2a680871bf20ce46e180830ee2079c31c81d51ab2122c767857f114e131c25c8ed11b1a3b54079859101aa2a3a245c08709063562043c335066e122c6d484e7002200fc043914289cf0cd419b8da9060a37b4041877109ce1894aa644e7866a0cdc6d4830528ce37b2245c335066e36a41828ded0216020c3b8857f008e04da1dbc3131c263cdc19a8ed88627020c3b8851f2ae2541c10d41e38efa0e9209fc1e3027e3b2c1898eb5066a37c2189c1e306263b142458e53076e0a4c6c443b783c637c427383051d3604fc76583391b7e042c04183b70ee1139e0f18df10ffe075499a80830ee204fc76583391b7e06ac208431383c6122c7298df106260a2c6c4448b83c604fc7658df1067236fc1828e9b0772020c3b881ab0ffe075499a8406876f188cab24141803e09f209fc1e301061dc431d813f0afa3aec1db963502810ede2418d56827f078c1828e9b076e19f438780830ee21d243ec813e88d716c459d43b783c60c1474d80830ee2042c70385812aca3b146f882a51b110c160f18305063e0c7418d8e211be21df404187710c7236a42c09502860b0be418295b3060a0c840f18df1060a0c8408d82f901061dc452d87d90efa19f43a183b708d635e43be81e70c7207546a481571bd203c4069840b944e28942d98a2a876f020c3b8960d0afa37fc260847f1c1d0c1617c81e301061dc418283b71b7e296c3ec960d0efa19f42be87431b8e102c235c2630559102e2418d42876f020c3b883b7035655f42bf8dff081611160089498876f020c3b881ab0c560be4191957d0afe3c041db88ad2d1a006c04384751e2d0ede04187710c560a5c74b43138106132c3b84305860a11146fc43059b86078c75a80830ee218e42c0877d2a050bfe1b493351595078e0418771076e55c4182836703c618e4406863b0916139c189846b064e0bfc3158ed906c616449e58ed088d7020c3b883b72ae2122c18284e706260cb431c863b08d64f2c6e885911b95139e31d824d048a384c6a485912c6a3812245c30506fa0e0c1b387ff0c72075499a8b24876f0d9c3ff81d5266a0d9c182837d070a20343ff87810c72338c2d88cea8627384c2c89462860b122c1db80830ee21424189946306ce1ffc4068781060a15fc273450989160edc041877106260d9c3ff880d065e4f3c3c083050afe11d4780448b8626020c3b8957106ce078c31c880d09160d841b1870f0a7a046c196813f1c26518c3ec81590b2227ac568857d04c2142229ec367101a078c245836101061dc429e8da90b0218ac0858e071bf2559470d82a71af114f631c863b06ce20340f1848b06c64f2c1b0870f01061dc4ab8871d0c6e0c9c29e85b713d616046e88dcb0b2230246068c07132218945b545b781061dc4ab886390fb204fc7688ed90b0216444f08bfa8a7b0c9c31c863b06ce20340f1848b06c64f2c1b080830ee2098429e87d91ab211f4768453d8e1e020c3b889eb0b0215f42eb8dca89170c4c31c863b05fe11ac9e590af0916372c23e8d4289170c4c17f846b215e0cb429e946288d736b41968de086270d9c041877103c6203410b8363062604fc1db87d908d60cb418a8db90cfa1c3c3a4830d0afa006c6e3808708ea372a235c367101a078c10b8363062604fc0418771076e1f646d483171bda1c3c186801b13d615f46ff840b810e122a1dbc3b71c420cc46d443b7865a0cbc6ee431386ce20340f1821706c60bfc3ff878106ce20340f1821706c60d9c3ff81d51cc50bfe1b380830ee24adc31595951bda0c4c6fc42cb91ae23bc32541dd805a094c3e5413f827e07746df83271b85077619683331d6904fe6f88da9065237e2092c33f0209021e31c863b08d5020e3ff81d501064cd42ec88a7010e18e4406813f059609040ee8e6f024a01d4a7c87812a4e180c05783b6824b18ec28e812483bb0b2c09f85d9114e0bfc12087ff0106021c40687812a4e07742058ebf08ea11e475d84bd1d81102e3ff81d501064cd40f38811059a1ab401e83b7810620340f18363010e))) (q (ReplayFast.packedGroup 6 0x275426482971fd5275684396b3091121be2449635098a131c7f489d48913104c13082632c6a552c0208b6d00e612241208b5110de2784559847922fd2ace5598b330af209042a38479221248049028677065e1c0c3968935127603ec43c8125042a473c01982110216409c5bcc0a700492ace559876f16652ace23c920493c309045598b5090df160c55944898826098413196352a9612f425c84bb094e12242c18b6a89132dac2a3867f0af22de434f8df30bde2e3443789e1242a480c90492190b22175424449e193c22e66152903290df4424870868b10dd27861529029204e401c817868b13c12e363ae966c96f31a8ca7c868f0b3d2db6aa59635082609041318a890a3a2d425b5d0711fbe0a948524b57a0660a9490e4b518a8e44348ef91ff213e160c2bc921124161dbc33b832f0b221c0c3968935127623bc43c8527000a08525a3c44d04392cce23c91dc882701fca7b801d13fa552c0b5844529ee58d4028892529f2104c26494f7009e014c54780190cfe2b045999071211a0a348524b33ac6a53dc029804f151e01444928413098e2ccc3bf87770efa03a4bc08bc90bd6106c2ec4b33af6a2f245994b39889a1e02599d089213641c484a824508c12c5e23c91e8958309ec32c86a6882753dc00e954b13fa05ac222804f01ee0814b1a841300a62a3c5e48ab388f2426a553cbd10a0a2f52209d4f700a6014400e801913fa58d4020807f0826427c866908b20fe090c55397af08c12a9e33f86a90d1e5c32209d4f7003a552c4fe816b08890fd620985b90b622af45ae83f51651104e5538ab307ea104a559cb250b96337a553cf3315712a6689691df04864622547d781059911862308c090b962b42230c5b108c10eee547963529ee014449283bb00fd11862308bf6877753dc02989fd2c6a0eec2dc85b1166a2b54230919323fd0eeea7b94f900a6013c00d89fd15322d246048bb11a5a33ec1dd8cdf10420e248ba88c7125a4fbc69443bb809e006c20d82052f6a20bc21f85d901ee1df420783bb2d1a40446474a998b962ae45688b4f0c162a6459282052f6a03dc3be84c72d1a4a6c57d4a9999e24f6c548c249049e43aa547d4f7003a27f4aa5816b00fd2a1ea11827714be13240a3cb75028d297ea0b809b1292443414591a294b754a47084a55999a2f1c16c82f10a0a310a521c47920b10fae31d830c87bf0fac2e585b107be2d3a283c507174128f651e85072b5128f66418511190126564ca8a3d20ae0a2c8e04a3d851a0a9480b4a378b7234b2512c6c5094917ae0ed94f700a2013cb1a954b124a162424585eb11212856269878f0949284650685ac90ab1e4c2fa42cb8202061c01882cb10aa04aa507c7031b2127be5948b0f15aa27bc575483f941e16c45998b4b15d22b44592883f1619283e2dc85cb189a32d460489ef19bd27f6a7b801d0082014c00d9781138219fc3538659097612f400c89f784f64afa4f0c20700160a94816486fa22a442c88990e12222443c104800a8c9b4c349fa8dba801719bc35884470baa1c0c437864d11b6237c00549df88f245824eed15708f2452a4ead07f138f11e483d449d934200942a280a7029e127404c499d86660cd485349959ff2454c14990f8932343f4800829322d5262607b84c7014e162408a8024930705cc012493f948a11e4808407b8cfe5a94020893f094e146c28080cd00f52496a6597af124925e62dc8c0892df188caa540f3934203ca4b4c2010c6d256e6de89d520ed24fe77f9786925724ac288850714923bfc5fb492b9826292c2828eff17f1249e4de962482ef09bc0bb943b25c9249633f86a8924719ecb9b491b87724c3247bc4e700ba585a092c319024923a602d805703d1239608b871918392336a9081490a8922f60cb81e8915b168c0a58136914f02540f4489381da18aa436c677064200dcaa98e3d127621e4ada48698cf6250ca6c469990161a64134846c8107020c0ae815720e9020e7b881591eb10176041805c906f020c9d448358106271a418c0831311208e04189dc903f020c7e9481781062492408c0832f9d20360418aa6900f020c5f947ff810631223fbc08312550abe04182ae8f13020c44941c1810607023c2c08313ed1dc60418d3c8eaf020cbe4474f81065762397c0832f49022e041808a8e23020c388471381065f0a380c08321591a9604186a48df3020cbea46b38106435a325c0832be118ee04187128c73020ca6d4637810653b2315c0831339045604181148c07020c4ca45d981064caa2ebc083261516de04193528b5b020c4bc457181064bd21d5c08307551536041896e8a7b020c977450981064ba2273c083102d07a604181e882d708040b5448b81061c443804415965216a45924313862610545ff85b517f510562e0977086272b3c56885a915a908763ad878083cf13f4a36414581060174236408781061b0c4924083810e11fc0438475028a020c3b8863b2c6a3c1c10e8d93097e3c440a2863b2c6a0a94702413f80a60984a00408781061dc404384c501061dc4043813f098e0c4c49f413f810e0c4c0f38f2b1e5219bc20a813f1e4910560f3808706263cac38180830ee2131c6cb81451e1a3c1c2c8854d2a9615fc6e7810100621054293413f828a020c3b885712a95021e0a280870c7218ec6d78ee9027e118e2d885cb15f5) (q (ReplayFast.packedGroup 6 0x15142f3878f29b2134a110c00d04c653dcb1a8051124a006c004811b2a9619fc26384b101d21aac35397810efa1ddc3bf865b0b1217ac2a285d9101217d2104c3390e3d060e23c893f154e06041688c210a0a30920c0d1a12405040e88891a5051a4862006c00d0206440c0c0912c8207040c25d84c90442477a081c10323be478c25e950a82070a6492684bd2a1102f633b80371b6d0166b2580592a12408202cc2972a16478a006d635166658d4006847922560a5c81d400dac6a132423c800d22550026aa596350826098c244800900b2060408180bd0b0611e49214103a172160c927405980121224209826104c6552c2a3963500b2040c0c181812172462491f912d0afe15e4104868b24964924005924d0992088614b903c830749140c0c4bd09765422081c4b1094e12bcb2440598012104c131963500b211e489540bd88f242da02cc41309120a5c00482632c6a016426484792075016623c800d85324902004c4892a9621bc2c18009017a003402c832f1479035e053874a80b358d414c84792521003605e80092a9621bc2c18489001a0a6494e84bd1175003605e800d0012552c43785790afe122420982410a8e58d40818297065e19dc06b8215000a0a640c084bd20ce01643b7870327010606197867725321dbc2c887032702149a06bc32f0cee21c443a88ef12420a6402c84bd03024a6202cc05920ce175406b41818ede5562081c103024a12f414c9288824b0a6482b4103865e19dc0198125042902f600680092a9621bc2bc85830afe122420982410a8e58d425d84c9017a040c0c0829720a106061978677052e417c830876f0b221c0c2ea872d145e148a081c29720c902f605e8297148502f619782970ede151c05e847920a502f633b87030e5a24d449d88ef10f2085400286330baa11e482a400d8012552c43785790afe122420982410a8e58d40068677065e040c23c80bd25061dbc381872d127621e410a80330532413c2649284824b21d4490876f0e5a1cc4381928b0f564a32081c0092a9621bc2bc857f0912040c05ec4b1095e02f2081c103052e049425e82992525049614c905c820712ec264829720b5035e38185910a4502f695f8a5b2725016614b9068801b552c4378583091258d40069287096212bc45d400d8012552c4378583091211e40068299252e129c94e400d897612bc94a4009aa9621bc2c19635001200348aa915f094e2eb2006d6352a9621bc2bf8009001a456c8a884a708f2458a006d6350012003424480591ff2452c25795e880b3552c4378579001201648ac84a713bd016638196352a96151c004800d09121dbc2c8847900b202f42538ffd22ca0a4cab190fb126a38444778d5a817b3fec14f915c80b312ec2579156801b12f425889dc8013552c43785790b0615fc24485472c6a002425e800d175a4552006c4bd001a12f4264805922a645348a7876f0de21ac433787ab0e06558c4ac86d280b312f44ef87030baa1dbc2c8852311de24d4ab1847925bd0026aa5886f0af215fc20982610a8e58d45e5800920023fb47ff8ff904121a2c0059003097611e47fe400990de2f2caa585790afe122420982610482151cb1a800929ea01648a9914f0ede1ac4381956325c2358202cc059053e45a202cc7030baa02143b78591173e148c4b888f911e623bc41c88db126a55a4bec872721fe43bc89187af15be44fc19e80d6801321bc5e5954b0af215fc244841304c209042a3963509760024006d16308f24542004c059001a43a4700914d229e18f42ea80bd09be137400482b1056643e435f81031ebe4474a02829b226d040e35f88f911e6228c48181250c1e44743d79405226d002638185d50ede380400488f911e223cc477883911f6236c48189351ac2183c30886430c8e1ad43d4818303021cb4111949706da1742004c7030baa38047af85230c6644742ca85930206002447089091ac2183c30886b50f52060c48e4009801220e4110833d05360a1489b90f901af0ee4a5940bd8e06175431e80d7010a123c46e88d911be241447585230c66183c30885190b2a164c00481030f521e8c0c186ef05ae02f448e400d93be003423c90ea801b2e8434585d50e06003435786b70e061dbc2c889710a4623e44778839126a19b439382b108f21ebc87d911f280a44ea5e5d54b0b061224b1a9155117612ec5d6c47922cd21be244886f097a12ec5d5cfe91fba0a7c8424ba18b222e7e2ea86430c8a358444f852290df21bcb1a8b9f151243325cfc489174213245d58479173d2e865d08bab88f241fa5d0c489052e11e47f3486f891221bc83f8ba1052e3f9a5d2cc7515f60dcc6314ba1a0fe13245cfc29921a927864b385a090df104c244826104c658d4aa5886f0aee15f45cf84c9096227840eb85f11742420c83d908120fa18f426d85d519f92e8623c8299219d2e7eaa5886f0aee104c13082632c6a5a644f0c5a129f22756a8e8f0f138f22a46668a3d06fe5c0a437c48910de27544e389e11fd2275443789c713c2104c2448b5121212db608781e896a303a407180732a9601041078e4513112786244841304c2552c2a396352106421483d906d1b4e0824345828720de083c14f8fdd01c6029c25880e90e9641f408a800b2101271e2449635099227844e34ab38d7e50124f0c29708f23f924eac489210e) (ReplayFast.packedGroup 6 0x18ce1598281053236748dc84c9236218cc356c4831f2918ce31982b30502367414c91b901d646d4264847f236118ce1598281053246e417486330cbf0994349895d087620bcabd4633856636742f9c03d12ba4e3c31942b3852a0a0c14e829b056643fc7f784c3099243dc23f90fa884b12047b5441391062a22159c41309420acc35f827929a6007c00994d50536082421282950be6197c3c8939902663f7478a95d48cbf2f2435086d88be7104c25086cf041210942e78559987a0b5c677441385661afc4ae97db13d10ace15982e994b212845e442b38e9a023413b95970d8e1964b3d8209052a0a744eb82b305d212841ef82651f02104c02284398906451a209c29d052a3e048ae874d084a0fd4060822f00be14048a9841301f212f423b9146882703b48b284db19a2328c1bd8b2087eb04b4012823f02e60c0485543df811a09dcacb812d007a01cc4d7841321550ba64eb874d2cf60234acb86c704ee0acc14e82951c32082417483df29a200f40b790ab07ea067ca4481592109104e2e88c6887eb09dc0b78425025a17642e880250216295c0d982d50c5230fa1efc2e90e9a023413b95970cb20a7414a8e19041204b41328f8107be52240aa90852906010c0cb90ab11d2174438043df8e9a023414e82951c3210940e781d10bae42141948c1e85d31d34046829d052a08249c7948329a242147c0832902aa287416a8adc85670acc718895c85670a7414a8e190e9a0824250857122de0cac1598f8102ba1b3a159c0eb01c6220c51e916484e71dc4454420984120a54141829d053643cc89894d51fe504fe104824f04920954872813f1ee50826893828105320a5c8d6923729aa40e20e2c7ab0f6247c20b0c209038905260a48161143a048c50b4161823e048451941499446299408e8a34810f08040b781b0801b3b845d24009808219fcaa5800902361fcc00683f508720acc14f80732a3a058417485770afa1cec04381b713b608040d8840907861d42043c69f171a1dcc39a873b2a3a01cc1b38411025a1134043814906be15640128153093e09cc269841301de0f7c3c492be87bf05641ef8abb1db5156608d801f0ab207640ef81188ab357ec95f41498ab20c2c0a4816a810f1a7c096844d083a26bc3cc808707a50ba60b083f505660a7ca8e807308720034004811b2a96010417485f30cbe0eac95f874d041e276c0ac8af716022abc36e972c8be717cc0ac8af48cbf0bac2f9815916010ba62f98a3c82c30fd4159829f2a3a10e400687f30012046c25e82e92c5e05840a38ccd147a0dfc36741618012046c1fa82b3053e0ba4057951d08720034aa58161234e566c51e83ab865a0cc488a42e9897a1a7caa5820f1c8a0ba20b0c4bd0d3e552c741814702c20ba65a8808708990a7e1fa82b30d3e10e400683670fe60024aa5867f00820b449828079009e2a2432f84bd016621ac14f920f221a0a8cba28a87075647aa14fc17b0d5a0b1cb608271089a0a7c45482e905d6298232fca890cbd1a2e3c98a248cbf10e428e84368c870cb48864633a60a02ca2f5cb0318362b722e8c30104ea00922cacb5722290ace3f982b3001a0d9c634923329f116468859111221e0b2c7f84437ac925cc490742b38cfe1a8c347865f001a0d9cb1a82b309421652159c67f0d46174400696e908720fd43f980092c6a16442f580730f6e0acc25e84b9094e039c21b45f3865a0cc495e44378cfe1a8c32f954b0082046c4ed841b0c9610dc32c85f304f652740ac8abb0c1e0cb4308cc371605183e80094f5222117ce33f86a30cb617cc32f865b022a009424e809903ae532a2f9c11b0cfe1d0c2c442b38cfe1a8c32c963500820acc1fa85eb00e6106c33f86a30b22192c21b85d10012552c02080e30cbe046c20d865b0cfe1d0c4c445eb8cfe1a8c347865f2c6a16522f3c14f0be5164600683670cfe1a8c347865f2c6a01043fc8a4d0b21174600683670836196421c896f105a5f6c52693350c9614749828917142914663e2864a88731464abd868f087258d42e842e985d20bb463c45d182f616560208591a60a5c3228cc5190daa10e40bd800d06ce552c33f875b2a4d146621c84c9097619fc36c86bf09bf2a2452f443987ea00341b384df2a3a293410284392af61f44bc444df899212ecb4c83f5001a0d9c3f9867f0a3205ac26f45198fe60fd4020954b2c6a002408d800d0976132428c867f0daa0aca28cd6992c0e0d9c78784df0daa587428c85908b27074c0f280f68b230d9c33f8c690d3e11343ad852790561e0228cc20f042246f409644df8cfe137c36c86bf14bd137eb4c836713aa31a226ed71906e20df42828c5e87eb00341b3807f091253dc3f9804f151e58d4028892500120104bbf868f25420fd2244d7b50d55104e3c985ee87eb05641b3883f13dd0f9604a89a88777043c0a942d182d6014403c42b38d4653e432f892729965a64982429f865a0cc48b3426d87ca2732111ccbb26fe09b2110c2df2e4105ae78783630d1e1a8a00eca5512550036006826300fe19fc3f9800d04c653dc028804f13fa088407b820503c6074caa5801d02d62a3cb1a892500360024111896f0c2e1aac3bf86a71792192c9bd963529ee0144492800902360fd41dd829f08f20ef45228a3c853f58d458b83ba844719fc08d8589074a1dfc353865b0c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc45d744db8186136a1ddc0c3084202ac0b794510c6e26644748967077517ce66e83fd17290f7e04683df29050c1e7e88c8a853704b49c882cd100a04e41e8830713350a0e13996130be61afc14d812d027e0a0c0618295025a218c16687fd100a5af4374890d2ec90a6e14d82732c260a0c09f80c301ee03d410485f3025a0a54a5382cd199a5d0c1758263147a24bc1f688a9224d0a6e139913b05363ff232fd61107e20fcc5b9428384e6584c2f9813f025a0a0c14a83f5a94e1472141c27305060a6c09f8ffd2c2617cc096829505d3529c544429f853e19b4a534283827e0a0ca53851d04e604fc14194a7151244ea141c2730be60a0cb0942958cf61afc32f4273827e0a541408299052e09cc82491b9011a0fd40618689059a57ec09c96a505d21ab6402812d007a03a403989af13660f42344c3f505320a541398297209204fc344925b097a19b49358fc5096211ec27e963724c11a2634484831f891a26075826124d60d6423992608cdb0984004835900f50fd614c829504e60a5c824813f0d12529c8c782430cda496c25e800907e919b68c794a70cda3f14240851d24d519b621082b12c6a49843368473110249ac46984c1103e0e74936856b21811a26174862b807a098465545d7896227421efc08d0bae067c02d862a850f054c0f4427384e61afc09f812d050e030c1ef84db0cf6197e15986d889b704b432f43df827e0a1c06182730d7e0a5c14a812d0cf61b6415994a7059a1ff440296bd13361ccc82587e1097e18a43119045026a28f419c8fe285671084160869309b50a1e13986bf052a04fc15984c9050e529c26185270cf61b641ef82650d120b34065939d1512497c7e1847724b11a26b5e877d2d55149e09685270cbf218c16686d72d7a266c39996aa8a4f032c53a44db8d4610963ad85ac856709cc35f8297052a04fc14394a70cf61b641ef82b30cf20a5414b9009048604fca5382b1084a40e41329635208619b4440887b11a621c41ce8e792b6a151c18a8fe328d240d2212c297052a098c2418f4a87bf5d0c4a5882d10a50ace82084bb15124112143c27305071afc09f8421025a0b0433d88690d261b6435185b70eb620d42934273852a0a046ce84c9236204fc9cd84c3236a12042398f952c6a46ca09fc2b3027e0a1c33d865f04e617cc26483df09b6130c34491b505061092344c2b3027e0a1c32f84db1ee619ec13985f309920f7c261868889b719ec13195e70d4e5154bc4427384e651549aa4287856604fcb09828705060a7487f8e1909b50a1e1599613027e37d489f828709b643d232fc13f1792098c159865f05061abca6a84c90d5a3daa357c65f053604fc5e4826312ba0acc2f980f51e8a534c00c84bb0a364e74b9d465f827e2f2413182b31ee6197ca6a84c90d5b120c1ef465f856604fc5e482631ee625742f980f529a6006425d851b226a4e74b16463385060a7487f45f3a0260a0c14d8fee87bf44d414190f6856704fc14a828105320a5c15983de89b759ecacb86590ca21b1c2db86a287eb3f14242926a85670acc09f867b07ea0814a2a843f2f121dfc35143f585660a0414a813f07ea535426491b11792098c35643f5852e0a546ce94d300322f2413180f51e9612ec28d9041273a11dc82142b3852e0a641408295027e0acc1efd1b91dba4124b3d95970cb2194436385b70d52098c174cfc5090a1ada159c281052a04fc4ae82b329aa132426191b52362296413184811f290ace33d82951b3a09ce35f827929a6007c52c935507320e4cb5e841b105a0fac66c4209840a03da09fc6b50566082413984bd226a04fca0a4273827e0ba413285f304121ad41598f7307ea44ea104c13f0d6a197c25085f30d5e584a09fc5f313ae0acc35a91390cbe128409f8209025a1b4ca6a967b2b2e023407480eb01c644fc13486592276586c378913709b618cc1ef82730e951b4e15986b50cbe584c369851b097658d489a8475226d1b4e2f986b52c26534c048867b0d7e09e44eb82b326aa1e4436991352a96131400488ff2d7a220a369c47f22751ad62f982b305321b4c38f94d51f8a1d4435a82648ea3565c328808d15811c7e36982970532197c25085f305664124357c6af04ca2f22369c2990cbe12842f989d7056604fc104812d0da63914a6a967b2b2e023407480eb01c64994134865904ee49acb0d926109b618cc03983df0e9626bc3b88115215607a448c83ba8da7197c14c82b3052e41242f994d30032024433d86bf13ae4d5436984bb0a364104b1a847520851b4e14b90450da65bd4821800908e64102369c299052e412433d812d2c6a1a4434c88830d46243475c465f8be60acc32f8a5904ca1b4c35796131ee60fd489d84bd0ddf120c89a43f5890211ec89a83f5226d1b4e3578299052e41247e286af0d6b1ad435bd26b097a120c92d46b5890211ec92d926107eb011402f83f48d5f1a4c09694d30d7e19ec00c809504f219ac910879507a1197e4ae865f0be64e3c98294d329a2584a32fc5f305660a6414b865f12b9082e2b5820a8cbf4e3c98294d329a24122319cbc317d10fd6acb808d0cb20fd413b45f3856618cc87a8287050a44fc7fa84c9226a5054159863321ea0a147fa85f301d644ec143913f099211fc89a45f38c660acc87a8287227e0ba432f8633056643d414285f31fe9) (ReplayFast.packedGroup 6 0x1a8405380af015a0ad409f969b0fd200944ba8407133623aca0649758ea21a7c36780af027e4fac475c8eb15d92366b2887b68ea353e4139c751015e5a4415a88d904c2098c13996350d421d742cf86cf0f6e266c3fe967091b31d440579691040237dcb1082ed16ae2c5c0a297ae8ea32db43ae869f0ea20ad409f897504c201d496089fd0a36586cb1288d90d9d27f6b4c97af2c6a529c367497596da1a8434f8751056a04fc07a8df705da146cbd792c125e22c7436189bf12ea27f25b6c75116ae09ceb5e826104c648cc3db82732a112d5e6fb8b170d4619fc4fe92f08ea30ad404d80ad014e259c3a8826104c601cc07480e30e9648cc59986a1121e4b6448c80e181c2087c08a4b33ad7a351c3db959704e629ba3a8c2b5015a029c4b38b17027e1d443ae97af16661a84260851b2c6e09943be8407082210745a8d5c90b592cce05382b5015a259c58b87510eba5ebc350813f0c6651bc58e840716661df420895c9098e2bb2599c7fd04ca1e04b1b973d270e269a58ec75d0b5a10423a8c0ad014e0ad44b38b170d4619fc32896bd027e2bb407680e50d9e1d449f54b178d22532a43fc87f053258f2577c80f03c21692365c6cb13792bb6b3f829915da3f3423f8fd695db120c242927893fb120c4614125918611dc4fe88c308ee0494b9d46b78d6e1e22478c03d2c9a4c144784297901e0784b9342859c820a5c140828500910a5e6f182971af52b7e25d8a5e958316c45924aa794a20db451d4a9b8fae1a04547c80d0db10ad615a80dc8d9f1b3c2e590372cc926e605289b8950f54241c38a3a875b2afc58e8aed16b20eb45b04a558d8e2952542c15927862bba53fc9af12ce07a23cdc79b17e129e6406879c94e71da4a7c4a6f94de46bc140913094df0a6462d4837807a593441b49d193a21be2530c681128e1b6252ec6d70daa1d8a332c6650cae1b6240fc019103d29561e0827894a71c449d048958932220a176c1d303ca03c216ac89505da29e416a8c3485db0bb416b8a5294a3294452a4a4f98b20bb416b8a5c930f2e144c38b409437599c17682d7143528ee5278c26946328c451d4a239446258a51dcc272cce047451d4a5b905e1be252aca7305aa30ba518c2ed05ae28c2521ca4d0ff620b4b408361081e28ce18089a0945f277c24281469447288cb3e82d514fd288e17682d71781287e611811d16ed285602e846e93fb0a5caf449ef840206c2380c6930e01277ea5e82992ced1f4e3e387d293b755b40e889da93bb03b407281e893b7582432c870093ab1d8c27349d190060ef41b049cf85924b9402b97c4933326641739348936f1c8445d42e5936e0b941738a288a4f006429349cda266445c19290748fcf11bc3f349bb90561be24dbca1905da2b5a4a6c94d17dd082e33c820a933329241768c128ec34c743b0468798ee1a1c59445278022149a4c4c3450eca19aa4b8c66104f925be20a89599096334c2da8cd6882b10542e085af19bd19b6653866d19d525260fc8a208a5b1c6c08a852d02a524fe9f587fd149924d63cc866a925f4e4c26a492b950a142c549492782ba05647b249258f265a823e9c7d309cd247631184d48ad724742b5856d2479247691d856f24a51d9e418846c8ec71d9c3b1866a9213590450f440b9536102a481c51d151259220a7c793029e17d247fd6bb16b123ee84896c491f31b1427348f38e661042478c9170bb229d23d4c29d0b965afc17587a891d7117415880dd0822101c4158271098e24343ee48db8c52102246cc26f080d0f961f28b6c9187230cb4448d38982163a3bdc7750ef6139a465c0ad0049228e25f858e9103232c2e7829c90df0fd44cb47f58fea0b22431c6bf0cd520fe3db8805101601cc03a80c30562037421093c101d21d2c4d981150e3520e69cd8a890a3a252240fc01f02a51fce14b8fe08f631f6c20847a985da29f23d1d129225e15ac83a47718562037421086bf058210e23a8c2b101ba108413e89670d6d1c7e31c81a103320a1a377c3bf0da70254a8646b7877e07a235acb85130e003a356c4c326791a263e287d109cd19b61bd8b288c67074c0f280f88baf175c822427384e61b3a315ce990255175e9349263217e0b2c9334559a17614ce0ab8fba89b7023485582768873109436c43f591520a7417582ed14de0db4530429d853a0bac98d42e9a1761584928429d94420bb4595427384460bac2ac82d704e50a6e10b883d03d225ac380428390561f7a139c37b185504fe09f829b05d20fd4141829b05d212f4139829d226a18aca0a429d89b60a0c174829b097a09cc14e91470c56590a174c29b050609cc07584bd05d20a743778f7285d30a0c14d84bd01d6136c13984391f0108f611e89b712d607a214dc13f0bae0ba4a53829b1511149e00d89ba853704fc174829b0506136c319808d01864e4416681390dd21ab435342e985060a6c01e85328537175c293829b05d204fa2ebc4db04e6580a14dc13f0a4e529c14184db0c660234139812d01865a6ca379391059a0a6c402813913360f4438c967f2b8601144e7452789b604fc14182730a4e0a747b9913b090211ec89a85d7226d149e7c0848522c9136e141813f0d12136c29384c30cd91a2614184c30d111abe0ec81d103651a26336867b138919b614184c904e659fa319c2730c6642d22f9c5f307e6)) (q (ReplayFast.packedGroup 6 0x29ba0c8d2f102ba542208ac70104c902ae09f80ab022a19ec0928139179210840c841398cf6106cbda882f0eee203409c86d88323254436c87d102731f1432586a6824b19ec0c893bb0fa20bcc20d81ba822b14240558125022a030c09c82cd0d264eb46008359045d045608a92c10a1202ac09f8bc914aa106c14a97b4824b045417580c301ea02ac09c82cd0d261a9c33f8c1902490bae08a82ed0a1202ac09f8bc9040a5ed40788777017e4b04b6c87f685cf025413e42e38a5e16820ddc49b03210516128824b21d9045609f80ab0376051408a82eb02720d5a117d4b1045e0b8c17388e2845f08bc4a6435788424fac22e85b685d75af4af980c308425af41d082cd27d60d5c3fb4295827216da117cbed05d6302a0a2c1bb0a121ddc09f80ab179210d420d822f028a060e3e2974309cd051609f80ab179208bc20081bb0a121ddc0538519015e30043be8435040a106c14a8183097a03ac28d88eb0d220514b8b939c83072dd40558bc9083604e4408848513be0d64b6a85211dfe060a117c0af037614243bb813f01562f2421a841b081e08bc139c67b151d08be09f81bb01562f242848777014e146405780ad0efa081420d8273097a0394260853d0b1e08bc47d4273827e06ec0558bc90a121ddc0538519040a2dd45e4841b027e04e42db8485078609ca28cc41b2cf61fda284c0ab0d55126e28c9326852b25843c7864b266509ce4ef85d92c7506ee08a80ab0911045608a80ab093606ec0619743059a0a549f541bb822a02ac0618139059a1a4c353867f015a374c0dd851b04e504e609c96a483770b34349977f15d904565e480ab822a5474b5e85090376106c09f80ab07fe04fc6a3883f297502ae08a82052a3a5af428481bb0156106c09f8d47107e4b0413d9609002614f2284c13f0156069c02181152a3a081420d853d03be031409f81a72d1a0434222939d0b4253e216bc0e30a121d2a055c0ab022a547420d813f1a8e20fc16b81152a3a5af40dd820504c656dc95f42d7827e045420d951d015620fc6a396bd03760b5c1ff94ba837706ec0dc42d7822a326409f840f08365474055883f25822eaca8483b9150a53e416b9307228908be35a82d7045e287c007422f92aa2ab40918adc815708bc08a951d027e02ac13186328bd719d433c965f22dd0eb633e87c10e5d0ad61ea879512690a1633e87130e8508be08a951d2d7a02ac12f87b7072604fc21a8263083608bcaa7881113be0a1425e88eb09061a44351867d0e0e1842142c0ab04c628ba117c1152a3a04fc200822f097a1304bb3867d037908be0558263145e045410280ab04c603e4060841b2d36022ca37813f2a3a5af412f87b7072610d4107845d0fee565c1dc864b0cc21dac46581190a5e0ad461d40ab822a5474b5e8205083604fc64c822f0186589cb20893f0f6e57cc857822b267a1ab425e8285033a0ffc05581e92b9600944a381110b1640742ac800e850b0454102822f083604fc49f8c99081e0efcb20951d2d7a1edc857933d097a1ab4116851b028a23aa117c115040a547420d822f00e6038ca7c8d5d13720454a8e822f01c6351cacb813f083620fc47d80eb16ea0a1414dcc99081d0a1613081152a3a04fc102841b107e53e49198a6f00ea29343fc914505ae1bc406e85eb14fe26bc1968331003e0f54b7b916e845f02bc13286932d46045452688191932081404d951d027e18cc2ac8285075a0394367822f015a029c4c1829a8d9f12f409f81152a3a18cc132956f11d50eb609f8115040a099420d946f2d3603e438080ad14850a161d6828505ae2bac5788ae103e6182c3689376856b0b5c4bf8c4715d6171c6294285875a0b5c5564125824a4bc2112d63d0502089208ac13f056a045433d87e9123e098413182850d9e58bc493c6bf26aa059c3ad87d10f010a1609f883f0b2612ec142491f8fd2045433d82b5027e03d417686cf0186254436c87d10f8a146c325872f0caa230e461891f0b7a16c438f83b3164a0bac5a5491f96520bac5ac48c391860ecc2e585b91a520bac66f48c38b96171466b82eb1a3120fe33d957b2f121f443e2872e8fd3045433d82b5027e1b3c21080c312a21b643e887d70f8a192c32a87e904c220fa3f4c115056a1b3c21087e90cf604fc4a886d90fa21f14325875b015e101c25b84c32d36030c32a84fd09921f5c3c0825f2c5e0ee46bb8c672f36247c222941d1186404457f85bd15f1247e633979b088a507446190110b96171464448c3947a12146b847e9822a04fc319c67b0d465e2426187d10f8a18cc3974751898635da38fcb4105d6212a2acc0830532249c2ac4273ac6e23aa08ac2b504e604543a8869f0d421fa4130826300e61b3c21080c3294e1edc004880b0ffa1b944cd88c32a120ad409f8781168e1ccc38784111cee1c7c4548bab05d605642b2884a91e70b0413247e9822a04fc139875101ea146c36780c32c1e4bc4960869f08d20bb409284b90fd2097c48f88351be65ecc20847e984ca1edc3be964687cb02fc4cf4115856a04fc05780a70fd2098413180e901c61d2c4d48b330d421b3c21087b72c5e04541f2880b100a266c479871a9353029c3a580e301d2107c4d894bf135207a24bacd350c1617f45da47e984e61b3c061979b0fd212f4475d14305323d9a3f4c2730ea21a7c36780c32f36) (q (ReplayFast.packedGroup 6 0x26a64b385a28be314ac2f849998b7a212a4c4c09504fd05160a28fa72306091c8884983ac6e1a44919846892ff4e74b1a940e92f703bc07381e892e726242734053842e20f4029946f11d1058608d816092d35c0418449638f0e440c7b8824b21c50d2e882834b22f51e1e6c7878704a2093c7c34707948a11d438349559cda090c6f74839877a0c2a3f3c7e7107120de54c8a91106d2546474823a828b05147c682431efd25361de874e928f48e48ec83ab212d240e0b88902927f10444b48408926b10448ec491f8e26559a484c8050fc5240e0ed889102de29e2365c8030d951d0e48184850e85240e7e1847d24bd23ee8de8410849b20f447d824d048a351247fc87306c523ee41e8d55048e37ba362d5290a821e6a043c0870811178e27388070e22178c36248f192f61c8a147d001051e43f2144c2a10512406a165c555059523aea898b6891c7075c04c896a91970b5c5bf83f3170d0f9e1f38b7e87b7150480e43cf87b60fc45be417387a605cc1f583ce8d6746dc823828b22790f9635983e491872cf459f85fd168922be56a8bef06e62f8a440cbeb06e62f7a143c5d9050d21fe304860716e521ce4d8971c8eaf1d5ca65866a85c7052c171486fa066445414591a8907347fc23a91f4906f44348c0824523bd206688391fd064647323fbc41d03d11fce4af8fa08fd3020c81291070516467a3f3c47f08f247ca3a8c7511f011ea601688728bf717ec5db47518ea23e623d1c08322e24382148c7a31ed60a447b947a3851a0a8c7ca479da9e25c323b5c02b12e51d4e367914d08fa3dea3a8c2891f891d0e23c8fc08e4346441b2428181060a02378cf6d1f520a8c7cf46c58d8a1e72367c48508f23dda35ac04725b215fc26946ad82d635d4129824d115e5db233ac6c709cd18ce8ec91030546478a2b5d1e709063e7a2acc0831afe3a3c1528de6847308e439145198ea64b0a140c28123f51426041974a88ef020c0c094af050211dcba4449ba12e0ce48f843f5810647ac7cf848123cd0f0e0418e490512379a179c08322060a248cd42ed8106443414491a285af0fb41fb83f917350a7e041945c8327020c14f819305420a3c87841938106064a0c1ce4103050a7e04194dc8527020c3a6910520460a948f7428181064a8a112c0831415060e0418e4929be35fa0b5c0832336478c149902082cf00e4838413fa03e0a948ea413d97ea2c0a092c6732eb502ae07482d6810704fc055813d010629644a5812502ce05ac1ca9743139d05ae0b38083015604fc09e812512962964417933503a25d0c9724167810602ac09f813d024a252c4178a59084219ec0bd86bf26aa1d6c0c14083827e02ac041816b084223c441c813f02d610840558083027a0a0447893050d3e0984a53829f04c619ec0bd86bf26aa059ca86866b0eb61f6c20083b908060d7c1fa851d1ac64cbcafe81350f4615ac3f9416b8106098c055895d083604fc09e867b044a098450d82ed2a2223c40e7899702d62a9a176c0ab14450b960fa8a388503108441f422585ca4d52041c13d015604fc17682f3083620fc1cc826501064e6c1128838810704f4179813f083620fc1cc826510d61a7c176813d10d220bc33d80ab02f6020c09a8445168e08fc35c86f8810702ac50d8083050231ec0ac815d1eb50bce176813d015604fc4ae8421273620fc34f83c304be0b1cb6d82f310710f0e055895d05da51ec437813d0156257413282ed27360896b1b84c909862a2411243579c3e5692179c4c90ea10bb609e867b015605ec09f8e410d7e4d5441f89bf0eb61a7c2d682e505661bac132839911850bae241847d244d0b96a1a840112b90b5635e888283231d8c1b04077807a01dc0c8429d812a58aa0ddc0192a36111209ec13d037602ac2e582e4845753f456a41bb815626620c8c917106d04f6055813d03220e643d4419183764b0409e86a10d3e064421080ab053a5444417890303a21baca53822b106a1e043ac875d276a1f9a14ec0ab0f5106ee09e81bb10d60b54417813f0156064421088f105390b560558191097a0114258808109fa2a245ba429d84ca04f40c8842101562bb4475851d2c7251e49cd875d106a1e020ddc0ab053a04fc09e80ab0322108447886a10d3e05ec2ac95a5034e57cc70f87fd0dca2d1a09ec191015604f412f94a70376240a164c3b906161984ae5429584e20ee4117c76306c906ee09f80ab03225af409e825f059a032c16494a704c6351c9ce851d151206ecb45804510fd04f609e81bb015654244848190827b064421080ab027e23c40558191027e5af4af995a50ab204f42e480ab11fd06ee0558880832302ac4ae841b027e06440dd9511105e4c140e888f12582240c52a89d72db214045aa84e683770644131822f032204fc055895d083623c20c8c0ab12ba06ec1cc8a1b032202ac4ae81bb14360e6434f813f04ca1564ad289010032253c11f41bb8156257420d813f03760a54219843525820b549b384010f1209dc0ef80130a7a28c45d542d5815628ec4b196bd12ba106c5278285136d0a560dd822f8156258c5438a1a837702ac4b1895d027e06ec1c98a3b1226294411788fb14624d9c1ff82d5149d08be09f80ab122628ec4b1895d2b2e553c328866107fe10043a18a31149e1c84b5a41bb8156286c055813f0ab2569404689df02ba) (ReplayFast.packedGroup 6 0xe941cd875f2cb22b347a6930d0336161425d8b84827f2e1c03f801d278a146c09f884f078e1aac10497b5110258d44ac867d0ef25a94353865b13d624a42b889d5082a39b2494c7bf0f1e289426a4881adaa107c3af867d0ef25a942b889c50e260d7c4f58791061d0826202813f909e0f1c355807f003a146c1049753027e5ed44408058827f5d4c10496d50eda007407780e70736106c417843f12520a1cb6e813e92535d4c3b6892884133004ba98953129a082402c4953aea6107cb6a876d003a1dfc09f835112f64afc1e2830f16d61d3a494d635027e4c7422848a387122be2427c07f0d5619ecba189c50f6e4f144ac875b13d2534c57043e9a7ea4c321e5d09b175e48121e3c6ab00fe00749e296d5114625641f4877d0cfa1de43b9873b089a2714b9b96a50f6e146c42783c72d720f2c95f43c78bda39dc97f83c726f5213ea6581e112510fa645196d50a8e1aac3b6807f003a146c09f963507d2213ca58830c827f058409f48a38d56007433d895911461cec36c47f7adee1c3c089c113021e1fdc185494d8756440c84a833923c924a622894f30ae6135436084a491f30dac58948f193f20db45f244dd866613722f1d2bf07720a4a26ec321239511fe1c1837d06d62c1a00ecb8701060074886902b08fe19ec152920e88ff5cdc3f3401d970e00721acc41b0a42080c478938e841331cc57c838917a500761048929041201fc00e847f06b23bfc40587fd1ed25a9223fc4dd08fe29ba26ec07f003a19ecba197371dfd0bc66668a3d06fe141200ec07f09ba0074a7883592d321aacbd78959148a0bc200ec35901a2007226ec07f2d3208242f187e709ba58dc5ed45e3841211fc8ed42d9a206425419091c8841323e403f85e3278a5b54104804108365a64b038205131a0b644a6882f12a6294604187e692a72d5459b494da9fe23e603f85e3278a5b54104804108365a64b038205131a53c430182d9147a1414a138507023a23e41ac86ab2f5e1df44a948f988fe4262360c6c111f123c60cc8822900f29045eb851717a90f1e1e392be8bc7020c2f1807b0fcd178e03f82d9074a1df4a78839b0ebe4f14b6a96072d322b34528877f083e2d342ef97372e9e222c33d84e7100e135c31185e311e2253414948f191e24e6c1e0829294a300245cf495392a6294259bc0552bc636bc403888a8a0b5c0c59b850516b12b3620f8acc9763084c83843ab875641c419790a6975f0ce48844bad8fae51525d5d10b06724272457c3372229007633d97430d4e1a4c3db801c89bb333426e88ae8c87190c84f4acda85a2b341b24ba393760e6a16ccb8705b21342576d0af0736236216cc07f0d560b64102882f027210fa16ccba300fe5a643558aed06b25ebcba187b7178e16c42e58ad105b22c925d1c67b0a7d2bb657687e6973716b4344812c95db2e6cb9b4acd807e2bb4aa648af91522b3428588ae8937126c8824ba187fa0fc463e4b9fac6a1f9a5cdc67b09a122ee417875f11752e1e5a6807a970b4afc14995fb034218da5bec6c70d861dea4f8c37d0706212a1bcc37915e5063e08e818e8eaf107c3af880c82c305844f846fd8dfa1d5a5bac82b0fc1275657789728bdb107c4ea4185a4d241840c290d28bcb139c4bd937b0bda179426a4b6da7364e4c5914415882a22024acc6590ca21a9a178c2f112b1213eb19884e9253122403f441592de0c4cb8c838906e216a458642f18a8e105418982f10b5f16bcbba8b588b5f16bc4944b6b8ca65a924accd0d12b20bc41894885910a5d7a1e5c27f083a139c1e5897a96d3427c2b69210827f4c5452c859514de4c0446889212aa604fc8804b5780aa585a104c9a104112cce402871b134d2c768f890970ade479a578c9d7257d2b365668bdd06e62fa24fec60b156d220644089fd194a0ddc4254aed8402180a283cba30a0e2ee2574caed2f550b6616c8ae895db158c2af91f884d709ac7e4856724352b860c1868903252b7632986d8955b269c27f4aa793360b3254cc21921c12a4652e8364950f146c1344341aa661a741a043db8a8e0f6a45dc3952e0d0f7eab683de8ba3083c2e8459591761652081c0830205060604181809127039444941dd865e07723b5c55b0ed519565428654879f0fb41e749db857e276a4e0d5351381260641393ee92ab020c8d343e98cc20fa2487c0832ba120e65428980849309244aa41778e2e20e203dc07b0011031e0638176916f0e5445b414b8296243a542d62702f50ade2ad82b694ff202c75c4535880614d2352c6b90d4929e6838908d05163f7a537d10723f60a948124a5981062daa528ca450cc2213a527d1fd220e0ce484c4a4589a2129430b84d69487058ca634a3b866a0c7c89049cb93962ca463b838317dd28e61be8383165d272e4e5837f06fa2b524e5caff07122f521aec3612d0225aa0c8c191041a0d72128cfb704a244b22fbc5f713962152518c38719b528be1c0837f16851c4638885a28cdb32e433646878d0e288e5118aff06d22c3a511c37306fe319250fc373195d286e48687809417044c0f4488191022b3a124c83d048a09246f349fd87120dc4585495592aa20f23cec07d00aa1e72410c821285d26264d78988927b208476b893c93bf3eac24191fc87f72f5460b83fb16dd273e59485b919bd26e655e85b9176126de55e85c51751)))) (q (q (ReplayFast.packedGroup 6 0xbfcb288df301060dac57f85bd08c62be43ae87812a4e20bc5828af507e64f6c2888b0086d7172c1c4837718ee296c63242ff849a54fcb288df3031e0cac2fc838306fa0dac4178b290b6220bc4158a3907f20e0c1be8b2b05fe4c44510436b89ce1be435642ff92b20e0c109836b06fa2cac5838b25137648cca588151147227a42cc83f90da224fc89f424d849a32a4126818f0ef20cac4408ad50b7a16c45678ad10ae64bec4458ac9039e0bfa126c18f12a6093410989d2831f020c19585f90d5232a40c78df32ca254fc881869b15aa16c4568875d09ce20bc565875315ad1a6e04185cb0b8a16e45ff8c090eba139ca93882f182e1e7460983f903ee1a6a354c083065617e40c78df32ca254fc354910304262bfc231875d09ce20bc57a96610ea714444ab46a9810601bc7ce469b8da25c8c3f88820870b4bec966859f0b421a6cb41432b870a0cac156867d0d52559c347869129f23054308859f042615dc8a14385870a0cac0c7c18f0cfa1a9c3498962831f32a433e80832d4a1a9c0c78e6d0ae1063e34887730ef21c743c187b30b8a16e42e5875317fe302439d94f3031e3be49bd47b38e3a2b5456b85bd0a222b3c3d9873b15b51d4e38e85c50b962ffc5f78c130e760fb40fb8c170da224f2356c75d14390e16195838513a60cac1c289530426093633e96a512b21a9c12686930d221b343a991430a3a12f425386ad16465824280495392a6274e4e9824d849a19f43bc87732d4a1a9c273869303365db24e9c9d3192e2bfc36885c519361cec64449d38b7a172c57c873b2029254e109837d0706093433e87790ee65a9435385710d261a443c1819b0ea6450c36784bd0d5a254c59488af037229524a9c3830e3a16f42d889f10e7615dc2288b4b0f662d3a4a3c0830da21bda47cc51b1dfd1ece04183f90da21ecc9b586f6870b0cac1c28ca911022b5450c85bd159e1cec56d85b115a21dcc33e83f90d4e2b5c348931129e62b4a440c67d0b72172c1b68c0917c634fc91982330d4d0e16654867d0d4e1a44bda819515aa2b2c2d8836915a252c4564419586fe0652195c8f9065630545468610865723e419594f9182a184444089f906d60e1458996ed260e4bec919963712364e6a47cd53f2ca20cac4a989d31be65ecc47c894714165f4c7de8fb9148a3eea505c083294a251e0418df32f66251c56d8a0b15ad251e2e58a49182e01ac56648f99be65ecc4e98947010632a456e901511f12b762e5806f192e4f6464d4acd9f7a3ee43d58fba951b020ca524a678cfe5cda505c6d123c5274eb28953f0656254c4e98df30656282c65497b32fa6020c7d48fa71f56291680a87ab1457172c64d4a0baca237cc505882f0f021be43ae8a1d045616e41b68be0943b0e0c1b58b0d0b622c3a505cdf32f661024041894d1226178c2ca832f140b0c6488049d39be60cacb28953f12a65ecc4a397b5010632a447c90150b960e2463b48f9aeda1a4c353867f11f1254e4ac867b0db21a9c3478688928f5ed46f997b3010625641958411129a069c95f960f0de3030cb04432b8de218444a986f1140a184460a89f904260e14515806d1f060cac7b946f19be62dd4378894693175f4c654494792b2282a378c9471be628145ba8ca92fa6020c4ac89e90de1251e90f8df316ea59440418959143a27a44aa89472472262cacb84bd0962010c085874313a6270250ec95913a928163558a0512b237cc5ba8a0b93d218ca502cdf316ea54fcb288a05015a02bc50580af015a020c4ac89e912aa565c06187b70d261a9c33f88f92e8e4054076815d02b214f47ae4a0b8106487caa683aa940b25646f98b7513ab27a4149498ba472277c4adc32f2209254e041890292530de41874633810618ca481d23923b100365d285b9001923e68fd84831f5122fe186931d123122be102882f08792206a7c8c150c2234fc1fdc9f9070a23e20c7c3fb031d181e4d384f88bf73cfc30385fa909f33743058b948f734a9c3dc8561117d1ee6953898b140916be46185b50b5d141e3308adc8a0b141408e85068f47322c7058c72878f0f1c3d18aa50a1e34123d1c50b0a2e2a323cec21317dd176e5c18c9318ee176c64d473d8f72256a2fec7c90f7a17b2238c6eb08e1179659285b3165916be68785fd1a1100765c3801d00fe03acb1d808300aa1f9a290c80d151e5aac21c450d8f464612230c1a3033a07a2226d3550d124e921bdc64f27ad0926581824916062f341bd8ac6882b0c3cb4f874e878f2aa469c850d1a0d0e3e457907086f3043c50543598f22192a13fcac906d22b2a0c7cbd515aa304c60b8b6f181e20740f6818e84930e3c1bc401d81060072104c383163d066e340880d0f7a1b6209fc5af1a1901f65348a1d0b6a299a03dcc97160216d4648401da9e201fc09f93c52daa066c00e8521094206ac1ac401d833604fc01f807d00a20154b6a81370a424f1403f801d0d565ebc03d89590a36082439e87350e761de422687732d4a09fc73e824908c109fe07380ef00a218dc2ec89030bc9082600e813f007e374cb6a807d03361aac290805112b23c3c03f80e701de18dca9f8aed0bb209fc0cc8192833704fcb6a8521003a01fc077803f00fa4f140cd841b0bb2066421f87fb105e1e720cdc13f2daa148400e807f01ce03bc01f807d00a218dc09b8dd3278a) (q (ReplayFast.packedGroup 6 0x15462b48551242d1ece0cc81328597159484f4251a056481c84f82cb2419093e3d9824f04a1183643f860d182d24ae54697ae838324343ad81c091c74acc5e54107826e557c0834557a426155c90d48ab91c63c3a44bc08314f1218e0418a6e8c8f2a14553455981524fda249c4011155060e0c18558858707644ed400b8d860b0a003c02d005200bc7fb80631e863ff417f8583200a15e47ff87030a8e00142538ffb0afe40042ea852911be000c00384bb2006002c32388dd092517de10788628a5b077c29640e18046038209cd51d027108f6106823c83771e4c2fb40cb819606ea159c20d05650eee05283ba8c3b20ac30e46cb912e38fa300c80b0d950eb63e683ac852b083c14a400b8aa6002a2fdcda10bf618020b4ccf702d224aa5c7c92106e10f861f091068d674fd43c7949d2a190a3e36e8c4085130a2414786b2951b075c0ef8a8c94af2b2cb42466d859a1fd40ec93a482d3145c0b443e1a3ce0a8481242238cda295c28b8222879f0fdc1e783e1171d2f2e04c8bc2978f1fec9e84bc3826204bc01241898d7a27a20c2c18903092f061fb83ed172d041e08385a697771afcb4e943485db0bb48f54bb982b205747b14a95952a461a12ac1f904a90f9e1e783e718d50b0e16196088b7f1afcb04431f863e4402144c2890d6504f62df813c82db0de4184409982da02625dbc41f06a620325dac88309f61b9c237438987124c325d9c3391ed92ebe38c811717492c8e796920a8d2f4b34591869696d32da49064ad189fa54cc56842cb8596482a5d2c8fd134e220a5cfd19103612a56844833921c106260c48a948ab7484c851855b24352e161cf8b79a5f653e23b1c76311212b56b1b84fd15a9278608689e096d7098c00e4b5b834206642ec4b43802a3e5a535c8fd09fd29a65348a6b0a26325a534c5150a2229a259bc41d0611225601288fd11292c7e6fb972696270e2cab74b0f961e120cbe64b0f9f4211f48f94b0d84be14fa41cc67b0d461a446bb45458b0a25a42a2438ba7360e2a3ddc7bb07a61e54186438b907258dc327838a960f3f3c1918fae95e74d447d04aeda22a461c1238faa87f7067c1fd4add962e5ebcabd424b8496090c7bd41898312062c7f34adb8f7a1f243974969ad62163a162d58110220b144b4487f90fe23aa56cc70d0e1e1cd4b7d4ad7a3ee47f42a991f8919b196c6dd88cc8387322c0e18c72863b0c7426e910095ab51e497d956e95a731cc65e83e317292b4627d84f9019a5d6241cd39b2c6e20e4bc582c6847708fc1cb823a957307640e881ae8a9315248fb4891958204dc4b5810b06c90f261a88353079222440f449b99372172c2d88ab88d2f54cc11b869700ae14022c3d2b7263a161a525c5130a22292a566c46529612a7654e84e691fb032447e4acb8ffa3c82564c7fb1ded1e8e63987a303f6299210dc5c104352b060098e26953b1a4c3764a8d8132259a3f0c9770fc11c5ea5992c70e2e53aa1e4c1e9079224a2545c96b06c91c563c7871490cf3d1c4334a8392665ca2475c8eb17fd25f63fd897c94b74beca81486790ce49fc2a5929e8c032eec3008bb2947712a4793497d9006202c4b94381870225f2499c9330ded05ce0b9893d86165a7c408417387a605cc0ec969f12790e0651d916d063648c2089c11306190dd65d480a115250dbe1b7837507020da4658436f86ea32941b78cda948b0064a86460d8c1a2dba51cd4ab151619aa0b2c82902c90dd65818c7306ea3182511c01b1c7d28764bb87de914f024445347a7802a1e9a50cd6090d6d1d465a1884b07022be2148c2910ea1285eacb89d709a928568f891ef0f5647b2505cf6d1f220a2c7a449eb91a2248497646759c8a19d4ae549d3a3b63e7424091de91c7077c471438793d60e1c4e98b28870f0e1c1bf8cea93f31e4420349eb960631dc1c68afe93a70e045ad43fb825e065c02e802483df07bc513425583fa07cc50b424984aa0fec12441cb8c16072a4e7c265031d26f64e785cb158125e651184630b9616c4388c369161909fe58b866b137a1c4212ac27f0491093e12782551ef5171e7dd918b0496478a17fc67f2aad082617f82088b7f2c0c2df85c715fd05f600d817c92c7249c7ce495b81065d1a4a9cfb702ae42e2104c2092a8d1aa63548f928b87254c2e285c315b1254e4a9800e92a31a4c4a842f385e647624a9c5cf180524f61bc830c924f120c8ed49038d22140240bc20f102d23c604f8f6c91031a4450a4821a472240c4ad91f0902f205c12647ed89ce192c37647b3a21a3e9412991de8f0f02b45bc42d385a6258c3c38a828f3b19fc9dd47538ec60d8a2cbc6930b2d1cc62c5858f0c2e36ea395d11104a63e9a356c6b509a108ae11585cb12f105f600c817d11d108c611880248d5305740ac8f5c8d3719fc29f457394de120c23fcfa91eda0a947a443f9805e00e47b04389a7ea2a021c1c6c30d8e15c21bbc20f124d0dc639886450e550dae30b87ec8657231c496894684ff09fc56c836f159109fe1c388f08413082413f42ff88fe0bfc57a837115e50bfe1c4837718b909363bc87730b5a1c4c4f541958c0a2a720c7c6ab05fe32a417f824d031e0cac2fc96511be6020c0ca8ad50b7a16c45678ad10eba1e04a93882f15b62b2c56b83f90a224f6a0cac5cb06da065452d8be285ff09340c7832b0bf2) (ReplayFast.packedGroup 6 0x58d41368279014e0a1c14b84d1012e4afa14bd69910710a1e004867f018a3b2213ccd5d003a01d4039802504da0984a7c94ff12ce09e458b82e30a5e1a8cb1a86990cfa19fca538969096a2bc213ccb172af509b6136851b2c6a03ac00e826104c609e43db87fd149a0164b768c6884f3146cb1a829704da002407780e701d6186c00e807504c6020c57884d529fe188c31293e30c2214f44a6426d8a3658d400480ef01ce03ac6ae861b1a8e007413182410cf655ec15484bf09521a3c4f48c991126262435994d304f2390400f93990f2220fc39787c904da53fc04183e10a8e440c410809e84db5bb400e8241050e4b14136931701060f842a38b6308ea027c1f89136912712a40758d5d003a01d44498a8d29f1224e28d9635107355ec3e9c68f2e4d1ebe3fe89088c1b183447547a18cf61094abd47438efe1aaa39ec4e706a620421efc2bf07bd0d6633583592b951c8619296188cab18a40db446588ca1692290cdf701e2030c3c4406180c2176c32a80f5015e148232ac5db07ea1ddc3bf880d0d421a7c030851b01da12ec6fb89e917b6020c06186552c1e04d4222941d166d198608583ea8c6b18a43f245db8bb6127414945db893a0fd42ed82012eee1ddc3bf87a08bb70fd4a8e8061154e04d224ec3f52a3a018402180af01da04cc09a844502962a9c15d82d71c7e1d0a1fac06107ea03d4057849d0a43132c264813512d25a3224ec3f501ea02bc030804328de097caa68521093a136c4aa452187ea5a6ca37825f01ea01840578135008655342908205131a5a344bf87d28a4302bc2088407073e188c3c893b317d9147e3fd8984893b030c3db8d2b27210fd6030861b1a8e0fd426184bf095212ec41f957b13d2588431a952b0d22515409a839f296215121facd5d00c203b41fa822f29fd0fd603080ed07ea351c62789f681db010c05780ec87eb146c12f80c30f6e58bc5de880b088a224c9ce8b1e87cb2bd457f81f718ed08be6fb962104020f94b0740ed81ca03b429e40a58d8e09ea030c367014a0184a8e869f0d420e5c3bb877f045e03d41498bcb151d08be0968521015e04b450e82d7045e51bc1fa82d7025a12c42638aa110aa162428f931d0e7a29e42ed85cb157508be25e80830ad50186030822f1bee351c5f989e8845f130c264883880c3029414980a504be351c0308205087e1ff43db959712a90186096839f00c2198446994fe80c326c46a3867f045e351c30d80ad097a19fc26396e915425a6c35187b70b121a4458b9597022e018424e4537818a529c5f540a5814a547429b87211bee2fca390c0a50a6e5474390862329fd1c8605285372a3a20fc6ae80ad040a1ebca37969b2652263439089a112fe19fc3e98aa08a6f0294a8e883f014a54741028537037203c46a39609257d14de05282050a6e1304263946f2d3626344bf8d768a6f54746a38d5d015e02b410287af28de5a6c994933d131a2684b04897f0fa65eb429b47d385c653e23d7c7af29fd02961eb825f014a1a7c35087770efe2fa43e986cd0d1220343ed86db010609ac4ca80f52c425874281851b0976101c5ed888f2c5e0ee40b08c8918e6278c645499589861324ba347d38eee0d9c5fa80f52c42140c4fc86290972188c3e984070bc626524fcc9ef13f25eca5fac77f015e101c3c88bf12f6613044ad4be988222a3c10080af2eee1e866fb83b797d24afa052c83f014a37dc5f980a51bee53fca7c8b170d4619fc1db858e814b1e84052969b17e753fca7c888f162e1e5633f86a2814b1e84056825f0982357430d8d47276657243db959701491986b4d94f9162e020c351867f2e8d05b60b6811302de1e5433083d297e31324bae4bed86ca5a4c10789b097d70234a3646958d2a4fd24a4c7d10f8a25225f4ca55079a139a34ac695266d2bd60fc81ff15e928961a78112878b0d441e281e888bb201422e93ea93bb162425c858a925318d4bc488548f5f12f446946c592520d9229bc08b081e133425286c50a6e54a2390c205086a022c4c68a25099902961cf80a503ae1c82052c9dd06a225ac05288fa838b1ebc0e2921c97cb48643d6921a97c72f8c68c4a2592c228943ee47df8ffa20143ef424b84963e2a04ac09516fa09f2537d753098e09aa369c2930da6064a418c83108dd265604195c92ea605842fc8a6e85d7450c175899497c75be466b4be197c23222330d59709b6198408945eb8bd64d325f0c51119152f7e106805f00492f763058b8a97b71bb45cd4bd1adbe5a92153c2a71ee52f363ee89f90fc92f2e25f88cb825a25dc5ba43c5812a0f144b8892885af0b5c4654bb38e760aea59bce3f161d2c1e9c8954e941b020c5874995a2862c1c23a8b368ff3265423a8d0287cf2834a93419b90061fe40cd43cf879e0f9a14dc29b080d2cde59b8f76974331e44ab8c968f2f54a49c9827d0f2e17ba59bcfb106463f52553c411080e188c3c897b2950b595c0784a7d9272216cacc4a79810647b22b4c6310ad107be3188a7903ea29f20f6c1ed03dd29e631885691651257e1e692be8fe71fcc4af8f7504863e22165c2cb23e914be00f852f13511d86a58876094df020c4b943c3878639c218dc31b2125276e7ae8bb31f5525ce63989571911232e5d088ca92931b544b9487f83d606c4b72456983fa252226ed09709ba44121f5cb3707d5))) (q (ReplayFast.packedGroup 6 0x63638280ff0c55056e00e818e8283007407a4111803a03e2079c11101e615e460a822b14ce1142079c01d022203dc102841b075e2564355882f087e053c079853d0266030c0629609029605e423b40f3803a03dc102812f0282069c079414f803a248c5064141803a03dc102841b025e268407680f08223081420d8111086a04d400e92cb034e148495f8139107d0446102843f105e170a081c0a509cd03de01f80430372081420d8df701ee040c417843f0eee0eda081c1110206010c102803f01e206e4be89608822303dc02192be8207106c01f951d07ea040c083c37b0919040ea8e841b075a515207bc03f083603dca8e83f5175a298207bc0f7008e106c01f80432c4208146fb898d01e20e8408197892db62832081c03f008606e420d9621040a37dc4c68017002a51544168401082a254454840f7840a20bc09c843e81df005c011813681d74afc2f18141061103a6184830b003e25c2073c6c10fd901d635289e880e756f49c5839c80430074131807500e609b4a8e80210012552cb4880e70a36031425880a7176a09a40a59651004a566c09640e781ce0074136951d00ea1a8401080092d225b9428d80c52a9601cc131969901d2431411040e7803a01d413686a10042002428d80c504c2552c0398263041e039cb4c80e981d2177c27f8aad0e6a5942074c14b283a269c44a40e78a3614da010c103004203ac95f8021020603ac1498021003a09b434f86a101d6040c28d820f052e547407388db080d039e107802101ee0074136951d00ea10744d7897b01ce26fc13a89671379039e010801d041e26bc20e897b07820ee4136869f0d4203ac081851b052e58d408380e901ee03bc073951d00e601d43ac8111004a054c137969f068a16b440b851f124a10440a7875482235474a7489bc820f03dc00e826d2a3a09841319233137903a607b80e9003a09b41308263003a547408389bc81ef03dc081802101d6140c00e826102b604440c68b588223056c074837f192e056c07b8103004203ac281801d04c206fc14387b70db60442143c5030222146c14741f985be5c7c331415b82b607e42e5828684f31c4457d41f9803a008408180f703f2037428d80eb0a0609b4350869f04f2020c95f93db0bf20a5e039807509aa025c9da8e110e961a2c29d85e684f303ac3a641f981d606fe28186df0221056e136801d04c2098c91980f7020603a401080eb02b654744548503031b0634088415b803a54742e586868223209c041874d1bb103de07480210a060074136951d04c2098c0df851b01ee04440fb842708522d6459a818d0df624c447393b9020e2d22088c0f7003a09b4a8e80e902b62ca2083d2330d0d03de010801d04da547428d84e32dca26b408180ef01ce03ac03a81ff137a0074b1a97af0d3e2e340888aef09c61d74b1296e50d4228e41f28761029e135443f849f01ee041a0a7c6250f0a24443834103804203ac00e826d0d42547434f8075029e138cb7289ad0a3612fc254963510fe040c0ff81f90b622c943ae8107076617dc495414f8d9a03a40108503003a09b4a8e8261020609e414b82a9031a1bcc11085f901de039c075801d04da1a8434f807300ea098c28d84a92c6a053c1718abb135a4d5449580990b7a267c2d742e39056270c36a8a1a85530074a8e88a8852f172c081427982060084075801d04da1a8434f826100e601d413185cb246609e4143c5b1169509e63af8e772466167420f86cd0a06063437985bd0bf212a40a788ab1b7617dc38796510b0a16b42d7418d8db61b7c36e87b70a362b92081c18d0205071e64b837f16b1063600e826104c648cc1368e770b3a03a401080eb0d42547434f807300ea12fc254814f115636ec2fb86bf0e1e59442c288670f6e1d8c5f183ab1911040e074801d04da547434340e9803a098c130826d0d3e1a84074802081ef0ecc4df40e981d600741208083132e01640c1935523b645e4810820f0bee1afc4e18733084a146c25f8bdb23ca2d5c8f082b123ba1ed40c64021804258d452840e18106477a06bd0bd025902262b7809e80430074136807300ea0314010809b01d202243b980d7003e008c07089a90bbe294206bc021003a035c01080af003a09b40108089025a03dc3bc87732a3a040c0e38a9b08221f6426641c7ae9e2942081c12d0ae21f0420840f78136087c0d38e34811309b400e82632a7e0074131826d2a3a1a7c01080f704f201d403980e90112009409680c52ca237cc77f82690bbe2d543c0882b050e5ec436584b508c217a425b81c7041e040a143c20f0b46075c1ea80af081a04b213cc2110e960226b28808881ef00740628073004203a400f809b01c209b403a86a1004603dc77f89190bbd03de40589b316650086062801d04da098cb0396990b2603dc100802104f2594400e826d0042008c77f85df050e14e448c428784d2125c4df427980461a843b9877904f209a438986c1137d09e60118ad9134d008600e807300ea0084012820f257e007403a80730042009406280f703d609b4a8e86cd044309e41108a070b96264a110c12d07ae037436f822084f30ea44f24021ad32007413686a100e601d41318021088657e424c88950eb6177c26884cf0ffa1e0462285a284db007403980750c363574136828704f2007c0538297112a12644d284d0852f) (q (ReplayFast.packedGroup 6 0x60a0f2c2650c76351a0c1c0ad0ba1051e071850901ca051c06281d112fe11ec0c0410381061432005c0490016040a091c123158d012602480210305074e01080f88093012420d842112b9060e0c181e503a62a12024c0490eda20f210fc263170d01260248db31bce087c73682571d264c2473483210c81095e6f380491b660ce433b821f1cda107c20d856704ae02f443b88750b2e216c4908e872a7639a407f9553113a1db46a78263074520f610f8e2f1cd9087e10f883d06ce54fa41ec41f083608246f3821f06ce060c41e8217083e106c132954b1b5615f439d95731b663a2c343832d02b22bf210fc41f2b59060e024821f0136060a024c04903052256010807889f758844f7438591fa13ea06ad03101aa483a06cc5772c29034e06980d920c50d061c283408b5f159c0ab802b0b5d224e0418f9e91231c149ee42a792465cd214dcf45054e3e02087c3092dba24f4087898c81ef03dc14d8b1b18de03dc4488083115e32fc1bf91d881ef31bc58d8b93010603dc448811d080e425c44880f70106101c4498be7072e52cc3be8fca912703dc2038891042608de041910481ef2e4c58d8083040a0e54a8e8c6f19422f9c109811d20e203dc22280c3046e2a64619489197260fdc637487f803a3d7240dc70f1c2d1d9619682532a8116be07f87051d39165e43a892110ee00dc19c87031036165a055c04901550eee10083ba85bf079416f40ed809203b2206c20f081914be00a852e8ad3202c2d7452d872e007212cc40104b111963b2846483df15a40f741ed83e607b2059c0430166067c02488bc83c30784296424d8cfa0932168c02105a10fee02183fa81df03bc448483995c24afa1ddc20d077518763c7861c858b560c162481f84222eba18ec3d70639205e3489784902b19f440b45fd8d0217f2409c1d1284e23f2407c0af0a3651cc47c8b4d09ad200624a8a868f5f2434bd947a38e765eca37ec67f0012129c300462f897a4afa17ac7a527265434009979e85c7223c0b087a2852b1b5c397864b05c508c601086bf0de208c417a8e41041e20240e7893f0dae1f143e8829529aa09ec07a80190a3612ec3b386fd089b020c59b429584621afc37882f51012073c49f86d70402101c317844d05820a52317c6bf0de20bd43d78e410ee2063c11886bf0de20bd440481cf100224fa17ac205101108c617a945505ea18bc35f86f1046239043d787711002063a3b8c061073518be35f827b003e50d4a6a86f104621ebc17a80f517761e4425f830d16ea186a118c2f528aa1b5c3d786bf10120734100823101ea12ec25f8a57089a09eca1a80130f2218bc5ba94fe889b0b3411982290ee20e940c74231841e297436b8e410f5e53543d2808d015a5aac2268301046120266ef80f0900310843d786bf00c2099433d82b28fdb1e94bbd47b5a42244348fa91df0f670cbc04f47af8f5e1f243de86bf041e3904325890d0d491ebe34093548f5b030c3234763934e09a23acc983296114162828a3c8ea3037c98f8a028e9b1abc2658ab88e5316dc0c7471184820072383c083214d1bee18a849a8de70ce404f46cb83b207440d846c592ea5a5a0cac60b03291806b3c89030d45071650a81c517c91526659837319b91076300852e878f5c2c68c43c38aba15220edc1a90fc90446a2587af0b59012604181111402076c02485631d25012604d81110092076c749809b02222054734811114020c8c04f82578482007412b411187860f1c0f281d3097a04421e3c42108360f0c51f81db09623a4c2298809102607944008bf1097a131c6a08e8311063a2c3d583c687870f0c20e81e1102607940e989c9111612f4131869f09622a14bc288831512359c23e8f04883b076ca9f83c3a9fe078440785790839076e722841f256e076c04183c28d6725e44de41db9c8a076c20d81a711f5183e041860f205e0a9490c46a58d022b6a139c8130ffa202c13945418ec21502173c0c3022106beae582e7035d1a662b2855d214514c62be853085bf024416f468b95264f6c53d463b8122002c05285b68c6f13e400584fa8c6354445ff410982121eca2edc5db074918beb68888e8c57055c15b421998460864630426f8c7609ba2f4c5e923862d922f4c11d2d5d142e36e850b13c5179e39d86270b11170e40f88a68b5f1fec1a983ea8b3f20bc1ca8ea08b2f1c0cad1459392fa167a2abd7c5148a165a23cc479090a3e8a2a8d30106622e3c468453d84be1a6a29dc33d072114e633b802d065e094c10a45378fae298228fc68129b25a143bd8a6089c7002453f944502f600fc5a18a6a89a300846ed449f84c2007224dc08323ad10a697b8126871f126c4ce838e884f23a4be242f58d7e27a206dc2f501b618ba20ec5a329f110563a88415145e28c220acb03071a31ca206c99b2ddd0fd6096882b0d3e1a8450e43e18c6210c21eac79116e10f265cf81b6878325740b043b3ab960eca1dbc7dd0f1a1e2c4df43b3853a06c21d5c16127360b3e5328c23190e322c1678c6c87532b5c2a88556873b09f413b86590d8610842d64345806600b47a442dfa236002c27342a98cee0cbc3948214852f3ecc7d687ad1f69003e2c7800e81ef106c07b853c851f26b400e428783fa3ce213ac03f232d09be1e4811284db1f9488d97b2849718dc36242219786540a0dfc24b2671) (ReplayFast.packedGroup 6 0x427c5919210836b02bc0da418d806e06320dac02104020a3c0da84030a42173c25d92be836b0804096862903690a3e31485dc836b4acc0da828f2c1d177604182010042583c06280c12566100c29092bf0fa21f143b38b0e83b7069c0ed45cf815e081a2aac08310dd05e63488b8d02f1121e4d2867d2af6121c3354549804235ca243c6bb0ae111ae12287b2889f172c2354249af6a092220fc0212eee1c020d9c16f07fe06ca1ddc1fb2f310e2e2db97d086fb221445a82b1018d0cae19591ba821f2cfc2278ba8818f031c0878bff0b962b3a12dc6d10a1507fe07180f8821f5a1c08781ff06fa096a0ffc1ff03ee2cfa12dc10f018e020cb9488c9118e24b412d8b3f15ce0e2c28886eb12ae1bdc2fc86cd10022a1c4078b3d090e177455b425b821e020cb9488c5110e01bc2e5825b042632221bec37d11450e2e4c08b3086df007458740c7821e0b9c063808300420dbc1dd8f9d083e08b433e86a30c6e0e2c23e91dc87771df412f96eb0f6d0dbe1b382fb0452107a063c2e7021e0374063820701ba043c17380210106031c1b7822900c20eecb1b854923be3e7423d91dc8a93108c4e3845d9f4a105623e91fe87770bec27e84b113a50dbe030841e85f71524585836915f1031e06383bb05f6008403042fb85f653fcb28808300424fac7ce823100b212f449342fb8a06108c20a836f05f659446f9808327d64f6c11885f92f66117220ac22911b210521ddc0c300422ef21bcc06104c9031e1eb80c70aaa0eea063c4232572173c1eb80c706f20eee1f683f319190de610080c307765144b0783790e95173e1f883ed1701155606187b7058e08c43ef454986fe0dcc630441f81861edc20f82c688bb108c22e837317ba152222ec9fd16890bee50f8b3e85cf2b9c2e58c46821f0b9c425810f0b9e312a087c2e70aaa54745e2882f1846081422e80830426110421f92cb185a043c61882fb220111762aa951d05ce308c4258b77023a04d45e2808317610b9e2aa884b01ba23dc10280c32a3a0074078882f087e117417384412f6a23e405784c10956202448188f50f6e1ba43d748f581860074078845d11f25f1434988230f5e4fac3bd83bf2f66103a3d7c6e501061ebc85188f50bf5240e102951d003a030c417844101e210fc22e8809014e0b9c25584bd098202bcbda85e912124b34481847692134e440a2840127ea17ea481d73d0b6d23e6157803f008603c247bd6b7109523ae041894c91d3008403086aa8ab70f8c521455599ae147e2e5884a8677020c19d43438ab6155485085530e0d01361a1804d0e0d0c8e116851e8643273419187070642126a191c32312c90ed699083b502c62e9a3b8c8a7223515562ad85550ada485a3b5cfa52422427c886920b0cee1daa024c0490ee10a560248294821f012408745c38092170a2edc0490bb5044602481108d4b012435248db80922d6a453c049114d092e024824a80eb012403a45938092164a213c049084d039e02480e691a701244a440618092018224ec04909391e8602487a086b301241ac473d80921cf2418c04910610f1602483c484df01241374521809214820b6c04902d908be024822e917b01245a841158092045204ac04901290fee02483fa915f012454e4173809205ca13fc04904fd22ae024891e913b012450c424d80920932440c04914a5215e024888082fb01240be4815809220521c1c04907050de6024837890930124547419b8092066a421c04916f9118602484608d830124360483f80922e6a344c0490d111ade02486b6875b01241d6428580920a1241ec049107d1d9e02487668e030124380477b80921dea41ac0491421109602484248873012421c4823809223a2408c04911ed08f6024823c89170124245461d8092187202ec04900b9203602488348fff01244114789809220423c2c04910191d3e02487fe855f0124157474580921e22397c0490f091ca6024874e8e270124397408b8092022a325c0490c9518e602486388c07012430145d9809217622dbc0490b6d16b602485ac8ae301242b8454d80921532273c04909cd07a602481e88b5716ac2e285b91a1516ae5a485ab167d190624a861f02e2133c269937103610b4e00e82d28c7701240c7820f0e8a0e0c3bc89bf0e2623ccacb463780920b0441a45fb8bf6543c79f8d170c1634422e8d5cb125d15f65258a490a2a304a28fd7c70c8d14360248728815702ac00e4447a00a3d5c123900c8843313c13e441f804223ca20dc6a1168d105e3ae94ce874720ac39d80490eba1e04010806086030054180835c80ef012403b431180920f3416686b68587012433d87790ee61a7c406890d151d01fe02487d50cfa15f425f84cb040e05ec53087790ee61cd4406866b137e1a4403f8d7684af095c23e84751f7d095e92b84831f810946a7089d70c6d08cea3c814b17bd081e01080f48257020c84b40fd808e5532032d02b213e48340c383390cee079446a8e1d23ea0a949078683095e481c1288447010a019407e80ff23a21c6414f8a5f0bee0ee455983110dd208cc3fa4065806e081c97c812b2c46215c032884283cb061c19c885d109221e420b812700d202f20c1c0490a3d051e3be96ea81c701240a386f10186038c4ac81e5028e1bc44ac81df0586097c0c18d311a8d060e06181470de202fc16182770182))))) (q (q (q (ReplayFast.packedGroup 6 0x33c04c81db036a017428e80e195e2134a067c0990fca06840cc81db036a01dc01295c92766017407080cf022a099434981a30192156445384990a02054423741a380ba02643f293b30806076cae482771071033e0bd80cf16861ffa067c55900a2229a04cc099004a06d40bd883d2ca2033a070c1a10332236c93b811481332b2c04c81b502f603840d184ff09f212dc95940e1959602640da817b09864acc25481e4813306d402e80e1289e100ca6a851d013103860d2805d286a06d49b3802500ee09040bd822d01c206b413a826481c325744108a6301c248442af920c845b06d428e41ad8daa1f440cc81a10f8a22bc52e8700834b0174a1a81b526ce257401280770482151c0d2851d01c106960da8a8881c31ed42648a5e80bb18a4012807700ba202c3fe95c90dca2b2c0a980e128f658fc114950d07660d7c0098f3b04ca194c16840e180ba009404186eb036a4d9cb288c6928ea2a248ef405d81c201720a9c7912b610386314802500ee51f411493b31592100c3fa405d804a18a40da936700ba100c0a98c69034a351c0d6851d151203820d6d39b294e174433f82b2834b054c02e81b502f61b5c46994f882a701743148077036a05ec04980cf93861a22049c82b076d017631480770fca017432d822d0cda0b34963874c80bb18a43f280772af61a844654025834a054c067809300ba009403b93670c5257240d681e183a20bdc16641ad83620bdcb1841a5819e01749b3839f036a25742018025034a0584986835306a2168c31485892a05069602e861082a7054c067c093004a1952049c08303c2100c049930d057e06940d693b300ba00940da879f02fe0b8c76680cf0a3a4c340ef84ed0b4e540a067d30d06860a3c1838169149e033caa784cd09e611cc0c042e3a61a1624bd64093834a07840d6802500ee09040da817f0106058404984bd14d2058488691d1213e2da409290d0812700940418161036a01dc12081e1035a29a4bbc82bf08060f5c04984ab0a3a1884067954f111e0eaa15fc1e100ba4d9c23096ff073d078631a81a58c5206d401280770482054c041838f09925de42618a690125054e02e883c81274844032d09f23ea1bcc886405d80ee01740da9367072e00941b3817b04c61a8434f87770b5a1b6c0418629159609ac2018093097613240a985e728d605845349211221a01947d24153899212ec9b782f5002a297c1848130812709ac04982e302630584534409386124c3400d8919166d017603b81b502f61a8434f87770c5222f2012c077036a05ec012805d004a18d4201862903b6024c26a9393257d024e9b3839f13922de202ec3f50d421a7c3bb81ab1179014602894c0804b18a402e8ac91596054c09886d7004a06d4049807702f64d9c0d2839f03c2068c30d89ab29622f0c2a2878f293907860bd93051ae625acb9341a58d3e232a02ec1530dae1b5401281b5012601dc20181a103321f140f481a500ba176450641a582f620f44df83970eb652cc0f041538dae1b5401281b5012601dc0bd81a5080606840cc87c50c721cbc0f49585010620f44df83970eb652cc0a9871b0b362c3a0d2c629036a024c0bd8acb034a12a428e81e5834614020d2c093034a010c0cf82ae834b18a401284cf0126064c3148acb26ce1fb44eb879128a20b345ba92ae804b4dc404984bb095e132426281b5004a2b2c441809995120a7a012c5790126132425784bb004a1b543418077036a05ec20181a103321f443e2950d286a07a400c949f0ece164c2e1822906a2297438d8646804b011c0da817b0132297c0c981a1033218e40128a8900ba0e12049c093098a06d426492b308060afc25d84c9008e07640bd936f025e204c26f4093810606d40bd8093034e12dc0f284c32d561e9417681a51511024e36b86d50c5206d40bd92b308060afc1aa84cf14be024c54480cd09ea1a24469875b04410d563e287d10dae1b540da817b26ce147427786890bda1d6c1cf41a589f2068e36a86910f4101de0d1801d0dd214840d1815b26ce0e6c1d2875f10561e1403b81b502f619ec31481a50d1217b421292b50f161e444a18f3b2a4106960d28aca857f0244a8641e580865144a27810b083253520b7c19702de1b4a0d2c1a326ce0afa0d1c07726ce076c0ad8635034206acae492bf07360e944dd882b0ee20d543a5414d85fe219a03bc07710561aaa03bc077029a18a49d99654829b17743e887c50c965d0203bc5dd26ce0afc0d19367073605341aa83a50eee20ac2ee81b509161dc434d80768347020c9b3839b029a1ebc1a783a50eda0cf400e85dd0f3e05fc0d281a304d63d0c15f860f0b2a29641b888911276440480f81e51f3505369b383a50bba05340d281a3057e20acae487dd0e964afa0a6d367074a0e6c2ee84030eee05341b2930d25f6179c415801d010611dc24588050f161f1c9de83c910ae1662245c7dd09ce06b44af4477a6ce0afc2ee414da6ce177415f9367073605440a681df039e0e94415801d0bba100c24581df1c7e11da245c6270cd21624ae4848a88ef020c23b92bf0b335eb45874477abf6023431495ec80ef4afc03b84610b3211da15fc7c52e8616dc1d2423d857e08f23d7c161069e25323a5c80314aa0b7c16646e9836a4d9c4a545dd8c6a020c32a801d0a43130c26482a685e7020c179428fa21a) (q (ReplayFast.packedGroup 6 0x840a3965100c2256434697411bee09d4405851b0dda06e4024825704ee0d9416092be84ef030cb28834f058e09dc5c6891b052509de158873107b6031a12bc14700421a3403089590a361bb40dc80c3177a5a9413a88050ffa09dc22293e72c2e0b5c12b422f815e08ba0a3c147004209d440287fd04f2037212bc41104ad09e613280832c722c3a13bc135040223e213ac68d0ffa202c01096e92f0212f433f951d2c4209d40a384b9141236ac4f7851b04ee1534335870f11e623ec0c942778d8612ec317427590161ff4b7480212f0201843c0422d88a21c3498b41238bd22aac0918ace844b1a642b0909884472a2c1cd42119eaa3d141518f4a8167013c2804051a60a0144a60804f0165079698e858883c7039cadc41db962609920ddc1590a6503564778a0e81a7034c06a4195806e06ea0a1c143032a2a7c2ff8aa4837702f443b885b10e223bc19c87cb0e16181497e41b5807e0696a6088db026502264a691db22064794044909483474e1446a885d0892443c0938317123644020ced20f221a0a8c21b891323d50606041847e82e7020c2b941678376372209fc03d260a593448b8166822f0234a68409981321ce40ce409981ce026408b870f0f2256343d6830f003e510c4aa4117822e04fc41581cf0d462c5ca7c4151823a0fbc095413f8efa1c4a04cc117039a039c38782110f921ef411883d30131045e073870f02a204fc3e487bd0462045c0b98353176e436c273413f827e1c3c0a880e712aa275c0c080e30de2210c48e874683030f143fb413f8e1e0544073895505260114071813f0fed05463d680c3144904fe1a882110e8a28cc1e241178422269c062826e81cf039c3ec87c10fae05443d187cd0df21ce409f811715424afa08bc7d90f821f5c0a887a301ce1f3437c870f0e7208444cd8181022e4c342a086950a8506063e087d702a2039c39c87cd0df204fc108870f134e570c1408475030104fe38783b91ad6007c20640e782a21ce43ec87c10fae1e8c387830d002a4b64715931d2c3e222c20092b707ae1ee407380c7027e16ac4b7851113e5039e3ec87c10fae05443d1931d0e1e587c4458e2b0e720c3400a92d90f9a006c41883b901ce1fe20a8c1511c561c3c186801508020ee43ec87d7042206743a38587073e31a4a7c816b096210720cec73f29fd0546a7c87692dd606b208cc4970c0d039e33e815102321c3c01287a7061a1f643e687c104221d1c3af86f9136a266c0738d8282a3069408cc73f0e761f343e0871281bb19f432586a681b325bc343837f05f616a413c4077856203744cd402580ee00740c78077004a4d9c0f140b1a0e24294151812a8133269439e4077804a01dc34087d70faa06d40bd8099036e064c35f80b10e1e4adc2fb868d0bf902c603b86bf004a1f5c3de87c9036a05eca288bbb04fa02c427389a3158102c635f868110161c2419185f68133009403b81b526ce026405880830fae05ec26182ed01b20bcc161822281b31ef40bd839f0ef626d454440b1804a02c403b81b5008612dc310857b0132513c7a6817b26ce2974054835d072e2e12058c0b1004a01dc3eb809901061a040da817b0daa130c2fe82ed151229a44d3870f00b902c601280770fae1f543578099289e020c0da817b26ce130c25b82ed082602c44da8e2b00ba298a058c7d7073e31a41794099804a01dc34087c9036a05ec3d286bf28a21c3c1ac4077804a01dc39d94f9004a026406c81ad0526255404680770e7606d40bd93670a5e04643198c69296248cc0588bde823301dc012873b0e7e4d9c1cf8151162e1a8a06cc083004a01dc39d87370e7e151c3148241036a05ec9b387fb28960f540ed81e50ed231a41858059044a068c0d3819d2a9e4e4c04680d9008a12f44b385a115aa04644ff41e5804a01dc39d94f883c35dcc2f285b50b9a338a0edca73073d06b63e687c109cd068e02c910323b6069c16c809e80ef068c3148099004a06b40ed808d00ee06da0edc0a9257d06b604c8025035a255403bc7cd0f8201da0d6c1ad013200940da817b04fa19641269464835b18a404c802526ce5144a27840307aa14d42f1808d1056519413d81e1291631a431941a38c52026401293671582068c0d69465038209f413d81e10a69070695f81a712a906b601281b502f620ac39c87750ef60f541ce87c112a9068e0128099036a56140bd94c104ca1a4c126848c81c3208c1324099836a068c28e81ad0c5200940da867d100a1ff40bd809901c106b6012867d100a1ff40d6873b0e2506b631481a30d1a009433e87fd101606d40bd80a90a3a069426686c12bd613dc33541a58cfa2a820d1c025036a05ec33e89b52cf1063652d839e82cf176453a40cf819e059c88340cf807600dc84c40998dca266c0e0861a80ef15c4455405d89ba0c7418d9070804b18a404c81b500ba4d9c012807702f6033c0bfc82b13861e02067c95d129a184203bc02500ee06d40bd87e50126100c067817f261a4c1ca7c417fa76601dc01280cf24ee02640da805d26ce05ec3f2895d129a100c1eb80930f3e05fc9678343059e1634534828f094e147422b84bd08b227640e88600819f06d40bd80770fca100c04980cf0c360c2a067c099004a06d402e936702f601dc4ae894d01261e7c0bf8c6923c247948819095239219dc2b6818c8133) (ReplayFast.packedGroup 6 0xfc84f8157221a19dc19c80370ace18ac90588e523a203fc53e955280e75cbc907403f858e482c01f85470a96089a01fc2c7241644340ce920d0582477c171807324221c0c33b876f03ba1cb47d2893b007e0084169887923ea39e43f382412ed501ce88682c7241608648e8822923ea01cc8ff84830a923e92114c19d241a16049a54219a21a067490682c123be0b8c114821923e90b8e1978315064e48448e891eb0cfa160440d42c196d65d1c0ce920d0cfe15fcaab419d833a0b0417142ed80fe47fa171c19d2e8e477c171819d058e4434176831523a24adc97d85df0fcd0bb6171867d033a47d488682cf013d0b8e886819d23ea0b1c90592110e060b8c8ef832f0ede1c92171cb6b2e8e0676163920b221a19fc0ce8dab24220b4c3818fa5005a07748ef853d037e0b8c4fa8415021615a433f80470d221a8c3bf954d0f0a009436c42e3a42219dc3e582150f3e21c425788d7240e4d542ea95692345077633b832f0ede556c29c419d833a36ac908419da41e1eac163920b221a1c741698fa503ba477c23e91ff046a0672169c67f008e008427142c793925d1c01082c6859f090429f8836858f5d1c6b987e6858b47d45b584831f490b065b59746844f0bfc8fa4219813e090400e824e820b12bc90740fb8fde482a03fc6910d4500ae8e8831701fe046c1208fa502aa443401591f50cf20b2caa0402b86ce19fc00091810d2644347d28155041a474418b80ff048200ac19e807f2a82159c908847d23fe0864bd1407f8002460410686930cfe44343398677241e484416186a2805744340aa802b062e03fc120887d242203ec10a97390c8a483c17e807f1142483442d85612b3103ee33f824110ea22c4ac8839080030d9c10b826523a20cfc18b80ff0482443401b887d24220004aa58577241604149ac8d4a80030cfc18b80ff023647d473c887110ee21ec07d885b05fa192411382cb02b2000215fcbb912a501fe3ea82c300fe1d0215cc7c90f7a1b5c36a817b0572192c33542b98e661a92159ca3b09fd0ac63ed812d0f9e1f0c14a429d9902452464b428f826a575403d417d85ae24d2089c17d0225095e12b957a834306640d081e884fb04d40954279905619a213bcb4f0b622d72043c087036d09be6fb97ae84af5e84355423580c2299a10cd56f0c6e2c4a0fec2a52215073627383bd0e5106ce5d183a483570cbc37d40a582f601045a180a482fb13e44418817029623f2089c67f2dd24ff4351410981063e72081d6a509f1029633f800911fa3b2203ec1fd0ea101ee041909480eb080c0d9405b8a06173a01dc025179900d60d587b0801f090403d801d006a00ec3bb8057105e016c16f80830efa003c0df8075003a299c23c400f80fa18bc007407d81ca4afa03ac241003a5d1a02dc035048201ec01d80830efa1ddc219805b00fa01d4052814700ae003a052c82f0622075c402801d10222c3a03ac035048201ec01d8777014a1a2403a40a580f600d41668241003a143452a803b086620bc13780830efa01f402d8241003a2bb43f985630866003c07880ed02c21304081858f0431003e120801d15da1fcc2b192bf0a1213044899345001d01f602d8241003a00d403d9781097612f4166850d14aa4afa02dc0350482007403d803b0efa10cc04180f9037e090400e8433060a29a4089848513f5015e03a867b2d4a1a2201dc24105a500d6120807b006a10cc01d92e3010601f4052817d0022006402b805b104604240e696690efa01d42db826b2bd61a6c0f5c2b10b1e135406384611dc905f612097c4814b20bc21992e304ae083466c80a52f8a009411a817d2e82258203ec24100f600d4219803b25c601f4966801d010607ac99e8a6308b907ae219803b25c6007426081b90a3907360ec81d7100a1dc4972407d848200740c7824100f6020c21981cd07fe095c03e81ea84af5b7421341cd80f610cc041882f058a07340f5c77d02c10736120807b086620bc04181cd0332109a0e6c2c5041a103c97180a500fa0582052c775035a1ccc39c899a80fb1114be2407b814a38c4417843f040a07440e781eb27a204b4120801d01061ddc3be82570d9a19ec42487852e861d3c2ab878904fe05141a58aed039a26e40c5807d068e01ea12bc24104ae5f14772829284af25545838292839b0cd418f40a5905e10fc10281cd27a202943dd939728821e9c4f48518814b090400e8277105e029428688530f321e4483c89d4814b0904052882f087e073440286c307a2095cb3d974301d5095e417843f039e073440283d1263a222c120808308e25e04120836e814b09dc718882f087e073400c801b014a20141e8830d0ca6095a052c01d105e143442980a484ef20bc21f8205039a4f4400e97c50032006c77287bb2e7a1434434829280771a5c01d939b25c500ee364829d084d00d6120815a805f00d4017803b1e8909d66d5878084af1aacb5285b68453160c023870f2b5e18a42984147810608a412b814704ea008428d84c3098202bc07682b904ee12741324277828e09d413c422984ae051c13a8021098608a428d84c1015e03b415c827704f32f44158858f018d09de120849d011108a60a3880b0ffa08a41b387808453051c13a96390ffa008447486ab149a5ccc63482292dc1095e0a380211bee095c47486ab04ca202cb1c972684af))) (q (ReplayFast.packedGroup 6 0x2ae5a586d1169d02a630b85e081171df4083400b8156097c04580ab00160e4c1cc81a7025a067c021843f09861ff44aa808d0152529c06589c1273a093411040a9811a069c0cb84db2f1a09ea005c08b0986093c05581a7032e02a41cb877f0a3a529c0e0800b09b502a6021839f01de02a4127808b0a06069c0968197033e010c04d836707f625ac04194b103d2540420581e1016a0982077d55f14b5002e0d3819f021615a438b800b02d902ae0d381a9032e54ac04584c3034e2554355808b0152130c25e81a9006209ec1ef8228811702bc01280630086069c0cf81a90116513409680a907f62a24535825104e62552045c18d0116069c32e408b833e010c09b818d0eee010c0cf80ab003a069c096808b029a557cac2839b01de08ec11e834105fe35da0a6c77728ce1a4c111413783be0aba055c18d0efa2b040d3812d026e02ac0304137831a010caaf81371232069ca3381a900c6053418383810c7a16aa0a6c0432abe06a40a64261904e0eea0c6c0432abe0634a8181a700862f1c456424f834e06a40cb952a849b007c4f0405d80ba25b41c740659322019414682a5203508d627484d484531474a538a16844f0eb4083407387c601ca10cc021046906562a981948123140c103400b8122002a10ac0670911084639d827883ff007c18041f3808222520f5d59b154d075e09688e283a715bc2a841cd87d60d6c0e641bf86320cc483941ab8e0e126c18b83208287050c28a86c4834b05ec2818a89092a51fc0ba864f08ae133c0d28805285617bc7729476834b125474a978303b217c20bac49502ea128c4d38ba506d611643c9978909990676441880527f5060e288816387fa07cc30586d106761fc45af413b83fe03d209cc067149904a63ae813a820b084414d82a505423f1204ec409004a101a03cc3c32426152c8fc4065a0d20a2c8e24037a94e00ce28e806480631b0c36385b6805f284c0d58a052229009e12f80610efa12341cf837b01325482003c57d0001001645290c90ace4a02001c031004e00bc6d58027006213640028503005e0bfc25380070972151c2bc803700663e0c7bc8f7f00063df201bcf571e9e00dc7a94005804e001401782ff006100de7a880038e06000a002c027005e136401885470af215fc01b802d00663d5c7a88f530e06000c7a784af16ce0a641a24003800a000c2ea8529113e123a01bc02701ea00c4013802f006e3dec2bc857f1efe1b3c348867f0c7a3e0c03c84af124613f456a82651eda0e6416e407982f6009c7bd8f45005e00c42bf8f7f0c7a15e47be87030a8e1db435a8f8109e21eacab1883512722a94483809d0c2900de01484851ff900be017889b1eea00a47fb402780f22d0c03c8031004e069401b82928203125c280403780f22d0c01b40f99056270c27340dd81ca37ca01bc02700f205ec47e803716d600c406e8a3b0dc61b9c09b87fd101605ec59c40dd804e511203cc51b006f00dc013802100f251140bd84ff0ffa201437186e716d603e420d80dc81f32dacb28944509fd01e6066807881cb1a7c12640378062009c01b80c5026a080415740378062009c8cb4031806e039401880831fe103960419070806f00dc01980831fbd038e03397b4812b1cec311809280e7058ca5a40678202019c03983a080cf081408080e504620414071808d01061db41ca882f001e10fc07982c9012a075c21395fb07fe14943be801d010605845638bd716ca2f643688fa9222642948ea921d00ce049410a811f2a8a554a04ac01d01f208c418881e90d6e5f141df8095272629bc26084bd03d50416080801d01ca08c410282931bee06e43b883cd07162272080c101040e04040728231040a038c0e9410196d60e64030810128aa041a080c061073210d40a383ad05090396102802101ca4afc07180f90a1212f407dc4830501039601080e501ea132407d88e9030614dca2a40fb8106547415340e58042081440480e5032604e401082051012039441e819281671ebc54a4073872a0e4c355406595120002031c0830001015602a80b2807305d472a402b8e1e039c3a4400180ca484401c8685007e427c07d91df02b204a4120802b1f4a0104004954b004209845518547221a190c0bd918124160004080870f2a82269c3398105022500ae07d8065242200e434280632f460674905803f213e04a407d91df00c600ac0329211007215dc38786852d460994349866b221a1dcc3bc8785154201ca0cec063025203ec132869323be00fc88696a3213e056403292110a9e04043b28673241e0b0cabd4129807e427c01c8b8701f6477c0ac8643049e2b1a07dc039043e3e9403292110efa1a1423e82ec807300fc84f97470072056400e826323bd00e68868065242219f4ba3803f213e47d401c82cb058a477c32180fb10b204a46a580ff2416474498e87e7179e177c2cd89c506c503ee43a82cf1cf1019607d97470e2203ec01f909f0ace019207dc19d043e0674020910d0cee00fc84f8339006e159c8ef876f02b22e1c33f886d056e098416880fa833b443433b803f213e0ce438e8fa502ae06748ef824f2b6a1dbc56388750ed600ac458853b2639067601f909f221a3e9433f81570cee0ce42b3819d037e11f405e954123fe165c07f869124164744351931d2c8a59cc4ac419d84be06743b6879c833b) (q (ReplayFast.packedGroup 6 0x4c7414881050062572c1d38183034a085c0a681a70255085e7e382a31f0506967b782a31f59060e7b28fdb1f66053639092e70349001600288b9054605340c142138106019c003803f041e5d4c05941a5aaa60a5c1b84007905e001c9e88134800f38c40d280070982004c14941a59c6200fc107896904260e542c2931d0026001c5b5839900ce147426a84e905d60692109c00b2d1906964c58104800f00fc00340f3834a050a01fc0271c61001e7188007072a0e6472b8083001e201c01f4007800e38c40858013072a1974a59968d0bc5001e90f8399116e001c1cc823d01e5083e7188013041e12f4149420f9c620e541cc8067000d08364a68901005d06c6013817b03620eba0f8c1f116fe2abc1b98b7a83e307c455a8369156107c61bf836d171107b6013826483d31444343416b82d635d2084c027021105ae0ae816a83c31a7c3bc8027041e0e0c20d4163965e058c55a41bf936a16b203ec6df016e145c03e41218b7a16aa08fd6d3023e04845c141098212055c03d41ad9a8e1e342b841a785463d620c1cf7505463f32013c1830efa19f435197c10d220dec01394f908ca1d8439181cf26ca0e7a013c1a703c22dac03384052d36009a0d3cb6b030604b43be84050a3a019c013839f136237da0c1c77d044d054e17781f0826326d40d640dfad0e02cc66b8c89167e2a4c28a837f00d6036c1ba802506563472059c153030602e40a98423109607b405981830b5604d406f811d2b39037eb4384231096037c1cc85b502622fea06fc423109601ec06f85b5062627c464240df80f6108c42580df05ce59040df40df80f6108c42580df1132069c0dfc5b5195a0db464240df816e0b8428b885102ba037a0d3c59f05c21b7c4178945042e3c3c73b81cf087a1a84015418382a604d40598423109607b4b4381bf1752322408e818300f627c41b68bff195e48ccb20821705ce0f1c03585151099060e08e839902622ffa059d68702a62a4c51a80b303062a5a059c0b30802054c51a8135029229941fb812a8167054c53b8a35026a052453283e30256020c0d388bb129e085c07380b2834f2994211884b14e20db41128399047a291a0a9c20302a6080c0d38631037f108c28f41a7ad0e020c211884b004a069c03485150b9632244f88947042622220d3c5cb1a39054e4358441001e291a098c08302610506b2887811be603e49d9413180d221fa066c23d1a3d022e2088d8a80af031c01085030e3e2d0459886630dbe02ec49888e709ca4ee422f8b3b161e5ebc25e8df680a3033436580c9178500d613b85cb146d007e9fa93fb080d004e0458083041a00040a08263049a020c009801f096e00d454494a713ae1fa42408a0a806b097c0a0401f841a093454484fd14d2004c02881e9003e0f044898035099d007e1268a6900260144041820d028220f41cb931d037e1f6c2678585034e015a009c24d02f62a2434181e9095e004c09881d900a2027453484c5099213640418141107a1ddc3bf869f037e1e140a982b50cd603f437f801e82630934544817b0d0608340f484af1106269c37f9685004a1b9c35c801300a2131426484d901060274534940d27aa007e2aa8161112e2eacb22833921e2443c8888491113e3642009c24d041a2a2425784fd0d06014404186bf26aa534ca0280250026007c099813080a3093410680510d061324257824f151213f42628a57032616fc441424f810608340004051849a020c019824d010608340a08001049e0974a538a69071e5304028930502da064a127c95b041b0504131824d095212ec28e814104be19eca53821d041a257430080ef0196077c06685a5166d09360a08021020e018211ec00f073505060a0814f0976018a11dc4110325050628181410cf62a2411184af029d08a61e7879105ad050611481410992020c00e82a6845312ec0a741ed83da0954172407f8cfe01fa02bc94d099220f43bb805704c65d1a112c135029201ea106c20d16d62832106c67b029e0e5c106808b037e1a7c5b5877706f220fc275851c841b083434e963916261afc21c421d838207a60f4821d0732053a111c923020508760e0806703d20e641ca84bb000f020c007800683d30704033821d010600cc36b817b03d212fc25982218c3603bc30341e98382019c10e82b90382019c10e8083006620b436b883d087e07a409b421d837e07020f8ca63000107060e097db193220b43e2817b052907060ad9789038107a60e7846529f1076e4d38a3b15590706abd86a12a220744bda817b105e076c0e086bd0d721e145aa850103c1069e0d3835683b7076c33d81e92fb6351c36c41e9907a076e33d96a32f6a54440e081d10d7a1ae40ed84bb11060786041803283b720bc99a81d1149a19ecb5181e90382078435c86bf0eae076c51d41e9907a10ea0f0d33503a219ecb5181c10cb21af435c878511061d742348d768383041c417821c837f27a413986bb0b6e351a0dac699044a47e20d8c0212d45041e33e81b1020e1dcc3bc884883631a943eb812d0585022e3be86a5011504e609c882f1829030610081d9017e03045e181b0835707c42ff890a835312ec0004197832e144c28a8b58832f28a42888a26831b2d0c0da416d93ae5b6402a414d9eb215bc7c14137825a1f82077c6912af5032e347957a816b0c840d5832f037d) (ReplayFast.packedGroup 6 0xd9c0378017015602ec3438ce90a36260c3688f668177146c055820100ca02bcb358065009a003401085030da2172c59086dd2eee243c57189310176239c272845f1ecd02ae032809399da172c597401780ba024c1bf8a2b012607dc02e83f30156005c0e340ab8b96024e28d8093160a405457f8b0115ee0fcc28540938a360174032836907da024c4548687162a096c58440938a3601741b38983001a0084587406f80ca0b5c0108411001a15aa00bc6d1002d0176010805d009a00340b9405d80de019407680af0156104402e406f80ca013400680210126405405f80ed098202bc20882d7220a47b47cf80b123ce01bc10540bf809a0034010817281570194057817c812701348f1806507ca140c28d80ab01262e844ab939f0dba31c2055c29d18ed024e00685cb08c616f457c8afd004e5972032c0e30d5653fc049802100e2019433e8265149a1fec102800d0a3658dc05584c10aea37dcb1085a5083e1cc41b040ab80ca19f400680ab01da163a055c02100e20194132851b0cfa1944102804d001a588407884d5104602fc252965d0899024e032867d001a1614010807104ca146cb1b8a4d0ff6081400684c11bee58842d38823089901c6013806080cb00840339792809b0084009867b009a0194a8e979280cb01c40268065012602ac56e83a301dd02ae04980710daa12a42618013056201940268107001a161433d8231132e19340c886b28127130c0108df680e30134083867b00ca003401084c30312141cbc486650a3612fcabd858f0b0a06946fb96212c6e5ebc0b34065802653fc02680212d46051c06e867b2f6a08c4006869f08721af428d84c3097e03e46fb96211252020c032893f2db62c3a032d52b0bf60a22026c00d029d01263688c16802f140c00ac827126610ba008c5d31872072c2ff8b72801b12f4010800d0022005c0a3867f004e01844ac8743002a37dc13f4015801a019c013802100c20304b7287430022388c00a82ff028e0d9c25c850311020134063968706fa1b7c70589bc802f005c32b92d8802300340108011075e06c40304011801a12e425e802100ca00447a98027043211f482a4011801a009c25e8093004200344ee801100ca1ddc10c820f08ae008403086a70a7a019c03884bd097608ac22387ab006a084446680488127024c0088459001a019c0108dab0a7a1ddc07e8c4f15160122049c021045d0196010822f001a009c00684b9004201840a380650a7a024c00680210432019ca58804881270514115406588ae003458680110f6e008425e8df7001a018403885b70eee08642d289b90456062c041834b14aa4312008c00d0022019c5c2401180ce00842bb80610749003625d84bd00b20084094867f2f2612e409480212d46129c25e96210cfe1a7c42a84bb028e024c08481a5001a2034032400d804212f409480ab02c6069434f823f09725a8c08484450042146c25e81290156058c0088e23034a034425c96a3094e588433f869f10aa5ed44ee8dbb016a0032008c01108b65e4c0d2869f047d058e01080c3177a12f40dc81292d4602ac25c84bb0a3631a40a3867f0f6e024cb1b82d70822020c8f4847d1f3d04a60558249041102ae010818f028e0ec4094875f097612e4b40867f01265ed428d875900e200d405585cb0b721b4469440ab937a01c428d850301562bac59a8b591692198c9a08666815716c40554129897a008433f8d5d1a8e07a46fb8752814731a44c196ec80e312ec25c807106ce051c33f80a300425a8c09480930a36084c0b140938d3e024c0d6842482c704a401084bd1bee5ebc25c807106ce028cb5184a72c4219fc34f8855021212ec0b18fd908fa4a3a0b1c9b9006a2aec30586050b72348a094c021097a37dc3ca807f0fa501960b58abb00c90426b10822f05fe27ba068d63704de07a2051c0a30d56299c25e802104dd028e115807106ce12ec01082410d365db2038c0710212034403380a30cfe1a6c18280c12dca04a43d68bc88253347c2818a831281042603884bd0976008434d810920063d54123900a821301c434d84bb004204247c08f8f04863ea2084c07101460344060869b097212ec084916b048e4662060c67f075e0c1447487770d3612e425e80211bee13ec10080672aae030412580488213051c06880a311d216dc3c180670976140c04181092ede01bc55a8b2902c617fc30e8b2682135b942818a830a0601bc55f8b59030e062c5af860902ca16c45b0968716a604a45a540d180e212ec010869b0b8e01c453386ab0cfe03446d18451045503460688021097612e405184a7248e12f481f8fbb00520892051c0a300e236ac25d8021028e085434d81090f6e2b148f140a3880a01c625c84bd094e12ec0108217004e36ac12080d11f76491c81f925100f60214014818701462114420885910760ba40dd84e100e10896042925124aa01ec0c380a3108e21dc05e9130842f008425d80611f76085c23e9240842f146c109d6370349083e6fb85a483db1d741164087810e104202fc05f15aa11b424c8bde83d319fcbc841a7970e063a08ad46f267604520d2c02103da0de20c1c517000105362888000828307a4454410580264afa01fcb97023a31da003c82b028100167188007007e020c1c78013041e00fc2f5806716d60e541cc80070eda262c00282130b16)))) (q (q (ReplayFast.packedGroup 6 0x2649d2402d80920034010969b00a601941cd888d002600b416b8229002e019c3bd402d8106014c04380110026008400688932a2a0d2c882834f15a2009c0168fcb239612d425891f10e0a47b441991e680cf26d43ef404980ca1044043805b015a003401080831c465d1a008c13901ba021c02980a70026008400680c5002212d426381e70a1202ec140401180920034010969b0022014c009813507360e94091888d0ebe20ac03781311799012602d80118022347c0308511182d004609c879f0092183400885f901ae03740298013001a05d422b80a88093014c0098021001a0124102813a80930124b72879f0cbe021c0468d1f103a1e7c04d8061001a038c06e8511018a079c0728495181d012668f881d0f3e021c04d805300c2019c04180e32dca14445f7976300922b0cb828c0f01162f9a032c06700a5016e029801301560e92029c0b501da0184010800d00ca081464c8a4d01ea5a8c02d81a5022a014c3fd878703fe103a032c0af00ca02bc076951d01860334076951d01f10336010800d01da1674439951d016a51cc698859d0822101c415830313a21b8c4df40b5814603f405a84a1015e0334032875f025a03b4350869f0b5a06fc56582b107e903f605784a1018502d625080af016a030e0a08060816b02d405784a100ca00844498061090211ec3af8083025a003406180f523d2479c05680a704665eb207cc0af019b0bc403040b589420b5a057c0b50042003407a84c90c6602d4006802101ea132406680f92f5a02bc0f540f9804203b413281e90169033607680212a3a07a413240b5816a01840418021019903deae586c30ce900460088c110396303a079d1db220e094c7d040f1a22a094c7d540ed8042063a072c0490692305a071c51116dd0376ad08060819b12047ce40c38042003447f40c18f56074a05fc3950732033205dc48100c102d604191da814700342e7409585f6212c652836d18e502462828060810f020c0068091000101960068083070e0534b144061801a018a00bc01705ad01762d58121089d014630f84950c8207440ce404182e2105c58881cf284d00ae19681870ada10a405e402390422534017810b0399000e0bd85030d06004c0118a89098a12bc36a82211056270c13a817b0d06088c11089bf0dfe1a7c083882b026e004c3b68241010613f4264879f0082000c38c9405129a15544cb889706860aa42c840238056140c25786832d0a5e24544978308b2141c0bd8ba50296131402880f326aa132401182890b06078c02e401b8036052c237402b951201842628051099212bc28186832d0a53649aa94910046050c015828880a31324257817b0a061a0cb4284c500ca2a24028888280cb13143419685099212bc28193710d96104a011c6832d0a12bc0bd85030046019454484c50a0e1a0ca6c9685095e181c4419491102e03bc0ef8a81111501960bd850308b2044c544402380ca008c53440658046004c0068063095e003451e82692ca21842020c4bb0992081c030801300ba05ec0bf817b09761324030801300465b8c06586890e9e06dc5348041057e0614557404180ba1a0c53f804080c312bc01186830cca141c25d80610ec6020c51e800080c3008c53484c90d064d5456f405d8026070426484c5010e008c02e806500c212bc25d85770a8e06dc53482d70bad021e0ea806103360874aff406180ba132401187d709760182032c065020e0c144f6406589760174264802300c329a414f405d89921a0c006805d089603d202ec02300ba1cec308405d846213240c984c50992004c0e080868047004c02e8dab243e36ac26280470d06004c41e8df306ee008c0e095fe8047004c0038023004a04ca02ec013016a041c0d34041897612bcaa580090082044a02bc30d117e288a026c7dd02ee1f9201fd6870a22037a01dc01304ad005e1eb82290505003600b80250076020c281803f001a0d9c4ab85f9002e0194026802100ae01843a18bcc80af009c006c021031e005c00680250a3600fc0418065009a008405183e7017e04d409086a900ad0036041800d0042258a01dc05d0a363404041803f16b207dc0e38c9707da10ac46488e70a0600ec04a845f0dc231440619637028e0b3204ac083001a0084b99403b802e025431180bb10561cec01d409580ba2d642e2968680bb017404a80c081a304d403d80c7823e043a060c01729fe00840c785ab017f20ac16d81b1028e039204ac05d00ca013401080952f2e176a04ac02700ca008400b882b00c20d9c02e803f104e020c01d86292dca10c44648865012a051c0d94095826a17e400b80650f2208a43e3812b023e03dc6448ba90ab62cfa01dc04d002e019401d405d802e0194026862300ba025405dc065009a008401385da80bb005c0418065009a0034010805d12c50256415873b007501764e58687070e167404a403f802e0194026800d0176279405f805d0a36188c01f80ed189e135406380c1139602541c340c18c4603044cb826d1c224e4c67582bd0b75031e03280bf002e188c02e804d004203043f281eb0bb5030639d8b62807f019405d8b2900ba00fc63b8bc1017e013409581eb16c502fe03280bb1652171466b40bb8b96266403285cb002e013401285c9165a02ae0f58bb280df1f8c114812a80bb009400bc08300ca0134006802100ba) (q (ReplayFast.packedGroup 6 0x15b419c81250cfe016c7d48b0d230a091c05e81952a8221dc90a80ff10b647540938187206212f402284b10002207c51e402b80b63ea485291e302aa120c242847d23f6000490184bd0972299c348807f20624864120911304ca00acb1c921d102a4afa02dd0a5003a0904131800923c6444c8fd85650de9013e013815a8093010caaf40218eaa31da008c033006e4b345b64005800a003400183f4800b003400182bb001a00140128083026a000c3f2802500225d4cb43838f170201c46398bd300da209c28a834c802312e433f8a67095a040c1c7813a801b20ac39d8739001a008400180110fc6043c3c78691010607b438a80792f5a0a4a008c7730022020c019402180421f6439d8025026a04ac00680250b7a047a010c00d0b8a008400685bd15fd008602d83ef004a013cb7287330e72012403b80af0bf2333402e8021165501762e2800c80432ca40108ae3104a017202dc0250e76003402d85bd1579016e2e089b6809f1f6400240498fb21efc3bd8049105610ea024c049004a1cec3df882b09ce1d743bd86f9001a013c10d80d0809f1cec027404987da1efc415877b0df21cec01283f703e20a3a006c00d0ae21ce439980af0006003441580490bf21f8c1eb873b016601dcb4382e7004a5b9406e81f90e76147c06f40498e7602cc399873901065a1c05786db0092037406f8e030225012639d87330e725a1c03b82e7015e02cc012804900b62e545ce81fb104e143c5d4805da6e618fa024c73b01661ccc39c80772d0e0b9c057805d07de0124665850f00e6037a02ec73b016600945c08c7307e20172039d37313cd017639d80b318e600945c08071001a1ccc39c882b19125a1c0768be128324fc42fc85ff118e321c496805d09ce1b6c501405d8eba0aac05a400d8e760034644873b01660034639802517021e4463683dd0f1e321c03885ff28325a1a006c7910e7602cc012800d012a2b4a006c73b004a1f0413e873b0166009402e88b311821e443e080c7001a031405288292f7501763e0873b01660094051878f0f221f043c1873b004a04d4006809500ba04ac06280a5076a0c5c01392350a2e5a1a006c1350019017628180250e7604d4b78878f0f221f043c18829012a04ac02e80a506ce01cc1da842d05f2232448a80910356054459e40918e72024439d802501722e2c566823880bb04d409580a5076a01cc02e93431615029658c811d1721017617c930700b9028e66b8ba9026a054459f409587b20fbc5c8407380e652dc5d3407d8066189411a4055804e273a028c2e100f9006600c816c807f06640b7403b810602c200ac3250b5d000e01d97890a0e27a433d8273031255ec09186bf010600cc0018055002a140c04a97850886077c445813701460144574803e80a300ecbc481890a0e048c4f486bf010600cc02a80150a0619ec04a844303be55ec13997851116004c09b80a30996029402895e5276203e435440a5807627a435f821d0475028e0ec80030cf61a9c120957b0026006c08a80a3099615d40448159112d028e26780a30b1d005602a803b13d21afc04180332736000c10e85072f12048cabd8001097e2ba400a85852f62029200ac1070d9a5a1c06f82e7002a1bdc36f94ab126239340548851118601ac14340a580aa020c019800109da00ec26184bf000627a435f85072f12048c0c4858f014a0684a5581d708ce1512052c083000200ec10e84110076130c4f486bf03250056366968701be0b9c2f996f10dbe00544278e4c80ab00ec4f480830066000c2839789024619ecabd8119027e12fc0ef80552f5e151402e40958db25a1416a4055827e0764061403b80aa009436a957b019603bcb718693010600cc01b81412c12032401d80a7107100ee02a803a8007000c0d4405580aa004c09082b1000d015600982b10d5604b4003404f81b2025410d868680730fa401c4009970e002433f821f2a9613440f980a5009e1a7c080873500aa129cb2884fe80ab0294aa584d103e6013c33f8009170e1a7c0808735043e594402a410180ca02bc08040a583e6013c37e80a4801b5754569812a800700340014011802204c2020c011008100fe006803e806f003401b4141801a0aca06fc00d01bd04fe006801103b504ee00681528167003405940078022001a09cc00d031904de006819680670034019411980220462099c00d131504b600682b8814b00340524117801a045a094c00d027d048e00884868243004416141158022204a089c00d0d15044600696c2821f0044088410b801a0f02084c00d07c1041e00681ee81fb00445e140f9801a2d0a07ac00d14d103b600681c281cb00343d340e3801a521a06ec00d02d1035e006840a819b0034a4d40c5801a0522061c0110fd502ee00688ec816b00443ad40af8022269a056c00d122502a6006922e814f0034a6840a3801a520a04cc0110c050246008897681030034040408b801a1472043c00d145101c60068a6480df00345364067801a2902032c0110cd501860068a2c80b7003451a4053801a2a5a024c00d14f500b60068aa8804300345104017801a2a92008c17b001b028c029802100e2014c03283a50042020c0298065002201841cd8049005a003416b834b069e009c7e58a3c801b00b4024800d004251bc032805b026a005c048812a802f014c00983cf002e) (ReplayFast.packedGroup 6 0xdc2011c0090252005c00f8009098202b404180290002009c027867d0d5206f400281e100b9007e25e8008802f020c00d81290011005614980e312a9004e8f2801b005219c41fc845511a21304490979d06e10046002858f001f130400d400d82aa4052004c0030526002404180290002218c95f800d00b2003c7f88011002629640ac81a30142018436880868027002409c81728023002443185630aba15942ca80110c1d003e006800910c6020c01482a5001e158c2ae85650b2a40bc008c86114b1003e0ad824100b2218c37a8a59010600a4152809f0c5a0cbc80f804b0b2900365b581730013020c0148001001e00240c0800d004e011425c860f0f5600442e5806b002d0046007800d0972183c0418029004e01142af87ab094e0044337867f0012060400080050026368c0219015131e0a9400f910e8027020c014860f0f5619bc95f8a590b12005448d9101054a407a008c08303fa40a2007c0090106003c33f802900024afc02c81812f4659444e7815d202a00bc011882f1d8d003e0068083097200a40008dab0d0a4afc02c81810c1e29640aa97a3009e07842b08004801b020c003c009003500165a286d12d0d000600980010006001c00287910f461842002c00d000e009420380050c21003600386110002000c12c800701060034bd98df3017e0e541cc800f0266019c0088bd500a22efa009c0010006001c0128083026a04f4415800d04d602cc5e640018c4600043ec8012800300ac1b380250002140c2fc80070106188c25c8135027a5d4c0598972805700943118135000212e426085f9000e020cba98c892d0e2e040388af90142423c96b4013800a53fa000c083000203d4003c003002600940188007130e03140418035008200dc041811b009a00ac00384ab098205848838bab22220e24980910f01aa233a020c025130e031425e80378306031a01ac0130236020c018802b066e01340128237129a058495f85e31d5a03a4416843306a60b7c1e240318106004c0188035004e440a01ac083002600d40188333004e476201ac083002600c408d80e7004e0b62018c31706520cb488280e72201004e0128013006204d4003873f001a018a018c013010601ec0189071062a0c9c84980e7025500c64758013804a020c00980310052009c01a80e520e2058401d828d0ad2423475683b9105a03da01ac01314b100c60128027000e04d2016c5cb004a00b469d803119da00d41bf8c9a805b00b428985151a7100d601280350b96005a01ac025006a172c69c4035804a00d44128827006233b201ac06b03ea00040198003004a172c0188ced0212548c06d88c51182072405b809b245600d442f88b302be3154312804102364e6c69981b72bda099c1eb97af08ca5074a03807d1992115c138806480630094101886b105e110460b823d266900b60168511002d006eba380310002006c3548136803700040238e230cfe15e4bd1818f139e1a7c23c801b00bd00c6ba3867f000200cc001853d006e01b44eb803100161ab2036c4850a1100c629e802700060944533807f2ce600c41cc80f52b2e03ac085405b81061caa026c339005500e67d587ab1f4d007e38186b10baa358446e892111be241439385230b66023a003c039000e000c3118025003e02ac4158395010601340b0401f800e016c311801f010605842c48dbb00fe1d8201cc8eb000f016c22b8623004a00e4003806382b60334bc940398c46000c01c8025015a018c249882d0fba1e34210810480c700e402d8579000600940f58b8480b7188c2c28039111e043498c805a80bb03ec284405b8006247431184d7003e016c02e8dbb010600ba02ec06301060172031c4e9011501763b0802e80b7020c311801309ae247401c803309d204e4587403980060aea00fc619003e000c3f2401f800619a4416809d010600e400f879b013a02b42f1401f8072186402d801f13924efc3cb405b9042004c3f2401f8f1e186402d85f5003e1bbc416866880b700e498a802501c618642e9879f0a8e35b404b8819131e00bc67087971c3a004c29588d10422241430980a101ad00e630c816100721254019405780ae293c24189da80af2dac4a6402b805647f44a6805704c6120c7d54057929a058401589df23fa015c23a920480af1aac182852d00ad00ae0048fab02c2253488a801300560114000805b2066131c02e847b079601fc1cb81e52f5901760048fab14ce11f4902405b854a4452022d115097a2e62014c0291f52011400491fa808b00a47d4804500b6487402e854b2ac2485202ec05d23c6016c90e911300523ea433e8063048a27148c24063a2260114316809f23aa0c9c02580ad23dd017602d80272439016e0148fa900b62dac8f1405b80b646142b1846b2225016e014849f1f51012e2f18f4c8087002c14992bf0bc602740748f3b07260e54156400b8016010c056808112a900a624191fb005212f42428062805340c48898029008a120c8fd8dab243a121423e800124060bfc25384b914ce01fc2a38579241248641208179242a02142ea84d909d61c0c24781dd11c2478c43c877f072e1984abb91d4808b016c7d48045090647ea022d1130057429402d8fa902ae42940158027243a0ce4092867f00b63ea4022921909722c34263918501a6012c12387a8808b42940158027243a))) (q (ReplayFast.packedGroup 4 0x2e0068083000a001c1c78029000218cc9c79015004218941c681c50059001e004800d12aa023400a800b007e04bc0cf80fd02b602640704005801200344aa808d010600a40088013002a002c05d8633271e07140028007075100160008083000a33741c6802c80270044009800d010600a4000803b071e006c98980cf000a5a1c3688053002e4414883910f13d624da00dd7ad00110046004801b2f5a004200dc049001100460068083005200041c780112d0e1b446464017801a020c01482a323ce027c1208069003a224a009c00d010600a48f882a322290046006803b010600a458e82a327c10036004800d0a8e4b7404180170982007c0da400d801200342608016801b0024056801b001204a40418023002200a4000800d20e23db488181550b1e0012006c02301060024008820d001a42647ae807b04a6027a006c0830052008c0048011041a003412080f30d561db4009805b018203c2006c08300460024008820d0052000404f8089001a3e8200dc009000f020c00340118012020c0088007897a001a008c01b001202b40118083005200045b58af30021006e00480ad0046020c229801b048204a4241805711e1006e0418029001202b422980cf126e2344490801d08a6008c00480830052277c241801b00ae1aac260876d0072) (q (ReplayFast.packedGroup 2 0x2340058111000a001c2c7800d12aa002400581170106003a005c00d0106001400586250389002e00286250016003400280070012255404686af00224f4403a8203105e06bcafd86512f8100460088001012500460058367001a020c0028007071e00ec004809b0052000480a806f193a326c28b815701b5) (ReplayFast.packedGroup 1 0x600240068955000200f4041889500660064375852680030014004800d12aa0004013804f00aa18ec34981e109190016004800d12aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37947 : (runProg 6 (evenMask 217) (s37947,get4 s37947 0) p37947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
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
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3252 127),(R Z6913 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z4696 u112 112),(R Z7533 u88 88),(R u79 Z786 79)⟩,⟨Z1530,(R Z5295 u120 120),Z1530,Z1530⟩,⟨Z2354,(R Z6197 u82 82),Z2354,Z2354⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3505,(R Z7047 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1077 22),Z4857,Z7768,(R u22 Z1077 22)⟩,⟨(R u36 Z1831 36),(R (R Z5562 u90 90) u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2572 113),(R Z6372 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3742,(R (R Z7202 u82 82) u88 88),(R u1 Z415 1)⟩,⟨Z1273,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1273,Z1273⟩,⟨Z2029,(R (R Z5832 u112 112) u120 120),Z2029,Z2029⟩,⟨(R u49 Z2914 49),Z6568,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z680,(R Z4074 u76 76),(R Z7313 u88 88),Z680⟩,⟨Z1407,(R Z5108 u90 90),Z1407,Z1407⟩,⟨Z2181,(R Z6048 u88 88),Z2181,Z2181⟩,⟨(R Z3120 u108 108),(R Z6762 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3268 63),(R Z6947 u88 88),(R u65 Z29 65)⟩,⟨Z938,(R Z4740 u76 76),Z7577,Z938⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5423 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2384,(R Z6232 u82 82),Z2384,Z2384⟩⟩,⟨⟨(R u22 Z261 22),Z3560,(R Z7089 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1093 22),(R (R Z4898 u112 112) u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1911,(R Z5594 u112 112),Z1911,Z1911⟩,⟨(R u116 Z2688 116),Z6410,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z475,Z3773,(R Z7223 u82 82),Z475⟩,⟨Z1296,(R Z5004 u76 76),Z1296,Z1296⟩,⟨Z2084,Z5852,Z2084,Z2084⟩,⟨Z2978,Z6627,Z2978,Z2978⟩⟩,⟨⟨Z709,Z4146,(R Z7402 u88 88),Z709⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5168 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2237 u108 108),Z6098,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3182,(R Z6796 u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,Z6982,(R u65 Z65 65)⟩,⟨Z970,(R Z4770 u90 90),Z7658,Z970⟩,⟨(R Z1657 u88 88),(R Z5484 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2509 49),Z6286,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3614,Z7126,(R u79 Z331 79)⟩,⟨Z1168,(R Z4919 u76 76),Z1168,Z1168⟩,⟨(R u102 Z1965 102),Z5680,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2738 113),Z6468,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3860,(R Z7247 u82 82),(R u15 Z519 15)⟩,⟨Z1355,(R (R Z5039 u76 76) u120 120),Z1355,Z1355⟩,⟨Z2133,Z5958,Z2133,Z2133⟩,⟨Z3012,Z6712,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z730 15),(R Z4402 u90 90),Z7459,(R u15 Z730 15)⟩,⟨Z1482,Z5211,Z1482,Z1482⟩,⟨(R u44 Z2255 44),Z6126,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3210,Z6830,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z139,Z3452,Z7018,Z139⟩,⟨(R u116 Z1006 116),(R Z4815 u90 90),Z7703,(R u116 Z1006 116)⟩,⟨(R u36 Z1770 36),(R Z5514 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2534 113),Z6336,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z379,Z3670,(R (R Z7174 u82 82) u88 88),Z379⟩,⟨Z1192,(R Z4954 u76 76),Z1192,Z1192⟩,⟨Z1998,(R Z5740 u120 120),Z1998,Z1998⟩,⟨(R u63 Z2826 63),Z6530,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z618,(R Z3974 u76 76),(R Z7272 u82 82),Z618⟩,⟨Z1390,(R (R Z5055 u76 76) u120 120),Z1390,Z1390⟩,⟨(R u44 Z2149 44),Z5994,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3056 127),Z6736,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4510,(R Z7508 u88 88),(R u79 Z752 79)⟩,⟨(R u22 Z1505 22),Z5241,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2328,(R Z6172 u82 82),Z2328,Z2328⟩,⟨Z3226,Z6889,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3256 127),Z6921,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4714 u112 112),(R Z7544 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5299 u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2361,(R Z6204 u82 82),Z2361,Z2361⟩⟩,⟨⟨(R u65 Z221 65),Z3515,(R Z7054 u88 88),(R u65 Z221 65)⟩,⟨(R u22 Z1081 22),(R Z4879 u112 112),Z7780,(R u22 Z1081 22)⟩,⟨Z1885,(R (R Z5568 u90 90) u112 112),Z1885,Z1885⟩,⟨(R u49 Z2609 49),(R Z6380 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3749,(R (R Z7206 u82 82) u88 88),(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),(R Z4983 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u36 Z2037 36),Z5838,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2940 113),Z6578,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z690,(R Z4096 u76 76),Z7336,Z690⟩,⟨Z1411,Z5116,Z1411,Z1411⟩,⟨(R Z2185 u108 108),Z6056,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3140 63),Z6769,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3274 63),(R Z6951 u88 88),(R u1 Z36 1)⟩,⟨Z948,(R (R Z4748 u76 76) u120 120),Z7596,Z948⟩,⟨Z1625,(R Z5430 u90 90),Z1625,Z1625⟩,⟨(R u102 Z2394 102),Z6244,(R u102 Z2394 102),(R u102 Z2394 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3575,Z7095,(R u102 Z282 102)⟩,⟨(R u22 Z1097 22),(R Z4902 u120 120),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u102 Z1953 102),(R Z5605 u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6424,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z483,Z3827,(R Z7228 u82 82),Z483⟩,⟨Z1300,(R (R Z5008 u76 76) u112 112),Z1300,Z1300⟩,⟨Z2108,(R (R Z5857 u112 112) u120 120),Z2108,Z2108⟩,⟨Z2987,Z6648,Z2987,Z2987⟩⟩,⟨⟨Z715,(R Z4178 u120 120),(R Z7410 u88 88),Z715⟩,⟨Z1452,(R Z5174 u112 112),Z1452,Z1452⟩,⟨(R u44 Z2243 44),(R Z6104 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3189,(R Z6804 u88 88),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z88,Z3380,Z6990,Z88⟩,⟨Z975,(R Z4780 u112 112),Z7667,Z975⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5491 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6294 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3618,Z7135,(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R Z4924 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z1969 102),(R Z5704 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2745 113),Z6491,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3873,(R Z7256 u82 82),(R u79 Z550 79)⟩,⟨Z1364,(R (R Z5043 u76 76) u112 112),Z1364,Z1364⟩,⟨(R u44 Z2137 44),(R Z5964 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3016 u90 90),(R Z6717 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z735 15),Z4422,(R Z7489 u88 88),(R u15 Z735 15)⟩,⟨Z1492,(R Z5219 u120 120),Z1492,Z1492⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6134,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3214,Z6839,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z158,Z3460,Z7032,Z158⟩,⟨(R u22 Z1025 22),(R (R Z4822 u90 90) u112 112),Z7714,(R u22 Z1025 22)⟩,⟨(R Z1812 u100 100),(R Z5519 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2538 113),(R Z6350 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z390,Z3688,(R Z7179 u82 82),Z390⟩,⟨(R u22 Z1196 22),(R Z4960 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2004,(R (R Z5747 u112 112) u120 120),Z2004,Z2004⟩,⟨(R u127 Z2850 127),Z6536,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3998,(R Z7281 u82 82),(R u15 Z634 15)⟩,⟨Z1395,Z5066,Z1395,Z1395⟩,⟨Z2153,Z6004,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z6748 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4550,(R Z7513 u88 88),(R u79 Z757 79)⟩,⟨(R u22 Z1509 22),Z5260,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2339,(R (R Z6180 u82 82) u88 88),Z2339,Z2339⟩,⟨(R u63 Z3232 63),Z6899,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3260 127),Z6934,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4722 u120 120),(R Z7551 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5306,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2370 u38 38),(R Z6210 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,Z7080,(R u65 Z232 65)⟩,⟨(R u22 Z1085 22),Z4884,Z7796,(R u22 Z1085 22)⟩,⟨(R Z1894 u38 38),(R (R Z5574 u90 90) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6396 u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R (R Z7211 u82 82) u88 88),(R u65 Z447 65)⟩,⟨Z1287,(R (R Z4988 u76 76) u120 120),Z1287,Z1287⟩,⟨(R u36 Z2047 36),(R Z5843 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2952 113),Z6596,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z695,(R (R Z4108 u76 76) u112 112),Z7360,Z695⟩,⟨Z1418,Z5131,Z1418,Z1418⟩,⟨(R u44 Z2191 44),Z6066,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3154 127),(R Z6779 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,(R Z6957 u88 88),(R u1 Z40 1)⟩,⟨Z960,Z4753,Z7629,Z960⟩,⟨Z1631,Z5447,Z1631,Z1631⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6254,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3585,Z7100,(R u102 Z291 102)⟩,⟨Z1129,(R Z4908 u76 76),Z1129,Z1129⟩,⟨(R u102 Z1957 102),Z5636,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2706 49),Z6446,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z503,Z3831,(R Z7236 u82 82),Z503⟩,⟨Z1304,(R Z5029 u76 76),Z1304,Z1304⟩,⟨Z2115,(R Z5864 u112 112),Z2115,Z2115⟩,⟨Z2991,Z6668,Z2991,Z2991⟩⟩,⟨⟨Z719,Z4202,Z7434,Z719⟩,⟨Z1468,(R Z5179 u112 112),Z1468,Z1468⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6112,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3197,Z6809,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3397,Z7002,(R u65 Z116 65)⟩,⟨Z982,Z4800,Z7683,Z982⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5503 u112 112) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),Z6302,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z353,Z3637,Z7144,Z353⟩,⟨(R u22 Z1183 22),(R Z4931 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u102 Z1973 102),Z5730,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u22 Z2768 22),Z6500,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z557 79),Z3877,(R Z7261 u82 82),(R u79 Z557 79)⟩,⟨Z1370,(R (R Z5047 u76 76) u112 112),Z1370,Z1370⟩,⟨Z2141,(R Z5975 u88 88),Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z6725,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4458 u120 120),(R Z7494 u88 88),(R u79 Z744 79)⟩,⟨Z1496,(R Z5227 u90 90),Z1496,Z1496⟩,⟨(R u44 Z2265 44),Z6148,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3218,Z6849,Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z162,Z3488,(R (R Z7039 u82 82) u88 88),Z162⟩,⟨Z1064,Z4831,Z7732,Z1064⟩,⟨Z1817,(R Z5534 u90 90),Z1817,Z1817⟩,⟨(R u49 Z2547 49),(R Z6358 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3699,(R (R Z7188 u82 82) u88 88),(R Z400 u88 88)⟩,⟨Z1200,(R Z4965 u76 76),Z1200,Z1200⟩,⟨Z2015,(R Z5751 u120 120),Z2015,Z2015⟩,⟨Z2875,Z6548,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z648 79),Z4026,(R Z7293 u88 88),(R u79 Z648 79)⟩,⟨Z1399,(R Z5070 u120 120),Z1399,Z1399⟩,⟨Z2167,Z6026,Z2167,Z2167⟩,⟨(R Z3093 u52 52),(R Z6752 u82 82),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4638 u120 120),(R Z7521 u88 88),(R u15 Z761 15)⟩,⟨(R u22 Z1514 22),(R Z5265 u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2343,(R Z6188 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,Z6939,(R u65 Z24 65)⟩,⟨Z922,(R Z4734 u76 76),(R Z7562 u88 88),Z922⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5311 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2380,(R Z6226 u82 82),Z2380,Z2380⟩⟩,⟨⟨Z244,Z3542,(R Z7085 u88 88),Z244⟩,⟨(R u22 Z1089 22),(R Z4890 u112 112),Z7821,(R u22 Z1089 22)⟩,⟨(R u102 Z1901 102),(R (R Z5582 u90 90) u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2634 113),Z6402,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z455,Z3764,(R Z7216 u82 82),Z455⟩,⟨Z1292,(R Z4995 u76 76),Z1292,Z1292⟩,⟨(R Z2054 u38 38),(R (R Z5847 u112 112) u120 120),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2958 113),Z6604,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z703,(R Z4118 u76 76),Z7393,Z703⟩,⟨Z1438,Z5146,Z1438,Z1438⟩,⟨Z2229,Z6078,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z6791,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,Z6971,(R u1 Z44 1)⟩,⟨Z965,(R Z4764 u112 112),Z7642,Z965⟩,⟨(R Z1653 u88 88),(R Z5460 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6266,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3594,Z7111,(R u15 Z309 15)⟩,⟨Z1151,(R Z4915 u76 76),Z1151,Z1151⟩,⟨(R u102 Z1961 102),(R Z5648 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2727 113),Z6455,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3848,(R Z7240 u82 82),(R Z510 u90 90)⟩,⟨Z1308,(R Z5034 u76 76),Z1308,Z1308⟩,⟨Z2125,(R (R Z5870 u112 112) u120 120),Z2125,Z2125⟩,⟨Z3002,Z6696,Z3002,Z3002⟩⟩,⟨⟨Z723,(R Z4242 u120 120),Z7442,Z723⟩,⟨Z1478,(R (R Z5187 u112 112) u120 120),Z1478,Z1478⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6120,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3202,Z6825,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,Z7008,(R u65 Z127 65)⟩,⟨(R Z992 u52 52),(R Z4810 u120 120),Z7690,(R Z992 u52 52)⟩,⟨(R u102 Z1756 102),(R Z5507 u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2530 113),Z6312,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z372,Z3663,Z7159,Z372⟩,⟨Z1187,(R Z4935 u76 76),Z1187,Z1187⟩,⟨Z1977,(R Z5735 u120 120),Z1977,Z1977⟩,⟨(R (R Z2801 u86 86) u120 120),Z6512,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u44 Z581 44),Z3881,(R Z7266 u82 82),(R u44 Z581 44)⟩,⟨Z1381,(R (R (R Z5051 u76 76) u112 112) u120 120),Z1381,Z1381⟩,⟨Z2145,Z5988,Z2145,Z2145⟩,⟨(R u127 Z3045 127),(R Z6731 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4494,(R Z7501 u88 88),(R u79 Z748 79)⟩,⟨Z1501,(R Z5234 u90 90),Z1501,Z1501⟩,⟨Z2304,Z6166,Z2304,Z2304⟩,⟨Z3222,Z6879,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3496,(R Z7043 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1071 u86 86),(R Z4846 u120 120),Z7752,(R Z1071 u86 86)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5539 u90 90) u120 120),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2551 49),(R Z6363 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3706,(R Z7193 u82 82),(R Z404 u88 88)⟩,⟨Z1235,(R (R Z4972 u76 76) u90 90),Z1235,Z1235⟩,⟨Z2024,Z5822,Z2024,Z2024⟩,⟨Z2883,Z6563,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z659 79),(R Z4050 u76 76),(R Z7308 u88 88),(R u79 Z659 79)⟩,⟨Z1403,(R Z5099 u120 120),Z1403,Z1403⟩,⟨Z2171,(R Z6036 u82 82),Z2171,Z2171⟩,⟨(R u116 Z3108 116),(R Z6756 u82 82),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4680 u112 112),(R Z7527 u88 88),(R u15 Z765 15)⟩,⟨(R u22 Z1518 22),(R Z5289 u120 120),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2348,(R Z6192 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R Z6908 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3253 127),(R Z6915 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R Z4698 u120 120),(R Z7537 u88 88),(R u79 Z787 79)⟩,⟨Z1536,Z5296,Z1536,Z1536⟩,⟨Z2355,(R Z6198 u82 82),Z2355,Z2355⟩⟩,⟨⟨Z194,Z3506,(R Z7049 u82 82),Z194⟩,⟨(R u22 Z1078 22),Z4858,Z7770,(R u22 Z1078 22)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5563 u90 90) u120 120),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2573 113),(R Z6374 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3745,(R (R Z7203 u82 82) u88 88),(R u1 Z424 1)⟩,⟨Z1274,(R (R Z4977 u76 76) u90 90),Z1274,Z1274⟩,⟨Z2030,(R Z5833 u112 112),Z2030,Z2030⟩,⟨(R u49 Z2920 49),Z6572,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z686,(R Z4078 u76 76),(R Z7316 u88 88),Z686⟩,⟨Z1408,(R (R Z5111 u90 90) u112 112),Z1408,Z1408⟩,⟨Z2182,Z6050,Z2182,Z2182⟩,⟨Z3124,(R Z6763 u82 82),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3269 63),(R Z6948 u88 88),(R u65 Z31 65)⟩,⟨Z939,(R Z4744 u76 76),Z7584,Z939⟩,⟨Z1606,(R Z5424 u90 90),Z1606,Z1606⟩,⟨(R u102 Z2391 102),(R Z6238 u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3561,(R Z7091 u88 88),(R Z269 u38 38)⟩,⟨(R u22 Z1094 22),(R Z4899 u112 112),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1913,Z5600,Z1913,Z1913⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6412,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨Z478,Z3814,(R Z7225 u82 82),Z478⟩,⟨Z1297,(R Z5005 u76 76),Z1297,Z1297⟩,⟨Z2104,(R Z5853 u112 112),Z2104,Z2104⟩,⟨Z2983,Z6628,Z2983,Z2983⟩⟩,⟨⟨Z711,Z4158,(R Z7404 u88 88),Z711⟩,⟨(R Z1445 u76 76),(R Z5169 u120 120),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2238 u108 108),Z6099,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3183,(R Z6797 u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,Z6983,(R u65 Z66 65)⟩,⟨Z971,Z4773,Z7659,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5485 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z6288,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3615,Z7127,(R u79 Z334 79)⟩,⟨Z1171,(R Z4920 u76 76),Z1171,Z1171⟩,⟨(R u102 Z1966 102),Z5688,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2739 113),Z6472,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3861,(R Z7248 u82 82),(R u15 Z525 15)⟩,⟨Z1356,(R Z5040 u76 76),Z1356,Z1356⟩,⟨Z2134,Z5960,Z2134,Z2134⟩,⟨(R Z3013 u90 90),Z6713,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4406 u90 90) u112 112),Z7472,(R u15 Z731 15)⟩,⟨Z1483,Z5214,Z1483,Z1483⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6128,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3211,Z6832,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3454,Z7020,Z141⟩,⟨(R u116 Z1016 116),(R Z4818 u90 90),Z7705,(R u116 Z1016 116)⟩,⟨Z1782,(R Z5515 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2535 113),Z6342,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z380,Z3680,(R Z7176 u82 82),Z380⟩,⟨(R u22 Z1193 22),(R Z4955 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2001,Z5741,Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z6532,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3978,(R Z7274 u82 82),(R u15 Z621 15)⟩,⟨Z1392,(R Z5056 u76 76),Z1392,Z1392⟩,⟨(R u44 Z2150 44),Z5995,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3057 127),Z6741,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4534,(R Z7510 u88 88),(R u79 Z753 79)⟩,⟨Z1506,(R Z5243 u112 112),Z1506,Z1506⟩,⟨Z2329,(R Z6174 u82 82),Z2329,Z2329⟩,⟨Z3227,Z6890,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3257 127),Z6930,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4716 u112 112),(R Z7546 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1549 u90 90),(R Z5300 u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2364,(R Z6206 u82 82),Z2364,Z2364⟩⟩,⟨⟨(R u65 Z225 65),Z3527,Z7061,(R u65 Z225 65)⟩,⟨(R u22 Z1082 22),(R Z4880 u120 120),Z7783,(R u22 Z1082 22)⟩,⟨Z1886,(R (R Z5569 u90 90) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2610 49),(R Z6386 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R (R Z7207 u82 82) u88 88),(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),(R Z4984 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2038,(R Z5839 u112 112),Z2038,Z2038⟩,⟨(R u113 Z2943 113),Z6580,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z691,(R Z4098 u76 76),Z7341,Z691⟩,⟨Z1412,Z5120,Z1412,Z1412⟩,⟨(R Z2186 u108 108),Z6058,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3151 127),Z6772,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3291 127),(R Z6952 u88 88),(R u1 Z37 1)⟩,⟨Z949,(R Z4749 u76 76),Z7604,Z949⟩,⟨Z1627,Z5432,Z1627,Z1627⟩,⟨(R Z2397 u112 112),Z6246,(R Z2397 u112 112),(R Z2397 u112 112)⟩⟩,⟨⟨Z284,Z3577,Z7096,Z284⟩,⟨(R u22 Z1098 22),(R Z4904 u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u102 Z1954 102),Z5606,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6428,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨Z484,Z3828,(R Z7229 u82 82),Z484⟩,⟨Z1301,(R (R Z5009 u76 76) u120 120),Z1301,Z1301⟩,⟨Z2110,(R Z5858 u112 112),Z2110,Z2110⟩,⟨Z2988,Z6652,Z2988,Z2988⟩⟩,⟨⟨Z716,Z4182,Z7416,Z716⟩,⟨Z1464,(R Z5175 u120 120),Z1464,Z1464⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6106,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3194,(R Z6805 u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3384,Z6991,(R u1 Z91 1)⟩,⟨Z976,(R Z4781 u120 120),Z7669,Z976⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5492,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6296 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3619,Z7136,(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R Z4926 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z1970 102),Z5725,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2750,Z6492,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z551 79),Z3874,(R Z7257 u82 82),(R u79 Z551 79)⟩,⟨Z1366,(R (R Z5044 u76 76) u120 120),Z1366,Z1366⟩,⟨(R u44 Z2138 44),Z5966,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3017 u90 90),Z6720,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z741 15),Z4426,(R Z7490 u88 88),(R u15 Z741 15)⟩,⟨Z1493,Z5221,Z1493,Z1493⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6136,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3215,Z6841,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3462,Z7036,(R u36 Z159 36)⟩,⟨(R u22 Z1031 22),(R (R Z4823 u90 90) u120 120),Z7716,(R u22 Z1031 22)⟩,⟨(R Z1813 u100 100),(R Z5521 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2540 113),(R Z6352 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z392,Z3690,(R Z7181 u82 82),Z392⟩,⟨(R u22 Z1197 22),(R (R Z4962 u76 76) u112 112),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2009,(R Z5748 u112 112),Z2009,Z2009⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4002,(R Z7288 u82 82),(R u79 Z645 79)⟩,⟨Z1396,Z5067,Z1396,Z1396⟩,⟨Z2154,Z6006,Z2154,Z2154⟩,⟨Z3068,(R Z6749 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z758,Z4630,(R Z7515 u88 88),Z758⟩,⟨Z1510,Z5261,Z1510,Z1510⟩,⟨Z2340,(R Z6182 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3234 63),Z6900,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3261 127),Z6935,(R u65 Z20 65)⟩,⟨(R u22 Z875 22),(R Z4726 u120 120),(R Z7553 u88 88),(R u22 Z875 22)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5307 u112 112) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2373 u38 38),(R Z6212 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3538,(R Z7082 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1086 22),(R Z4885 u112 112),Z7801,(R u22 Z1086 22)⟩,⟨(R Z1896 u38 38),(R (R Z5577 u90 90) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6398 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3761,(R (R Z7213 u82 82) u88 88),(R u65 Z449 65)⟩,⟨Z1289,(R Z4989 u76 76),Z1289,Z1289⟩,⟨(R u36 Z2048 36),(R Z5844 u120 120),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2953 113),Z6598,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z696,(R (R Z4110 u76 76) u120 120),Z7363,Z696⟩,⟨Z1425,(R Z5134 u112 112),Z1425,Z1425⟩,⟨(R u44 Z2192 44),Z6068,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3162 127),Z6781,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,(R Z6958 u88 88),(R u1 Z41 1)⟩,⟨Z961,(R Z4754 u90 90),Z7632,Z961⟩,⟨Z1644,(R Z5450 u112 112),Z1644,Z1644⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6256,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3589,Z7105,(R Z294 u86 86)⟩,⟨Z1130,(R Z4909 u76 76),Z1130,Z1130⟩,⟨(R u102 Z1958 102),Z5637,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2707 49),Z6448,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3832,(R Z7237 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1305,(R Z5030 u76 76),Z1305,Z1305⟩,⟨Z2116,(R Z5865 u112 112),Z2116,Z2116⟩,⟨Z2992,Z6670,Z2992,Z2992⟩⟩,⟨⟨Z720,Z4206,Z7435,Z720⟩,⟨Z1469,(R Z5183 u112 112),Z1469,Z1469⟩,⟨(R u44 Z2248 44),(R Z6114 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3199,Z6816,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,Z7003,(R u65 Z117 65)⟩,⟨Z984,Z4801,Z7684,Z984⟩,⟨Z1712,(R Z5504 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2527 113),Z6304,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z365,Z3639,Z7154,Z365⟩,⟨(R u22 Z1184 22),(R Z4932 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u102 Z1974 102),Z5732,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2774 u38 38),Z6504,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z562 u76 76),Z3878,(R Z7263 u82 82),(R Z562 u76 76)⟩,⟨Z1371,(R (R Z5048 u76 76) u120 120),Z1371,Z1371⟩,⟨Z2142,Z5980,Z2142,Z2142⟩,⟨(R u63 Z3031 63),Z6727,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4470,(R Z7497 u88 88),(R u79 Z745 79)⟩,⟨Z1497,(R Z5228 u90 90),Z1497,Z1497⟩,⟨Z2295,Z6154,Z2295,Z2295⟩,⟨Z3219,Z6854,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z173,Z3489,(R Z7040 u82 82),Z173⟩,⟨Z1065,(R Z4835 u120 120),Z7734,Z1065⟩,⟨(R u36 Z1819 36),(R Z5535 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2548 49),(R Z6359 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z401,Z3701,(R Z7190 u82 82),Z401⟩,⟨Z1201,(R (R Z4966 u76 76) u90 90),Z1201,Z1201⟩,⟨Z2016,Z5818,Z2016,Z2016⟩,⟨(R Z2880 u52 52),Z6554,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4034 u112 112),Z7296,(R u79 Z656 79)⟩,⟨Z1400,Z5072,Z1400,Z1400⟩,⟨Z2168,Z6027,Z2168,Z2168⟩,⟨(R u116 Z3099 116),(R Z6753 u82 82),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z762 15),Z4646,(R Z7522 u88 88),(R u15 Z762 15)⟩,⟨(R u22 Z1515 22),Z5266,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2344,(R Z6189 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z6905 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3265 63),Z6942,(R u65 Z25 65)⟩,⟨Z925,(R Z4736 u76 76),(R Z7563 u88 88),Z925⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2381,(R Z6228 u82 82),Z2381,Z2381⟩⟩,⟨⟨Z247,Z3547,(R Z7086 u88 88),Z247⟩,⟨(R u22 Z1090 22),Z4892,Z7829,(R u22 Z1090 22)⟩,⟨(R u102 Z1905 102),(R (R Z5583 u90 90) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2635 113),Z6404,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z459,Z3765,(R Z7217 u82 82),Z459⟩,⟨Z1293,(R (R Z4998 u76 76) u112 112),Z1293,Z1293⟩,⟨(R u102 Z2060 102),(R Z5848 u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2961,Z6608,Z2961,Z2961⟩⟩,⟨⟨Z704,(R Z4134 u90 90),(R Z7399 u88 88),Z704⟩,⟨(R (R Z1441 u76 76) u90 90),Z5147,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R Z6793 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,Z6973,(R u1 Z45 1)⟩,⟨Z966,(R Z4765 u120 120),Z7648,Z966⟩,⟨(R Z1654 u88 88),(R Z5461 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6268,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3595,Z7116,(R u15 Z320 15)⟩,⟨Z1153,(R Z4916 u76 76),Z1153,Z1153⟩,⟨(R u102 Z1962 102),(R Z5650 u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2731 113),Z6456,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3849,(R Z7241 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1310,(R Z5036 u76 76),Z1310,Z1310⟩,⟨Z2128,(R Z5871 u112 112),Z2128,Z2128⟩,⟨Z3003,Z6698,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z726 15),(R Z4354 u112 112),Z7446,(R u15 Z726 15)⟩,⟨Z1479,(R Z5189 u112 112),Z1479,Z1479⟩,⟨(R u44 Z2252 44),Z6122,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3203,Z6827,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,Z7009,(R u65 Z128 65)⟩,⟨(R Z996 u52 52),Z4811,Z7695,(R Z996 u52 52)⟩,⟨(R u102 Z1757 102),(R Z5509 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2531 113),Z6316,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z376,Z3665,Z7162,Z376⟩,⟨Z1189,(R Z4936 u76 76),Z1189,Z1189⟩,⟨Z1978,Z5736,Z1978,Z1978⟩,⟨Z2806,Z6518,Z2806,Z2806⟩⟩,⟨⟨(R u44 Z584 44),Z3884,(R Z7268 u82 82),(R u44 Z584 44)⟩,⟨Z1382,(R (R Z5052 u76 76) u112 112),Z1382,Z1382⟩,⟨Z2146,Z5990,Z2146,Z2146⟩,⟨(R u127 Z3049 127),Z6733,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4498 u112 112),(R Z7502 u88 88),(R u79 Z749 79)⟩,⟨(R u22 Z1502 22),Z5236,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2318,Z6167,Z2318,Z2318⟩,⟨Z3223,Z6883,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3498,(R Z7044 u82 82),(R Z190 u100 100)⟩,⟨(R Z1072 u86 86),Z4852,Z7755,(R Z1072 u86 86)⟩,⟨(R u36 Z1825 36),(R Z5540 u90 90),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6364 u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R Z405 u88 88),Z3726,(R Z7195 u82 82),(R Z405 u88 88)⟩,⟨Z1236,(R (R Z4973 u76 76) u90 90),Z1236,Z1236⟩,⟨Z2025,(R Z5824 u112 112),Z2025,Z2025⟩,⟨(R Z2884 u52 52),Z6564,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4054 u76 76),(R Z7309 u88 88),(R u79 Z660 79)⟩,⟨Z1404,(R Z5102 u90 90),Z1404,Z1404⟩,⟨Z2172,Z6042,Z2172,Z2172⟩,⟨Z3110,(R Z6757 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z766 15),(R Z4682 u120 120),(R Z7529 u88 88),(R u15 Z766 15)⟩,⟨Z1519,Z5292,Z1519,Z1519⟩,⟨Z2349,(R Z6194 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R Z6909 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3254 127),(R Z6916 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),Z4706,(R Z7538 u88 88),(R u79 Z792 79)⟩,⟨Z1542,Z5297,Z1542,Z1542⟩,⟨Z2358,(R Z6200 u82 82),Z2358,Z2358⟩⟩,⟨⟨(R u1 Z201 1),Z3508,(R Z7051 u82 82),(R u1 Z201 1)⟩,⟨(R u22 Z1079 22),Z4876,Z7774,(R u22 Z1079 22)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5566 u90 90),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2575 113),(R Z6376 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3746,(R (R Z7204 u82 82) u88 88),(R u1 Z426 1)⟩,⟨Z1277,(R (R Z4978 u76 76) u90 90),Z1277,Z1277⟩,⟨(R u36 Z2035 36),(R Z5834 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2921 49),Z6574,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z688,(R Z4094 u76 76),(R Z7318 u88 88),Z688⟩,⟨Z1409,(R (R Z5112 u90 90) u120 120),Z1409,Z1409⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6765 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3272 63),(R Z6949 u88 88),(R u65 Z34 65)⟩,⟨Z940,(R Z4745 u76 76),Z7587,Z940⟩,⟨Z1617,(R (R Z5427 u90 90) u112 112),Z1617,Z1617⟩,⟨(R u102 Z2392 102),(R Z6240 u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩⟩,⟨⟨Z275,Z3566,(R Z7093 u88 88),Z275⟩,⟨(R u22 Z1095 22),(R Z4900 u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1923,Z5601,Z1923,Z1923⟩,⟨(R (R u116 Z2695 116) u120 120),Z6416,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z481,Z3823,(R Z7226 u82 82),Z481⟩,⟨Z1298,(R Z5006 u76 76),Z1298,Z1298⟩,⟨Z2105,Z5855,Z2105,Z2105⟩,⟨Z2984,Z6632,Z2984,Z2984⟩⟩,⟨⟨Z713,Z4170,(R Z7407 u88 88),Z713⟩,⟨(R (R Z1446 u76 76) u90 90),Z5172,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2240 u108 108),Z6100,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3185,(R Z6799 u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3376,Z6985,(R u65 Z68 65)⟩,⟨Z972,Z4776,Z7660,Z972⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5489,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z6290,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3616,Z7131,(R u79 Z335 79)⟩,⟨Z1174,(R Z4922 u76 76),Z1174,Z1174⟩,⟨(R u102 Z1967 102),(R Z5689 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2743 113),Z6488,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3866,(R Z7250 u82 82),(R u15 Z530 15)⟩,⟨Z1362,(R Z5041 u76 76),Z1362,Z1362⟩,⟨Z2135,(R Z5962 u82 82),Z2135,Z2135⟩,⟨(R Z3014 u90 90),(R Z6714 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4410 u90 90) u120 120),Z7484,(R u15 Z732 15)⟩,⟨Z1490,Z5215,Z1490,Z1490⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6130,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3212,Z6837,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z147,Z3456,Z7021,Z147⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4819 u90 90),Z7710,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1808,(R (R Z5517 u90 90) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2536 113),Z6346,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z383,Z3684,(R Z7177 u82 82),Z383⟩,⟨(R u22 Z1194 22),(R Z4958 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2002,(R Z5743 u112 112),Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z6534,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3982,(R Z7276 u82 82),(R u15 Z622 15)⟩,⟨Z1393,(R Z5059 u90 90),Z1393,Z1393⟩,⟨(R u44 Z2151 44),Z5996,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3061 127),Z6746,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4538 u112 112),(R Z7511 u88 88),(R u79 Z754 79)⟩,⟨Z1507,Z5245,Z1507,Z1507⟩,⟨Z2331,(R Z6176 u82 82),Z2331,Z2331⟩,⟨Z3228,Z6892,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3258 127),Z6931,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4718 u112 112),(R Z7548 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1550 u86 86),Z5302,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2367,(R Z6207 u82 82),Z2367,Z2367⟩⟩,⟨⟨(R u65 Z226 65),Z3530,(R Z7068 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1083 22),Z4882,Z7785,(R u22 Z1083 22)⟩,⟨(R Z1892 u38 38),(R Z5571 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6388 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R (R Z7208 u82 82) u88 88),(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),(R Z4985 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2039,(R Z5840 u120 120),Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z6586,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z693,(R Z4100 u76 76),Z7349,Z693⟩,⟨Z1413,Z5125,Z1413,Z1413⟩,⟨Z2187,Z6060,Z2187,Z2187⟩,⟨(R u127 Z3152 127),Z6775,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3294 127),(R Z6953 u88 88),(R u1 Z38 1)⟩,⟨Z950,(R Z4750 u76 76),Z7616,Z950⟩,⟨Z1629,Z5436,Z1629,Z1629⟩,⟨Z2401,Z6248,Z2401,Z2401⟩⟩,⟨⟨(R u102 Z286 102),Z3578,Z7097,(R u102 Z286 102)⟩,⟨(R u22 Z1101 22),(R Z4906 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u102 Z1955 102),Z5632,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6442,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨Z485,Z3829,(R Z7231 u82 82),Z485⟩,⟨Z1302,(R Z5010 u76 76),Z1302,Z1302⟩,⟨Z2112,(R Z5859 u112 112),Z2112,Z2112⟩,⟨Z2989,Z6658,Z2989,Z2989⟩⟩,⟨⟨Z717,Z4186,Z7423,Z717⟩,⟨Z1465,Z5176,Z1465,Z1465⟩,⟨(R u44 Z2245 44),Z6108,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3195,Z6807,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,Z6999,(R u1 Z104 1)⟩,⟨Z978,Z4783,Z7671,Z978⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5495 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6298,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3620,Z7138,(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R Z4929 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z1971 102),(R Z5728 u112 112),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2753,Z6494,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z555 79),Z3875,(R Z7258 u82 82),(R u79 Z555 79)⟩,⟨Z1367,(R Z5045 u76 76),Z1367,Z1367⟩,⟨(R u44 Z2139 44),Z5968,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3018,Z6721,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z742 79),Z4438,(R Z7491 u88 88),(R u79 Z742 79)⟩,⟨Z1494,(R Z5222 u90 90),Z1494,Z1494⟩,⟨(R u44 Z2261 44),Z6140,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3216,Z6846,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3463,(R Z7037 u82 82),(R u36 Z160 36)⟩,⟨(R u22 Z1032 22),(R Z4825 u90 90),Z7728,(R u22 Z1032 22)⟩,⟨(R Z1814 u100 100),(R Z5525 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2541,(R Z6354 u88 88),Z2541,Z2541⟩⟩,⟨⟨Z394,Z3692,(R Z7184 u82 82),Z394⟩,⟨(R u22 Z1198 22),(R (R Z4963 u76 76) u120 120),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2010,(R Z5749 u112 112),Z2010,Z2010⟩,⟨(R Z2855 u120 120),Z6544,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z646 79),Z4006,(R Z7289 u82 82),(R u79 Z646 79)⟩,⟨Z1397,Z5068,Z1397,Z1397⟩,⟨Z2155,Z6014,Z2155,Z2155⟩,⟨Z3071,(R (R Z6750 u82 82) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z759 15),(R Z4634 u112 112),(R Z7518 u88 88),(R u15 Z759 15)⟩,⟨(R u22 Z1511 22),Z5262,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2341,(R Z6184 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3235 63),(R Z6901 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3262 127),Z6936,(R u65 Z21 65)⟩,⟨Z888,Z4730,(R Z7555 u88 88),Z888⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5308 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2374 u38 38),(R Z6218 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3539,(R Z7083 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1087 22),(R Z4886 u120 120),Z7802,(R u22 Z1087 22)⟩,⟨(R u102 Z1899 102),(R Z5580 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2632 113),(R Z6399 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3762,(R (R Z7214 u82 82) u88 88),(R u65 Z450 65)⟩,⟨Z1290,(R Z4990 u76 76),Z1290,Z1290⟩,⟨(R u36 Z2049 36),Z5845,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2955 113),Z6599,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z697,(R Z4114 u76 76),Z7368,Z697⟩,⟨Z1427,Z5141,Z1427,Z1427⟩,⟨(R u44 Z2193 44),Z6072,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3163 127),Z6782,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z6960,(R u1 Z42 1)⟩,⟨Z962,Z4761,Z7636,Z962⟩,⟨Z1645,(R Z5451 u120 120),Z1645,Z1645⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6258,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z300,Z3591,Z7106,Z300⟩,⟨Z1142,(R Z4910 u76 76),Z1142,Z1142⟩,⟨(R u102 Z1959 102),(R Z5639 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2717 49),Z6452,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3842,(R Z7238 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1306,(R (R Z5032 u76 76) u112 112),Z1306,Z1306⟩,⟨Z2121,(R Z5867 u120 120),Z2121,Z2121⟩,⟨Z2994,Z6671,Z2994,Z2994⟩⟩,⟨⟨Z721,Z4210,Z7437,Z721⟩,⟨Z1470,(R Z5184 u120 120),Z1470,Z1470⟩,⟨(R u44 Z2249 44),(R Z6116 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3200,Z6817,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,Z7005,(R u65 Z118 65)⟩,⟨Z987,Z4802,Z7687,Z987⟩,⟨(R Z1737 u38 38),(R Z5505 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2528 113),Z6306,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z366,Z3641,Z7156,Z366⟩,⟨(R u22 Z1185 22),(R (R Z4933 u76 76) u112 112),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u102 Z1975 102),Z5733,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2787 102),Z6508,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z579,Z3879,(R Z7264 u82 82),Z579⟩,⟨Z1375,(R Z5049 u76 76),Z1375,Z1375⟩,⟨Z2143,Z5982,Z2143,Z2143⟩,⟨(R u63 Z3036 63),Z6729,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4482,(R Z7499 u88 88),(R u79 Z746 79)⟩,⟨Z1499,(R (R Z5231 u90 90) u112 112),Z1499,Z1499⟩,⟨Z2300,Z6162,Z2300,Z2300⟩,⟨Z3220,Z6855,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z179,Z3493,(R Z7041 u82 82),Z179⟩,⟨Z1069,Z4836,Z7739,Z1069⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5536 u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2549 49),(R Z6360 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3703,(R Z7191 u82 82),(R Z402 u88 88)⟩,⟨Z1202,(R (R Z4968 u76 76) u90 90),Z1202,Z1202⟩,⟨Z2019,(R Z5819 u112 112),Z2019,Z2019⟩,⟨(R Z2881 u52 52),Z6556,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4038 u120 120),Z7305,(R u79 Z657 79)⟩,⟨Z1401,(R Z5088 u90 90),Z1401,Z1401⟩,⟨Z2169,Z6030,Z2169,Z2169⟩,⟨Z3101,(R Z6754 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z763 15),(R Z4658 u112 112),(R Z7524 u88 88),(R u15 Z763 15)⟩,⟨Z1516,Z5267,Z1516,Z1516⟩,⟨Z2345,(R Z6190 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R Z6906 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3266 63),Z6944,(R u65 Z26 65)⟩,⟨Z926,(R (R Z4737 u76 76) u90 90),(R Z7566 u88 88),Z926⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5419 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2382 102),(R Z6230 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩⟩,⟨⟨Z258,Z3553,(R Z7087 u88 88),Z258⟩,⟨(R u22 Z1091 22),(R Z4894 u112 112),Z7832,(R u22 Z1091 22)⟩,⟨(R u102 Z1906 102),(R (R Z5585 u90 90) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2636 113),Z6406,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z471,Z3769,(R Z7218 u82 82),Z471⟩,⟨Z1294,(R (R Z4999 u76 76) u120 120),Z1294,Z1294⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5849 u112 112),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z2965,Z6622,Z2965,Z2965⟩⟩,⟨⟨Z705,Z4138,(R Z7400 u88 88),Z705⟩,⟨(R Z1442 u90 90),Z5165,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2235,Z6088,Z2235,Z2235⟩,⟨Z3175,(R Z6794 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,Z6975,(R u65 Z62 65)⟩,⟨Z967,Z4767,Z7651,Z967⟩,⟨Z1655,Z5462,Z1655,Z1655⟩,⟨(R u44 Z2465 44),Z6270,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨Z323,Z3596,Z7118,Z323⟩,⟨Z1154,(R (R Z4917 u76 76) u112 112),Z1154,Z1154⟩,⟨(R u102 Z1963 102),Z5656,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2732 113),Z6458,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z512,Z3854,(R Z7244 u82 82),Z512⟩,⟨Z1341,(R Z5037 u76 76),Z1341,Z1341⟩,⟨Z2130,Z5883,Z2130,Z2130⟩,⟨Z3005,Z6699,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z727 15),(R Z4374 u90 90),Z7451,(R u15 Z727 15)⟩,⟨Z1480,(R Z5191 u120 120),Z1480,Z1480⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6123,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3208,Z6828,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3420,Z7014,(R u65 Z129 65)⟩,⟨Z1004,Z4812,Z7696,Z1004⟩,⟨(R Z1762 u100 100),(R Z5510 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),Z6320,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z377,Z3666,Z7172,Z377⟩,⟨Z1190,(R (R Z4952 u76 76) u90 90),Z1190,Z1190⟩,⟨Z1980,Z5737,Z1980,Z1980⟩,⟨(R u63 Z2814 63),Z6526,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u44 Z585 44),Z3885,(R Z7270 u82 82),(R u44 Z585 44)⟩,⟨Z1388,(R (R Z5053 u76 76) u112 112),Z1388,Z1388⟩,⟨(R u44 Z2147 44),Z5991,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3050 127),(R Z6734 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4502 u120 120),(R Z7503 u88 88),(R u79 Z750 79)⟩,⟨Z1503,Z5239,Z1503,Z1503⟩,⟨Z2319,Z6168,Z2319,Z2319⟩,⟨Z3224,(R Z6884 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3500,(R Z7045 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1074 u86 86),(R Z4855 u112 112),Z7758,(R Z1074 u86 86)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5541 u90 90),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6366 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z406,Z3735,(R Z7198 u82 82),Z406⟩,⟨Z1259,(R (R Z4974 u76 76) u90 90),Z1259,Z1259⟩,⟨Z2027,(R Z5828 u112 112),Z2027,Z2027⟩,⟨(R Z2885 u52 52),Z6566,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z669,(R Z4062 u76 76),(R Z7310 u88 88),Z669⟩,⟨Z1405,(R Z5103 u90 90),Z1405,Z1405⟩,⟨Z2179,Z6044,Z2179,Z2179⟩,⟨(R u116 Z3112 116),(R Z6758 u82 82),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z767 15),Z4691,(R Z7530 u88 88),(R u15 Z767 15)⟩,⟨(R u22 Z1520 22),Z5293,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2351,(R Z6195 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z6910 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3255 127),(R Z6918 u88 88),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4710 u112 112) u120 120),(R Z7539 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5298,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2360,(R Z6202 u82 82),Z2360,Z2360⟩⟩,⟨⟨(R u1 Z213 1),Z3510,(R Z7052 u82 82),(R u1 Z213 1)⟩,⟨(R u22 Z1080 22),Z4878,Z7775,(R u22 Z1080 22)⟩,⟨Z1871,(R Z5567 u90 90),Z1871,Z1871⟩,⟨Z2594,(R Z6378 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z434 65),Z3747,(R (R Z7205 u82 82) u88 88),(R u65 Z434 65)⟩,⟨Z1280,(R Z4980 u76 76),Z1280,Z1280⟩,⟨(R u36 Z2036 36),(R Z5836 u120 120),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2932 49),Z6576,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z689,(R Z4095 u76 76),(R Z7319 u88 88),Z689⟩,⟨Z1410,(R Z5114 u90 90),Z1410,Z1410⟩,⟨(R Z2184 u108 108),Z6054,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3128 63),Z6767,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3273 63),(R Z6950 u88 88),Z35⟩,⟨Z941,(R (R Z4747 u76 76) u112 112),Z7588,Z941⟩,⟨Z1623,(R (R Z5428 u90 90) u120 120),Z1623,Z1623⟩,⟨Z2393,Z6242,Z2393,Z2393⟩⟩,⟨⟨(R u102 Z277 102),Z3572,(R Z7094 u88 88),(R u102 Z277 102)⟩,⟨(R u22 Z1096 22),(R Z4901 u120 120),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u102 Z1951 102),(R Z5604 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6420,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨Z482,Z3826,(R Z7227 u82 82),Z482⟩,⟨Z1299,(R Z5007 u76 76),Z1299,Z1299⟩,⟨Z2107,Z5856,Z2107,Z2107⟩,⟨Z2986,Z6640,Z2986,Z2986⟩⟩,⟨⟨Z714,(R Z4174 u112 112),(R Z7409 u88 88),Z714⟩,⟨Z1447,Z5173,Z1447,Z1447⟩,⟨Z2241,(R Z6102 u82 82),Z2241,Z2241⟩,⟨Z3188,(R Z6802 u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,Z6988,(R u65 Z70 65)⟩,⟨Z973,Z4777,Z7665,Z973⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5490 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),Z6292,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3617,Z7133,(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),(R (R Z4923 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z1968 102),(R Z5698 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2744 113),Z6490,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3868,(R Z7255 u82 82),(R u15 Z531 15)⟩,⟨Z1363,(R Z5042 u76 76),Z1363,Z1363⟩,⟨Z2136,(R Z5963 u82 82),Z2136,Z2136⟩,⟨(R Z3015 u90 90),Z6716,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4418 u90 90),Z7488,(R u15 Z734 15)⟩,⟨Z1491,(R Z5218 u112 112),Z1491,Z1491⟩,⟨(R u44 Z2258 44),Z6132,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3213,Z6838,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3458,Z7025,(R u36 Z156 36)⟩,⟨Z1023,(R Z4820 u90 90),Z7712,Z1023⟩,⟨Z1809,(R (R Z5518 u90 90) u120 120),Z1809,Z1809⟩,⟨(R u113 Z2537 113),Z6348,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z386,Z3686,(R Z7178 u82 82),Z386⟩,⟨(R u22 Z1195 22),(R Z4959 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2003,Z5746,Z2003,Z2003⟩,⟨(R u127 Z2849 127),Z6535,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z3994 u90 90),(R Z7277 u82 82),(R u15 Z630 15)⟩,⟨Z1394,Z5062,Z1394,Z1394⟩,⟨(R u44 Z2152 44),Z6002,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3062 127),Z6747,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4542 u120 120),(R Z7512 u88 88),(R u79 Z755 79)⟩,⟨(R u22 Z1508 22),(R Z5254 u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2338,(R (R Z6178 u82 82) u88 88),Z2338,Z2338⟩,⟨Z3229,Z6894,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3259 127),(R Z6932 u88 88),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4719 u112 112),(R Z7550 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5303 u112 112),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2369 u38 38),(R Z6208 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3531,Z7070,(R u65 Z227 65)⟩,⟨(R u22 Z1084 22),Z4883,Z7792,(R u22 Z1084 22)⟩,⟨(R Z1893 u38 38),(R (R Z5573 u90 90) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6394 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R (R Z7209 u82 82) u88 88),(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),(R (R Z4987 u76 76) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2040,Z5842,Z2040,Z2040⟩,⟨(R u113 Z2947 113),Z6588,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z694,(R (R Z4106 u76 76) u112 112),Z7351,Z694⟩,⟨Z1414,Z5127,Z1414,Z1414⟩,⟨(R Z2188 u108 108),Z6062,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3153 127),Z6777,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3297 127),(R Z6955 u88 88),(R u1 Z39 1)⟩,⟨Z951,Z4751,Z7617,Z951⟩,⟨Z1630,(R Z5440 u120 120),Z1630,Z1630⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6250,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3579,Z7098,(R u102 Z288 102)⟩,⟨(R u22 Z1102 22),(R (R Z4907 u76 76) u90 90),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u102 Z1956 102),(R Z5634 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2700,Z6444,Z2700,Z2700⟩⟩,⟨⟨Z492,Z3830,(R Z7234 u82 82),Z492⟩,⟨Z1303,(R Z5011 u76 76),Z1303,Z1303⟩,⟨Z2113,(R (R Z5863 u112 112) u120 120),Z2113,Z2113⟩,⟨Z2990,Z6666,Z2990,Z2990⟩⟩,⟨⟨Z718,(R Z4198 u90 90),Z7432,Z718⟩,⟨Z1467,Z5177,Z1467,Z1467⟩,⟨(R u44 Z2246 44),Z6110,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3196,Z6808,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,Z7001,(R u65 Z115 65)⟩,⟨Z981,(R Z4799 u90 90),Z7672,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5499 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),Z6300,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3632,Z7143,(R u79 Z346 79)⟩,⟨Z1181,(R Z4930 u76 76),Z1181,Z1181⟩,⟨(R u102 Z1972 102),(R Z5729 u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u22 Z2762 22),Z6496,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z556 79),Z3876,(R Z7259 u82 82),(R u79 Z556 79)⟩,⟨Z1369,(R Z5046 u76 76),Z1369,Z1369⟩,⟨(R u44 Z2140 44),(R Z5974 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3024 63),Z6723,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4454 u112 112),(R Z7492 u88 88),(R u79 Z743 79)⟩,⟨Z1495,(R Z5224 u90 90),Z1495,Z1495⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6144,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3217,Z6847,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3465,(R Z7038 u82 82),(R u36 Z161 36)⟩,⟨Z1063,Z4827,Z7729,Z1063⟩,⟨(R Z1815 u100 100),(R (R Z5528 u90 90) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2546 49),(R Z6356 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z397,Z3697,(R Z7186 u82 82),Z397⟩,⟨Z1199,(R Z4964 u76 76),Z1199,Z1199⟩,⟨Z2013,(R Z5750 u120 120),Z2013,Z2013⟩,⟨Z2869,Z6546,Z2869,Z2869⟩⟩,⟨⟨(R u79 Z647 79),Z4018,(R Z7292 u82 82),(R u79 Z647 79)⟩,⟨Z1398,(R Z5069 u112 112),Z1398,Z1398⟩,⟨Z2156,Z6023,Z2156,Z2156⟩,⟨(R u44 Z3087 44),(R Z6751 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4636 u112 112),(R Z7520 u88 88),(R u15 Z760 15)⟩,⟨Z1512,(R Z5264 u112 112),Z1512,Z1512⟩,⟨Z2342,(R Z6186 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z6902 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3263 127),Z6937,(R u65 Z22 65)⟩,⟨Z917,(R Z4733 u76 76),(R Z7556 u88 88),Z917⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5309 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2379 102),(R Z6220 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3540,(R Z7084 u88 88),(R u65 Z239 65)⟩,⟨(R u22 Z1088 22),Z4888,Z7817,(R u22 Z1088 22)⟩,⟨(R u102 Z1900 102),(R (R (R Z5581 u90 90) u112 112) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2633 113),(R Z6400 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,(R Z7215 u82 82),(R u65 Z452 65)⟩,⟨Z1291,(R Z4991 u76 76),Z1291,Z1291⟩,⟨Z2050,Z5846,Z2050,Z2050⟩,⟨(R u113 Z2956 113),Z6600,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z702,(R Z4116 u76 76),Z7381,Z702⟩,⟨Z1429,(R Z5144 u112 112),Z1429,Z1429⟩,⟨(R u44 Z2197 44),Z6076,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3164 127),Z6786,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,Z6969,(R u1 Z43 1)⟩,⟨Z964,Z4763,Z7641,Z964⟩,⟨Z1648,Z5457,Z1648,Z1648⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6260,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3593,Z7109,(R u15 Z308 15)⟩,⟨Z1150,(R Z4914 u76 76),Z1150,Z1150⟩,⟨(R u102 Z1960 102),(R Z5643 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2719 49),Z6454,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3847,(R Z7239 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1307,(R (R Z5033 u76 76) u120 120),Z1307,Z1307⟩,⟨Z2122,(R (R Z5869 u112 112) u120 120),Z2122,Z2122⟩,⟨Z2997,Z6672,Z2997,Z2997⟩⟩,⟨⟨Z722,(R Z4238 u112 112),Z7440,Z722⟩,⟨Z1471,Z5186,Z1471,Z1471⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6118,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3201,Z6822,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,Z7007,(R u65 Z126 65)⟩,⟨Z991,(R Z4809 u112 112),Z7688,Z991⟩,⟨(R u102 Z1755 102),(R Z5506 u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2529 113),Z6310,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z369,Z3661,Z7157,Z369⟩,⟨(R u22 Z1186 22),(R (R Z4934 u76 76) u120 120),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u102 Z1976 102),(R Z5734 u112 112),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2796 102),Z6510,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u44 Z580 44),Z3880,(R Z7265 u82 82),(R u44 Z580 44)⟩,⟨Z1376,(R Z5050 u76 76),Z1376,Z1376⟩,⟨Z2144,Z5984,Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z6730,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4486,(R Z7500 u88 88),(R u79 Z747 79)⟩,⟨Z1500,(R (R Z5232 u90 90) u120 120),Z1500,Z1500⟩,⟨Z2303,Z6164,Z2303,Z2303⟩,⟨Z3221,Z6867,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3495,(R Z7042 u82 82),(R Z188 u76 76)⟩,⟨(R Z1070 u86 86),Z4842,Z7740,(R Z1070 u86 86)⟩,⟨(R u36 Z1822 36),(R (R Z5538 u90 90) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2550 49),(R Z6362 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3704,(R Z7192 u82 82),(R Z403 u88 88)⟩,⟨Z1207,(R (R Z4971 u76 76) u90 90),Z1207,Z1207⟩,⟨Z2022,(R Z5820 u120 120),Z2022,Z2022⟩,⟨(R Z2882 u52 52),Z6562,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u79 Z658 79),Z4042,(R Z7307 u88 88),(R u79 Z658 79)⟩,⟨Z1402,Z5095,Z1402,Z1402⟩,⟨Z2170,(R Z6034 u82 82),Z2170,Z2170⟩,⟨(R u116 Z3106 116),(R Z6755 u82 82),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4678 u112 112),(R Z7525 u88 88),(R u15 Z764 15)⟩,⟨(R u22 Z1517 22),(R Z5288 u112 112),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2347,(R Z6191 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z6907 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3267 63),(R Z6946 u88 88),(R u65 Z28 65)⟩,⟨Z934,(R Z4738 u76 76),Z7567,Z934⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5420 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2383 102),(R Z6231 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩⟩,⟨⟨(R u22 Z259 22),Z3555,(R Z7088 u88 88),(R u22 Z259 22)⟩,⟨(R u22 Z1092 22),Z4897,Z7839,(R u22 Z1092 22)⟩,⟨(R u102 Z1907 102),Z5591,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u116 Z2682 116),Z6408,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z472,Z3771,(R Z7220 u82 82),Z472⟩,⟨Z1295,(R Z5000 u76 76),Z1295,Z1295⟩,⟨Z2083,(R Z5850 u120 120),Z2083,Z2083⟩,⟨Z2977,Z6624,Z2977,Z2977⟩⟩,⟨⟨Z708,Z4142,(R Z7401 u88 88),Z708⟩,⟨(R (R Z1443 u76 76) u90 90),Z5167,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2236 u108 108),Z6094,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,(R Z6795 u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z6980,(R u65 Z63 65)⟩,⟨Z969,Z4769,Z7653,Z969⟩,⟨(R Z1656 u88 88),Z5463,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2478,Z6278,Z2478,Z2478⟩⟩,⟨⟨(R u79 Z328 79),Z3613,Z7121,(R u79 Z328 79)⟩,⟨Z1167,(R (R Z4918 u76 76) u120 120),Z1167,Z1167⟩,⟨(R u102 Z1964 102),(R Z5659 u112 112),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u113 Z2733 113),Z6460,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3858,(R Z7246 u82 82),(R u15 Z518 15)⟩,⟨Z1343,(R (R Z5038 u76 76) u112 112),Z1343,Z1343⟩,⟨Z2131,Z5955,Z2131,Z2131⟩,⟨Z3008,Z6711,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z728 15),(R Z4378 u90 90),Z7454,(R u15 Z728 15)⟩,⟨Z1481,(R Z5208 u90 90),Z1481,Z1481⟩,⟨(R u44 Z2254 44),Z6124,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3209,Z6829,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,Z7016,(R u65 Z130 65)⟩,⟨(R u116 Z1005 116),(R Z4813 u90 90),Z7698,(R u116 Z1005 116)⟩,⟨Z1765,(R Z5513 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z6328,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z378,Z3668,(R Z7173 u82 82),Z378⟩,⟨Z1191,(R Z4953 u76 76),Z1191,Z1191⟩,⟨Z1981,(R Z5739 u112 112),Z1981,Z1981⟩,⟨(R u63 Z2815 63),Z6528,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z586,Z3886,(R Z7271 u82 82),Z586⟩,⟨Z1389,(R (R Z5054 u76 76) u120 120),Z1389,Z1389⟩,⟨(R u44 Z2148 44),Z5992,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3051 127),Z6735,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4506,(R Z7505 u88 88),(R u79 Z751 79)⟩,⟨Z1504,Z5240,Z1504,Z1504⟩,⟨Z2327,(R Z6170 u82 82),Z2327,Z2327⟩,⟨Z3225,(R Z6887 u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3501,(R Z7046 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z1075,(R Z4856 u120 120),Z7765,Z1075⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5559 u90 90),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6368 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,(R Z7200 u82 82),(R u1 Z414 1)⟩,⟨Z1260,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1260,Z1260⟩,⟨Z2028,Z5831,Z2028,Z2028⟩,⟨Z2912,Z6567,Z2912,Z2912⟩⟩,⟨⟨Z671,(R (R Z4066 u76 76) u90 90),(R Z7311 u88 88),Z671⟩,⟨Z1406,(R Z5104 u90 90),Z1406,Z1406⟩,⟨Z2180,(R Z6046 u88 88),Z2180,Z2180⟩,⟨(R u116 Z3115 116),(R Z6760 u82 82),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4694 u112 112),(R Z7532 u88 88),(R u15 Z768 15)⟩,⟨Z1529,(R Z5294 u112 112),Z1529,Z1529⟩,⟨Z2352,(R Z6196 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R Z6911 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37947 ok37947)
