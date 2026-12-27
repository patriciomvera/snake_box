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
private def s27264 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 990895278289027120) (lf 90117)) (node (lf 30239321546759) (lf 1134999473395925016) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663171) (lf 1004396184787566604) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 7674674271766769500168) (lf 1958119) (lf 1958119))) (node (node (lf 92368641532036) (lf 3416479) (lf 9003074068540780544074) (lf 92368641532036)) (node (lf 7315169293) (lf 1134992876326256668) (lf 7315169293) (lf 7315169293)) (node (lf 44535523139655) (lf 122608834625572) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 8707745985290935238668) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 1116988376039227438) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 7600923345159537033262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 134148203995184) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315707) (lf 9002947938064399990804) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 6715371526736136437776) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393259) (lf 9150548936441364922432) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057749) (lf 1062972121162809418) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105597) (lf 945866977925742628) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1335435) (lf 3342667) (lf 1098992666072973360) (lf 1335435)) (node (lf 8486322024707295297670) (lf 117653515960344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 1062972117002059788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 6789068428839538032652) (lf 1925227) (lf 1925227))) (node (node (lf 10537246859) (lf 89619861766160) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971407) (lf 981870487116922908) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465169) (lf 122606686961702) (lf 5436465169) (lf 5436465169)) (node (lf 112434528969722038816768052) (lf 747678904554389524) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117108525670547) (lf 963872585778118714) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418983) (lf 1116992771199516724) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839151127) (lf 882810542673657912) (lf 5839151127) (lf 5839151127)) (node (lf 114852675792886373586534460) (lf 828755793682972708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 79171280076816) (lf 270363) (lf 270363)) (node (lf 8389107771) (lf 981901273442500692) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 1098999263142862940) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 936839987327270950) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 8707755016679445807160) (lf 13221568645)) (node (lf 12416524425) (lf 105559559241752) (lf 12416524425) (lf 12416524425)) (node (lf 12175328519691862294538) (lf 860290892853379092) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389501035) (lf 990868890009763852) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892706439) (lf 10939170840) (lf 13892706439) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 7896026211044618059816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211795902611) (lf 105014769352746) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 7305658332095684329492) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 981901277938794580) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 117654187327540) (lf 66524279136297) (lf 66524279136297)) (node (lf 712729) (lf 1004418178241675324) (lf 712729) (lf 712729)) (node (lf 9445872510601273245884) (lf 129749620228132) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564827) (lf 954842292282884112) (lf 1564827) (lf 1564827)) (node (lf 105565801365660) (lf 630578720997998600) (lf 105565801365660) (lf 105565801365660)) (node (lf 942183) (lf 765686706262540296) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 1062942977795948586) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 9003002003250161090620) (lf 13355901063)) (node (lf 3288686605) (lf 1117012562409111576) (lf 3288686605) (lf 3288686605)) (node (lf 14832771269) (lf 122606686879780) (lf 14832771269) (lf 14832771269)) (node (lf 16040943823) (lf 891789696731316236) (lf 16040943823) (lf 16040943823))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661834773) (lf 963862685677174824) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995624981) (lf 105015306240048) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130805) (lf 7231925398996240449556) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698111123) (lf 783705503086870544) (lf 14698111123) (lf 14698111123)) (node (lf 105565532897448) (lf 864793389479493690) (lf 105565532897448) (lf 105565532897448)) (node (lf 67626206978123) (lf 1098986074036666436) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056383) (lf 909830483788398628) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 954848888546885656) (lf 6509830161) (lf 6509830161)) (node (lf 96716463925156082222497824) (lf 891817738707189768) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8929278100447367282850) (lf 8117315064743311228936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 936846584397054000) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 936856480001851440) (lf 155659)) (node (lf 88859811120685952419553314) (lf 864786790262095896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15369674949) (lf 860288693293219852) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 7231970428395444469768) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973654683660) (lf 9297996768450533867548) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 100949364644900102929432590) (lf 114355585286180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 8117459182130410602508) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 105564055535668) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 8043735274921919152174) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 860290894866645042) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298289549712696230074) (lf 765703198936973348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682645) (lf 756683908678221840) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227824150620029082) (lf 1135012667535917120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 1004418179583852624) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105537) (lf 945870276460675108) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1089541) (lf 3211601) (lf 1099008059235991600) (lf 1089541)) (node (lf 22542605918217) (lf 138546787024920) (lf 22542605918217) (lf 22542605918217)) (node (lf 663623) (lf 105013292859412) (lf 663623) (lf 663623)) (node (lf 7181262891) (lf 9002677717688710758412) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 927831143100301328) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664227982) (lf 783718697629237288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712335) (lf 860290894061338662) (lf 1712335) (lf 1712335)) (node (lf 136905641320661) (lf 828743699055018004) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 116558232961156) (lf 1135009371618508858) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 954868679756480564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1004411580903374904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067049149) (lf 936842186350477348) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221199) (lf 7822257235954015617040) (lf 221199) (lf 221199)) (node (lf 68723839311925) (lf 1135023662652194900) (lf 68723839311925) (lf 68723839311925)) (node (lf 778331) (lf 630578717038575624) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 7674674288259443916838) (lf 3277077) (lf 3277077)))) (node (node (node (lf 882786900221427845) (lf 3375457) (lf 8117504242315940200504) (lf 882786900221427845)) (node (lf 3959775243) (lf 113256140750872) (lf 3959775243) (lf 3959775243)) (node (lf 15772377291) (lf 891817739512496148) (lf 15772377291) (lf 15772377291)) (node (lf 1941739) (lf 765688905688498188) (lf 1941739) (lf 1941739))) (node (node (lf 44531361882121) (lf 113260637044760) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 7822284270745919422504) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056162730178) (lf 1004403883382341674) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 6567806583544469602324) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677893641) (lf 1117010366271782998) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023605) (lf 138546787385396) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510256153) (lf 1099000917242314812) (lf 6510256153) (lf 6510256153)) (node (lf 1007711) (lf 882803388063301668) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 9150548910053085855760) (lf 1826967) (lf 1826967)) (node (lf 138551150198940) (lf 105012487553032) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 846751500763168776) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 6936804527508742930474) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 9002956971651933814852) (lf 22541666230281)) (node (lf 7315218469) (lf 1135043453861691416) (lf 7315218469) (lf 7315218469)) (node (lf 14832771213) (lf 14965669924) (lf 14832771213) (lf 14832771213)) (node (lf 16040714415) (lf 1098955282677366796) (lf 16040714415) (lf 16040714415))) (node (node (lf 936836693155233928) (lf 981874339434151964) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987412501) (lf 1116985074618466344) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852499029) (lf 107764957872176) (lf 7852499029) (lf 7852499029)) (node (lf 16712114361) (lf 7305739396888977145876) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286173) (lf 864770297587499024) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780456) (lf 954865382027067450) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956933029675210) (lf 936857586962661446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 1098981670956531748) (lf 1958111) (lf 1958111))) (node (node (lf 12953329809) (lf 1116978477548142616) (lf 12953329809) (lf 12953329809)) (node (lf 141300197728441) (lf 1004417075240370184) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 8707628889501600137224) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 846777889042399280) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 945864778902454320) (lf 1138821)) (node (lf 96218610196615) (lf 981880382318559256) (lf 96218610196615) (lf 96218610196615)) (node (lf 5839118407) (lf 882810539720867852) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 9298023790048298139676) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 120959097602084) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 8707773006888699510796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 864791194952532022) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 981880382721572910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 1004411580500721714) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329366109) (lf 846767993437601828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572181645) (lf 7084333429808762830864) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026805) (lf 963883576398102606) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766869) (lf 990907379560972370) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293443) (lf 1062964968028782628) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 9002857882564526833714) (lf 4630585349)) (node (lf 31339370061861) (lf 100062001020952) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436383241) (lf 860280997248581652) (lf 5436383241) (lf 5436383241)) (node (lf 15906726059) (lf 801717702841630732) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 89619862126608) (lf 5301985295) (lf 5301985295)) (node (lf 35737416622121) (lf 9150368779262130241576) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 1004411579695415334) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 909808493555646484) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3691192343) (lf 105564055797824) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558581) (lf 1135012667535654964) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1098979471933562936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527069) (lf 101158828245028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614215221262) (lf 7896071233846752313360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4094074909) (lf 9298140915524447191126) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 6936606350433440595976) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 8707709970787567370278) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 7674728343549600366652) (lf 4765048839)) (node (lf 129205167022219) (lf 116554675683352) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027415749) (lf 1004418175557320724) (lf 14027415749) (lf 14027415749)) (node (lf 2072813) (lf 7305676342096147333132) (lf 2072813) (lf 2072813))) (node (node (lf 82209907429036952849072140) (lf 117660831105048) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089971177395601554) (lf 9298023796645367906344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206034056095482002) (lf 1004411579963850794) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 828743699055116308) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 1135026963804553306) (lf 3959660571) (lf 3959660571)) (node (lf 35737953443865) (lf 864791190456238134) (lf 35737953443865) (lf 35737953443865)) (node (lf 991329) (lf 1004413780731969604) (lf 991329) (lf 991329)) (node (lf 2105595) (lf 1098976173398310948) (lf 2105595) (lf 2105595))) (node (node (lf 2214830105) (lf 1116971880478933008) (lf 2214830105) (lf 2214830105)) (node (lf 516151) (lf 1004393985495842824) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 990866690986508296) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 7674692304856976687146) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 9002920943954426413126) (lf 79790579942186610048679940)) (node (lf 4094042149) (lf 7895963154052764991516) (lf 4094042149) (lf 4094042149)) (node (lf 15906414733) (lf 122607894986788) (lf 15906414733) (lf 15906414733)) (node (lf 1941713) (lf 7674674273965792755724) (lf 1941713) (lf 1941713))) (node (node (lf 5570207763) (lf 864783498371137576) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 864786790262145070) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 114362027737136) (lf 7852433429) (lf 7852433429)) (node (lf 8389615707) (lf 9002857866071852417044) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 981863889643962384) (lf 51131384569877) (lf 51131384569877)) (node (lf 94902964506261946789871642) (lf 927847082797678656) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956382669815962) (lf 1004423676470984774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 1098986069003108388) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 819747494782369816) (lf 417827) (lf 417827)) (node (lf 1153027620231151776) (lf 1062972116733624328) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2007269) (lf 882780298319101960) (lf 2007269) (lf 2007269)) (node (lf 3506487) (lf 936849882931986480) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1062960569982206000) (lf 1204359)) (node (lf 6715398561535624495238) (lf 100059182432280) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575865442498) (lf 945860934504169484) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2040037) (lf 8707754990291166740488) (lf 2040037) (lf 2040037))) (node (node (lf 1946296333) (lf 89619861536784) (lf 1946296333) (lf 1946296333)) (node (lf 91277957943850287122137102) (lf 954848889352650780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 134153237332004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 9002947933666353479692) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371656237074) (lf 1135007172595253302) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135802102669491) (lf 864791188308672564) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653250196) (lf 1062972119552196658) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658419772) (lf 990883183660941348) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939732) (lf 819734300642934800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124085) (lf 1135020364117311566) (lf 4094124085) (lf 4094124085)) (node (lf 139103053766813) (lf 1098993765584724050) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 828753594659766310) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 8117414170323392626744) (lf 4630683653)) (node (lf 10920724719606218145828) (lf 1116994970222805016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 58829979639883) (lf 1004400583371014164) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 891789696731217932) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 89620666875928) (lf 13892722831) (lf 13892722831)) (node (lf 3288670225) (lf 927833887449972776) (lf 3288670225) (lf 3288670225)) (node (lf 102158438002440724053245970) (lf 1062954526560845862) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863572) (lf 1062930883167944724) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5838921751) (lf 963883580894396494) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 963886874261880884) (lf 35737953558569) (lf 35737953558569)) (node (lf 794711) (lf 1004411581171810364) (lf 794711) (lf 794711)) (node (lf 9445872513900345131228) (lf 111055640854564) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564833) (lf 9150512881256066826256) (lf 1564833) (lf 1564833)) (node (lf 106115557187741) (lf 1135026961187078234) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 6567707497755597504520) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 846770192460939306) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 8707773033276978577468) (lf 13355786375)) (node (lf 1053944578863022218) (lf 117654187327512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13624713357) (lf 1098983322371915796) (lf 13624713357) (lf 13624713357)) (node (lf 1958123) (lf 801717702841729036) (lf 1958123) (lf 1958123))) (node (node (lf 88520417976457) (lf 136352529055768) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579237) (lf 954855486422417448) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433491) (lf 1062954526829281322) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 990873288056373268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 138546787385411) (lf 10537361547) (lf 10537361547)) (node (lf 106115288719529) (lf 963870382258569270) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691900407449786155032) (lf 1004423676336767044) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2105535) (lf 1062950674377408548) (lf 2105535) (lf 2105535))) (node (node (lf 2214797329) (lf 783712100156669976) (lf 2214797329) (lf 2214797329)) (node (lf 1564855) (lf 1004406080123928584) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 6789149491433807593480) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 8707800044979138199594) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79174032212100) (lf 3187075) (lf 8707854103567829532742) (lf 79174032212100)) (node (lf 7315365937) (lf 864776894657495068) (lf 7315365937) (lf 7315365937)) (node (lf 1062963874826322060) (lf 107758515421220) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7852679251) (lf 7305757406889440149516) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 1116985077504344104) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299813) (lf 1135002771930906670) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 122610311200816) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 8707754996888236507156) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 6198808649475800924176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648939) (lf 954868680561950784) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 1099000917913403462) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 990900775847247908) (lf 8658034785) (lf 8658034785))) (node (node (lf 3557105701) (lf 954855485616750616) (lf 3557105701) (lf 3557105701)) (node (lf 614467) (lf 860268902083624972) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1062924286098276360) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 1098979471933243440) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 1062952873400696880) (lf 155653)) (node (lf 56628540153895) (lf 95661001654296) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728707) (lf 105012756086796) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 8117396129536604045320) (lf 2023655) (lf 2023655))) (node (node (lf 1138699) (lf 3441021) (lf 8707809073069113884752) (lf 1138699)) (node (lf 7315365901) (lf 9150404801462079504412) (lf 7315365901) (lf 7315365901)) (node (lf 61028331806795) (lf 111063492804644) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443662547) (lf 7453376395475658784780) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 1116999921649516590) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 864786792409727022) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 134155384815664) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250203) (lf 9002956945263654748180) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186381) (lf 7084306408210998558736) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260044443) (lf 981890278326222912) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767837) (lf 1098989367538212938) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050817) (lf 990902974870536228) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1062964968028782640) (lf 1335443)) (node (lf 1384489) (lf 119852807651352) (lf 1384489) (lf 1384489)) (node (lf 5436399685) (lf 1098983321835044876) (lf 5436399685) (lf 5436399685)) (node (lf 7315742795) (lf 7305577262904345001996) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720901) (lf 819744752043212816) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 9298140883638609985564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 860285396503117862) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676543674628493180980) (lf 765693303332306964) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117108525670533) (lf 981886984287633466) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 864793387331960884) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667591) (lf 882806688410271800) (lf 7986667591) (lf 7986667591)) (node (lf 139105067245805) (lf 846770192460890148) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 1134986279256490000) (lf 270359) (lf 270359)) (node (lf 68723570860061) (lf 9150566961834990714964) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 1099008059235991647) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3457297) (lf 990883183661023270) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 9002902921859335503928) (lf 10000375941)) (node (lf 101166412513416) (lf 1116998268757737496) (lf 101166412513416) (lf 101166412513416)) (node (lf 14698537163) (lf 1004406080929234964) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 1062926485121433612) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892968591) (lf 100066497314840) (lf 13892968591) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 819747497601056808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361361107) (lf 860285396771553322) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 7674593213570546450452) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 116559172075604) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 119853210615860) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120885273) (lf 1062954528037240892) (lf 8120885273) (lf 8120885273)) (node (lf 1056891) (lf 134148203610148) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 9150539902853831098384) (lf 1826971) (lf 1826971)) (node (lf 138551351550138) (lf 860268901815189512) (lf 138551351550138) (lf 138551351550138)) (node (lf 942187) (lf 74770012209160) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 1098971775351783466) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 7674737355146901635140) (lf 13356032135)) (node (lf 7315267627) (lf 1135026961187029016) (lf 7315267627) (lf 7315267627)) (node (lf 15906513093) (lf 105014769303588) (lf 15906513093) (lf 15906513093)) (node (lf 16040943791) (lf 936825693676109836) (lf 16040943791) (lf 16040943791))) (node (node (lf 7674566190327676371080) (lf 864780749122306076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325524299827) (lf 9150548923247225389096) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 122607492284464) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554745) (lf 7305712375291212873748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627467) (lf 79168327057424) (lf 12550627467) (lf 12550627467)) (node (lf 1116998273120780456) (lf 9298023806540972556346) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 51133398212635) (lf 1098986069003329604) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023663) (lf 936852081955274788) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 963856087935844376) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 891787499385962504) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 765686706665242632) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 990889780730806320) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 1062957271447273520) (lf 286739)) (node (lf 88859811084653856798556166) (lf 927837185984806936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295801989) (lf 1004403881369075724) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 7305757404690416893960) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 7822284264148849655836) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 122609505796132) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 8707754992490189996044) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004465171) (lf 10939531316) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 954858784957300782) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206549) (lf 1004406082942500914) (lf 134705007206549) (lf 134705007206549)) (node (lf 2072701) (lf 91262686642212) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 9150341744470226436112) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150619963546) (lf 8043735292514105196622) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839366271999406669852) (lf 1004423677142073424) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3162371) (lf 990906273405468708) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3260753) (lf 6936804531906789441586) (lf 872488965)) (node (lf 31339370061863) (lf 864791188308672536) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436399625) (lf 122605478903828) (lf 5436399625) (lf 5436399625)) (node (lf 16040960235) (lf 747674506507878412) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 954852740864573456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719401) (lf 7084333443002902364200) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 882810541465698342) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 846758097832935444) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954848892909928580) (lf 927847087293972544) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 963875879145439284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 1004418177973239864) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719085) (lf 1062942977795899428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778267) (lf 9150422809263519252496) (lf 778267) (lf 778267)) (node (lf 4362575901) (lf 9298276022413756923988) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 6272523563778688778248) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 7231970444888118886438) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3408225) (lf 8707800052675719594040) (lf 1105927)) (node (lf 7181131819) (lf 1117005965339246616) (lf 7181131819) (lf 7181131819)) (node (lf 14698504331) (lf 1004411578487455764) (lf 14698504331) (lf 14698504331)) (node (lf 16980484331) (lf 6789167508031340363788) (lf 16980484331) (lf 16980484331))) (node (node (lf 44533509398541) (lf 116559171977240) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213598867) (lf 7896071247040891846696) (lf 133603213598867) (lf 133603213598867)) (node (lf 8043744303020015894674) (lf 860290894329774122) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 8707628896098669903892) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410069) (lf 1135024762163740739) (lf 3825410069) (lf 3825410069)) (node (lf 31339638497305) (lf 7822257256844736544822) (lf 31339638497305) (lf 31339638497305)) (node (lf 991317) (lf 891820491177246788) (lf 991317) (lf 991317)) (node (lf 974959) (lf 891810587452260388) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 981863890047156240) (lf 1564815) (lf 1564815)) (node (lf 138551351550108) (lf 74773166325768) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990885) (lf 882780298319003656) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 7674674290458467172394) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1677860873) (lf 3309941) (lf 9003074065242245660740) (lf 1677860873)) (node (lf 4093992973) (lf 6420223628153316507676) (lf 4093992973) (lf 4093992973)) (node (lf 15906513037) (lf 105015306240036) (lf 15906513037) (lf 15906513037)) (node (lf 1958125) (lf 8707664920497642422284) (lf 1958125) (lf 1958125))) (node (node (lf 936836693155217544) (lf 89620667432988) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33538930286629) (lf 1134999473396383784) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241820693) (lf 107758515421232) (lf 6241820693) (lf 6241820693)) (node (lf 17249018041) (lf 7674674278363839266836) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237069837) (lf 927820693310210064) (lf 51129237069837) (lf 51129237069837)) (node (lf 136352328261800) (lf 981886979791339578) (lf 136352328261800) (lf 136352328261800)) (node (lf 8191345281055680184474) (lf 1004417079401119814) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 891820483057057828) (lf 1958079) (lf 1958079))) (node (node (lf 105563922071696) (lf 1134992876326060056) (lf 105563922071696) (lf 105563922071696)) (node (lf 869299194305118368) (lf 945860934235734024) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564517) (lf 801715503818473480) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 882806686598234160) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1062958370958917680) (lf 1204357)) (node (lf 127005338443943) (lf 95663954444312) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 891817738975625228) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040039) (lf 7674728314962298044424) (lf 2040039) (lf 2040039))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 8043708243428550230044) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781650092566125297862) (lf 122610311200804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 7748569336651822268428) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 927841589735833654) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 1116988373153349678) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 1004413779524010034) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329366077) (lf 882796790993436708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730837) (lf 783705506442493968) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362575931) (lf 981897974907617358) (lf 4362575931) (lf 4362575931)) (node (lf 121510733455517) (lf 1062964973599031378) (lf 121510733455517) (lf 121510733455517)) (node (lf 3318163) (lf 1062970465587003428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 9002893911361545863218) (lf 1409392645)) (node (lf 26940786647049) (lf 1116992771199516696) (lf 26940786647049) (lf 26940786647049)) (node (lf 565257) (lf 1004396185324437524) (lf 565257) (lf 565257)) (node (lf 16040943819) (lf 828739301008506892) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 1116982327450206224) (lf 9731956875) (lf 9731956875)) (node (lf 26941189333009) (lf 9297942731852075089960) (lf 26941189333009) (lf 26941189333009)) (node (lf 50033618231379) (lf 936853736994242598) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461525) (lf 936830091722522644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838675991) (lf 1116998271643877440) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813353) (lf 954876376337989684) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272597) (lf 1099000916973879352) (lf 6510272597) (lf 6510272597)) (node (lf 139104664527037) (lf 103358119936036) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319067) (lf 864770299735310352) (lf 1319067) (lf 1319067)) (node (lf 8389107765) (lf 1117010363385905238) (lf 8389107765) (lf 8389107765)) (node (lf 1827023) (lf 8707493781512778776584) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 7674737338654227218470) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 8707746011679214305340) (lf 9597689991)) (node (lf 837765199679471754) (lf 1117009263874179096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027415693) (lf 990896931314827284) (lf 14027415693) (lf 14027415693)) (node (lf 16980484325) (lf 7674611223571009454092) (lf 16980484325) (lf 16980484325))) (node (node (lf 82209907429036952849072136) (lf 10939531288) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089973376418857106) (lf 927833888658145320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 1004413778987139114) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 882786895388868628) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 136350381572192) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023593) (lf 9150449851752004452406) (lf 66524816023593) (lf 66524816023593)) (node (lf 794649) (lf 945863686705791044) (lf 794649) (lf 794649)) (node (lf 2105591) (lf 846777889042399268) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 1134986279256850448) (lf 2214830097) (lf 2214830097)) (node (lf 516143) (lf 105012487651336) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1062924286098178056) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 8117414162626811232298) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92918464454791) (lf 3408249) (lf 8707800060372300988486) (lf 92918464454791)) (node (lf 3288637453) (lf 783712100559470620) (lf 3288637453) (lf 3288637453)) (node (lf 15906611341) (lf 105015977410596) (lf 15906611341) (lf 15906611341)) (node (lf 2105553) (lf 8707691942095406694412) (lf 2105553) (lf 2105553))) (node (node (lf 5570256915) (lf 963862690173468712) (lf 5570256915) (lf 5570256915)) (node (lf 64325255864357) (lf 927837185984856110) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045637) (lf 115461539381296) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 7748515297854340235284) (lf 8389615675) (lf 8389615675))) (node (node (lf 85835946946058649289785356) (lf 79171279847440) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665770) (lf 9150512907644345892928) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 1062972120894373958) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 909835981346619428) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368227) (lf 837761893560287256) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119008) (lf 1098983321566609416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876165) (lf 891787497708060680) (lf 1876165) (lf 1876165)) (node (lf 3522871) (lf 945857082320945200) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 945870276460675120) (lf 1335431)) (node (lf 8486322024707362447522) (lf 105557411659800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963883583311200390) (lf 1004418175020449804) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876137) (lf 8707800026287440527368) (lf 1876137) (lf 1876137))) (node (node (lf 9887580933094851559428) (lf 107212047581200) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943849737030778894) (lf 9150539909450900865052) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092016033906830) (lf 134148203995172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 8707809035685718540300) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840614172431630340) (lf 864793393975787578) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 954863182198259764) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1098983324385181746) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 1062940778772611108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 864770297587728400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 8043744303011894837332) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353237) (lf 1099000918718709842) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 846767993437683750) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 8707709980683172020280) (lf 4630814725)) (node (lf 101716168335497) (lf 927847081589604376) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081278475) (lf 860288693830090772) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 909804095509135372) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 92369915805720) (lf 11745222795) (lf 11745222795)) (node (lf 4362477585) (lf 92365419610152) (lf 4362477585) (lf 4362477585)) (node (lf 102158438020455122562727954) (lf 1062972118746890278) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498644) (lf 1098959680723779604) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282159251) (lf 113260637192270) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558553) (lf 981901273039798324) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967255) (lf 1004413780195098684) (lf 8120967255) (lf 8120967255)) (node (lf 9445872513900345000124) (lf 114354578391076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826977) (lf 9298086833846011674640) (lf 1826977) (lf 1826977)) (node (lf 139101174472891) (lf 1135043453861691488) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 8707529810309797806088) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 882798990016774186) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 8117504244514963456060) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 1117010363385823256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906611403) (lf 1098959680724262932) (lf 15906611403) (lf 15906611403)) (node (lf 1958119) (lf 828739301008605196) (lf 1958119) (lf 1958119))) (node (node (lf 114908697043081) (lf 138549404860440) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579221) (lf 9150539916047970631720) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933397) (lf 1062972119015325738) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 1062930883168043028) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 1135043456478969976) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184567) (lf 981884780768084022) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1062957277017636932) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 1098979471933243428) (lf 2056439) (lf 2056439))) (node (node (lf 4362346521) (lf 819740897712504856) (lf 4362346521) (lf 4362346521)) (node (lf 1564847) (lf 882810539452432392) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 6936723444023752441864) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 828760191729549360) (lf 3506479) (lf 3506479)))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 9003074066341757288518) (lf 756683911430455428)) (node (lf 7315267597) (lf 954848888547082268) (lf 7315267597) (lf 7315267597)) (node (lf 1062970472298791052) (lf 122608700391460) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7852679219) (lf 7453331359479384997900) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 1116999921246863400) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 7822239238048180518958) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785989) (lf 129755190755376) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599003) (lf 9002902902068126203924) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 9150287701274697891856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399648923) (lf 9150539929242110165056) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605909) (lf 1004417079669555274) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 1062958370958917668) (lf 8658034753) (lf 8658034753))) (node (node (lf 88255274414891845003001860) (lf 963862685005709336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 105012755988492) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1098953083654111240) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 882808885621522480) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 1098981670956531760) (lf 286725)) (node (lf 30239724199943) (lf 819750793317302296) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 860285394758287372) (lf 1613893) (lf 1613893)) (node (lf 1892551) (lf 8707691939896383438856) (lf 1892551) (lf 1892551))) (node (node (lf 5033271307) (lf 3473789) (lf 9003002014245277368400) (lf 5033271307)) (node (lf 11068532865974057386020) (lf 7084387479601361141788) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 44535523139599) (lf 122609103093796) (lf 44535523139599) (lf 44535523139599)) (node (lf 16443662515) (lf 7674737324360576057356) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 100066497314868) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 9150449847353957941294) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319253) (lf 860288695843356722) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250171) (lf 9003001981259928535060) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 7600815242275805528080) (lf 88521223348365) (lf 88521223348365)) (node (lf 7010609527555859234970) (lf 9298140903429819285568) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057693) (lf 1099000918181838922) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105593) (lf 1062960569982205988) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1062970465587003440) (lf 1597587)) (node (lf 26940786663461) (lf 6442876952) (lf 26940786663461) (lf 26940786663461)) (node (lf 581701) (lf 1098955282677751820) (lf 581701) (lf 581701)) (node (lf 7315742763) (lf 7674512144379207122956) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 837759150552727568) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664260774) (lf 1116978477548699676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223377) (lf 1004400584578973734) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187076642734132) (lf 81367081975828) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85771907383428) (lf 102265520914490) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 954865381221548084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 1004410481391730744) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 882798990016725028) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778273) (lf 7084369458605781860368) (lf 778273) (lf 778273)) (node (lf 4362575925) (lf 9298140914424935563348) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1099008066416705644) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 1098969576328527910) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3342685) (lf 7674755362948341383224) (lf 13221601413)) (node (lf 1400875) (lf 1135012667535654936) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 882810540257738772) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 1098955282677268492) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1187857) (lf 102265520603160) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 9150404808059149271080) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410819158163) (lf 1004400584847409194) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 9002758786880050085908) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 117658683703382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953542185) (lf 1135026961187029044) (lf 35737953542185) (lf 35737953542185)) (node (lf 794709) (lf 1062972120223285308) (lf 794709) (lf 794709)) (node (lf 1056863) (lf 828760191729549348) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 9298113855443775946768) (lf 1237135) (lf 1237135)) (node (lf 1135012671898730652) (lf 666607518017028104) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 801715503818375176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 6936777505910978658346) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8707755023276515573828) (lf 7305658333200028598407)) (node (lf 4093992997) (lf 136347495694360) (lf 4093992997) (lf 4093992997)) (node (lf 14027366541) (lf 122606955348004) (lf 14027366541) (lf 14027366541)) (node (lf 16040911055) (lf 990868890009862156) (lf 16040911055) (lf 16040911055))) (node (node (lf 936828446616682632) (lf 927831143905607708) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 9298122875837170237480) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 105015708942384) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130745) (lf 7674647256766074994708) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698373275) (lf 819734300642705424) (lf 14698373275) (lf 14698373275)) (node (lf 136352328261814) (lf 7822347331036307374138) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 1099000917779185732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 990895278289027108) (lf 2023647) (lf 2023647))) (node (node (lf 10805813393) (lf 981870486713761816) (lf 10805813393) (lf 10805813393)) (node (lf 96718788228421268288176160) (lf 1004411577682149384) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693637) (lf 6936741458422261956616) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 1062947375842476080) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 1098986069003108400) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 954858784151683096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 860290892316508172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 7674692286165279014920) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 864776896805077020) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717255) (lf 115461539381284) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 9002902897670079692812) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004497941) (lf 138549404860468) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 9150539919346505515054) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 882810542271004722) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889558125) (lf 801731996492808228) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719763613) (lf 9297915697060171284496) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227823600260169882) (lf 954876377143345230) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492374438441811996) (lf 1062972121565462608) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3260675) (lf 1062963868517138468) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 9002839868166017318962) (lf 1409359877)) (node (lf 26940786663433) (lf 954863182198259736) (lf 26940786663433) (lf 26940786663433)) (node (lf 581641) (lf 860278798225293332) (lf 581641) (lf 581641)) (node (lf 16846266603) (lf 765688905285795852) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 963859940119330832) (lf 3154255887) (lf 3154255887)) (node (lf 4362477615) (lf 7600842277067709333544) (lf 4362477615) (lf 4362477615)) (node (lf 14027448465) (lf 1004410480183771174) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028069) (lf 882786895388770324) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 116558702747780) (lf 963875884313002048) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 105559559241780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1062972119954849848) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719069) (lf 1098971775351734308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 188431) (lf 7600923328666862616592) (lf 188431) (lf 188431)) (node (lf 8389140541) (lf 981902372954128470) (lf 8389140541) (lf 8389140541)) (node (lf 778319) (lf 630578717843881992) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 7305757421183091310630) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 9002947957855609290808) (lf 2617319431)) (node (lf 102816082649227) (lf 963886874261880856) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314800843) (lf 1004413777510744084) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484325) (lf 6936741460621285212172) (lf 16980484325) (lf 16980484325))) (node (node (lf 44533509398537) (lf 116561319460888) (lf 44533509398537) (lf 44533509398537)) (node (lf 837769598262853778) (lf 864783493874843688) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929188018558074372242) (lf 882810541734133802) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 9002776801278559600660) (lf 16712130743) (lf 16712130743))) (node (node (lf 3825410057) (lf 119857706958938) (lf 3825410057) (lf 3825410057)) (node (lf 66524279119913) (lf 7600923349557583544374) (lf 66524279119913) (lf 66524279119913)) (node (lf 696345) (lf 891820484734795844) (lf 696345) (lf 696345)) (node (lf 974943) (lf 936846584397053988) (lf 974943) (lf 974943))) (node (node (lf 1826959) (lf 9150566924451595370512) (lf 1826959) (lf 1826959)) (node (lf 532543) (lf 122604673597448) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 891787497707962376) (lf 1876163) (lf 1876163)) (node (lf 3375401) (lf 7231970447087142141994) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2751602697) (lf 3342709) (lf 7748542346939895201862) (lf 2751602697)) (node (lf 7315365931) (lf 7084306414808068325404) (lf 7315365931) (lf 7315365931)) (node (lf 15906611397) (lf 122607492284452) (lf 15906611397) (lf 15906611397)) (node (lf 1958097) (lf 6936804511016068513804) (lf 1958097) (lf 1958097))) (node (node (lf 1204243) (lf 1134996726765027356) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 819750793317351470) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852433477) (lf 108864469516336) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284664) (lf 8707691946493453205524) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521677) (lf 954842291477086224) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 1135009369001033786) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1004418178912763974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1827007) (lf 936856480001851428) (lf 1827007) (lf 1827007))) (node (node (lf 303139) (lf 783718697226534936) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 990896930509520904) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 828737101985349640) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 891813885987192880) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1098987168514752560) (lf 1335429)) (node (lf 100616656707719) (lf 1116988373152940056) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023109831) (lf 1004411577950584844) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892521) (lf 8707745983091911983112) (lf 1892521) (lf 1892521))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 927827291588378652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191291231262545068174) (lf 129755190755364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329415221) (lf 8117504218126684389388) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46732801187861) (lf 100066497658934) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 1135002771931267118) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098995421161226388) (lf 1004418177570586674) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329235005) (lf 891803990382395428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730829) (lf 9150368766067990708240) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026781) (lf 9298140911126400680014) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353243) (lf 1062972121699680338) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 1099008059235991588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3293523) (lf 9002902918560800620594) (lf 2483134469)) (node (lf 31338833158153) (lf 864793387331960856) (lf 31338833158153) (lf 31338833158153)) (node (lf 663561) (lf 105013292957716) (lf 663561) (lf 663561)) (node (lf 16040943787) (lf 846753699786424332) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 9731956871) (lf 9731956871)) (node (lf 35737416622097) (lf 819747494782468136) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020456222141603906) (lf 945860936248999974) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513108) (lf 945837291111481364) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838659603) (lf 1116999922857476160) (lf 5838659603) (lf 5838659603)) (node (lf 31339772813337) (lf 981897974504865844) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120885333) (lf 882810542942093372) (lf 8120885333) (lf 8120885333)) (node (lf 139104664395965) (lf 107756703318052) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319063) (lf 9150449830861283524624) (lf 1319063) (lf 1319063)) (node (lf 68723570810909) (lf 1135024762163822678) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 666607514057605128) (lf 6510321745) (lf 6510321745)) (node (lf 3522845) (lf 801734195516145706) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 7674737350748855124028) (lf 10134560903)) (node (lf 1053944579064422562) (lf 1135023662652096536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832722117) (lf 1062954525352886292) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 8707628891700623392780) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 13087014936) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 7896161319033439420456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241820755) (lf 1004418177033715754) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 891794094777827348) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 136352529055840) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023577) (lf 927841585239539766) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967193) (lf 1004418178778546244) (lf 8120967193) (lf 8120967193)) (node (lf 2105583) (lf 891813885987192868) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 9298275985030361579536) (lf 4362346525) (lf 4362346525)) (node (lf 1581247) (lf 860288693024784392) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1098953083654012936) (lf 1892547) (lf 1892547)) (node (lf 3408175) (lf 8707709972986590625834) (lf 3408175) (lf 3408175)))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 8117513257211776352326) (lf 92918464454789)) (node (lf 7315267621) (lf 7084333436405832597532) (lf 7315267621) (lf 7315267621)) (node (lf 1062970472298791108) (lf 122608163455012) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 140753462198480) (lf 9002839847275296391180) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5570453523) (lf 981877088682983464) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864341) (lf 954858784151732270) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 122609640030256) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 9002893894868871446548) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 1116971880478343184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 7896161332227578953792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 1098987173548294214) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067553) (lf 936857579513495588) (lf 8658067553) (lf 8658067553))) (node (node (lf 1400995) (lf 864783491727163416) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1098953083654496264) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 936823494652854280) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 990893079265738800) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 990906273405468720) (lf 1597575)) (node (lf 8486285992611741450374) (lf 113254932578328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 1004423672578670604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2039977) (lf 666609713080860684) (lf 2039977) (lf 2039977))) (node (node (lf 86321394720907) (lf 734172510832263184) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218744414351) (lf 9298113862040845713436) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 134155384815652) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389332) (lf 8707854071681992327180) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371454885892) (lf 927843788759089210) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 963870381587218484) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 1099000916571226162) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672121417788) (lf 93461709930532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 927820693310439440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860085) (lf 963886874932985940) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832803997) (lf 1062972122370768988) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 882796790993518630) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9002857885863061717048) (lf 9463472261)) (node (lf 12416524455) (lf 954868679756480536) (lf 12416524455) (lf 12416524455)) (node (lf 12175328519692063694914) (lf 828743701672427540) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 936825693676011532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 95668450738200) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 1098983323579875366) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 6567788569145960087572) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429642899) (lf 113262784675918) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023607) (lf 116554675683380) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510272537) (lf 1004417078730031164) (lf 6510272537) (lf 6510272537)) (node (lf 9445872513899808129212) (lf 115454224236580) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269911) (lf 7896161305839299887120) (lf 1269911) (lf 1269911)) (node (lf 139100906021021) (lf 105013293342740) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 9002677715489687502856) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 891806189405732906) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 8707800054874742849596) (lf 13355835527)) (node (lf 3288686629) (lf 1135024762163740696) (lf 3288686629) (lf 3288686629)) (node (lf 14832722061) (lf 1099000914557960212) (lf 14832722061) (lf 14832722061)) (node (lf 1958095) (lf 846753699786522636) (lf 1958095) (lf 1958095))) (node (node (lf 114909770817677) (lf 756694358065217564) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864371) (lf 9298113868637915480104) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995625029) (lf 1098983323848310826) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131065) (lf 1098959680723877908) (lf 8121131065) (lf 8121131065))) (node (node (lf 14698127515) (lf 702640708586242064) (lf 14698127515) (lf 14698127515)) (node (lf 136901614297257) (lf 1116992771199860790) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398278219) (lf 1062957271447494724) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 882808885621522468) (lf 2056431) (lf 2056431))) (node (node (lf 6509830169) (lf 837755296490422296) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 882780300131205128) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 7231871349203642138632) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 882803388063301680) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92368171745412) (lf 3375485) (lf 8707800062571324244042) (lf 92368171745412)) (node (lf 4093943821) (lf 981870486713958428) (lf 4093943821) (lf 4093943821)) (node (lf 1062970471896088716) (lf 108856349286436) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7718199347) (lf 7674692288364302270476) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 1134999476013858856) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 9150404811357684154414) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206611) (lf 129757338239024) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980598971) (lf 8117504222524730900500) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 6420223621556246741008) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393267) (lf 9298113881832055013440) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294557) (lf 1004418179181199434) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657838145) (lf 1098987168514752548) (lf 8657838145) (lf 8657838145))) (node (node (lf 1368103) (lf 92365419511832) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 122604942032908) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 9002812823478508863496) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 891816085010481200) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 891820483057057840) (lf 155655)) (node (lf 88858040197222780681601030) (lf 837765192095219736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940565910645915652) (lf 1004400582834143244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892519) (lf 9002839845076273135624) (lf 1892519) (lf 1892519))) (node (node (lf 5033517067) (lf 3506557) (lf 9003074071839315427408) (lf 5033517067)) (node (lf 11068532865974057385996) (lf 837755299040804892) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 100949364644900102929465358) (lf 114362027737124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 7748524300655548481548) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 102265520603188) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 9298023799943902789678) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 1004403883919212594) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846119099) (lf 9003074038853966594068) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 7895963147455695224848) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029098) (lf 1116998268757999680) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 945870283775557712) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018049) (lf 1098989367538040868) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 1098999263142838320) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 136347495333912) (lf 31338833174565) (lf 31338833174565)) (node (lf 4765294601) (lf 1099000914021089292) (lf 4765294601) (lf 4765294601)) (node (lf 8255266891) (lf 8707529812508821061644) (lf 8255266891) (lf 8255266891))) (node (node (lf 10537279629) (lf 864780748316999696) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664260750) (lf 1134992876326617116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791076880) (lf 860288695038050342) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104933028083) (lf 801722100888141844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558702747794) (lf 1116994973108994106) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 1135009369000722484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 891817741928415288) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067180221) (lf 891806189405683748) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 221207) (lf 9150404794865009737744) (lf 221207) (lf 221207)) (node (lf 35738221977629) (lf 1117009263874277460) (lf 35738221977629) (lf 35738221977629)) (node (lf 794719) (lf 5460866824533992112136) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 6936804525309719674918) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 7748569360841078079544) (lf 13221666949)) (node (lf 3959808043) (lf 954876376337989656) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1004410478975811604) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 6936723446222775697420) (lf 16980484331) (lf 16980484331))) (node (node (lf 26939175837705) (lf 105564055535640) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 7600923341861002149928) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361377491) (lf 860288695306485802) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 765693303735009300) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 117660831187030) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 136347495694388) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120967253) (lf 1098983325056270396) (lf 8120967253) (lf 8120967253)) (node (lf 1007735) (lf 846774590507466788) (lf 1007735) (lf 1007735))) (node (node (lf 1564823) (lf 963849491537641488) (lf 1564823) (lf 1564823)) (node (lf 1135012671898730652) (lf 1004384089891045384) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892581) (lf 828737101985251336) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 8707664936990316838954) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3178869) (lf 8707800059272789360708) (lf 1122313)) (node (lf 2885984269) (lf 138546787385368) (lf 2885984269) (lf 2885984269)) (node (lf 15906611409) (lf 12818186276) (lf 15906611409) (lf 15906611409)) (node (lf 16040911023) (lf 1062926485121531916) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155233932) (lf 954852741669879836) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987412517) (lf 981877084186689576) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820741) (lf 105015977410608) (lf 6241820741) (lf 6241820741)) (node (lf 17249018101) (lf 9002812830075578630164) (lf 17249018101) (lf 17249018101))) (node (node (lf 8043618171440365453450) (lf 837748699420622864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136351858475176) (lf 8043735281518988918842) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003542139091) (lf 1004413780866187334) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 1062952873400696868) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 85768349646872) (lf 12953329821) (lf 12953329821)) (node (lf 106115557171361) (lf 936853734980976648) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693605) (lf 7674611221371986198536) (lf 7315693605) (lf 7315693605)) (node (lf 3391797) (lf 1098976173398310960) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 936857579513495600) (lf 1106053)) (node (lf 100617059377319) (lf 963865983540641816) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 1004406080392364044) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8707709954294892953608) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 9150449837458353291292) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 122609640030244) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 7674755338759085572108) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 837769597188259894) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 963865984212058158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 1004410480989077554) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 70926889558109) (lf 828753594659684388) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 103914386137229) (lf 783705503489703952) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 9298113889528636407886) (lf 1548349) (lf 1548349)) (node (lf 14832853205) (lf 1099000918584492112) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 1098992666072973348) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 8117414167024857743410) (lf 2483101701)) (node (lf 31338833174537) (lf 963870381587218456) (lf 31338833174537) (lf 31338833174537)) (node (lf 663621) (lf 1004393986301149204) (lf 663621) (lf 663621)) (node (lf 15906726091) (lf 76969035464716) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 981874338628845584) (lf 5301739535) (lf 5301739535)) (node (lf 3288719377) (lf 783718700582027304) (lf 3288719377) (lf 3288719377)) (node (lf 1712273) (lf 891817740720455718) (lf 1712273) (lf 1712273)) (node (lf 139104933028053) (lf 891794094777729044) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 981890282822516800) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1116998268757737524) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1098983324787834936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719037) (lf 97859890708516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778255) (lf 7822284257551779889168) (lf 778255) (lf 778255)) (node (lf 68723839311901) (lf 9150566962934502342742) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 6789032397843495747592) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 8117414160427787976742) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 7305793462074738245692) (lf 4764803079)) (node (lf 129205167055019) (lf 981901273039798296) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1004417076045676564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941733) (lf 7231889365801174908940) (lf 1941733) (lf 1941733))) (node (node (lf 82208726765350394861289480) (lf 117658683621400) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1089973376620322978) (lf 9150449844055423057960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206032956583854226) (lf 1004410480452206634) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 801722100888240148) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 119859854442586) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 7822284278442500816950) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120868889) (lf 1004411581708681284) (lf 8120868889) (lf 8120868889)) (node (lf 115457138689183988937637950) (lf 1062947375842476068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8191210140627507527822) (lf 9298140877041540218896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516155) (lf 860278797419986952) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 936823494652755976) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 7305757423382114566186) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751668233) (lf 3252619) (lf 8707773038774536716358) (lf 2751668233)) (node (lf 7315218445) (lf 7822176177757792567324) (lf 7315218445) (lf 7315218445)) (node (lf 14832672909) (lf 105015708942372) (lf 14832672909) (lf 14832672909)) (node (lf 2105581) (lf 7305739392490930634764) (lf 2105581) (lf 2105581))) (node (node (lf 3422724115) (lf 837761900606865448) (lf 3422724115) (lf 3422724115)) (node (lf 64325524332597) (lf 837765192095268910) (lf 64325524332597) (lf 64325524332597)) (node (lf 5704818709) (lf 122608834625584) (lf 5704818709) (lf 5704818709)) (node (lf 2056315) (lf 8707709960891962720276) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 963849490866044944) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064487979) (lf 7822347334334842257472) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 990900782491205702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 1062957271447273508) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 319523) (lf 92362466721816) (lf 319523) (lf 319523)) (node (lf 9445602264933595545760) (lf 1062924286098661384) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941733) (lf 846751500763267080) (lf 1941733) (lf 1941733)) (node (lf 3424567) (lf 909828284765110320) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 936859778536783920) (lf 1138823)) (node (lf 127005875364007) (lf 1135002771930857496) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393151111) (lf 1004413776973873164) (lf 118211393151111) (lf 118211393151111)) (node (lf 16711999657) (lf 7674737322161552801800) (lf 16711999657) (lf 16711999657))) (node (node (lf 1155085) (lf 89619861889040) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 8043735265026314502172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 129757338239012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 8707800028486463782924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980732527781374738436) (lf 1116992774085738550) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 837769590141796404) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 1062954527366152242) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68726792364093) (lf 936839987327189028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117288054694580748428) (lf 9297942718657935556624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311931) (lf 1117005965339394126) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853149) (lf 1098993770618060882) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 6936741474914936373286) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 9002947954557074407474) (lf 2483200005)) (node (lf 31339370061833) (lf 954865381221548056) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 860285395295158292) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 882782497342259212) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 11745239183) (lf 11745239183)) (node (lf 4362477609) (lf 864783491727261736) (lf 4362477609) (lf 4362477609)) (node (lf 102157552558725185994768402) (lf 990896932522786854) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 990873288056274964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838659591) (lf 1135012670153392192) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136309) (lf 113256140750900) (lf 66524279136309) (lf 66524279136309)) (node (lf 5839167513) (lf 1004410481660166204) (lf 5839167513) (lf 5839167513)) (node (lf 139104127525053) (lf 108856349163556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319055) (lf 8043708236831480463376) (lf 1319055) (lf 1319055)) (node (lf 8389107741) (lf 1117012562409160794) (lf 8389107741) (lf 8389107741)) (node (lf 106390194929471084095471648) (lf 666607514862911496) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 828755793683021866) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 8707755018878469062716) (lf 11208302727)) (node (lf 1053937981793255562) (lf 981902372551442456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906463941) (lf 1062972117538930708) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 9002776796880513089548) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697059469) (lf 136350381572120) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286643) (lf 8043735271623384268840) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704933445) (lf 1004423674591936554) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 936830091722620948) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 138549404860512) (lf 10537361555) (lf 10537361555)) (node (lf 66524279021593) (lf 954863183003811894) (lf 66524279021593) (lf 66524279021593)) (node (lf 991257) (lf 990899682979577924) (lf 991257) (lf 991257)) (node (lf 2105567) (lf 936849882931986468) (lf 2105567) (lf 2105567))) (node (node (lf 6509830173) (lf 756690501989793816) (lf 6509830173) (lf 6509830173)) (node (lf 1564859) (lf 1004403881100640264) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 747672308155727880) (lf 1892515) (lf 1892515)) (node (lf 3440943) (lf 9002857878166480322602) (lf 3440943) (lf 3440943)))) (node (node (node (lf 756683911430455428) (lf 3539321) (lf 8707809067571555745862) (lf 756683911430455428)) (node (lf 4094042125) (lf 837755296490618908) (lf 4094042125) (lf 4094042125)) (node (lf 990906280788394124) (lf 107764957872164) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1990771) (lf 7231970430594467725324) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 92369916264488) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 95663954493486) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045589) (lf 120959097602096) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 7674737328758622568468) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 1134986279256260624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 8043735284817523802176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 1098987168514957382) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 945864778902454308) (lf 8658067521) (lf 8658067521))) (node (node (lf 1466531) (lf 927833887449874456) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1099000913752653832) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 990866690986606600) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 1062950674377408560) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3293515) (lf 1062963868517138480) (lf 1204363)) (node (lf 8486322021408760414342) (lf 116553870114840) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 1062954524816015372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136354878750888) (lf 666609713886167052) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 9731940491) (lf 756694357259911184) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971431) (lf 963856088607408156) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223439) (lf 105014500917286) (lf 6510223439) (lf 6510223439)) (node (lf 112434676557187077582258228) (lf 9003074034455920082956) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980840616371656237060) (lf 954865386523361338) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 100617327796375) (lf 100062001020980) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667603) (lf 1004406083345154104) (lf 7986667603) (lf 7986667603)) (node (lf 114852565098911132447113276) (lf 801734195516096548) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615890572) (lf 954842291477315600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094124061) (lf 9298122900026426048596) (lf 4094124061) (lf 4094124061)) (node (lf 139103053717661) (lf 1098999268176199772) (lf 139103053717661) (lf 139103053717661)) (node (lf 3375377) (lf 891803990382477350) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 7674737348549831868472) (lf 10000343173)) (node (lf 11342766217) (lf 963875879145439256) (lf 11342766217) (lf 11342766217)) (node (lf 12175256455500754599946) (lf 1004403881905946644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 945832893064970252) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 107214061027352) (lf 11745222791) (lf 11745222791)) (node (lf 32439284441139) (lf 7822239234749645635624) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092925651) (lf 1099000915765919782) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982748884) (lf 6936723450620822208532) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12282159239) (lf 1135020366734786638) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 1135023662652096564) (lf 31339772715033) (lf 31339772715033)) (node (lf 991319) (lf 945860937725395004) (lf 991319) (lf 991319)) (node (lf 9335178535360133824700) (lf 120952453464100) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269903) (lf 8043735258429244735504) (lf 1269903) (lf 1269903)) (node (lf 139101174472861) (lf 107764958093380) (lf 139101174472861) (lf 139101174472861)) (node (lf 876647) (lf 747672307484622856) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 936842186350526506) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 8707854098070271393852) (lf 11208417415)) (node (lf 4094042155) (lf 119853210615832) (lf 4094042155) (lf 4094042155)) (node (lf 15906463885) (lf 105014500835364) (lf 15906463885) (lf 15906463885)) (node (lf 1958063) (lf 882782497342357516) (lf 1958063) (lf 1958063))) (node (node (lf 114909770817673) (lf 89620667072540) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538661834789) (lf 8043744278822639026216) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045651) (lf 1099000916034355242) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515448) (lf 6936777493816350752788) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627475) (lf 756683904919994384) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184553) (lf 7822284280641524072506) (lf 136902151184553) (lf 136902151184553)) (node (lf 51133398278171) (lf 1062972120760156228) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056415) (lf 891816085010481188) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 864776894657298456) (lf 4362346513) (lf 4362346513)) (node (lf 35738222010417) (lf 1004410478170505224) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 7674593206973476683784) (lf 1990819) (lf 1990819)) (node (lf 3195187) (lf 891810587452260400) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92368641532038) (lf 3391869) (lf 9002947967751213940810) (lf 92368641532038)) (node (lf 7315365925) (lf 85768349843484) (lf 7315365925) (lf 7315365925)) (node (lf 1062970472298741900) (lf 108864469516324) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16577896691) (lf 8707709956493916209164) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 95668451147822) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 7822257252446690033710) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330785941) (lf 134153237332016) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315739) (lf 8707800032884510294036) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186389) (lf 756683905725431824) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399583387) (lf 963875879816708160) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 1062960575552520266) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050873) (lf 936859778536783908) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239724216359) (lf 1116985074618007576) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 860280996711710732) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 6936804508817045258248) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 936852081955274800) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p27264 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x440288ac1e92229440e3479102a19f0fd486750ef879e43ba879c5af21e504b61ed812ca157166485542a587b60a9224dc5b30935094e0fa825284af07d412b425583ea09522b4c5af0ad1113e200844ea13b07dc84e44958b661252249c5b3092512662d98498864f0f64193432b87b20caa196c3d90659132620184c8871b0f5c1c6438787ae0e1a1c2c3d70709087e0f9821e843707cc10d422183e6088212cc1f504b10b360fb82cc85a307dc16844d188061342265c403099508660f98218883f0ffc20f45318b6214c2297c5b10a5d14b62d8852c864b0f64192432987b20ca2850c3d721410b560fb82d4859f07dc16742d383ee0b4a12dc1f504b510761ff841c88330ffc20c441b87fe106a267c403099d14a62d885288a5716c429543ed87aa0fb21f7c3d507dd0fae1ea83eaa147197485145718b5e15c22b6c5af0ad915ae2d7856a8adf16bc2b7442187fe1082899c4032265448e0fa9122a227079c88950c98b624322873c1f721cd43561ec90d4a17b07cc85e5157814e4452885c0ef0582442c08e515581d2016c10e515390ce1a82153c219043e182c15351518ba61ada3f7c8750fdd1f363e987cca29f079c1f8514d8f5621aa8a5c6470c9a1782210c0630c2210828a4c0bf0176009a779c4d909e213b4779514787b602dc09651458bde187a42ac1d710aa05d43dac80b0f69450e37e8386881b010420651418c0e187a89fc54f0a8e14d452c51398cb619642f04341868244e44fa833d13e144e61aa834315790d061ab834106a628aa834cef509b641a2562cac5227144f620183fd0a2944ee200863b0bc10e261eb838896a7015c03b4ac596a60d4419d8ac496a72b3c19f8b52a27328cc4ff8339148544c68989134a26f324c26a8c8ea26b015c10f51338b5e16c426451318c1e182c3b742c183e20b02897c279050638ba875c78121d5133620184cc8f33211c3cc41818ece1d940c0512d8c32197c884512b865604fc03e512987fe181420e512783e6181c10d5125815a0a621c5c3d70715448e31d809504b144863b986990e350aa61ed82a8a23f0f540f383ea8ccf199c33185e09c4327a404c8974965f05340a48e209643426c88f8b2f16320d545904b2f86760d0c597511fa136289c50c833d143544761eb86810d0a0e3288dc6b90d06144288cc5e5080d204e42388128f57211c3d551178bea1ccc35b47ad8ffe1eb2852c6112149445605b80e6a2270efc888c78307e10f8e3bb83e2a21f07a41f8510d8cf613c4077811b0582442e07587a6a21343e43bf876ea20f0ffc2d985b10841441637286eb0edd1f760a484f1023503ae43c87dc81cb03ac0db80e4a0d744142f585e720d544167b785e31ee13c4e119822d1e253e7679a82291f39440e08384d086230f441885101862e4292164c027215a0b2419450ff8b6242bc0138157039d1f4e44687d2a1fb212c87dc8810f5d43e637c86f70bc143de0f480b701d13e8679d8fa1045237d210ec1f3043942960f990a487e70f543c3835b07e543d61ea83f2892f16cc0618496a1e71bfc261856ca1e3201c428c85310a103e602180f9004d43be37a815506e943b61eb870521d719643b750e98b5e0f5c383876ea1cf1a3c08382d0833f02dc0f480e0833b06740d9819ea1cb0ba427c80ef0239438e32f8674a1c31bf43b750df8f021ce227bc71109ee1a8a86ec0ab02fa06140e750db86fe073a407c80f10bf21bc42f50d98316036405550d785f21c4c351478f8f1e21a435150d58dae050c19450d3802e004403c50d1802e004406d8078a19f17a401c84f9080d4336337866b0edd432e27280f10239432636b81430a59431e3df87a990c61ea2862c6e10dce1dba861c4a92183197433a50bf836e06d41548763065504b632f82a8824f04b400981269b6742fc13a82731b6542fe6d4827b1ba5020604680aa80ff0204007807ea17b181c11e831b00be087a85dc0f9024942e60a686dd12e903e607c80f7039d125e33484968e830f6c153473f8e7e1d443a0418983ee06223e5c5b3092d1e563ca87caa16f219c40bc879102d42d623884651f1942ce055801f024920ce3c788328fbf206c43788308f8f1f1c43d87de903f17c42f98f7085470f6c15147938f26207a3e2c8790f8942c61fe840c8f4721943d150af827a050401350ad827e04ec01343f187aa0fc2855c6fb02ba15b2854c0ad056a034a853c5ef0ce94296031821ea14716bc2548443092d42861dc81e707e1427e3fa888d10f90f961e683e4a13b03ec16846bf80e601d401346b98d7e172c35c509ba132426c1a783371455426e84c8b53066a290a84cc34906620d1c5195097a12a39241408fc0a12b09d4139825d1ca940b67178f4104de3c727cacf951e8609ec7224f698a92151c2998a5a831303ec34282d0830306040c481ce9e8f07cc2e982c704413d167a2902d1e8e3da416c90309e8b3d1417782d705d63d42849d09305de0bac7a1503d8eb21d440ad83889e8f0b741798f46a05b40f47a2d02d05c60be47a2502d9eb60b7c81650939e620be47fc503d9ea640ac173903ca123016c02f81ce975f2ebc2a3853517592ebe5db8533175d423e021812aa11b4234847802b005e3872847d08d1b6a00d46d3508d805a00cc01b8da884db0a0c13c826d1c91422e136827904fe3c72844c1e307c5) (q (ReplayFast.packedGroup 6 0x491e9218a65248b14fc52c52438a82155c5d952418aa21514529523f8aa615444f441058aa6041291ec553247714e44fd5239828614c24f5c57713d5296e378912a820b154429c8a5a8203041408081cea46f010403e4f9384f63e4a91ac4bd0a5148ce008801700f948c63c4922f895e438a916c23d0c3d48ae1eb815b039d007600c801b003a005c0f280a70d7e02d407152298f12430a913c15d089215ba912c7510e021c1485385e0a44729a42bb8a60a44316748cb8157004d471612b86612389487e33480c3093148761338c66a3cb3ccc72e82671f7104e609c91e4a4370e4c8c1c247230545b612383930dea05548b6837724331fdc4015217811a48563188256a427095c048808d01cd48465c3849f16e5483e0f1916ca41b129424f89b8a4170ae404c8e2ea3af054437a857906ee475c0bb46c582721b140d887f10621482601e80aaa40f12f429652058bea1ada8f4c66923d1480e31c8258a403069c1bb51ff8de21c728fec2e71bf547ee01f8078a3f304ec1924825904a213a0abc1570242065a8fbc2bf21dd1fce09c87f2a3eb03ec16651f3828614ba892d1250e351fce2d583cf0d8a0afc18887f3111547c66fc8427202544ae3ba912aa3df4524154444b889612f43ad856ca3db154c50a51eb880610042b551e981860aa28f3c1f91e6147963628310889712f42b5852d089642ba8f1c4972246455a8f0c0190249477622191dc9e0b1a6c08a8f04a3bf04e436290e482c305840e751dd8ea21d548edc56f23b306fc3e551cd86b243d43a987552399475e3d987fca3ab010c04051d391121c6a8e8c04301551ebe2c287aea39f06fc2b751cd841e0aa40e2832aa3971844031841ea39307fc1998f98a2af030c8ab51c38be2470a8d8c3d72361033e3d180cea38f06fc07451c58c761f2a8e1c50d2161459e0f19166a38303ec094518584ae094c31d9184907720ec42551bf87ca05dc3d98806a37b02bc06851bb9ffe407c13f8f3aa21f1e2488750ff814643fa8d0c151234105660ab8159004d46e60af81cea3430e8c8d0511183d244428dbc2471f7146d6367876ea367195c24351b18e020e24344c6890edd46be0f391ad8f120fc28d5c657052d46a602c8078a34f0ebc3bb83e4a34b16143ba85b6a34705448d0c6f306ed467e3188254a33b17e48584e5384e6394a8cdc77723330f9438e8869100545de0ae9176898b1d443aa856f0ada448c26291490e81465e0548123032d198e15182a90cc609628cac7c31029464e3e9879ea32312f436c518fa15a0caa8c6c0b10911462e71e8e5304ba398a8c4c2b5015a45c61f2917101a1461e380815f05960e328c2c1650add22263da8888a307055437a8376a303015c10e517f8cba02e486180e708be1f2a895d12b0b6d45f6303821ca2f71814249517982ba15ba8bbc4430add45d60b287070add45ce0878174a2e31e94403516f816e1d028b6c77d07c9194e32986b30e7145ae32890c2a2d302dc8ac51678efa0f94878d0f10b6d459605c90a2a2c705440bb51618572370a8afc7111bf1457601e915ba1d601ea8acc65f0e81455e33487408533195c14c51538c0e44d2898c5f30c0a187a5a3c7a30f61289e5138553168d44be4169152a25b21a442e512b8e3a4496434884aa233029c0cb510d83ce43d2875c05300aa073a006c00d0f6d43960d8885aa1bb197424c50d98156435e00b8076a17f218c2e250a9815e034a844cf350bd23d0a834c65f05493e76083868f05a53c4e1ed912c958b010c86e42c987b20b22153c1f3054d22561ec912a912707cc898489183e24432447cef320d122367898f9c8fbb00b43ee44f78bc613da440c5eb21ad21fe0f3915690f71be4875487984fe44ba43ac3d322490d061a08ac487c70f341f1486f87ea4462432c7890ce9214e0dc90be908f00f486c483d8072439214bc3d3052d202e0ef90a88b6f169c2db431387a20c4a106c1ef041908260f78208841707bc105420783de081a14cc3d305310a4e1e98292862b0f4418a430f87a20c3a186c3d106190dce1e7837285370f4c14d429587a60a520fdc1ed03f50b0e0f882c289730f3484443e1879a0f82203c3f5080d0fee1fd84b8896b0fec25a44b787f612da2b2c5a90ac9121e2d684869013202c40447f390161fca0d8c85303611ece42987b2904f214c41347ff90a620f23d2c8530f491f0e3ff87c28f3b1ffc3ce47e38ffe1f8a006c84700191e6e423879a906b211c41a482590ca20923ecc8650fb11f4643287d08fd321d43f44869910221fa41dc88110751fde44087f68fcf22043f347cf91021f3a42cc88d10b11e4644687909047223441147f5911a1fd23f5c88d0fd5218e43188689087218c421484190de210240dc86f103520e643d8838905321ec41447b990f21ee23c5c8790f1520b643c882c8e9f22443a7488b912a1d3a42ec88f0e9d216e449874e90b3222c3a745c590b6171242bc8590b891ee642b85c48f6f21742e241b18f7206c23c8c7b7036100363c8800c8f1b1e34006478b8f1600323d7c1d70b4e16dc42588810f5e05440ba887f0de61c6c424888d0fea0ba41ba4371879e0dc21bac3cf06e90dde1e78376891316b4244443f87f210fa220c3f9088110f61fc843c89770fec25d514387ae450a206c3fd081944d60f99134a27707d489d51018c22) (ReplayFast.packedGroup 6 0x449c303823f047a088c110800f00962f9c3cc8c7f179231bc6149291028e4a9495380710f2e1ea408d8bc3255231da5e1c4d3185901c6038842708564a8463b8465190d1e665f3802907b20f6c893823d17861e642f685e7005249ac5ed8ce919f63304238826718052f6e014926b04e609749568bff08e233625e1d297178630ec1728d0497870bc4955479987b200a41ed9127047e2f9c5e182230f3207ea5e1c03725222f0a3cccc1317ce00a41ec83db0c0e08840079127047a08fc93c87c10f561e645f08bc3006e2fcc2f88bc317aa10945ed90b109a614045f5814b19d91e663e088130f322f9c01483d907b6181c110804b224e088c93c9291198e349c2038427256a31240a384f5253e11a46b74d2780522f9c3e08cc707b20f6c89392910c0e0884025822324f2349c2168d4a9a4f1e646b4814d085a119494e807099db03c408d4cc787b2331a609cced18260f640148cc787b6449c11e9279085a349a609c69307b200a41ed9127047a1d643b383d517db1bb45904be787b200a41ed9127044608f411f92791aea4ac42f58c13198e2f6c5f08bd517a64acc17981fb0f82204c203842309e62f9c5f6846708d236ca663cd75256217ac1ec802907b6449c111823d005e42e40fd82f3198e339285cd2b1005e304c6ba85eb00520f641ed86070442006400787c1102642e49578406a1734adc0144c139aea304c676c7590ece0f6401483db224e08f434986ed038e08fc93c852f17aa1b74082924a98274ae43ac876707b200a41ed9127047a35d434986ed037208fc93c81cb08ca03842168d2719da42e460952b9805249e46b4c42d086a35a2958c02907b20f6c893823f24f231fc2168bc89aeb0f6401483db224e08fc3038221256249e495c8bf3085a35d295cc019001e143409452b1a56200a463b92b7a55a33a2958c43325614ad621384311ad14ac69588028a56700ec0188bc8a5630f641ed9127047e49e42128be0a55f134c09452ad84ba49ac66642d581e20b52955c2d9252e30da16ac3d707b232d416a86851b2d4aa61ec83db224e08fc93c8c7f084e2f22953c2db252e31aa952c0ef01e231ac65a8c8ca5471b6c35052a198ce031c5fd529f80e2109c94ecced018e304a663c25d198e49ae1eb83d907b609549358252a4eb036c8fd4ab5a4ea2ad294dc5d90d6d4a6634180fd0a0a133294bc3d707b20f6c16782cd0ba60064110529587ae0f646b08bcf1a194a4e046825aa52300bc0168c28a51f1e2c3dd81faa51b17ac17381fa938f150c2aa89c6a51727244ba853d13a142e606390b8a51316b405881b0a50f259419e8968a4f30f641ed92718c22018c110526b8ba2005c110526980b2107a8e1c0870c52110239bc737197b06541e34cb99026101a65ac3d707b2041c34782d4995726d41578b0499530f5c1ed927a994f0f5c1ed919e9947046c8a686a098bf12bc07340298052317a64fc18f07812f3e34282ce805332d4651802905b20b9c6538cbd0dd232d4651802905b2327c65347dd808e470a014c02924d209045e7802f196a328c11187dd19521b6c3748cbd0bd619ec93881fa995300a464fc3d907aa0d92616c5f321611f769438cab005249a41208bcf005e327c11184d30fba1f040fd85eb0bce09c465e8cb919521ba439986b88fbb134c2f987ab250649a41208bcf07b20f5461692790fba49ac1b25287805249a41208433179d423e2f886ba94f306448474a7794f229dc1cb8a80a4f70234129526f806e046c86381fa996f181420f4cb38dba289a657c67d01ea0fea014cca724d2088c0e383d90ece0f54590926f0052185c6598cab0bda10cc21281fb179e32bc3e08059083e1eac2968cb7185a00fc28280fd025132de93c814b09de046a659c5f124f649dc8588bcf008e053421a8c2d143e32cc2758461196d49ee1ec83d516421d840e0850d0d5e141c2808c2d196e15b40a58a23944a288c2bb8a28805300a401d80371956470c616526f87b20f546538b2124db1d643b386ec996b49a411183d707b20f5416790e723ea1a1465a8c2d197a139417e80370bd607ec3df886324f61b6c1b28b21194d49a69378ca324d249b2938c6a110c61efa937cc5f07b20f54937926d87b249c41ea8b19156a0f6c93652858e1605a41e25283808e42c2936d26d15d949c61ec83d506c249c2940c5f9081949fe33d86a0a4fb1ccc1e1527b87ae0f6416786770d0a1a8465e527987ae0f6407680ef059a328a938d27107aa49d465352778be6103293ad27506720cfc50d527593de0cec55b527387b20f541b0527198be49a465183d907aa49be16c8361194d49b61588c9ea4d30f5c1ec9268a4d71ba465e5269859e47d43428c2d197a0bf462f421987b20f6c02b8218a1bb12b486e43e387520f8a1e7c3cf0de62162933c1f503e60a92344c68d0d114996379871ca4c71aac3598666a4c306f42b851b3816246ca892c5770de21dd40eb91a5076a449292fc0a703ca066a92ec1650e0e15b292dc77f0d5e1bb292cc0b3016a009a92bc6d5065949563ba85770b6d46f60f084a32379494e0f4924d86be49328d1c3b7048e468a928c58502ed493e3f787f890bb1fdc42e524d8f0e43d207cc08d03ea03e28ebc1d723ad492e9218a64a493492472d82751c654926140827b1e6139ce73982731eb1153e2a1854f1739))) (q (q (ReplayFast.packedGroup 6 0x16e617282691985139e1eb83d907aa07ec11183c30d5e0d8a1e2c4d307ae0f641ea811d02d20f121b7c20509a60b5412d8d0d182231141b78ca9199a139c1348d5a878b0f14357836489cf03bc17280291636358433d8d6904950dbe6868029188a0dbc1828d2105ca00dc69a84e70eda179c6ad8bdb04ca3332273cd351a1a311407782e5006e134c1ec83d50f761f043df882d0f56218c08e811b02e2355c2738d6106ca17ac33d92a289cf03bc26984fd1aa619f4440436f805235a401b82e501de00a43c885b8840b0b541b7820509cd16e62e087bb03f616f42dc82c10f8e08222e0c7c501d617023c8cca917cd139e608825b1a1a311417283db09ce2bd46548ccd17c200a2125c0370bd6092c0fd44e7988a13c42758d6115f2355a102c36f05aa096c1028bf909de096c60282e50bda00ec0148bf309f207ea1fac7911001081610284e7040a13bc6298af909da3162124c1d5237d08166548205186232a466182e50491092e1eb83d50f821efc3d58863023a4a14351424987b60f545948af5055a3302102c2490052081461b8d1b05fa0f6c670828d15e909261028b25162e0924102825d19fd092607785ed00760fd401481ef07ae0f6c33d8bf303f62bec100820303fe2bfc124824b00192c9612e8c34962f0b9c1728c58840b0f5c1ea8b17040a09a41e1873318a90816043802907b609a459282e501de2bec57a85ed00760fd40f781ff040a4a3a57dc3d707b20f6c5a5824715f52c961eb83d524fa345a58bcb17163609a46bf4b1b87ae0f5493e4b1784d2117c584c25d19f520f607a883c95f30f5c1ea81950e6a0f1241ec67d09750dbe16a836f181a20f46548cca907b20f41348d4295df4a2442d47318e6229ce2fa86bc907b2f6c665825d19cd1f8601481fb044a339a1b7c2d506de1416132827f17fe329c60f436f85aa096c282836e8f5332a4666436f84b6343416f802907ae0f6c3d48ccd06de2f8457747a997b609fc6ad476d805207ec112826519523302282c3d70eda1ea461b82df164a0dbc28247a987ae0f5417b8b2507262ca23b6c26509de14166548c3085ab096c63b82d50a0a31bc635876d18e60b8c64c83d907aa1ba41b2476d87ae1414639825b18d62fec6548c6306de00a41ed8a7315dd1d8643188608a0b096c6358c7717f60f5c1ea8505193e30a2282cbfb0a0a03bc3b6886b0f52326433d82e90ec11ea61eb83d519520f0c6318733192a098c633476d80720f5c1ea87ab10261db464c83c30e6621bc64a476d87ae0f5441e816907811d862f4803907ae0f54351870b078e05a408e87a91022101a16acbfb05aa31ac2828c7305ae00a418283d907aa2c641ef8c668a0b0f5c1ea84e7192206541e042d598d600a41828bfb05aa17942f48c9519321d8428247678aba12ea3b0c2db0eda30a2282cbdb18c60f5c1ea850506de49f4639450587ae0f6458b42d598d600a41828bfb07b20b54614876d163631ac16a8bfb18521db43b0832f0eb20f643b383d517da00a41828505191a19f407a82c10fc220d4440c54107f51db61eb83d505ae327c639476180520c141ec8a1885ab31ac5fd82d517f600a4182876d007a319c57c876111012be63b6802918ce08ac01c804b00b231fc2ff820d19721f22440c3d907b60f545158a05056a25923b6c02918ce08ac19781fd07b22f24121876c85ab31ac0148305065e07f41ec82d501b6319c5e4824304561db60a389f08b8308242e082c085ab319c3b587590cea31ac16d8029060a0f641ed8bdb18c60a34576425b85aa096c5fd4761828e01e45e445178f161e9a12dccb507ae0f641ed83d5059a47d4167801f0bb21a1412d8c6311020f0c6468c771852138c3b083d70eda1d641ed83d5078206548558c910a2e1ce422f8c830aba2d9c1238b0891030f5c2ec83db04b6318c64c8c8d18ee30a4271802918e60bec4408a73851a319a440c3d707b60f5457a8aef15e2145c1cb839515f2167c53942d5857a0b542f685eb25290b566768d0505aa35bc6828ced05aa2fe465a8c190076352c01484f9844a300a16acc3b11021b6c01d8cb500520b5427c82fd219e205440887c310c607ec35082250cf233ca16ac03b005213bc203880d102a204441687ad0f86210c69382d5044a33fa16accb51b2e0b541eb83d907aa07ec17b82cf1a8e0f0433b83c302d206541fd870b022e367c29e858c910332d444084e309f2349c6cb4881807622045f58d2f17d600ec60983d707b20bc45e74beb990e00a2440c8811a4e33fc12e8ca919b922061eb83d9110219dc167488187b20f541b182fd007632d41eb83d5044609040fd8d4b0f7e2fac43186a308621c2c6c386711b26220427b8d3f197a364261dc3d707b20b3c61a85d91876097461842d581da0b526b7cd27184534be17e81fb0f82204c8674bcf979e34ba6a5c2fd1a9607ea693c3d707b22f3a682cced196a0af40148d53188a00dc6938d051a9607ec6b4c22519d1352e33c84e501e21eec3e087bf105a1eac43183fb0236150c3504d2785fa4a52682c2bd252933b61eb83d923e9331e0fd8c87844a089c6724c49867a0d545024c3b87ae0f6c9494c1383f62fce65c87c097cf33345f0c28d19d12f6e1eb83db0c624a4a5e1c0850aba11023ccc27504d233023cbc14b023501c6156916c805300a493c83d907b6) (ReplayFast.packedGroup 6 0x2ecc5d3529da466095a94bd0bd039d4a5602b805506592fae0078beaa5271d543b186eca5230de46974f0d85d23c32947c183015542ce02190b29ed73dac6e584251b993dae21684331ed54a2e2198dd2a513018c894528586fe024c331527d811a0a8a93cc1e921e942ce0c790b2a4a3007c055524b8b361ce2922c0a7079548e608084d0a44f01648945225886637228f9c0ed024947560ad8388a37f02dc15151ab95e20ecc58351a7816e0794074478d810a1e328d2c059083946663348d92a313462413c82771c85462671a827b1ecd34160778d048f1b07c43c646c58b561b128bfc75d244945c60ef9170859317741644c778bc631da52dc57714b544fe0eb9250a173077c8c44f058b0e3c12449c4af22fd1ebe1ce87ae84330864449489185d222426b7c2af2171355e0818d6e9a3744fc6ab4cd98af2346a584c03719b11d9e27087668edb0f5c3b64aff96122bfa8cbc3d3251145de2ce91968ca7166c329516d8f1243d26c3c13f1b0d1e462fc8790a29b165c913510783aa469a881c1d7234943862cb917689731df425c50dd81724372855c5af2155432e0d981bf01cd3f46138825d1fa1431e15682ab11e142e6155889ea10b0f0c1e5903782b60e325cdc4e5173540d633182529ed31b5c8f94efd8c02180c3b745938b263bf2780c6c30621209604680890e8112262db882509113bf625e856d82ba15b24dbc9b7094a12845c949b79396127c4db46918ec61d7434891389b8b1bfc6e24ee580c2106a771c1bd036a065a6e2c15d098e165c2b64db98c66113a6cfc24100fd365e2ce8597099d364e304841c9b2301740e74d87842a0caa5b8c4a116e12d562508b549aff35fc17282fd206d35fe78082e71dc935d66ba82e705ca3bea6bacee305fa40d26b7c1c3038235a634482d29ac316cc05c81ce91a3233c46885e097671b6c92192449293252429e895283bb169c2d58bb283b307640ee89d09aaf3da45328f690a6e2eca6a9cefd1f160bf48424d4b8cc217826a3c4af10fd34fe3ae87ca9a5f023412c4d278eaa1d7439c41618b5e05821f7c1e707dd34863b48757095e19d268dc1531a2f075c0bb4d0d867a0cec5324d09839a06ec62f4b9b806e0bf45cd4cdf9b0a2fe466f4d058cf60b0267ac2fd05d231b23b3c0f10ecd33ce0c791d499db1a0c2684cdd8d0a1ada66dcbfd02de324a66cc2f103f5332e6658c6d05ee342a665c2e505c231d2265c5b10b5e132a54dc5b10b662a6a650c5b10b6633bc2108ca0998f003c8584cc384ea328265ec18f23a1170627286a0858703ac0f887b9058618842e0411b806e046a65cc5b10b662f942108bd0996b023412b4c9999320b641758d0a9933347c16f8d06972b2e2c2c08b949923015c91b4c8d862e0b3a643c5af0b66023c2274c178326049a600cc0117f2305a641c18f079531fe6c0855d1b29222e27e8a968f6b1ed44454c778e221a72635c6790d41318e2598b8c98b30a041338cda98ab19441e54c5381f60492622c4611ad531065ff8c808b47064c2d7850b0b4530ee3188258986f13fc4f54a9b98c2108464047318d0a142c398479397462e9c2bc8a9a801715741fc8bc3103a1e4c41987b7001612ea3c6c3f9182603d43c64c35807e08ec57a4c318b6216cc65f84211af12a962d885af1549308e2fb90b0983f323c1398cf4983317e49414c138aba20f2606c68501f60b4a2a7c5550a9d2e6e33c8b9b21951e36419878c8997132c89980190ba6441a604c623106220cc40d8811088200044374c058e222e925ffc5b10b6622023c7c78f10212fee28189ea953b16bc54e8ba50af22ea25fcc5af0b662fce04a863b089d168e39a85a297db1a141694beb802e02aa5f3c5391449288e2d78a22969716bc5a54be18b6216bc4f24bdb8b6216bc2d984190836174400b844e979f0cb41b24b9ba29a1a8a5b3ca67144a1a645324a638946078405782bb22e11e5e3cb8b6714be16145314b678af215fc5334b4b949e29442bc89e0964b43d484d4b1b816246aa58bc46b0e712c262d885af0aee16045cd4aff8b6216bc5cf857517612bee37a885d23ed2be636d85b10aaa490a57ac05700f92a9607e84d093d716c42d789ea952f1a0c89949eb81fa132a4f2c4032205271e17e81fa9103016420d47e18aee2a5a3e3c3af074628d23ccc7770de246623cbc9e513d6279a3c8c50108191db63c090e08e6f271c94545c186da09622dcc7ab106a046c2a183fa84170144105455b8ab60b9c1748db48ab736e417e8dc48a0b156c25a44e7862e087a1e2c31705a10dbe36b923885ab1f04409824b807617b4203420585aa096c102836f04960f1428284e705be0b9462044e78bda00ec26984e717e61f82273c5ed0076134c27345058bda00ec2698c371a120bdc27344f98aae2a92273cbf30ed90f162828c0c84970dbc10282d504b6092c1e285c109cd0f162f6803b07ae0f541e28ca909ce49f42dc44e78bda00ec2698bf30bda00ec6638028878b134c0148c0517f2302407782e5044e07ec3e087ab0f2d092e16a836f0bda00ec10284d304b61cdc6028bf901de0b941258c23078a431c273424b8cf60b94077802909f2092a39bc2d5040a1e4458d851907ae0f5439b47918f2232a45848cd88f2332a43cc45c1962e30dc17e8d1a8b7316e462a82e51a2d16e62dc82691861)) (q (ReplayFast.packedGroup 6 0x269c3f98131057e27241b98dc50ffa27340aa9196931f24042ab8b0d055e27544e8898f0a92270a4c7c2af13a21974906898ea13f0edc8d18b13a13e49924c7c3b70ca60abc4e881d9116622d489c910310921fd48d189ab21e6289c4e6898f04f6296a586c5570cbe4cb2582c903160a240c97682bb160615544814b05855e0ab42aa89b2932b005c20e49039206265415d8b0492070abc15689b49203197c2ab93351626194c48089032272152498a8b0ca66b155c15792eea5971d541ac9331259543ce0b290f2a667163c92e53318eaa1d8c1ac82c721ea06d41944aed86862bb2997cea304c63ae2996c55316254cae31a8254a65315345d353278de61dcc3f94e2784ea09cc7134f0784ea3c1a879c58f21e54c961318f22a64709cc7364e73a49239ca765c27504ba3b2a6efcddf04663c5a990c01b08394c7e6bf817b085635d298ec1f304854c6e98a9138a197167c0f284af014e1944925847f219614340cb5319895e029c2d0865108fe49dc072531786520c9c09f821ca62b1aac925c75d0eaa492a989c4af02ad4c460e280e886df050c25f832d255e0dba0abc0a70b3a039407390cb02ae065c01f9258a61f0714073524b8ca2492a986c4af01c94c2e25f852ca613194439c530783ca02e405393058956039a981c4c3088615a297cc04302494bde31a8cb49a970d6493c46658cca352a95dc347144d4aa635486eca52b12fc942c52d0a52050420e523d88060ffc29451cd857a0e228dfc1f708061a3c2f0485386b247341078852a30300f403e515583ea07cc8df4fb3a15e14ba35dc6830d752c5639a86b896172c549424b079eea08947d94af1a5ee0abc5814ab1893e2c024fbcaf1055e266a439c49f158d1f9615f86c3060221cc3f281a713ed21ce18087e50fce1fd443983750e861b7a42ec2bf10b927de3f58f009113222415c82ab1329222655882af1315194e3ae875513ee194c444865f160e284c155861b13f92c1e30c924093ef22244fb865f142e0aac30d8a009113186c4444ad18122095a444c8890cbe2ace2a98aae9323264415682ab15a1264658382b71565222630c91811112264488781e90cba197c2e585c7252a186c8aa8b0b055648f4921529593ee4a52950c557176d4a562a9855717753f662b881bd0a612c2e0f4875524f21d8c1dd836702864a8495d85309113197c444875d0eaa194c5854b1584ea3f62585c65f13ee154c58a48898aa6153458546978d2e1a6450f41758de2054c38d888902e93f667ec825d1f1927de30c861b252a197c4fb89fd0556284a4fbd2952302197432f85f10cd64be415589ff13ee127c954869913dd4be65058a15093e4aa434c8a02a52b186494a865f2606186c557caaf05564be2557cb03056e2aba981d2950c36197c2aa92a6a6031bcc1b952958c3226448c08553252a0aac30d92ff8aae2ba294ac65f15ee197c589869903d21d5493c910f0cbe172c32785f10c364aa494a8aaea553421c13a8f8ea52b07e49548f95014a4a5297eca13055a290297dd2fb056e0aac50452fb93da0ab44fa52f9855a2b32953d2a7056e0aac58252a795620ab456752a18ed61da43b192af083a0cb400c805d254146062578990a2ab46048aa4de984ba37a284ad095254d4bde4d992f5855a264a979c961055a25a28bcc2af15e116662cc9178a5bf4b7c50452f186f20952977c55313a14bb62aa8992931f04344c752eb8aae2c4a952c7a50ff9264630d92a493071554513497da5d625f415b82ab132125f6975897d055a260a975c2b905760abc55552a5a54a0ae4155865f12c2154c4c952e98aa62622973c14306594a9695289890aa6257a952c65f055e27b42a98aae931f0ed4963497f92fe0ae4155898e92ff25fc1578aa8a4fb2acc157898c8cc749f43314afb87a22bea42ac8550b6d3cb679682611c8935fe6bf8f8f1d660ba47a6417b82f64a92725d2e71c66097472552e784e6098479052e584c238da950d2a1039d4b8e02c849490bb21741b952d3a5a6290296cc55325b14afe0de832ca2c7075c1cf9162a1e31df487884b89aeb35d495f52e19d9a097475d50bfa17e1a8a96fc55316054b762a88a24a5b70a8c0e752d98aa2290a96bc03b080d4b5605290aca5a7155c5c352d18206073a70bc4251c2d4b3e0a1832aa59b00ec0fd52cb87da43d40f383c8a5931d743aa8ec5877a1cf2105c5ff04153af675e82e71d89419608192a09c3327d46fec553159936f66de8e19084a38526dec433085a41922adc9f50a7a2b2a0bdc55b1b7a0b946fe417982f206840bd47b58b4e1ed489f52c78b0a440c87e817a8f5f1dd43d75199a55e018c8cc52c582be1afa4ccd2c51332258c19b896493330d0c1a78998a58b269c513833512e94b0e9248f58a55b017c10f4dbf846e08ac6df52a7a54e4ab2960c2e91d454afe7be8eaf05d23d2a947c08b251d4af669783b901014aee7ce832ca5733dbc13d8e36a56f09ec7bd52958ed61da43b1807d06ce006487592a125294ad67c6827b1c794ace26080269edb3db421a842f1b953db67b684331b9d4ac60b2838ca55f018c10e52ad9e560984721527d817649f2955c2631b814aa62f8881f08623752953c27b04c638b2952c55b1ba94a167c682631e510a8e0df928505454a8e1968366a5430dec16952418aa6490294fcd1b020a) (ReplayFast.packedGroup 6 0x2404d506b8c16086a806c53715c1395613e8e549fb340b413490969fa309bc1418f229f831464480405184ca36aa006c051001923ce45d88f30a7a23da6ebc2351bad3ef61178f0a9f67182c10e4f09a11217ac2f6900c9e0319ec3514e97a01a13c47694873901a205c220436f955e21cc15582b706dd21ce24f8873155b0ab45564de99bf235866e182691bc52c4e58990091ac237c2589cb131ac2108c6f94b13962637d26b0c42b0862401a5d9cbb31a9710d42178df0976737d421990089713407c1348fbe950725dc42e80e91ac225721cac3951505151e2a3853f0aa22b825b8cb710aa2154c4ff4b71a5fe27f25b6c29f11f12d9e027804d1f3d2d8671b84271c71276e34789da96bb17948354b13884e403a586d1f120152c1695a82751d2e09cc95a4aef9e760a047314ae995de2ba2581cfbb04d23cd257dcf3704d23ef2577d08b1f8209947a04ae99f72400c1348f329507054412449c395060d544e14ae38ec6182494283a895133434544835514612406920890114a2152c5324adb86aa0cf446141d983b22942558c09f25a92a1e5588397075e2a1a558cb6d072a2a9a541ca83067627a2544cd0d16b9285e78081a706e928462c88738941f128454a420d80a20832505c58722e5282658991a087370e6c1ce8a90940f0e9c08241eb831607aa4edc107099d266e4cd89db136a0d3c4b449db868e0d244ba499b944e266c1aa8962934f00f403c49a5934e4a1c1aa83431349269e4da89750676269a244c7750911019620b806493b315444b949bb893e26ea4eacb711365274607e850e933b127c4ce49cd894224ea4e4c75d0ec63f624e1c9df067a276a4dcc4af08f1058e0b192c49357254c2a988d6820707dc08186be87472a345b083a31711263e260852c92f73da408243a98c121062082c105248d0b266c382c8874f48f47d9439187220e9c1d48a8892ef06d4988408b811602240e749718ed61da414f82a125b525ae3b5876926562b4486d412b801e04aa4b3c989093e26124b2c37b0599257602e841c91f737a46e948f98c6a095a329c22d1e36098c784454795d214e457143fd8126073a1b7cab11605076629d8a4c803b007432d86530c3d007600e836f0cbe4bf42a88a15055a290a00ec65f03b2443c00e83bb26561d540f492790cba0dbc32884af04822c2c07481c5016a364c1fe8a4b093e29921fec6590cb60dbc329876307fa4c5429788d10a762eca1fec52f24822eca00ec65f03b219741b7801d1496299424f81e90cb21dac3ae87690ec612bc90990cd161500763aa865303b207a46a59279065e0dbc47c88fb2142196432d865d0caa1d8c25780a70a8e167400e80e70d6e364c0e2852f07fa23440ab88db118a230c99388c091f70dbc47d89498aa2299a47dc75503b2443c1e488f90ca6197c6a5838f06de15443b9865d0caa292450988d511a628c451285ad07a644e436190f30f2e297c378912d224123e63aa88f903b249e425780a70482039247cc1d9095e197c0ec81e90cb20dbc90988f924822d9a47cc1270d720dbc970924114a2279c08a8a2490bb06cc8e3436f961a0aac0ec855706de079442e88fb11f22ba42a4931315b521761b781d910ba432c1b7885d2632076242ec65306de07642ab885d120124d628885190d061ada42ec1e50cba1d8c25780a70b3a00740738d93038a14bc2a386b707fa252498943fd88060ff4287454783ca17742ef931286df155c58682ab03b2197c32987551202151c95388fb11f249e4887913906ce4c5447c88fb2272196c3b183c915d20b1c29e836f15c5151e2ab8901161a0ab40ec86530a8e24d4257885c926b24d4499931a90bb07643aa927903d219743b1824101d2071405a8d930a5e041492145478aae196432e8b0d055a076432f885d151e0f2c2a39211095e226c7b18cb504e639f242ec1d9095e194c0ec910f079207a432f865924260094480875524f21d744ae9095048202940748125037e21741c6913d03ee49624aec76b0eba1da43b190cc804b00940119187227124062ab8553265122fe1a78ab691373f447b1825f1e51217688e86b68fe707d40fb892f2562246a3bcc58f0ad1151e1d883b71661121e0da930e83b3194c0ec8487055e25d444c889b22721de44b98547262a25b23bcc48703b20abc3298899113644e4155895f12ea197c45a89770fe625743bc89728fe725dc3b9865d12d616b41e987550caa42848d78967071e258c96586f3048e2594361885c8ef3076424382af12ea1dcc32e896b0b5a194c44c889b22720aac4af83d30cbe22d432a876303ae1de44b3933112ca1b0c2a3853b12da25bc87984bf0a5a25c409781530de22bba3bcc5852346427c3fe827b0f66458a243c65f03b228545098653117a22fc4b09139057227b445a84870a8e4c5450644878cba282c3bc85ad117a22fc89c87550caa285c24389d903ce42848d7916d140e0e3c50192cb065e1bcc50287f30d86283c57d8dc51421121e0f0865d1416128c05788bd117e44e43ae8655076e026488192c71092212c41190fb090e336489f84371422053c2b884c31406045450648b5a5e60abc15d8a0883b3194c480865f160a155c58682af116622d489c89d50cba26e444487550caa07644e88775131e25ec0f390a1235e45b44d5838f144e4b2c19786f3048e)))) (q (q (q (ReplayFast.packedGroup 6 0x181493485708c9712746bb4595819e110c21e85f7093a10a421a85951ac62f8c27d840c8b2b033c22185f7093a181420f800f00ba42c468087ca887b033c221843c8ae310d42178bdc887b16ac2d3864b019e17dc21e849d0b2a326c2b881bf0f9634045ce869b1681326e24e80cf0b56169c3258945128e17dc3ae917b0dfd2c460de81c51a7e15c2325c0cf093a1ec432587630eba1234930852c8c971274067864b038a123a325c49d0f62033c296875b035e123e22187ca835f06fc2478570819f17dc2d685a90b56169c24e80cf129e2eb45c9894d035e1ec420a8c9b162214b43a986cf0bc2192c33a4c9b8b4e16a42d6865d17252c462d485a7129e25342d58bad0b5a2e4c20a85a5038e149c884882a8f6314ac29481c50ec612620d7c43d0b52169c5dc81af0f62326a4e5c5a90b4e20ae5db855714bd1ec606785a90b4e16ac5d686cb0a5a25342d68b93129e1ec441589cb08aa144a4e5c047088e42ba415c5a90b4e16ac5d685ad1726033c365852d038a127467547b18b4e16a42178435019e16ac5d686cb14be14b40a090c916b614545ee803f00f201f4929824117060cec69141af8b52169c6d140cf880617dc21e85ad0b5216940d581a5035e16ac2d3849d175a2e4c4a68d99082e1054292913d23e606fc0db81cb017202f424780c313962c4441592b30026473c2f084cf0c9221ec8bb847908ea2ee455080970ae60abc9578a5f0f6201ac06751cf8b5216942d391cf0d0e4c3e3c28bb6a567169c2d4894d0b562eb42018027098203f45d082af09d920ae2d385a9129a16ac5d6840310564acc858482b8b52169c205804700822e84415806b14bd47ce2d685a90b4e2e4c24e913d0f9616ac5d68d990a4a10544a684030bee169422285e10d16473c5db87850c3a1dbc97e8ae707b600a45ad81ff1621473e2d485a70b562eb425f854b174144f62d485a70b562eb44a685ad1726100c2fb913ca353153452f4d998b4e16a44a685ad172616ac5d684030bee12746cc8499227b199425f8da394be36862a68ba09b33169c2d4894d0b5a2e4c2d58bad0bee12740e292030a5e1d8c36784931b0711142f04531892612543b181c50a61165624e8d5d0b56169c2ca8bb49aef19742494d63892612543ae91ce9abb15a42b5875d23b1326e64d8bb69a63163c4a14d018b56169c4a285ad172216a45d689470eba199426187789393272424946ff8dfe1c0c2f04ceb8cba1f2a64dc699168531e605c849898b70d3c5a14c258c061b3c2f04bf58f0219d25e2c04123512c260238503216120fe02290b0905713c45e2467d906a21aa2fbc5f3085e31e42f78d5d04ea33aa25bc08d004d10f621e842f1ac510f633e84b7184a2fd462d80410bee368c2d685a90b4e10a46bb84591b06188c21e882110321f0c41484a7018a44f411182411a62326c2f38b08896f49dc5fa8c5b096e20ac2d685a7261d12de26985a90b4e20cc42184b71b3213ec6d0816f0b1512de2d485ab01e212da2fbc5ad0b52169c2fb847121623094236845709a636846c1816f010a162c21f8817107d2fd62178d6317ea368c2388c251a0209cc64d4bf5885e358c2f98bf51b06011c85885ad0b52188c21e881d10664c4c41f80470b56169c26985090a0636846cc858b096e05a48f953138b5a16a440b843d087e188c0428da308e23092988c0fd004d2fd62178d6317ea368c22c8c250502326a987c4a7019634025fac42f08ae358a33ec43517e90b0633e82c0a6171e0c1f653038c461102878c1e321e14bfe35386ad0cc94bf61ec86cd0edd0f9615d83e4a12312b405b928902593cb630c86130bc12ade15582ad156d395e796827304ba395a770d09104413ab675682fd05ce3b82646c68919194bce037806d12c5480e369852e9e930e049014ead9d5a0ba47a452cb8cbe04b496582a4a5db17442e4861ea5c31a2416752db884a37ca94bd29702594b5600b80bb043e04b2343c68b0d0e1dba967c6cf0ede1a2c29852cb81760962963d1290c0a2574031812ca58b181c10f52c18c0e4ac41ad821ea56b1a0433f876ea56308f48a04b158dd22c52957c1d3076e02640bb52878dfe4c0a932c6fd07190f960ef83ad07c9491e3c290e2853302c414c52438cae07fc43a46c98d921b1c2f052418f0e49e2909c77f0e713c7e9608f1ea4231b2c297520d808a30b28f8c019083947ae317844e8cd3472c15486690751471e93380272292015c1545199802a006c03d4ced8a3233b4288519783be0f928c6c6830991461e2eb9320a2e701ec02980590931453620c841f00ba1f2a89ec05900f544b63ae87510ce9448630c861321f1447658d91b3104e1f6a86dc6150c3643e208fc5ed09c603c49374119823e000c08c50cba2da06dc096460987fe1822543c351067228c21d1ca8707452e6e2f58b9a80e3078c0384e97a12a3a5a5aec63f16b9427e367930aa12f195c8c645998df61662845c6d7259d40b630892ae9fa31c0c8a644c5a3d613122dcc0f10b71112e8f5844a9e27184c789460b8c164662304c6090bc1153e009801900f907662a781d89d2f40b47ec909704ce399a276ce9709da13bc76e426d84da3c0c71a82691c993c0e1408fd09de7005400d807c911f01646c944d7911e3bcc27784d71e052a2e5bc8a8b0af22dda844c609091a469204dc16f023a) (ReplayFast.packedGroup 6 0x43d419787f90fde04e4526911314aa49344fc914f071e06a4506865f0e820a940e290a524210a168898a5507c6294c0f3924d13f21e1c87a832f07e628b48508a37229e0e3c50f82bf0352283437981f906e61fe43fe87fb0fd221443e88301050a1c4431f870d248e351c528849d12da07842db41a98de60aac0ff824703520dcc3a587fb0fb20a521f1d11314aa287c1f18a2d052628dc1dc91ae87c70f8c2b6c1e722d90f8e8898a55143e1a5c36d86b906b227e40fc8f4305720aac4b68d4714190a4e1ce83e283530e843798247052606a40d68377249e0c4a1fec25301220ff2149c3a1048e1bcc14987d70faa1fbc3fb92010625159e11382291bd90b066eb8f9881eb03d416045319d5a40cc1728ef48a4b03f429644c79ed240b4845413b87b204ec96886cd065112362468d5b19d209ec13187a918211236674848d194e097c6664491803e0044092448d9a6a12346748ca704c23332246c3d707aa304464f820488ef1e1433a44038806324a006c1ef001911362d885b3021d10f623284158ed21d5c33a440d847e3242201c40319ae097467c44038ed207342d885b3080633e41398c1d242e0aa4238846b084235646c584231ae1100e6ce827519f1100633c84ba87c70cdc15f86c30de61dcc34c83e310e21b7a1f1c7eb0fea285a0eed02d01864a220d5c1b521e9069635886a90bc1043e3028418819f069408781ab0bee033c85881af801e44a2067c5a7021e16b42fb893d127616ac5c885a91726033c28384bd0816112422586d3037a481a0d5c5f70b5a169c087893d127616ac5c885a91726033c0d28bcb081a1e4428384c7246906960878571244e2efa087c5f7093a043c0d281ab019e4774396858f0d7906962d385a9035e069462d8a5e838f07a41f541a5835e077408785a9034a169c3c087891772071c5c141dd819e1a4c3a687450dbd071e43b880907c62d0a0d7c10f0b52169c98741ab8356033c2d485a714be06bc35492a0835f16a42d38da08357033c341810f0eaa1d4424e8443092606bc3e5410f819e127408781ab03ba1a0c33f81c708022c442964401819e16a42d38ba10d52272a0e3c0cf03ba1a0c0d585a5093a071c24687b083bb17dc24e81ab082a10040ee810f0b4a169c698843c8803100c20083ff139110f6332843d0c961bfc2f0844d0f96072c248876e882b07740d5810f019e16a42d3849d129e2e844a684fd0f6210542fb85e10c9243020eec1ab019e16a42d285a703ba253c4a684770a4a105424681c70bee360a292c1ab019e127429286830f6114960d581dd0b52169c2fb8477129a253c24e866509320714222859488ef169c2d481dd129a253c0d580cf093a11dc292853109261a0c332452583ba16a408785a71742033c29286a9105511de067849d0bf211da292c5a703ba16a40d58415129a253c06785f10bc2192486141dd8356043c06785a7093a110c6ae8d6308061a0c25e8415128607748ed87030dfe2e5c23bc5f508e9077606786610be218220d5c1ab021e169c2d58b9d128a251c2d48bad019e127423b92870886357428084750bea19948ec81dc88ef16a42d385ab175a110c2d485a70b562eb424e86051ac5077637f85e1089a15ba0d5c5ab0b4e043c5ce85a90b1e2eb2088c6810d0615b2087c52508ee16ac2d38a5908ee07742d485a70b562eb4067810f153e2d0408881ab176a42ac94c8bbd0d6906ae38585ab0b4e11dc06781dd021e2a7c2d48bad09a617dc35e868121c1043e2d585a7168216ac2d3856716fe0f54087816909a61a4c3a481ab034a1d1409386b5176a0ed450546b58b56169c4a289470b522eb42d286fb25fe4bf43b78b590dc60cd461e4567821e05a42d585a7128a251c2d48bad09a61d242d281ab034a1d141ee8567176a1bec97f8b41024e0d1c5de8c3d0dc61dba2b3c69314160ed41d78b2a891f1814934447789a6123c0e281cb017211dc29280cf0b5216942d38bb70cba4ad436580cf0a5a133c009919d0cba12742b8861d22e5149624784d3019e17c40e585a5019e197495a86db22d61ad2248c75b0a4a06ba23bc4d31202124424e8443092610541ff848f0396169406792b5018202e40e284d30d961dbc3818b970a5a159c23b89a70ae1124624781c50ec612442974a0b8b0e474c5054b978bf242c400a85e0891f16a42d391a9093a197424741c7a56a1a0c33f81c70a5910f62e985d7082a192a067c0cf0bee16b42d585a7087a2e4449d893d172e2efc5e08bcb081a163c25e84c78da6112637f84c70bc211242b44bcb885210d45f14bc18b4e16b421e8b970b562e440679235171a153452444c7898e2f2a5cbc5a70b5a10f42d58b910c0a2f045cb8bcb8d9e4a125cbc5a70b5a10f449e893b0b562e4406785f70dfe17845e092850d962e5c5e5877988921de25e5c5a70b5a152c5c64bc1883a003c8d280cf0bee12f485885708c9719942498499089a07142cad2030bc110f621e80cf0b2a131c25e84030bee12743258bbf2162110c00a866509252efe214842f1a99192e06784430b2a105421e80cf098e12f420185f7093a192c20690b1002a011433286ff0f9606fc2b7846d086a2f045e5828117dd192e24e8595082a10f429280cf097a100c2fb842f0ae219743e580b9177e169448087850c3a1dbc8cc86fe8b2b033c221864b0b2a)) (q (ReplayFast.packedGroup 6 0xd1c19a8abc8c5718ac316876e8d6b0aec56644c5898a0fc2358c29d237230ea34bc6670bc218c43a0467f936a0adc4c546618c5618c48b746558b924a6a325cf4907d21dba2fbc13d0b2917d6365898e8b731a9c35685e08b6f29141ce8a348b570cd457e44b783ea01641ff803d096d1656365852c87d718c41f54531936614ec4d844c5836e0aa203bc0771479112e26d85b887d730ec12a809105510ebe05b82a8873702e432e84ad0f950e463188d2e86e70e3c1b9827123110dce43c8f4104fa399a18fc6d725cd0c567f382e51db90c4e2988f7082730e7415f91f7249e04e206fc1cf01be01fa186c6190d910ba602b823f00f90a2617382f905fa3b7a122c24505ca0bdc81842459de20b7c77342138b92176435e41a7a2361ada0d1ca7707220e6c54241a18b6246d2062c1a114860aec4ba80c50f02068a0d0c0c50f0206840d1c651245d068606287810ca2438c4ba82b913fe197c06287812226299442988d711b2388451389e9076206841dd86510c3618545198a39057e436c1ed854514a6166c39c86ab059e17840d184530c7a09148eb8a610b5e15a48c8876e834739ac13a8e3083434c2c8d681b7047a0aa2097c5d30b96187a062c0c5148604bc15d8974825f04bc4f4819f816e05860f280a718bd04be257812f036a29a40628a43075e299432f80b70e82091415488d911ae0684109819f01ca025c0d1816114c2475c51c861b049e1784082909f1201068e52183af0cbe02dc154820f0b0a16520d0c0c514860adc4ff419f8cbe02dc11f82a882c3127c8518a4a825f0314521865f016e0aa415b89ff095e08fc07440c594d2299432f83db11b2235c0628975016e07a41548741025e058437786f30de228e4530824d0b5e05940e7805f033e27a4881849d01ce03a401e8027215e040468d925d0b1e294a0cfc05f03d202dc1ed83b907d60e2418d80ff06ce051411d90ff033d058632f80b70e82091451382a903d229a453288d707660c4c0b089e9062a220c43e87ef0fea21fc24e81a1089644aa0d0c1fd034606841bb8a39077242841f58757207a0cbc91582bd063e0c3451941618766197c05b8741048a0aa40fe877507b6236446b858522061c7424e8883110e221407380e90fde1ecc3e88097104a00f402b913f19b205e41448027034e298417282f1061a05848568a32825f03144ba8a6514d2213442587ef10d20ba44f4812f062b289c32f80b7055207a4534877511ae0ecc189871d0ae616049118a5302ba029c8bb925f033e065c1dc8c35098a49e2097c6ef0de628e40ad83b9239a04ba174c84b10d221243fa884d0fde197c0628975016e1d041228a2714d229943ba858523420ed451c831323fe1c74530816505d204ba189c63f246104be32f80b7055207f40f483db0e8e1bc453085af039e04bc18a837285d329a432f80c512ea02dc51383b514ca161442590fb055207a43ba83db05d21d1c3788a610b5e073c1898179012e12bc88a4313825e21343f781fd05b60c4c1b9ca3306360a5a174c3b510d243ec38e871b04f60ba40bc40c594ca078453487750cbe235c15c89ff10a628cc25280c513d246bc0f383b9071e45b45138a39065e0afc37983730b6e112e2b985812446294c0ae9177089604121b9c84d10921fbc3fa837506e6069c122830d03fa0a92062c4a514d205a488190fd14d227a41db8585018a388442987890cbe33648b1817914c228e48748a27022a294c2d590f30c2a1b622d5c4bd2665165659090f08ae3050c36b90d5065a083c1b543fd8cf203c465143e3807e4c4214ac4eb09d23b720d6c36b065506a62db883b0ac901de0d6896d052a27e403b806d07c501de14a89f9143e07e40d6896d035227841fe8077002e02ac90543fd835a25b40d489e1052a27e401e920a87c70a544fc8a1f03f206b44b6829522c227e2187c1f91b850a5614a861d14a5034615780ad01a10c063c483ec852b1b6c48041ad835a240211cc2e91e8506b650f925313f21e1c0d6824503d207e493c9169052a0fcc1978a0d145a07fc14d8a4704720a6214dc1e911250a5e3c49278835b06b40f483f312010a166158cf5193906b60f481a913c20f5446588cd145a0a1452a8783221e49e40938a1f071e0eec1978a3702a20afc1b887f90ff61fbc3ec8139149a16c414d8311061e06b409781fd228e28341fe81ff13f2494c52990db052e1dbc36986cf22960b3c15f8fb51f8e09d478f87e4852f195400e829685370a1452a878324f20cbc5168a1f221e0eec51b82bf035227840a8838f06e21fe43f78139149a16c43fd87d91196233436086c314a6494c4fc829b1e26283211cc7cd04710a1638581a9221e0a1418092530792049c50f8a530d721a6476e8fc306f23f9c1728f42860327e418081f9143d0c064fc8285145a0c0450681ff224e3c2a14dc1ff061a0c3c0d6874b05350a1614a8285060312bc32f80b70552454c87b4295941a0aac4fc8285a4a624020d4c1e7222629541f18a530f0e287c92690f507e642848a789f9065e28b451b838f057e06a450682850572351c4b64285a22629541f18a5303ce49344fc878721ea0cbc1f98a2d214228dc8a7838f143e0afc0d48a0d03f20f541428245052a47dc52785af0cbe0a946468f2e852b0a1412283e314a6287c3c390a1146e079c1f98a2d057e) (ReplayFast.packedGroup 6 0x53c1c386ef051e09240ed83ed8c7e2ba20edd19b03b622e2193c84d11d10a460fa828f03e60c1c14883ed06130a3c0fa83091e463f5413a8ae886131cb40fa828d15d10a460fb81f5070a056c04b805111c606c4383892f0afe1dcc488814f070e1bbc147872d07a607cc239902f1fa63ebc498830905221dd43da430790fe0a3e0d8805103ee07d41d683b711261f5c47141b180a207dc0fa893703620e4c1d589290fae23b20d8c72d00a224dc15681f5036223f414781ff12321dcc8db8928851f1cb40288937055a0c9a0d8c72d0bbe07dc2e781f5121a06c449482471f8a3c8c15f82e712323f5c46e86b683631cb40288937055a07d47dc8307065e014449b872d055a07dc0fa838502b623b40ea83e1100e1c1c4a885a90ee624640a78051126e23b40ea890d0e5a0f4c01181f3002a236c0928131021a06c41478ebe860f1cb40288937055a07dc0fa8875048e24a438383850ee6056c4a8814f123223b42d481d5121a0cc4183880707c121d6028893703ee07cc0fa8f971f8a3f24182891911ba256c1aa88da860f1cb41e981f703e607d4198902b1f4e3f24183828f0361164e37786f10de6164c491430b90021f4c40383d3015a077c43a830b0361239e3bb9197220e227219ec33b067a235a46fc72d03e607d47998f23051a3c4246ec1f703e60d7436648ad925215dc491484d8aee23aa404c5850afe2532187c1f703e60c3a3b9c1f703e607d41c383850eb64afa1f6cf971e2209a47d843b58e5a07cc0fa824707423e5a028d10f00a10e76053887e80a301441ce80510bbe07dc2e78f450fa21ada1cec90b07da1e1c4734051873a01442ef85cf06be1adc1da91af11be0edc45643b583ee008c00a91af024a1dcc456439d80a2236c1ce895b0aaa255a1cec35f0fa10c3e1ad86cc80a30e74028830f00da0ed4456430f917a227a028c39d002a006c03d872d1ade07dc01081f510120c3c05580510e421fae470809911490c3e0fb81f50fd6005400d807b101223bc187890690131cb40fa83a1048e37921cec015003601ec3968d6f073a07dc0fa88b7109a078425288090f3e1f4c46e87eb1252091c6f38b1b095224fa46ec8b7004207d400a80ab11da026402843b583ee07d41db83a111de1fac46e439d92ae22b448581f703ea0e741da89250fd623aa456c021002a46bc055887e8a47148c45648ff9132155445948e793062302396c72d03e607d483448d9a4ca0f021f2c77707c92356463853d125923460fb81f5206d2336466894d11d615f44a148cd919a23a42ba88e6919b15e42c1894091970e4c1d588e0917b01b40378898912724dc1d0891a910f4c947b3487f83ea21fc44188859c6a0984791488384ba09cc726487f83ea47923a1c1f720c23d94173902e8e5b23fc2a988bc864f07cc7cd41ab864e0c943a981aa8e430e140d9872d070d1c1e0b287068e3f1c843a1871e90fb262c4c3853b131121e6303823f226921de1c4838510e718e465a4871a4ea036c868805500a62b1242ac2951db1212e020807a9077212c41d842f1c2d21462e687010e0a3cb2426c8fd00da22da425c83b1c2210a4709483b885a10d421990628b0f15f42c3858317711c1e0fb81f50e0e0e32415cddb1f5a109c7d54809815a0abc06942c18ace0b023fcc2bb23791fbe7518ec905ce3b323f5c3b90fad1fa672585da8db33edc79882691fed17761a58357144d176e7db8f3104ce396a0bac57903ae1dd40ba45d58822425a2e6c5d50fd217322eac5390b9b173436c85d50aa6155c4aa45d58db223542a888d88b9b251c2ee85cd0bb617542a988d08fd3150446a47e58bda4b32366c6cd064d1f163e2820c8faf056c1c247d18f0e0fb23e6c50b08f91d463ad87510dd908362ff820c810f021c314887287ff18fc7ec428987720ffa122c28904891ea618e821e8f072d1c66c472d8ea20fc2028cdb100a236a236fcfe3204e0b9c79f46d98d9648f2308d1bd23262c6a1ffd03d229d0e0e1ad86cd065206d41f940df97fe1b641ed86df0e5a0e0c3c2876f01be1ea21c1c6d90dbe01fc05b87830706451c852861121224a243d887cb0e8e1e248f183ff06d6435416383792276193c8c4472d8c1a1cb48d290a523d10ffe36c83ff0f511ad635a89888ae31e248d6864b21e90ffe1ff86d90f06429436f83db17fe1cb406f876f0f021e241c192330f621844138827304ea15c461d83c31cfd15c619790d506f2451473f43ff8dbe1b641ed8bff214a1cb406f876f0f121e0c2b886df0db2429494487b107061e0c25490d523c60de4138932281bf1b7c1c186390dbe0e0c3c1926707b62ffc1ff80de870741a40eec1dd0e81037e0ee8611214a050c919825922fe0e0c06f47b180b246022b8d1010ae11ea68a3807e8f07472c8f488808ee71dcc17c82448ee71dcc75d82e31d4d1dce17082fb1ea11d3655d855313dd1d2e2ab92dc8e9307a41f946d98db201fa267c687099d1d1e33a860522891d16195872d8c1a1b5c934471d83ae15e442a471b81724c1236cc6d90c0a489c36f861f095a429c3c48b710e1a0ac438d855123d91c6e9758a128e1b4b6496946d98db212ac91346e380b248da36cc05907fe1e1436f86750c0a489c93480b9073618bc36c46df8cba223a36cc78523023bcc24380e71e5a16540dc868b03410c4e75683128d83))) (q (q (ReplayFast.packedGroup 6 0x209c8d99097086e01c445b85810aee22ac457815d0e0e15ac45284bd0a460f3a038c0510e5a0ef42cc88a500e222ba136c0510e5a0a64185826d12ae24ec1de8925048e447458d84370faa16643fb921b129909b63968051071e07d43be90b9012e0f74136893e87bb1cb4028838f12110c2e028838f0e5a24ac49b83bd1236091c88e8b1b086e1f542cc87f7230624ba14cc1f703e60c2c1ee829912220c7c46a42998eea01441c7872d03ee07cc90791672172201c40085770f4a209c3e9880b0532244c18f88c90a7a24e214cc067012e1cb40f981f52366425c58d8299238620843ca820d1f4219c474b43dd80a20e3c39681f703e624c449d89150eee0c7c8cb8945100e209c2ea430b80a20e3c39683d3123224c449d87770b5a195c85c9197100e200440188270fa621a48d98b1b07ba23dc4a0892511a21c1c377894d04de21648ff8563061525061e786c30c3a254a48cc72d00a20e3c48c920f100e1e94413880b120a24f62a988c892330784028838f0e5a24ac48c891b0e0e24bc92a8a5b1092213c3e987a3163609bc8de491986da1c2c1e18050922f1cb41da861d055e243647f88b09213483c40387a5104e202c482c42d212d224e157872c8b2f165c0ae889291cf17c435e48df80c2364246ec54515c1232e04c88b9857645c2456c0950c76095a449c1e5223121fe060802690eb125c944484b80b2212a0d4c15303ae06a2426c05119ba1a1418887810d7e1cf2404c5291ed21b3c16845d78bae173c30f455593be2a342aa8a8e8fff21ec0a844cd8d06140426646978c7205422e6c5cd0d2d16e62e685b88ffb17348f7430d8b9a0c321f1c5cd07c506962e681a48893173422446ff8b9a1bfa3fdc5cd18491fc62e691c682b317340ac47ed8b9a436a3f5c5cd22411b262e686c88fcf17348c747d78b9a3cb23e7c5cd1561058e2e681628207173408146658b9a19920abc5cd02ad1a462e686908f6b173493147b38b9a49623ccc5cd244103e62e680f88ccf173433347738b9a45fa35fc5cd229517862e6913886e3173488443118b9a43e217fc5cd215907462e690ae82e7173435f40278b9a009a0a8c5cd0bc104c60a8810d03a21b0c09882bf06221fc43f687b30fce1fdc0b982ff04ce0dc23a1c74304ba394a3a1cf2904c238f22e9c5d31f291c7e2e690c50c720692362c27304ea3a022e9c27304ea3a7a11cc2391e5d16a60fb81f305fa3c322c7c1f703e63af475045678ace230c1a589048acf0cfc19988c08acb0da41a087e885371e2414d44ef844a159a1f6c6fb14210f761599242867b25c419e42c98bbe0b22193c6c7064d0f463c490e2876b35bc396439da18e1cb21cac08d1e91033e0678c8881371734145872d229100ce019809a870b0f744e1433d8c6a25aa164c6d105910c9e2e9929486130f44362430785823c2c798822f1b850a3e5c48f3a850f07d4136c6511d2d076e2f2864483631cb4123890680a3076c028839d036101460d88051222609b40ed872d03ea09248db426d8e5a07dc0fa805122860a1c45282af04d90a1e0d880a703b621fa05cc0b90f9509b63288ae883c739241328e2e83b706c4028911303b607dc0fa80512286078c1d2890683c70e4c0edc1f703ea01448a1891b073224220eacadb067a245a0d8c1b103ea2ba43288050836306c412f825d11bd06c60fb81f500a2450c0d881db03aa246a0edc1f703ea01448a1872d004200540ed80ab114a1fac1578e48836307d40d8839f1e4601440f182750ca23f520f1c1f503620e7c7dc41dba22201420d8c1db03ee07d402891430e5a443c0d888e283b707d40288021002a02ac136887f0ca207d472a8f2a83ab07dc0fa805122861cb40d8c2ad11963ee2028c1e303aa076c0d880510e5a0a3c1838247050d0c1e470858512490a3e471858512610a1e147872d03ea0ab47dc41e3851e0e7439681e3048e07d414780511f72092639682ad055e229a0f1c05103b6246c0d8877703aa15cc1478925115a057492f88a510fe1cb404b85b5217107560ed80510e5a07d4124891b055a0fb4396805103b6092448d82ad03aa0a3c0d890010b2e249449181e30f310926147872d03ea091c7e98249050e3f52124c1f5051e1cb41238f2304ea0fb20eac1db051e014439681f503aa238c47082ad236d07560ea81db051e06c4028872d03ea092448d824702a2468c7918fd30ffa1fec3d987d9255e229c8b2892b163609d444184731fa909260ea81db051e06c439681f5055a441c403880110061ecc3e987f50f9e468c124830704de09b413481791eca163c237891f09de3d72183c72d055a06c4883880110061fd48d18869060e0a3c0d8871f0d26076c3a18906860f1cb415681f515d20a3c143c47310fd09260ea81db051e1cb40fa8fd316362474124828722ca1faa124c02103ea005413680ab08ba0e6a0eac1db051e06c4028872d03ea0c9c124805103620a3c0ed83270e5a07d40ea891b048e0ed47e9830708e60c22193c72d11c623a447082ad0de2091c90d81550ffa1fec3fa87ff0fb220042b28b1b11ce10dc1cd88e4849324bc4918777055a091c504839505023c8a0eac153051e06c439681f50eee0ab40ea82491e061e620edc1f703ea0e140ad87070362076c148c809064d076e0fb81f5070a056c18380970e5a0a4415681b10eee) (ReplayFast.packedGroup 6 0x2d0c5c1830f0b5e15ec1858b42872f1354695436d89d2366a14cc5b1176a14d4274829917750c3e1a38a5e86171a6c4f5829309aa34ac14cc6e91b350a4e2d885af175d0a1e68a851d1a210a1661382e7180d066e0e185730376066c0cc80a9050e0a4c1428299061616042ba8757037616bc5a283a507e22e12185c1c30ae606ec0cd819901520a1c149828505321d5c1858577167e0e941f88b7c861716bc5d283b316750a664f58d411a7a1194229846b1a6e34ec6a284dd0aba302441e91c11a150a1614981c30ae606ec0cd85af05320c2c69e846508a634dc1428d3a86170a1c14c829107660c2c2bd8b3c861716bc5a1429985260a1c2b981bb038606644f5819b1a823624187845308d631fc13f8c8e85270a1c2b981bb038606644f5925f05120a4c6a0830f06160a645d4430f8b5e2ee41d98b42861716cc2bd82b5973212844e94293838615cc92f8287051216c42d785b305262e4c6318b9085270a1c0e1857324be0a2414984a113810a661d98b3c85270a2414885af0b6615ec4db42918b6216bc5da8bb909662ea2144c5b3051215d42bb8b8f09462712144c5af0b660a242518b94851326fc2c089ce850f15cc3af87570ca21cf2142c55d09ba2e82124c249050a2fe462c8c9704de3192142cc7f0502091a136cd3b1a26063c1728c4c849330845fe8c1b04d215746004247990a157464741ff8b6216bc4f58be1231a0a120ebcd9b05fa323a0e9c1b118ba30ac1738c38836333d468e82e5193906a628c8aa50a1d05e63e389dd072e277a0bbc6670ff90576324864f02a1054e00890d6829f0f543c4868682630cbc14b8340822b18042f983a9083a427c663411383160202086c2dd225e32ba085c0f109c60fea068c5e909e61c443c7886e8043202409e852a802b29fc2bf8b42801b003448585531181003600a9199001a22f444f806b1175003600a800d076a034200ac61d029e04c400d8015022a0d9403c811302a60084011c55111a500860358115001a1cb40fb802303ea0054010810b024a227408687ef051a163a085c05107720efc0854153801a014439681f7004607d400a817b01a204941df818f055e395c34c88b68227005400d8079001a1cb446b81131165045600d80150229053e0a781f303ee0c7c00d801500f20034486815300d6235c29f88ce82a71cb406882b5126624b429d8930829f006c00a8359022904c6006872d0036005445188c300f2044e03582af01a100861978051071e0d644518899004222dc1dd83bf114a04c444e4021801a07dc011801505261a644528f4305120082085c8b705262292069ce2f1cb20b9c73440d183ee02c2006c00d01a2034c47f800d02260ed2069c8930019034639682af11610036006865d01a6044c25480d081a7034c08588bb0aa623da085c01b03e600542eb807b061e1ba416085671e61034e0fb801b03e600540a785d700f61ba406986cd02162442069c0d30dd2175a0a7c00d113e23c43498051071e177c2e7814f0d6e23f43c28777232e200c43490c30c7e1c6437886f311ea1c1c477414f80a21ccc39790c2822b01e498e4113803607cc00a80790dd2090a085c72d03e64722069c1f305820d1479840d180a2177c2e7911717ea1ada058cdc323fa37aa006c0b1001a129400689cd01630034454849f116102b625e852a80e33b7476782e71d4900860928314801b1cb400680ad02ba01c4028838f0042042c0f080b111ca238c157920f100e1e94413890501a502c60f08051071e1cb405882af013203443d1884f100a440c907893712361bf43f9410b8e5a02b4028838f124a23ac49880990e0e074c46580d1129a1dc43bb877b0f42054c4ab895321f61bf40bb86510ae623343578738804300340ae807100a21cb4010892511d6026438383bb03a603444a689570f42054c14890fb255d00860108071002a02ac396800d02ba01441c781f503c2042c47082af0e0e0eec47488ed07fe296a085c1e10f121cb401180b1055e0264068879f0f421e8c41190fb109e440c085891d1252248c30891b30df606c421b81130ae6160c2b4891f097a19441f684cd08f9044e37d8051071e345c0bc814f022a15bc2c8891e8217014438383bb12a102c60f08051071e1cb404c878301a100360ae807100a20e3c39683d3113a22a444b88b1114a075c2d680b10cae1c1c45781530af207fc1dd88b71142440c3ba8a5b0de21224892884903521c74321864110b21a542d4843b0226042c2fe800c83ff01441c7824922ce229a0aec07100a20db41e48021002a02ac143407180a21cb448b807107720efc0ae88b7125224fc4ab824703c22c6c3ed87a5215201ac46d415d80a201c41dc89170e5a0e3c0fb81f302ba07fc49d89251216091c58d87d50fee4c0415f8915063e0c3c4a288d30a86254a0ffc05107721cb40fb81f305322474483853912420c7c487830b04da1b0c493861d11de07fc0fc8f0a8617164c48f8549118909b639686570eea07842d383d310b2216c3cf826c853324f439682990fb6091c58d42998e5a07843d2826d904e2414854415d80a20e3c39683d303ee07cc45488b1114a22842d686570eea1bcc1238b1b0fb61f543ec88270fee1d3c84b9301057e228c18f852280e3245c028838f0e5a09b445488b1114e16b432b877d241e459c40388010ae6)) (q (ReplayFast.packedGroup 6 0x2bc3ab86510ed219d2093c11d010e049c0f0819a82ab16c494f4137826e05540cd811d03c316c494f86e903be30fc0a68bc683bf05240a58bd6833704cc0438b4a82ab4a0408e41358266021c2d78134826f306408e413594de2b642bc8ad68267135408e8a97010e04cc6aa84f5024e3142099c11d152e17e4275928318a104763ab875f0ae602bc08e8738815f021c09980af153904ce2d78587026615d42bd8aa6826716bc2c38aa30b022a8208ec0870b5e04740998135026e0554328858682ab16bc24f8aa0826f15d42bd857d0ca22a9a09ac1350afa16bc2d98a930b062e4a09ac5af0b662a542ba8a92826704dc09989eb09d231746c784f5026904de26f84dd1b1e04d62318d648267366c6c484f308c6355208ec087015e194454e40af810e16bc05787e1153102be2d785850afe2e82054c0870b5e2cf459d857914f5021e2b9875f0eae06ec0e185af0b6609240cb80a7010e02a40f080af023a2cf459d8b33133e15dc2518b3f162e35ea08ec087015202bc6c281f105fa3212057c0a903c2021c0f88573038606ec124819702d22fe422f8c8708b2176489980af026604740788cd504d23652099c573038606ec124819701521d5c3af845f0e72114c0f080a7192e322c64e8711051204ca08ec0390bda4b5c40a87ad023a0bf466f82691b4902be6b28d551abe31ec3888b9a8153021c0f88573038606ec1248197152e02a427084f51afa11646aa40a98ae6070c0dd8249032e066c04380a7071e02a4235845f0e6629cc6bd8c850d0a0a241368b3c815315cc0e181bb0492065c0cd8a97010e07c405380a9012e16cc0578133061604d409b815518fe321c22982131b1a0efc4d784a316dd055604b830b0b6609a413a815504262df464392bd19a505561c783bd077e2d7c4d78b6f0dea05541bb92a5237904d62b981c3037609240cb80af0266021c64284530b6a322a099c08703e215cc0e181bb0492065c053819b02d216bc5d08ba90b1a0ef44218b6910c21bd40aa8135190a325c64384590c42076c63d40af8ae6070c0dd8249032e066c043838f0e16084c6438c851b020a4c1348b3d19a64a44136408783e215cc0e181bb0492065c05380a9012e066c1c785af0b6604cc0f0829103fe077c5c589bf061602bc251870b0eea322c10988b908ca11ac5bb8c7b192e4af401c85e5080e021c63241ff852204cc0f08573038606ec1248197014e1d7c3ab85af0b660a640ff8b3b1666267c2bb84a3167e2c5c6454299852204cc0f084370ae6070c0dd8249032e029c04b819b0b5e16cc64e8247171626fc18584a30e22322c2358c96852304cc0f081f10b5e2cf45d0855d03be07fc0eb41e189d607c20efc133086e2a5c123413988222d02099c1f109d615cc0e181bb0492065c0538097033616bc099813906162e8209cc13303e215cc0e181bb0492065c0538097033616c42d9855d0ac2158c09a813702720efc59f8b9f03f214ec56e924d052104e62d885b316ea2dbc59489af05fa0bc417281f903c202bc1848ac90a762d3c5bd835d1a662a5c6954137871e1df409b8b3314c6267a09bc38f05e20b9425c880710021e943fa90ef026e1fe44e283bd135104de5c783bd16c904d61c789c1167a2ea417882e5077a0efc5b48b7906ea0aec0ef921907c104ce0f8803703da0fe42b981c3037609240cb80a7015202840cd81690b6216942d785b30526270459e8b8d17422e7417881f90aba10ec2b18ad902722de414c8133026e04d428b8116827316c45ce85af17420ee45b4813916ae0d6416491331a550a4e3858573038606ec1248197014e025c0cd838f0b5e16cc2bb877505122bfc59d8b8b137e07e4057853b15ae0a4445c924d16ed07c62b981c3037609240cb80a7012e066c2d7829303e2314415f8c2b061e31342ae8ba116760c2c0fc870b15ae187435c430f97f2117c619826918ad0c2e1c785af0b662e2c4df8ba5015e128c1df8b770efa22e215fc24903e231441498573038606ec0cb80a70ebe1d5c2d785b318ba0afc626855d17422e2c4df84a3189e11ac62b873918090afe1248c5d052615cc0e181bb032e029c3af875708be114c62b8739189e1c441448ba883e30a4c2b981c3037609240cb85b10b5e16cc5f0918d0992132c61c8c5d0cee176462581f1190e0fdc62681d318562ce459e8b3b166617ac2bb8413087242fa149c2490b6216bc26a8c51231a13a462e42918b5e0a420ecc5b103b10a465d38ba30aee2eaa124c19b031e0a4415f86510336092457f818f057e27ac0e682930ce20584144844d0a3a35aa15fc5731d2e2fe4941847c852315cc2f785f308fa2fe474b424985222cf4148819b057e2de41dc8b6904922ea42d88b9d0b5e2e843ab81bb21ea0cbc09c8b5707e64a7a15fc5af05222e840cd818f13d609245d485b1173a16cc5c681cd0b4a0a4c2af8521053205844e04299879a02bc1f281df07e90a4e60f8c1a84930a442d78ba113d6066c0c785730ebe1d5c984873304910a4614884d513d6066c0c78c1b09d2366c3998d950502323a148c9eb05260a445a482991a560db44f588e7191e1a1416c8d14852727ac0cd85af0af62d0c34d830b07722dac1878293072e0d6c1af91f516b62b9c15f81f918d90c3e4f5830f09aa366a187c9eb0ae6303489b82d909aa3452185c5af0af6) (ReplayFast.packedGroup 6 0x20c30981370c3a01fc779815d1a41020e3b280830eae066c09986ed010e1134309861d026e496c0578cef038604d2057c1cd0ed20aa43ab81bb010643d42d880af11e60574690897c836317b417881268337066c2d881a98c3a04120cdc60703fa07cc226819b0106021c3ab876522821bb492d8137034a05740d484af03622d4c0e18ca11ae609d454d41c3810606ec0438573038616bc184850d08ca065c3cb842d03be2f1a0d8c083010e15cc3b481cd039216c43b285af001e004c205821f043a33b41948741049e30320d4c607033607cc8a0813702ba10520cdc5f1058504de04180870eae1d949544083810e15cc2d885b3010607f4210819b026e19c46b581a9086a32e20d4cc35047504de136819b0b6216cc0418421051235e42f582d50db6021c26985af1ae61c4409b886110c61a740d886791a2227946b64137826e066c2d885b3010610841448d791ae61c4413685eb0c8a07fc3118d66826f066c2d885b3010610846b982891af209b404385731a9e143c0d4803b03b219dc09b4291807e0492101c2031a920b7c68e419b8616020c14482bf053230d4216819b0522118c09a430b81060a6461a8309885a10945ef42c3810e15cc2e582c285ab020c11e8289010e15cc8a0812f058717cc0d442998106021c2b982990106021c2b985b108124ac437485130962078415f8a230a82154c5a042bf8ae61d7c3ab9308847708ec14cc2890a3108ee11d840b15e90a465fb871117e109b613682bf052231ec04181fd15360a646158c9d0ae61d7c3ab81bb038610a4645846308ca1ce464b819719b61c4454042bf8512020a136c08305220afc3498607103e09b215fc0870ae60a6428984b103c10a6604181fd153630d4149c42d17990a4604181fd084a2a6a144c6070be209b6374922c84932a6c5e6842718f5091e2128c7a842710946404083810607b637481338b620412041c13303da020c04385730a1e03f46848043014e0492101c2e705f2342a057c0af179a08945e840af845a08cc6304083826602bc20780830ce2367c41d420185720aac4cb41ed826615cc28c808683c316bc2d881d313ca075c62841338266020c23180af026b10b42148be88267020c2318471039a06ec0738d9e815f020c099844d08e2115c2318d79190232c46b38d6b0b6a02bc2268d6b039a06ec2d785b3026a0bf46258bfb1ada157457389b70482038a09acc15006a17ac2d781fb0f821eac3cd813517f635b42ae8b42826b305404384d30ae606ec0e185b31896065c0b78a0f006504ce2268c81196235e42f58d4f010e134c96b88150f8600ec2b9850f17c2344494680af844a33ba041c5b10b6604cc041810f1af1020e09980af01061d5c3af85730e72021c26985eb03c207b42268c4b1ae62fec3888d6d0cf204d434e8867102e20b40ff8d670aba00269818009080107fe5fc845919a209bc60a41ed8b6216cc0878d4e83c304cc2d885b303c21c440878d7283c302bc2f5808709a64b5c4088863080a04cc2b981b10a1e07662d885b317c2043c68841b18bd60b9c7804133815e020c0d881d903c20fdc04385730a1e06a42588be10cee04cc2ff8cbb195a329401d813785ce0342099c5eb03da021c269813325ae357c68782e70d46219c3dc86230c4a35445fc8cce826717ac0f6880d10221ee443186a305ce04cc3118625026e2fe466241e1810602bc0d883f703da021c2698573197e36946b285ff16ba4b5c40681a90cee07820ecc083015e06c41fb81ed010e134c2b981a90cee07645ae8711197e35942ff92d7101a07863dc86230c4a337a0ecc083036210946af41b18362315c5fd8d950a3a076463f8451085236320d8c7570ebe15cc39c81b118ba2fec6cd851d03b215746c2842908a2363a0ecc5b10b5e2eb42a98a5683631c440cdc5b103362ed42a98a5c833716cc29c8411173104d62a885b10a7e2ed2057c0830eae1d7c2b987390b6216bc64e8c9718561c44057844d1902109463d8bfb191e091c28e8bb0815f325c5fc8c6504c631a2041c083193a318464b85e303de04d4057819b190a2fe46328bdb19020fdc2ff87b7102609bc8678bfd08b231ea0cdcc9d015e07bc64b81b1033502be33c867b015e323a0d8c5b10b6617ec2ff84191901066e1fc8135193a178c3db87b9106a219c3b384f7191e2f840d841358c4618946428bf918c9020e04185e70bd63692041c0831b4a09d468140838212021c2b980830962144a041c083198632ea041c109010e15cc28c82fd0eae1d7c2b98739026a089467e808309ee19ec140843d18362f846034083844a042404385730106144c5f08ce2826f16c42d78d1313ca35f2041c2fd006e09a443587ab10ce03ac38881ed010e134c077867b1a0a046c101820103361e2c0418136833716c44a5853d12b104de2d785b30f720b0c3108623089e334a09ac08705fa00dc26981fb0f7e1ef4431885f026a1c4409980ef0cf649bc57c86a0826b021c26986a30b8619ec32281338b6216bc68c89e51b29049e96b91950fc902be5f08c6c81530b543f24087815e16bc09980870eae06ec0f090f51516049c09a81370b6216cc30b80a90832066c1a38d25023b109469440af815e423c08e40af8266047405786a703b204cc04385af0f25078608e86e902a9049e111812703c207c6257807e83c3))))) (q (q (q (ReplayFast.packedGroup 6 0x8620f0c0832209077e041837083af020c86241d3810643320e7c08321d90736041876e8387020c0e7415783ca055a0ddc0830d0e48e20cdca410a6628fa0bac17503362b6429e8ad483371524806417593f227ec29989fc82731b243764137810605f485d40e3892e4712070c08311be1072064c0830c6a1c7a043c03d15e9020e043842f010e10940648083080616cc9138d6b01c230542338d73019216cc91382811901031e02b823f22f9021e0418403010e11b404380e30829021e06480870b6216cc4408d4f018e04d629c85531441038604184690805032607080c9089a038c09a8be481c3020c201842d086a03842268c448253192433a40c986120382063c0870b6216cc09c8b36810f04a4043844d1901021e0438129089a032462582fd1af1021e0638129010e020c2018c170a120382094c0c70106100c09a84610611038e0418461080503862268be50866353a063c12901c204dc06480c703c2317426c81750a2a038a0bac5b3244e312c041840308c210a462740c7810e031c04184030b6216cc0c9803f182e314c2848d0f084a22046884129826e021c0638083080616cc0948193007e314c91382868253038406485b303c214749138c4a81c304dc06485b30212075c91380e10a2a04a428e8d7905fa3202094c0c9026e075c26d80e38b622e742a98a4c81c316cc9138083080611840708429019235e417e8c4081c303246c782fd191503260f680e0810f03840f68087193a35241388d02810f021c0638d0b18ea0bf462180fb0106100c2d980c9007e489c69c81290a12109469b40c982ea13640438c7505fa310c0418403039a16c40dd8bd9033634dc284844d08de118469c8c0f1a7a038c28e80c91379066e043843317b1021e17c82fb033630ac0e1800f007e021c7b541c385f20bec61580c718da020c20181c30b3a314a0e1c2f905f630ac06391c118d9066e17c82fb1856031c63680fb0106100c2848047025105d609b8c8f1b360be46a041378106100c258888b186e078208ec6e906d5038609b80e11a66047468f82f918e1047609b819b1a5a05d4664811d04de302a08ec13718e2070c0638d0701c234cc17e8c3f01f6020c08e8402838704dc6388757037643d4041840301c234cc17e8c3f03260f2a0cdc13702ea3324638819b04ce302a0bac13701c234cc63882fd187e031c68383790106100c0c98757037643d41e0411d8b3629e207ac01f04b1038609b8083080616cc07085071a4a03d4913811c81eb10cc5eb40e1826e031c68380e10be21a1404184030d7a1cd407a40e1826e031c6838083080603ec398850b14f234b463882811815031e09b80c705c60b8416f8c9d18e21ba404184030b6230ac285929e818f0af40ba8ccb02ea0b9409b8c7102ea0b9408482bd0106100c0e987350dd217c435b81c303be2ff437481cd0b6206ec5e6814918d2038406381d992e625bc29d89748387020c2018b150a0e31ec234842f191505d615e81370106100c0ba81c3187e074c39a8b150dd217c428386b7188e07640efc241025d07662198bc68387020c20181c30326305c2848c7b03b2072600791e08387020c20181930b460af41738c170a1235940e1828525f2006404384251af1070e04184030b4609cc681419b810611cc201417582ea080c63a4175988604dc68f8083080616c428586e9253d055619890f513e904de04184030336222c0aa832f039216c43b285b3038607fc0ba81df05d604dc2d18d41065614742108d3883bf020c201819b1116070c0aa81ff02ea0bc42d885b303be1084628851d189507fe2d9822f044e323c5e6851d244e32020e1c155068a0d2c19787570b6206ec87a8a3e83370cbc3ab81bb21ea0cbc0aa8345069a1d943ab86ed0b622e0429c8b8682eb323c28e8a9a82ab05d40e18083080607fc0cd8a9b065e1d5c3b286ed02aa142412341ff82ea070c041840303360cbc3ab876505e630c437681550a1210946b241758336020c201888b065e07242d8876503fe0ca4195868502ea042417880f5191e2a6c39a814b0a3a239c4fd8507047e09220bac32f0eca07240ff83290106100c0ba8c2b0a16168c07d873118ea29e464b828317f905d62d885b3065e1d940e481ff0656108419486850106100c44586930b5e0bac109821d11ce142c6288c4b0a3a2b845728adf02ea1674538421d8106100c44585b10e6a03d469c8d410a16147446e8ad484270bac2d885b3065e1d940e481ff065610841948083080608fc109873517b210b469c42138d0a020c20188e70a16141c1848c4a83ff066c2d885b3026e077c210887903fe312c2168bc683ff066c09b81df10f20bc41498a9a83bf30bc1788c6083370cbc041840303921d940fe832b033603d40e1873503be0bc416c8c390be21a1435e82d10a0e00646238087084a312a0efc32f0eca07240fe832b033603d4041840303861cd461582db18da1a14168801911ce141c63d81d9810e084a0e1c1c3193a0bd461541c385e20bcc62e419b865e1d940e481fd065604dc3ab86ed065e1d940e481fd06560cbc3ab81bb164904de1978083080606242d18c9918da0b5c63a4015802a16142bb8a7c826720341a187c481eb03d40998c3f05d6310a099c2f105ee347a07acc7118560bb463a40af860a03d2043c5b10b66106a041c5b1020a) (q (ReplayFast.packedGroup 6 0x16fc313870f02da05ac350820923be0cd42ac40078cf2157463e8c13096a10047a585210a3e03cc0038821108a2f0c2c4858b0c4e1c3c0b690e4800f001c3ca8207060609dc1308f5f1e4e10fe1bc91f4878315742da80cb010a10fc40c8829094d002e1e6800b08523c5a005c3c10bfe157433c800b0c4218a433c86dd0a3a043425a8837105a1e54433820b0d3a0a2c21487151e523d349788f62891349dc28680eb244e3df42e98463087710a47c741a581d6069423284631c4e387413d8eb8878314741dfc55d0b7616f45e187df096906961df81a506f60104913861d09450efe1bd92270f220efc77d8eaf0c3a12c21dfc0eb078211c421d8429077d0f061e0843b88523aca1e0c0eb04e610a471241a581d6069475983c104e63892202cb2b14420cec58e43c19d6611c41dfc2751dfd06961bd80eb244e49dc0d285010a0e0f042388459077e06f42b584051d6e3abc75a8eb10b6a12042ae8b92880b10a413a8ef8878349dc0d2850106f6489c24383bf8a5606a20d2c0eb034a0f041df84051c4e0f040d283bf080a0dec0758ecb072f036406a807324ee01040fa8ca9072d1016075837b047e49dc26992271d6e3ae47578ea1185207bc2ff82631d4607d413d8e1d01aa027c22c80d902e63ac408080091d690efe075922708e20efc13984291c450f060758ebb078211c41398e2887833aec78380ea834b03ac913846d08de389c1e040eb86f608fc120922724ee01040d280730876088c24484b3080a03ac2148f9e81d712e421085030446134c2148f37202240542f582f30cf21a84433886d01d61f0c05781fb1fbe00d40fb80fb1cc2027c01344b989721b7421044b988524052202c223080a1222259c50d080910ee25781a5a4ee489c1bd8223048210ec244845108c61184232823f0c3a0f3c28681a4879f3a9470f82811db5069626981a509663c2c7528503079e17fc79b44b3895a12c61798cb2834b134c7688503034912b673482812051128e03c810500aa14aa244c4d31e763fc48078ed70a1a140c810901b0dba17ac179851d0cf21a84433886d105a1f0c1fd83dd800607ea0d2cfed1f323fdc0f785ff07b904e60d2813887bb3fe41ee8ff488cf04b4029807888770dec30e849d001a489c2f9804121a610ec094844d8ea6281a21ec4a5134910ee006861d063a041221cc9d51a1a2d544d2442188523fb2209c2c916410dee03f9237003607c493b815703920dea203c25708124bb21bdd237244e01541c18105080e07c4238923700a6015c096801708120dec7528ec704d23b6a1bdd277244e07c491b801b00ae101c238846f082617cc1bd86e90a261bac3098129237e10a41ac8ec11d5e0894201441595664bea209c6130f0a19d40948763034a1bb2208c2b705562c02207c4291ff904a632c81288813485447c8476880f48dc91380550706041491b801b24ee07c40ab81c900a6039c0dc8057025a005c3098785080e19d4236864902ba06941438512880f19ac47c8e96880b10a476a44039572127c55d437ba46e015c02a801b002e07c4913804100fe100c76b8ef71d863acc112840524220dea202c5f30c3e180c5034403a46e006c93b81f102ae07221bdc37b15c2154c4fd437b8a720dea158c403244e48dc02a8383056201fa1bdc41115a50ac691b805703e2489c15885410a7229244fe8411160e403a158d237020a015c029801903e2101452c8ae106f62dfc1a8812d161e0ac479d8ff10dd240840e48b4105fa3b5a1bdc05300320f540f492410f0e0fc410980e70dd20f241bd92f91afe2d02202c55313c627ec52e8585080a28fc0f4924101ce1ba423792f91aa62882202d0f122ce08ac1188f16880748dc00d81f124ee055c03f428f96160a3a1ffd18b012e1d0c79d82671f7d0fe64ce89a087ef49745f943f588523a321d1c21d05a105e61d185530a7205e452e43e58c6e113a15ac2b5094a26ea1f0c3d710a207321eecfef00123fca1e9c2571d2d0f3e7a18f391e823c2c79f8f3d03de00262f1862307f2157433c88570b8a206c4198008879b10a47c443c59efe10a47b943c19d660efe2148eae876b0f543c48246872f039c237809f0a26040401343599aea10a46bf407b8cba01041ac84510956126c060807a8707480c908830a86ef259c25084a515a50dd62cd927686e32a0c589436d895a43021afd0c306bb117c1cd435998f245ca18ec7fb074d0c3e25e8778861717cc30f411f86f23e72057c2dd015d017e02f805b0385042e01b85eb03f6047c3dd882d0a86042a184c1070d1e0f12085c6790215077630581dd20590c1630388790cde1dcc0a886d103990bee1ea81e9052e02dc1449169052e443c32f83d506fe024c15f82590dca4bb217cc3d5063a0c6c15f82f78126070a175c3d50706092410e8696829f053c0a681491d51053e6e3814b1b69020e041814e85c7020c46f42e18106457216fc0830ffd0b6e041887085b3020c97042d781061ac216ac0830c550b0e04184ce857f020c32542bd810615c209dc08302750a6604192ce8527020c6b4428981064a5a045c08301150a1e0418686850b020c95a428381063b82136c08322b5092604192fc848f020c77e423b81061db210ec0830d1103e604180f88203020c0804219810646c2109c08321d5080e0418ac483ff020c43d41ed8106) (ReplayFast.packedGroup 6 0x15400c908b1b0e0c94164875b02a218f48c2825309a20de4426851284a30b14128802686eb12b47a14315881a002c0678179065e010486981a5164105e619784af052e121c0bc8b2086172c848458104858f2c14577901e85630bc417a8f94851b0bc413dc74b144d09be7208f931e7d033e00381090016006c067826f001a010430e81f1065e434c209426f801a11b493b83d50cde19ac0f88083050a144a067c00b065e0a5c2388463090e006c005832f081a09bc0fb8325019d09be2388463090e006c005832f081a033c19586030da20572104c1b90396039a0eac1d51266231c1a1891083e318540ae40cf8c3a2c8200dc00b065e01fc14b9237003607c42068041019e180c44a8208841b0cbc18082068413184c1a04207887a10e20fdc1710a5107be3c286ec834b003417f8179865605c63a987630ce9059e0b88717150103fe07f814482af0e142aa410d93460aec598400b8016090403f85f30016090491b805303e2059c07381e9023a06e493b801b02ae005c00381a508da0dd427d810d0dd617cc2068241246e04740f88053025a005c203801b0c2604a433a81510d2242541b083cb058e489c91b8055070605e420782b0834b17cc084851306d61b94375861302520544261868b089e074c23d4167a4ee11bc005824103e2489c91b80d908e2006c0ab85f3081a014c0968017080e00640038109021a184c3c286e90cea04a4289875d0ed6178469391bf0426130c0b38387071e05ac158416d85fa0c520b5c42906b2100c09c82ab15e6127c57b413995f6404a086c61f0c0221941b540cfa4ee17cc1858785025204e2005c00b021a3cc40678f56821b0434231847102d63fc2086c10d1fe23fdc2329248821b09d482584651ce503ae2f58037138d02be96180af1ce6396a057c273010b49247fb400ba44e1084913800b08523d541398e6e806b3d6c1398e748017489c238842900163d52003d277244e0dec12080eb000e00d406780af010a14342149042815f3bac286904c806b001c075837b047e090493b84d3244e00d4057810d019e3bac7d4903f1eae142428181ef0bfe41248238009209611c40b5c2731ce1043682280cf88ca118c73940af88b2114422b8b04806b001c1bd8241244e00d42148f54810b10a4774403586f603ac13980070482489c01a8471085239ba01ac429001709d4820400781d60dec111927709a6489c0d285090a1a140c003800b015e00d404285eb05e609d4067816b0cf215740b686dd021a219c436882d0f860f7425d416d8aba10dc24e8481166a44b42b4416b885241da067c42920f102169138275085241ea01ac0af000e49dc0d2850d01d600d413a908708ca174a01ac0af0016001c93b81a50a061424075837b0446134c913803504e60bcc2f580cf03f6000c13a816b08ca3a6c04286dd0cf244ba0b5c2f30bd6420c36e851d0cf244bc1fd40cf85e617ac3dd87bf105a218c13a808508ca05ac8414085810a3a6c2ae80ce82d71b746354035806a03cc232827520e503ce13a8e8a806b0bcc2f5803502d607ea057c00b000e49dc0d285030a1a1424075837b0446134c913846308e202bc079816d04e63a120b6c2f30bd609cc7498e950dba147433c855d0d4219f425a40f384e63a62057c0af04e60fd2057c2f304e61b7426980af08523a1a057c5eb0cf21a84433886d105a1f0c0fd8003080215742148e888017001c93b81a50a061424075837b0446134c913800b0bd60bcc0798429015e41b436e86790d4221b43e181fb006a09d4741847120dd05ae3df88630dba043635086a50cf241d4388907681e7001c93b81a50a06142407580f3015f116422b80ae81e703cc139810d08ca09d483e410d84ea3a42079c46308e209cc74740cf8cf2147425a40af9d2e0fdc891408584e63a72005d277034a14340759227001641c422c84570ba5002e0039277034a14340758429001609d48408451210d002e231845720fd001e93b81a50a1a489c003800b1efa3e1c228843a8017489c93b81a50a12001c0058f831ef211442148f8a8017489c003800b01d6021471c8f7308ae4ada042d277034a140c00380851f0211441e640858cf2489c93b84d3000e002c07586dd0a3a10a404280af08a238f47c6826f18ee3ca44338bf3105a1412057ce3b04f63e12042c46308ae3dfa005c46508b20f12003d277034a140c286850909a6489c0038465001610ec7be400b88ca002c23880851ef63ddc36e86230bc61c4433c8c770ec21912042c465079a19e42ae86dd0a3a12d4416886718ee10a485a4007a4ee0694281850906f608fc26992270912001c7208e2b1c7e38e40f785ff0012390c23184291c79001e0d2848924ee140c28480eb06f608fc11184d3244e001c7c980851ef63ddc36e86230cf231dc85b8bc2810b021413d8f90810b19e42ae80850dba14741df84b5021a20dc418882d0f2a206c43391c326061a747958f1b1e9e1c541068f67060610fa003c1a5091249dc281850901d60dec11f822309a6489c231800700173e2c2148f78800f033c0058f151eea3ddc2da855d07821214241800705160a347938631015e304c7a592f104ee3d7a057c631106e20c43f18841015e16247a5871525e23d7a003c6790aba1b7463e8007106e20bc418882d0f2a20e440d884110ce2f0c2c4858b0b76))) (q (q (ReplayFast.packedGroup 6 0x1c09d8199242e11c4235889b1f9a02d412084311bc906661398271110622b490a81330122391c11286710cd6040473e87cb06ed04ee12e8271000e25f4120823d0202220c6f2847106ba3f32080c66b242a18c41f58093028d02d612e827504e23f5403991af1bca19442398233019a26347e989890b0a25e2039c03d235e4362003c073016a001c09d84651eba0404912413b820204ec121832f000e01cc05a8dc9034a3d8a09dc32f000e023403980b5020237241f28406800f0404039800701fe4622080c32f115a02d40398f61000e071c192831502024bdc65a80db017217447b191a51ebe12041cb861d033104061978073070e4622039c32f016a09d40398101242e383c09d82f1048504ee04692170616101a080c07304e609d400380b51cfe03fe33880e480e709d400381c7065e22b405a8325062a01441e68ca9242e4bdc65a808d01b2036c06a905901721744129905d234a415c240839700e606640b981630276040443b81c30bee03fa1e6c27304ea0cbc05a8e7f070f48543188011002e024c12a807d0cd6051a003c32f016a001c1c38243079a04cc8c48dc9034a3d8c1f2c46507bf10cc7ae41a5886210ac7ae81a51ebd0f36099827504e639fc707813305e30bc41e2d05d06171194219905285e310c4215905320ae0696022806302bd04ce3038051242a18c42f78017012609540a88f470e020e22003c387065e02d41928315000e31cc17883c5242e32d41ee8f670c3a17447888903034a119423484a91eba3d948d28f5f05b63aac01c84f510de04cc45a41a5865e0f14046803d05e20e1c1ee92170c3a001c45680b5062a3d8c0d28903116a269c4d28343061612945aa43c5800e0cbc1e2918885e3001c197911f21a648549049188800f0e1c19788ad016a0c9418a8275079a32a490b92f70c3a001c232846920a6417c2f682db1dde0bc427a8126800f09d482e81610926415c003842320a50f7601e805702bd0f3605a832f04ea09cc73f83c5a1a648521e0ce7b1cf2120473e4397955a2b1a0afccb5011a17440af8252865f02d41978f2304c609847b38e3508e23d741cb9224877f10ac7af4397816a0cbc79182611c6a0e5c06d8f6304c63d9c238842f1eb90e5e19780b51e46098471a82631ece11c47ae839706ba37221cbc32f016a3c8c1308e3504c63d9c2388f5d0ce23d8c0b0838388463d7a197c0b504ba09d44418fd508e23f3419784331bc90cbe19780b504ba220c13a8fd501b60e0c44d438f84763f3a1c1c471085e3f32197c0b504ba220c13a8fd508e23f341978de506bb19c4218889a865f09d405a825d1faa220c2388fcd0ce2226c0b084231f9d0bb61a3834f19550b163b9838a816b09c412f827904ee02d47958e2d08d611c4792842f1e5108ee1ae9226845710c46e0416180b2269a05ac31507be014405a9215194e18c404882550456071c11d82c50c3a0582162c6fd0c9a1b240e9423b8456071c05a863104aa48540498091062a00740a3801d07be01440b087810476086430186be82c326441db816114ea0aac197422b870e18741c380b50c62095490a8093003a051e02886150bde19bc10c8150816b09e418a83df04e20dcc64a822b25ee32d431c80b5070e071c1c18785039a2abc365855a816b0dcc0468253196a174497b831504e209e4456861d028e071c0cc82431ba602d4022825188663dba05ac27904e2374c7c2837307be057c05a821500c6126c7bd825101d211942138f6e84a303747c6848116e62d341a18a3a82bf0144013822102be0b1443b4199811a094c65a8051007a01cc0b1825110ed051e1b9808d196a094c30e827904e2325418a838f028e482401e815b10ee06640c288b502963ae2128c25116410666129815b07be01441098251004e03ec4d28199055e16848d54147871e0dcc0468253196a174413c8271192a0c5402882431ba60bb445a81471d724744021817d10ee017c128828285db0dcc046827904e232541ef81b5036e080c75c82ed13ed0e3e1b9808d04f209c418a911f23a2482475c8dd305da051c4b182af140508ae11582371e36031c6e94387860225f21c1c383062b0c54138825f04f209dc7908f59242e38ca1c2c0fb004d0e0e0e392a707062aac1a48aa88707071c95392fb069e2ada197ca6d055a29aa192c315046208ac11b8f11018e372218acf5304ba09d41398fc92076485c73643118e221c5c8024239885e3cea0b6c16d04710c2e02992e285eb2f9c20242c986221ce2158c2f105ea3d0a106c01b0c3a001a0bcc6ff07c9033e1788f3a8017434c0d2400782f2119400380cf00160cbc20680410592434c0d282b104190b2619781fb852e0c2a003c17908ca033c9139277000e14040fd8104800f05e423280cf051e023400d800b065e1034003810900820e5c0d2804101020b248d78b208593023419782b1908e45b45904179819e002c197840d000e17cc0bc82c9060245b486981b7062a0c9481a83bb0d6e0ac413d437b944e2bb450143258be61034005832f0036033c30a8179001a0b243c483150bc219d4228815122da079c180863d0df21c141e4431580160cbc164840d019e05e486990cb0bb20f4a164c40d0016033c0bc804108ce001c084840d0016006c0678179001a185419792770be6010418a846108a219b486980791642) (ReplayFast.packedGroup 6 0xa2c39381ec8517197c145872d07b6191c3c0864d0e4e0a7c0e643838d6a0adc15c89b2843f016c10f420b802e082a17cd1e901860f9c17c435d86d20d047394343a51225ea197c77f04910c9632f828b0e5a0f6c3c286c903990086873802084c34b9479240cd9c72098479340cb819603346d4825d1b550c8631683158e020542105c00f04150c2e0d086d302a10bb62a682ec8337066c03b8b750a7a2de20cdc19b0a9214dc5bf42f187020f0a176c54b018906e65a881b9170d0ba60a6814b1b750b6e597814b1b4d0b5e2cd847c855b2cbc6d7429f8daa1b440a841d98e6e076214ececb265d09e631b81cc84ef211c10989a684e31b1495c42639ce209cc7ab425f83420412128c50f1201092e1f582a4848b052c70e422b9eae09747e5409386fe024c61d404d809a1e3210cc0ab002e430c20e42078fda1cf20dcc343148106660dc81cb01d105161568c4915fa0cec50a410d9dda052470240ff811a21dc12940e38c1e1ea202bc2ed22f100560fe8029043a0c8416a8150800f001c00a8145033203fc02b8279021a038c6e4410d800e00540a2810d01fe015c13c84651eba47a421392c71ebd015e00380ff028a015c0cc8015040e038c6e94207800e00540a28057021a119407f8f6f23d2109c9638f7a81ff0514086819908ca00541038f5d01fe4892103c057028a06640868465002a09e47b780ff251506660868145002a036c232819904f20f7c6e44199828a043423280db00ae00541288dd282b3087c0ac82ff038504360a28007021a066410380e2841700643f84207800e451c0ccc145021a00f4174410d80ae051400a8007033209e46e48f63086210ac7ae810d1ebd06666e98f8d086210ac7b78f7b021b11640864057828a001c02b914701c611ac0cc420386ee0adc15c81c793aa127c4d64057828a11ac0a280070332015c4d3916901b2051a0ccc14508e200547b6416582ca0aec15c8acd159e14ec56541658cfe21f415b853082b7014405b85cd0cbe45a442e82190721054e341913a828f197c412803d0fe20f6c02882d705fe21e20a2c015231219c40a38277002a46240038e3d02a638dc09d8da90856051471c413b841a04ec8f44153802a051c13b8e3d02a610c46d44153802a051c13b8e3d2312071c00383db00a2197c09991e9244e108c71c4147802a46243388015000e054c8f48f6302b6051c6e4415ba44e08347af84231eb9054e00a81c72312001c1ed8051053e04cc6e48671028f00548c480071ec610c42158f5d1ebe051622b810d892e4b1a00ac007021a451c086827504e200541398e7f000e051482984650276417470784590856125c9449056828b05142198e0e828b036c11f905d01be108c82b413b847e083406f807a821b09d4138801504e639fc003810d23d23ec4112813b20a61194106819882773ec48f4813b1c1e109c963905682770f6c145922720ae082c21187c920ba204c23482db0496417c27a8eee821b04ec07fc03d047e2d4a039c14503850056138800707b6014403986310cbe054c1c885ef0cde19c400a9147025a47a423881bf036e08640a3815105c21814415822506ee03fa00ac6710cde17bc04683910cbe18c41ed8051053a181c182877302a2074c142821d04321b4418681b3037a21740ad8165235a080c055845f048a1944239800f092e043410f8015047a416c103903882a7001c32f80730c6209cc138805102a6451c965812d23d2391c12681bf036e08948d685ef0cde19c40a3821902a2180c30290e923d60f044c282bb158d054e003807304e209cc3388e7d0cbe0f6c02881331b6210c42158e771cf2115c43a41338bde18c4338823f060a48cc12c40ffa0aa3834213905081c704b405f89a6816b1cac142407d88be038a039c27104ba220c2388fcd000e455c235889b0862108c6f292271f9d001e00380b500fa0f5488791ad0f1246bc0d98073231203fc97b8cb5011a094c04081cf10ee004c18c83a281ff01cc05a82f100e602d4443407380fa46b40db910f00e602d4335867101fe22b490b92150f96005c894813304ee38f46d4842b1c7104ce6e483bf1ec503fe338807d221e01cc05a81c7113611c407f8153061501f6099827900fa02d4003918904be3cac65a85d10b924bdc64a863903c2187c1208dd308663dbc21a90b4826702d4003807d23123d9c1318f23196a17442e492f718e618e40f0861f048237242198f5d08ca10d47b1407d816a001c338807d242e11c444d80ff0266097c18a822a858b014416243158482037c2118f26826702d403e8471242e03fc338889b02660c2e2188dc8826702d403e921708e203fc338889b000e090406f838280fb02d40e3921502660404008801700fa25f20a9c25f045501ce0038241016a25f40399189038e054c90a42f184be09e479541c7910a097c13b8e2c834b10441cb40ff9eba097c79240b5800e09c412e827504e602d407f8fd51a8639fc97b8cb50ba2172431c81e10c3e0904257827104ea0666707843520b903fe1388007016a03fc90b825d08e23f34338889b0862108c1c78de481ff09cc1388883242a004400b807d048203946d88463095639dc89484271cf101f603e80fe816b09cc13a825d04e2001c05a8fd51a8639fc97b8cb50ba2172431c81e10c3e090409dce0f086a0f1205ac25d04e2)) (q (ReplayFast.packedGroup 6 0x4b1c03c842082f7211c170416582ca0aec15c89f482cb006c4b482b712bd04c600d801d00b200fc03f81310f1243d40db81e70552181c1484131807e006c03f801d00b2209400381310157181c8a080ab0be6062c0c181588263006c01f807f25da007402c8825001a47a496384210be6011418e816480b300fc00d897d0f1243d433a81e700fe119402c8605084103ce0bd8433086a0c4c2328d7e818b0f6c0f08395054901e600685f300af0d941278379053e0cb201fc0570036031409d861d0c2a08fc12090cb01e609c473991e9025a257405d81b7000e0a8c00e820b001a25ec01f8799120100fe00e820b0446006c03c8157134a426c0f582ed007e0264054824481e7001c00d83db04ed031602b861d0c2a06ac062823d025a47a44ae82fb01e624040e2840b01362404098810485f70f448f4812d12ba10da062c1ab00ae0bec7398db310a618740a680c50aa228c419b874a85f7187402b81ab0c2a15b4148c01d104a02aa0d5c0570c2a18740d5823d025a47a4082895d1ed20d920d5c1ab00ae18740f582911b6507ae00d80c50aa2290415d89728357015c0d5823d23d21854096895d0036187400e8825001a10842328045089a19d20d5c61d0c2a015c1218007003607ac00e8825001a02ac0c1815908ca011422c8675092e1d4c9638a0682b30f6c003842107224b1c8e586730186455c0e183950a4e0732055c01b0156011402cc01b08420e44339815880af016417d8241212a39cc02b8241047e187400d800721a6094c1bc81ab0431015e02c82fb04821874739801b00ad0bee02c8db30c3a07b600d82fb03da15444ba82af142907b600d81ec85f7155c03592ee85230534739421980362664157837b04320d3c2d54219870228520f6c973055e284a02cc61d003a006c00381ed00a7269c206805900a60834232849883db187400e80df0f1219d423283d5000e07b40ca818f222610ec7e041ed8036187400e80df0f1219d430a8159086d06be31e815082b3430c0d78218828b186c30a875b0fda104c1e340df8036027630e83f4803702740a2800700360f6c05b9155228e197c06f85ef0ce2198488a80e501ce0c140f681e5078d037e00d80df095e491a06fc01b013a051417d815906ba037c4bd4159813a4c32098c4c10a55006e04e81310ce203940a280df21ba006c9198407019904c60988785013a051400381590cda0a441ea829703c2097484a4291828a10520acc0e50cea48cc47c9094826312bc00e809d028a039424388650cea031c3a98159065604c4739422b8466194a109c233045a3c62051c66d25ee2c2a04ec0a322aa0f6c04e8145000e45a48a3865f072a02340f082130bde198433881d318760c1414f90f706d1084e05183db013a197c0039169072a07840a284af034b0f441b5416b87aa023497b82be8147028c0b58007028a027423886e50cd619bc33880a70ca20d7c1e483e11de6461c41d416b814e028c04e8145000e05ac04fc367014a027c32883c90bde45142eb9141076a0bfc1c7416b82b20272051c4af014e028c0a2809d0456219400e86e90e9207a400383e906da0f5458581a52302037c2a78291042625940b541a581460f120acc14506d5028e04e8145000e0e546548cb525ee0784976409d852e069405b83db028a0e7400384090806079404e81830146451c303805f02b1102605b85ef0cc219ac154916f22820e541924403834a001c257836f87ca438a13ac61307c2077c1e3422b828a12bc04f82750f0a10241af836f161506960a284af014e0e74003822b0f0a04a418681a50cd619441f083c6834b0514115878506be0694257809f080e2c2c24f8aae84570514257809f014a09d4337921706be069455785ef028a0e748a29141093e180c3f38131045509d600e84af04e905162018145087f0a5c21ec241261910ee2f882850d6d100e0a28403048207a430a83d5087619c45418471107510ee0a29253003a10e6257886488070a5c0a240f381e636ca174c0a718a909d600384030ce905ce14282870a2904360a7827505d20432081c09f02e6035406c83d90f9e47e408181c2886f1194210cf6b04ea36f220fc6052405104e1eb81cd062b073c18a44118c7a1fea190c321034105160a280a7000e31540a280a7095e187400e800707ca19d21c8cf6d04ea0e4470a842f1c350e46219843520cd05160a2930c81e709c4213839104e2109c0798b60828b051430e801d047e0ebc84a88ad0736103e10689b8828b19c4243861d003a08fc1d782410c36103c9138745073622b40a287e8881f19c4104800721ba083406681f504ba18c40e987fb02090336066826108460ffa059d2150126329c05981c2881b025c8698277197a081213bc03d251e434c13b4145828a4b640dc44038f024912012c0250f650e0619b8a0484bb18e41c0416382c607440e140cd819a09741398e5088032ca415d899e85c300f494782e087ef0a149024057933622d415d805687eb0fdc1fa43fb93020cd44af426184c209741398e4e87030e0412a43f78aa2240a1facaf105764bd21f2c78107950f7e3c38248879b165c38443c5851610d414743c185c6107a1dfc00f251e017a1cbc37f070d0e4613992b6871f1d6c1be832c870f181c141428b91f609d495540d781ba035c0e141d98a8e0ae40ec41ed8f02) (ReplayFast.packedGroup 6 0x217430d803f003644b405280a701260f241e5838d03d221940fb802501d1024e3c0836d0cea04144808763262a17848c3852e8107001c581407d80fa00fc120829705d101f6120801b22d2031c0fd80070db100fe01f930c80f3001c660921d180500fe01f801b22d2001c3388241018e121c14b85db00f2090414b86150ce2121c104866b0cde186c86e839b0e36123c3a2862f03ca075403e815080f3001c12085db0c36489c4bd8649020a14bc0ea87fa807f3a5c00dc01b007e485c8a3823d052e00fc00d9217228e08fc33891a718a900e601c8ea480df039c0f283ca80af0ca403787530ec6429a01fc01b0c62329c0fa861b0c2a19c4337866b02a2039411f83af04ba097a00dc01b228e08f400d9147052e08fc25790e3234e0f9200dc01b007e4bdc21c403f887e006e01f927b06f24bdc00d8241047a12bc4bb86750ea62f3a029cf3b024e402201fc43d003722b41cd801b015e2c8420783430485006e0fa8ca9011a49ec00d807501b2035400ec1630209006e93d837906fe32a430a861b0486006c3a987810ce60f2c4bb81e506520e1a00dd26b03ea4bdc93d837f0cea104c06e80d706460e5a003c0070036015c03f4007800e014c00e867100ae020c1ff80cb007e001c00e85ef00f2456483480bf258101e600d80790aa6264c15589888107015c003801d0cde00fc87a81b722b201e40da83d500a619ac33885ef003600344bf83ff0196392c1a583fb0c920d3c037888900e708743eb4057800e014c00e867107fe00fc30a861d0cd6006c0068105120210bc130845703e2020c84f86cf006b4a140e287ca800f0074335803f003600342f78631000e0f5402b803501260f9c14480911e920afc3fd8325020901be14f832880af00fc01a916d000e006c006801d036e04b430381b50bde18c40a880570c6219ac33785ef021a45147a482eb25a9015e0968607007e0f5400e866b0cde006c006861d01be0a640824035803a18c40038093007e0f542f7801b001a48548cf8ad104ba005c00f83bb03a60ed4186829f0ff6088401a83e700e500d601f83d5003a19ac33783f700a6006c10c803500ae25fc037888880af434c121403f803a001c04e80530ce200fc00e809d00a619c400d861d00ae41a41ff823d047e083c06640578c3a0074003809d0cd617bc00d800d00ae006c00e809d014619ac062820b23f5031600d800d003a027430a85ef0c62054406f80070126028c02986710486084441d8047184619441e583c3030e09343cc40a3813a014c00e8671000e028c01fc11322ae00fc1ff40a3813a006c062813b00a60074338861d014641a411e820f07fe033672580cb1349028e003801b001a007404e85ef0cd618740668057847a028c02b824a819b006c006801d013a031433886150bde18c40a880df243e19bc1ed866b050a087430e813b00a6090c066820f16424c7c131896309422872066c14f04e60b6c15640c5813a014c00e8671000e031406681138c62043439382f0821b0f6c33785ef064a038e1239144818b0274029801d0ce20314066d157258e0332062c01b001a007404e86150bde18c40a880df0cde0f6c3358287050a0874338817309ae031206fc3db0cd619bc33885ef258e030c8f183210cd103161ac8400813b006c04e897c80fb05140d04053803a19ac00d800700a601f406f80c50bde45148a083b5072a41a2062c3d501c645b41f980c5077e4b12079c03d21ae05ea06fc07d00360074238800700a6117c1ea866b0cde19c4006807f107618143a390b301be43d41f986e90dca25fc1f082d901e5037e00681b5036e1f2c20c815d0106165203ec007003642cc00d801d0cd6014c23886150c3a0f54337800d02ba05cc4804053800e006c029801d0cd625f441283db02f611c4338883b258e030c03e915680a7001c00d801d01be19ac02984710ce204348ab92c710750436003801b003a19ac06f83db0c2a187433785ef001a18c41ca825f02a1028e0e290bd055101be34c820124f9016630c87850c261b940ef83e1078500fe00d8202803b028c00e878700de0f6c02c803f00360034003865f0c32184c03f90951b660bac96a8f4903c2073473986cb029a08dc055d23b13f9007602c9095003a028c037803f000e02ac086836705f24b1c7b4410d80b2006c01f807f1b6639cc11b8b708157006c0ec40a3807e059400d803f0aa60e0a037c059007e006c03c807f1b6600fc00d806f00d64ba203cc01b01560ae4155896080b300fc03c80590146043400d92470cbe4564834807f08ca06fc0db8158821b001c1ed83950cbe0782051c03f0036001c03c805901461e1c87a80e3836e1e1c00686190c26197c8ac812d05d6044c00792c48147016401f801b000e059432f807f104a32f4086405980f200fc00d800712fa01fc02c86e521660d6c0b5829d224e0a2c11581490155016601f801b00fe016497b80a3086a0a2a055c01b13da0abc4af4079815601e400e8825000e04c41f383d5007e006c0d583bf258a038c15e9157258e25ea0d5c03f003a001c098807907d219d423280ab00360f541f382e123d24b1c21040ab800e04c403c801b007e0f541f382e125da32d40f6828a80f3001c00d803f12fa0f6c00e882502f602ac00d803f25da001c4be83db003a20940bd8131025a47a483492cb038a)))) (q (q (q (ReplayFast.packedGroup 6 0x89c5e4401d80522f541148c6e80373b9481692570831005600e8651007e00740038671002a11c4589801d007e01bc00a8055242e006c338819910ba443c3028a83058a079402940558cde17bc33891470c0e056a00dc06f000e00546f7803f003a11c47fd86710035005600e866b0cde17bc01f806f221e014400a807522d2031c04e8649014e014c05191450c06460402a81ad06820da4052409d807e0074238867100de001c7fd8fff013a007411d803e80eb00fc06c806f003a485c03a9146807f4c3400e806f007e18c403c8051002a19c42f7866f0cd604cc8a383eb0146035a04fcac906762afa041c5dd01060d141a68a428107289c1ab8353143501be00e80070ce217bc337866b010601bc0728471014e1944324835f0792028c8c38b1280df020c00e866b0cde17bc00a809f00de029c32483c91de6028e36483e0813f00743388487014644540f4829b0166027a051c01d0c9219c410480830c2619ac33785ef002a48cc77986c9082609d461d9307013f0ffc106842f0145020e04180a7003a039c041866f24f2005404f40e78106029c07340e3911a37c2041c01d0cd619bc338801501ca121c104806f0106445493c80c701d24284071875b0c5a4a8c149821d01f60f32074c0e3003a19c40728083222a031c337927900de121c00a83c9071e0d9a041c06f003a19c424380e5002a020c8b480c701c61d6c0d6856481c7007433880150cde082407140e780de0f2a051c0071cbe3cd41338fba810f10bc2149006810700743388487010600740f2819f0165020e00e85ef0c6207d400a867101ca082433583c7060a451c06b406f8ca20076257800700de021c30c9247003a028c08086590cba4bdc6c983a9111e461c7a0828f001e024c3048327216210c404140a3a1ba00742578087248e01bc003810125ee3cdc147842b0846370c10680a281bb039c7ba842d1b9d0076037800701ba03fc074801d08b204048448df90862402a080c087095e11da00ec087095e491c07f839b003a44a400791870c26106491380e901ba186400384770cb218246fc8327086242c4051401da252005c3c288f9003903fe06e80e901fe001c809842b1bf103fe86e8007041a404c211900a81d303742578007203d03762578087248e005406e80e90f0a430408040e9895e021c92380ff00de023c07440ff81ba12bc0439247002a0e6c07f8101a252005c00791870c26106491382690c321e140038675080e378c32c8609064e42c42188fba81ff021c8948017095e491c074c015080e0a3a06ec26901ba021c3c2806f095e001c33a924725ee04e46f1842b051d037686e80870f0a01bc2578007041a19d492392f702720a3c21180a2810f0054257808701ba001c1478093085610c409c913101450376043801500de12bc14780dd01d2028a06ec0dd041903a600384230f6204e2051c0070145021e00a92ed00de12bc65a83d1228e45042f98087234e0dbc00380e901fe10c47fd8f3504fe402a07fc0071b8637e413f8dee81d3001c8dd40e7886a10a46e640df808e42c4284847a803b07d4309801d08321b2c1f0405380a6068a06ed13100f502de31c81cc80df12bc00a80e51d2e01bc9239233080d01be25780251d2e005406b911521c602dc3c0806e81af0394976929c81ab001c6018cfb0502319a066c9ef13ea0d244ff40a38106402a049c0071bd101f60038139161a020c2138d6080af4b5412a405387560edc1cf8b62803b095412985d11329006e2188ffe802b1874029867100fa005411e9147242e006c00e847101aa028c0038d4a80a7005411e914700fa007400d910f000e2ba497b88ad073612bc33a878100ae014c23780a70126033489481c901ae3d0479f81671d49035e003827f1bf210d480f40cd800e0372029c4af002a08f48a3801b000e2ba44568223003a01f430d861519524bdc1cd86750f02015c42e80ff221e0dc458981e52252024c66e81c91e1213b402980cd1b8610c479a40cd800e09fc093900a80af3ffc21a8dee802b01f400e801b00a2090c30d8615019a19c4238866f0cd6056c4bb80d7002a192402b40d7800e49c458940d5800e3ffc06a8dee819b007430a861b048601f400d8223000e2ba425780cd042a083c0af88ad008a0e6c9448b12819b001c0668ae9011a2db433a8781225a035c22c839b2512037606e8dc31e6e10ac79d40dd800e09fc6fc901f0856404a06bc85d03fa00a4887800706e22c4c0f2928924e2024c1cd91e30c7644ec1c491bf05961a145908a2725f23fe47988feb1da2042c7f940cd9ffe37bc06680d588623fea066c45907364a242158ffc818b370c79b84271e6901f6986801d8c3a007203ac14707b9007603e801b00a2090411f8103003a01f411f9147242e0904257801b00ea031405240cb800e33041328c66818b443c59040a5800e3cc41328fb68147001c79d82651f7d01d623880071ffe3fec03a9227013b108c7fe40758476437200ec23f228e01f406a80d900ea006c028800715d232a4046801d24f501f600d802500fa00fa049c3a507620ecc548407d847e451c080403f800e00fc03e827d04d63c7203ec00703c501e66538078807f001c8f24025800e0dcc7998e5d0502400a00dc61d00fa00fc0038615095e066400d8471014e19441e581e906e1006e03e84af12ee) (ReplayFast.packedGroup 6 0xbf46e141078d1e041c0ed86650f95065e8328196840722447f0420186ca4324082404f9bea3cec807901d1fc2405c731901b005e013c3c641fb86320df40e641f187ae0b320f7c1ef08664b6a0f7cdf1085a401a00dc31f003502fe33480bf0186106a0f6c72107161c0416841eb9e863e941148dfa833306140cc41e5845a08946e741e393a2146204dc09b0e81077e534858513d1076e05e887e81af1d4c3ad876301ad07667e88dc502a107566f78ffb084e3ff20dcc2e30386038405e802683431e040d041af81220bda0d6c01324a106ae07d829283430054006820683371fb486f417ba00a400c388900080cb050403240c182f621ba032c0c100c902de65480b71a5d055e04c8156820326942528100833304840be82e3004d05ee40781da82f318ec04a817901ad05d6121801c82d71aac35981508207107c0a887fb0205058e2f9914082ab43041bb414d813a2dc20a3c231046e373a09dc65f028d01de2f9928280d701ac03b4135800e2eca03bc0771569049e28687cc81d318141e040a79e7637d411a8ff0813b0c1c053809d1b7d037e123815081bb053405140c981be11e2055c1270866028e6fc8dc3050236b204fd17513b5024e35285bd0d3d01de0cc81a080d705ac0358a1b06722862035c351067e2c6200ec01d16e2007413d81f9003a01ac041809f060101ae0038f30803b01ac3a6806b003a04ec94987510356154c19a807707be2b0a035c01d027601ac9498751012628940ba81348127154c1a8833f165a0f7c58f406b803a49b4949875102761e140e6824901d1007600e874d003a04ec373806b002a003405589fd0a8a14e44fc89fb09fa43242ca89f1036a055200ec5f10dc21b9c09d806b002a007400680a3046a184c0bd868102a20b5431c80928147003400e85f10dc2001c309817b01ba077c34088e70a0e13f47b580a32396432485285290a56183c956406b819201ac09785f10c3e423c3018605020a2dc413d852903f214047b540c9819204ee0038ded086610d47f58ff108ca19c405740e98d96058a064c06b01d20054006801d0dce1b8409d92f30c2605ec34087eb0fae239c16a80c9012505ee30986e10be200740eb85e10cbe0374342809d262e41aa09dc06b0dc21b9c2f8800701d20054006801d06960d140fc861301ba075c0ad81df0dfe04ec79f90f503ce1e5a09dc969078616dc0368dc881bb17c42f0865d0cda1a0c57180dc81d301ac00a800d0e9a02ac4fe895f0a8a27e4357853913f604e435484a50dc21b9c2f886130bc2104c5f6819b21aa27c4198910d13e902ae37086e70be215342a08553066a2b645708ac30d5204e426390d52116085c333841317d901de1a38dfc80d701ac03b8b71027609ea03bc06b00ee027e0828b7104f605ec2ee8333069a28cc4bd90d52192422c944811f22ad01ae93687510156027c3a89213002a01ac0d692f31c0e380c702871101d228a20d6c00723ce01ae3a8921300d606ae4fe853913f605d636581ee80d7154c4c48aeb00d6381c70187111c0904ee00391e6813f1d44936809f0157184c0e986c70275027e00a92930ea201dc055874d013e1e1c37682490d9605d45f38a2082eb150419f8b1c813f484c00683c30f0a027c0ad40e98aa62d22055d2930ea203a43c386ed04921b2c0b180ab0a820cd4560416386960ccc5178539146103a63a892130786001c06790b302da056417982dd1e5d01de03b827b037201dc00a827b16e217740fc834d12ea01b46ea82ef1b9101de00a807703721e1430986ed0d8e04ec07492f30e9903a66e38dff04fe381203bc0770fa24a4c3a887850dda027e12486cb035d01de3a8816324da4a4c7a2809f0f0e06b43768249043a1b2c16881ab02ea03ec03b834b0a8a03a204fcf450f0a49b494987510dda092436581ab013d06e600390931fd106be202854105e906b63c383ee82f704145b8827b098e17741a6817a83570e8c87380fb0a25060e0c581830385068e2e39150834327c419889f48337154c0cd89d6833f25ec1b3419b93de27cc3d78a0083330d2c36040cf819e3cc476882fd1ff105ee1998a3282db3a5c1bc802482d70d2c1a283331455059e7988ed105ca3f6a0b2c63304f1033e1588ea505e63b72066c0cf1dad020e04180cd02ca0d5495d4165917e2b3a059c6e300f501de1a2834b00ed01c6059807082c71dfc39d409f813e066c0ba8a8706a20ce42998a2e81ff22b474b409f813e03fc5a7833f00ed057e14a885509e2409a0aec01500fd056e3c283e082b3174c1ba414f826607c20a3d2670ff905160038ae880eb1a3403a413d8e060c3a03dc07b041904ee099815c827304f42fa4133802a0032011c023140d04c627283fc824f3cd480582811cbd044e00383ce821b3b4c79a82e51fb9039600a800d01c9042e70082331ead01ce3c281f70cd601ca084c5e10491040e143852c804726ac2ab802282032a240dc409f813e27e207fc351067228b2074c9e714ce28947828a5081cf074429640e58bc206ba037c06f1bee3e8c1148f3e81b34a24302908b0831035e18581cc818f1fac0f040b3821205b2053c09d1e62371c1168f0e814b197c83540a39f7a370a04ec2c109de08cc1188dd880eb0df4167406f842637841128dd080ab0a1484740538eb6104201fc8d907950076014801d045e)) (q (ReplayFast.packedGroup 6 0x1b9409f832d1f3a432406b877f02ba001c0dd80d50eba1bdc3948d5701b603a411440d58e7204a40ca80d48377444c10c8200827f444c100821922260d840a1813f038a06d41b5877f02ba08041de81bb038a32dc11341bb8b3e0fb42898d270375089e00382271d2e08a690681ee844f40d404685a11dc50866393866b02d60daa108c071062e033a00fc75b04ba007c15442058fd60922100c035041101e60c7807883fb17c40e581508373010c00c812500c20064021817d030a06e205ac1fd2251000e37485f3016a000c30f865b0c061e0409487250049000e05a80030e6a009205ac73300a202d2001c003007e1f7484685f30dd24ac4012847b0e4a1cbc33681d70386089c0e584d301ca0814003811302620804026cf0b1e7a38bc79c8f2f009a370a100c007040209ec88982e5005205bc72c420fa032399c811878d1fc908161bc820480071ba42f9845708a20094392872f0386430c0b88003044e4a141074083810602ba0abc157134906be0d78f4882f7197422184a923b50016002817a816b001405a41af800a06ba01ec005007901ce002807280f7001403d4059800a01620cec00503390816002821083af00140eb41fb800a07ea071c00501c506660028198835700140d54055800a01520dcc005037105e6002817881d300140744183800a060a0b2c00502c9031e00280c682e700140b941ff800a10ea02fc00500bd06ee00281ba81c3001407041fd800a0b8a0f0c00505bd074e00282d8839b0014161408b800a022a0e5c0050509071e002828283870014123416b800a0782094c0050399046600281c281bf001400a800d21be07fc0b5406d802a1e1486080df0c3a057492392df0232187470c82b300da37d208cc0151366154c4b440df81be071a04ec15d0139037e25289d4817f00140e940bb8eb60c5204ac0050f12197c09684c50176037a001c0351d2e00d40b885010a0e0054006847b000649748914003881611ec04a8bf3115a039c05f800281e71e0430a8015001a4834232812902d5025e00280f280d7114c072406980d210b42128e0880d3413c2198e0a8007487c4568002806705bc17e87ad0f3a1f0c019811900d203aa014d23f09f2279a002c005005207f43b581cb00d6025c00a821904862f14102820c843301ac1ea83d90c3a0d92102c4510935025e3b58759043100fe12080b2800b00fc1028097000900fe01f8004844f140435d42258cf6442a0fac47f08fa12a45f9409187b21b5c0ff404f8f7e218c3e0803705fa19e4225804e803f072c04840138026007a0d0c035034103e601f80f881971d8c065400b802a002a0bcc1f502f106660218198820f07dc08342218c0a453210ec5b92425086601a867483e303fc23c41e58a5a14ac306841c83a7078400e41c1844605720c8c4a9041902a617e80a883130fe425084a5166d05ee8ac82a70c2a08820a7c0a1024903460bd81f103c900260df800880f3064439f403f806a00fc0038cff18ce1dac3ac80970cea33ec232848d04b600ec670867b05ce03442348cf680d749cc1ec83d500d6001c672403f99520f640c4803f000e01e201fcca903820f540c7803e8263001c1378e6505024092091c12302622cc41c98b2682630e841d68b228123024406f40038926000c24a4103829204c206bc6af0b3e144a065c7530632019a027c6790b8100d6081804f019619c4337866b0bde0054006814f0c920a1c0e980d7006a14a20e9c1a9009d040e2f7804f019619ac3378015001a18543178151050e0a1422b861d08b6094203dc0d70a51013e00a807f009e19c4081883a80e719bc2f78015001a074c123830d0c3d013e00a807b019619bc33585ef001a192400e8103009e3da406b8529050e1f5c1b3404f802a01ec081801d0c9211c406586710cd617bc006810503c2214402790b100220964003821707fd013e06580150c9201ec081810508ae11b4335866f002a00343eb828700e619c4238807b09a6001c0278217885210d46f940cb87aa329c0038cc1042e319c00280cb04ce339c10286511905085e2388004820719c400a810307aa0f6c4be8bd3086a33c2081c6050bde187c00e86e50ce219bc3358015001a078416a87d70d1600d422b8134806b18148a68035020501ee425807a833b017c96241978dfa3b1206dc197033900f601e80db04d9037e7a48003039902d63c085f10e46191c33580b501bd016600a800d00b108568f492c6828f051c7d0416d82ba007207ace9702da03d416641d78cda075c02a421380fe0072108c1cd06320b62107c61d253d006e816801a81f703ec03342098b421cfa0f9c25704a618e48ea41f18e2a0c4481441e5a04a1c4c813414783ca377a09bd12903dd018e0f98063004d046e331927a821721ac3d5811a81c7104c0d540d5867a3a5a053c0e3111a372c1128ddc803f007c26080e680433da401040798196339a033c1f1074500c68ac821f054900be0538147021500ae32f8fb28013070409b400580f20352001c63504110006017802b006238dc033908d1c7a01dc2868e450a0638fc33c84d30006114471d85091c82157425d8833000200142318e43001216fc40e8440841707dc1c240538ec6014a004c4df001104de0d9813682470e941cc83b316c504860918121004d08261508ad0813f027c7ce42079b6e) (ReplayFast.packedGroup 6 0x1c4005811f2191000e0fe865500060b5a009c105002a00340b880130042012409d81f08043041400a800d02e2004c205813b004213ec03c4021802a00340104005801e00d401180af006a003c002861d051a044a002c00504723cd2011c61d09a6003c01a801504460214011856d0052009c0168e2f1d4a052c04c89d91c4100b6140828d1c3d009e7a08edb1cce06c40b7900b08c24092011c035001e187404280231e820a3476d4023806a003c30d8615002a003430e86730cda020c0a880850046387c1468e2e80471874082813d001e00d400a8281000a3a5c0fa86390b3a04a436b815680434a1407384470059003e30e890109a6008430e80350c2a186c0078015001a088c082802302e2004c013845d005a13f40398087096e2eca016d2850a5a071467540278a3214440a98474804718742698021006a185430d800f002a0034339866d08d205cc28c81510c4218e449a870b0e7a01ac01c827a8043187401a86150c36003c00a800d004219cc336890102e611a4229810500a6078449a40218c3a240401a861d0c2a186c007912d002a0034082802308ba0082011c171225a146406f81a6801f0054006883f08b21194237912d020a003c010c0e50bb212fc84f807700f5003e896883f020a05c400a800d0026037c022808d01ce008c03180270a022f1402e8065008a0034082808d03a202040c180d1056a46ea005c02123e2019a002c61d006a00540028241047e064410680411e62002c79d9229020100160008ea5006a3d0430d861d0c2a00540068dc3005a05244808105000a003c7a1803b1e7e13ec22a846102e214a403b852c8077041402a87111291003e28d84d30a0e140479f8f3d01e2003c3cb8169022e1e9c4168caf19ba3cba007c015001a1bfc0bd8448800b187448080011d4a00d400a800d003e166c014819b1e7e03cc0b78e2e800306a404780470002005c89480bd00bd0006023808f0c36187401a8015001a000407e8b09000a003c48084ff08fa06640924005806a00540069129004e12a402184788003187448080470c2a00d404780770a5a1d4c861841d0032012c0078005244e25740b8849d002a00343b190c90c3a134c84f909d024a00ec0cc818103fe09ec06980b10dbe00040264077837a06d40e2805f01c1011e00a800d012e05048fd807703a2011c0f74077800a025c0a0801523f6187448084d3038a06d40498f69011e186c01a8615001a028494287530ec605c402980fb093a03e4093802500ee00045b3827b0922034c0c98131009b0134140820e8143240400880f7161213fc0a7847c812f023c30d861d006a0054006852f0a56014c5848097011a11f427f8900812f00d4297861b0a562c2407e86cf002a00340478053000a185404b800f02ee02840ec8d9703ea33cc01081f2814300540068035011e14ac297861b1612025c07e8053025602b427f91d103e9025e1f181ee8127023c2548d76811f00d400a800d0126010c0478097074e114c0b840978126023c00a800d0086074401a80970916105c0b88525004d025e0498459244e114c5d94093800a00d4049821501fd024e30d861d0c2a00540068093227618ec03d84bf1201024e01a8e968107072c041408b802a00341e180bb2109022680f8f3b04fe0b1c8598ffe80ef001c0514005800a187430d92b1047e00d430a8015001a001c057800900ee1f7428481590262066c36e810501ba01565328a6903be15dc0ec8a608013001c05540058352010c30e861b256200d430a8015001a00240da81b700aa0224046808f000a014c7b490c921aa0364083865d0ce6038a044c043002a003401380fd03ca039c049805f895233aa02ac055002a2faa004c0430c3a186c95886150012010c00a800d00be025c044808d0116050c002409780be074410580270232435407e81c70186079202ac18502fa017c00a800d0142048404b403980720434060805481271fec22281e480d71a1400f81ad05a21cbc39281f700d61ab4084406b81260de40358685211d01ae39787250d0a07dc35985e1038601ac33a4093803e1a140d682d28123005400685e0803f02440ae801d0122007c889811c8123194401d40559fca3d041728eda8077001c00f805500761e0430a8015001a07f42d0819703421abc889827b020a1c34048909906ca074c057818f02cd015601d801f0f02187402a403b80761684964801f002a024c04bc61d1201024e00687b526563a5a01dc5a10c021d743b180df0b421974300801f0be21d743aa8763002a003405081d7007611d40b28db90222054201dc5f1107d00e601d80391e6900ee01d80371da5007e2d0801e8107033c13d407981fe11ea00fc01f002a003401a819a80e74084019ced7201202a479d401f8ca200cc889807902da08240c381931a4e3a5c1b0836b065e1dfc0d7831b003d00ce3c08201006601cc2d08d270e721be41de8015001a444c3f586750106025c2328d2f02ea077403e407384021c9c32380728067080488982190066444c1b080d706360dac372877f0402005400687eb01a900ce003911306c2035c108831706d61b6c181815d04021c2c0b4818d0316057c8468219026205640898093044a21b47978e59006637aa06bd11306d6080406b818d031608643bf8d270e72007c74b40d7a2260dac1b08201077a))) (q (q (ReplayFast.packedGroup 5 0xc60a28037006100b6392802c807300e40e4404586ee07e40c440418002007201fcb0d018a09fc0ea40378c6a18e40b54033834600a2017c007002d00a62f88028802f00040208ed7006602cc00b8ff10296033401789ee802f00cc01f8df5002e408437485f9085a0112019c0131765005e00b8bb30382005c0208ed709e200ca00bc0171e76010476b82fd1bea052401b802f000227ba01bc0411dae3cec6fa85f3029217ac17e84f1006e051c21680eb24de403c02780ed01de181480d8fe100523e748df80cb0dd6073a01bc0411dae3cec0a480370c0e08f402386db006a012418183170405012610d83d106c5011e0208ed702923cec2f582fd006e13c4081901b06123f84077810b24fd011601e900e808300d400a8088807b1814014403b8c0e00a201cc17f030e0462018c5d10b9200a2016c1c30053000430f4027a41a116402284650cba35dc05c87cb044244c4006813903b5005e00080b2801f197c00a800d004605ac3098001001e00c431c86e502b60012007c65f004600d4923800b06b601640124003804e088c0ae8017000e18640078075017e19b40018146801f0054006822302ba009c30c801700521ba4372800f000e00b401c86910cda1974584814700e2062201cc03502ba00e2016c22302ba001c016822302ba00a401a86e5001e00e63c380bf0cea09740058e96805b19b45d9402984460272013c223002e009c1f391270cbe06740b581bf037a1d740d78740802f005c3c383f103d206dc8a78035044600a49628beb004900a60a2811b0049005e3c383f10366014400b88510715005e3e886e500a2056c3c383f103661d7431a8389002e4bdc33580f4802f1f4411180170dca003a00cc0350049005e3e886e50f0e0fc40d98051258a005c00c81ed16da056a013c22302d9008601a90c2801f02548344003893a2ecc0018216801711a4232800b0f0a005400680010cda0084013800f20d204b40df81b7007a05d405f86e510a202da007c0350f0a005400686190c260b24000815d017e1d6c428800f016e06dc02d821f07e6007430c861300021e14273808b024601a2013c035000219b4232800b004605ac439815d00f9008e000816c80431ba4109401380020572007c785002a003432f874102b602da005c4a9251211a42328785002a00340b081750016184c30c866d2252043c0b586e5250a1bfc00c81cd03721462005c4a9251200540b086e902e9001602b82588007005400685e10cba44a403081148003000c00380008007001c30e89010c3a0414007861b0c2a00d400a800d000a08f412080130ce619b42548e97004a05e4001810504f6) (ReplayFast.packedGroup 4 0x94234851903c6010c01d809a802b010400f800f08ca19cc336800b0002001c02384690952146401b8367003607ba007c015007e0004020800f06d5005600a8001205a001c10b802e802b00bc0068001004e00cc00a8041003e00d421a842f014e11bc037800722be07aa013c001004e04d2023c025008100ae000802a806f00dc0d54045806a01b201fc03507a1005600a82b4807b0054022403b802a33ca01cc015031100ce00a8376806304cc0ad402d8be600ea014c0250fa1007e01286e90be200041b583e9005a00ca008c05b0071003600f8001001a04bc00880910be6057409a4011806a007c5fa400d802a00343f58613006a004400f800100fe2fd432c821d08de04d2008c01f002a00343c0803521c619d432c865b0052492c0f887810cea19648718c2d00220f4a014c5b90051007e0188465003e0054009800717d612a409b4031806219c4000801500fe0022018c03f007a005c018403f807a00040b18191029900f63368015001a1e040008205001e031c0ae912702e900de0fd80fa8007000c1b040178be600f2002c035235e00140038e970f0a00540058155002d00161dc81e70ada0fcc3098037000900c6000819e804b00d40238025028a00c465a801308ca001c25492c7007d011e0a28025006232d400780010349)) (q (ReplayFast.packedGroup 3 0x40038003025e0d9c002836b0f120f9c010800d03de02d410a906500350036001801712f50016005801880071e14007802300421b94014835b001a0004001800500660f24017866d0061003e0008007001e186400980150cda00bc019804500720d1400e801f00220004017803303d600e432f8025086a081a012c00b006a03fc0644011804a007c0008007014a00ac85e801104210076000866d005e00f479840158026000400e80590049003e3c28020801700040ae8007001e1194254800b258e07ba005c00f008212a4229846900160054232800106ce07bc087801b013e432200ac041003e003c232866d002a) (ReplayFast.packedGroup 0 0x8003000a00b40ae800b006a0022002c005002605d2002c00102ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27264 : (runProg 6 (evenMask 217) (s27264,get4 s27264 0) p27264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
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
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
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
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27264 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z7518 u88 88),(R u1 Z4 1)⟩,⟨Z925,(R Z4936 u76 76),Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6044,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6822,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3875,Z7817,(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1095 22),(R Z5114 u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1978,(R Z6200 u82 82),Z1978,Z1978⟩,⟨(R u113 Z2943 113),Z6999,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4362,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1310,Z5456,Z1310,Z1310⟩,⟨Z2170,(R Z6399 u88 88),Z2170,Z2170⟩,⟨(R u127 Z3163 127),Z7157,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,Z4771,Z704,Z704⟩,⟨Z1482,Z5741,Z1482,Z1482⟩,⟨Z2360,Z6624,Z2360,Z2360⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7266 u82 82),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R Z7551 u88 88),(R u65 Z29 65)⟩,⟨Z969,(R (R Z4973 u76 76) u90 90),Z969,Z969⟩,⟨Z1817,Z6096,Z1817,Z1817⟩,⟨Z2700,Z6889,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z282 102),(R Z3994 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1171,(R Z5183 u112 112),Z1171,Z1171⟩,⟨(R u36 Z2037 36),(R Z6240 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2989,(R Z7037 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z492,Z4490,Z492,Z492⟩,⟨Z1382,(R Z5519 u90 90),Z1382,Z1382⟩,⟨(R u44 Z2193 44),Z6454,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3203,(R Z7190 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4822 u90 90) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1509 22),(R Z5843 u112 112),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u102 Z2394 102),Z6699,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3393,(R Z7313 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,Z7658,(R u65 Z65 65)⟩,⟨(R u116 Z1016 116),(R (R Z5008 u76 76) u112 112),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R Z1896 u38 38),Z6126,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u22 Z2762 22),(R Z6913 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4066 u76 76) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1259,Z5241,Z1259,Z1259⟩,⟨Z2113,(R Z6294 u88 88),Z2113,Z2113⟩,⟨Z3018,Z7059,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4654,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1403,(R (R Z5573 u90 90) u112 112),Z1403,Z1403⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6512,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3229,(R (R Z7213 u82 82) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z749 79),(R Z4885 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5955,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2515 49),(R Z6749 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R Z7409 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,Z7729,(R u65 Z129 65)⟩,⟨(R u22 Z1079 22),(R Z5049 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u102 Z1961 102),(R Z6172 u82 82),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2846 127),(R Z6950 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4142,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1294,(R Z5299 u112 112),Z1294,Z1294⟩,⟨Z2143,(R Z6350 u88 88),Z2143,Z2143⟩,⟨(R u116 Z3099 116),Z7097,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4736 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5659 u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2303,Z6566,Z2303,Z2303⟩,⟨(R u127 Z3256 127),(R Z7240 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4914 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1627,Z5994,Z1627,Z1627⟩,⟨(R u113 Z2540 113),Z6775,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,(R Z7494 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7524 u88 88),(R u1 Z12 1)⟩,⟨Z939,(R Z4955 u76 76),Z939,Z939⟩,⟨(R u102 Z1755 102),Z6054,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2632 113),Z6829,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1101 22),Z5137,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2002,(R Z6207 u82 82),Z2002,Z2002⟩,⟨(R u113 Z2953 113),Z7005,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,(R Z4378 u90 90),Z459,Z459⟩,⟨Z1356,Z5489,Z1356,Z1356⟩,⟨Z2180,Z6406,Z2180,Z2180⟩,⟨Z3175,(R Z7173 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z710,(R Z4780 u112 112),Z710,Z710⟩,⟨Z1496,(R Z5749 u112 112),Z1496,Z1496⟩,⟨(R Z2369 u38 38),Z6632,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7272 u82 82),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R Z7566 u88 88),Z35⟩,⟨Z973,(R (R Z4978 u76 76) u90 90),Z973,Z973⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6102 u82 82),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2719 49),Z6900,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z291 102),Z4018,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1180 u88 88),(R Z5208 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6250,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z2994,(R Z7041 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4510,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R Z5535 u90 90),Z1390,Z1390⟩,⟨(R Z2236 u108 108),Z6460,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3213,(R Z7195 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z732 15),Z4842,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1513,(R Z5849 u112 112),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6714 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,Z7336,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3758,Z7669,(R Z87 u82 82)⟩,⟨(R u22 Z1031 22),(R (R Z5032 u76 76) u112 112),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u102 Z1905 102),Z6134,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 (R u102 Z2782 102) 120),(R Z6932 u88 88),(R u120 (R u102 Z2782 102) 120),(R u120 (R u102 Z2782 102) 120)⟩⟩,⟨⟨Z366,(R Z4090 u76 76),Z366,Z366⟩,⟨Z1277,Z5261,Z1277,Z1277⟩,⟨Z2130,Z6304,Z2130,Z2130⟩,⟨(R u127 Z3049 127),Z7069,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4686,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1407,(R (R Z5583 u90 90) u112 112),Z1407,Z1407⟩,⟨(R u44 Z2255 44),Z6532,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3239 63),(R Z7217 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4892,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5962 u82 82),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),(R Z6753 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3505,Z7423,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3847,Z7758,Z158⟩,⟨(R u22 Z1083 22),(R Z5056 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u102 Z1965 102),(R (R Z6180 u82 82) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2852 127),(R Z6958 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4170,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1298,(R Z5308 u112 112),Z1298,Z1298⟩,⟨(R u44 Z2148 44),(R Z6362 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u116 Z3112 116),Z7109,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z671,(R Z4740 u76 76),Z671,Z671⟩,⟨(R Z1445 u76 76),(R Z5689 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2342,Z6574,Z2342,Z2342⟩,⟨(R u127 Z3260 127),(R Z7247 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4919 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1645,Z6004,Z1645,Z1645⟩,⟨(R u49 Z2549 49),Z6791,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3566,(R Z7501 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R Z7533 u88 88),(R u65 Z20 65)⟩,⟨Z949,(R Z4961 u76 76),Z949,Z949⟩,⟨(R u36 Z1770 36),Z6062,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),Z6839,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,Z5147,Z1142,Z1142⟩,⟨Z2022,(R Z6218 u82 82),Z2022,Z2022⟩,⟨Z2961,Z7014,Z2961,Z2961⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨Z1364,(R Z5499 u112 112),Z1364,Z1364⟩,⟨(R Z2184 u108 108),Z6416,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3194,(R Z7177 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z715,Z4802,Z715,Z715⟩,⟨Z1501,(R Z5824 u112 112),Z1501,Z1501⟩,⟨Z2380,Z6658,Z2380,Z2380⟩,⟨Z3325,(R Z7281 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,Z7587,(R u1 Z39 1)⟩,⟨Z981,(R (R Z4987 u76 76) u112 112),Z981,Z981⟩,⟨(R u36 Z1831 36),Z6110,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2733 113),(R Z6904 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4034 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1187,Z5220,Z1187,Z1187⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨Z3005,(R Z7045 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z518 15),(R Z4538 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1395,(R Z5541 u90 90),Z1395,Z1395⟩,⟨Z2241,Z6491,Z2241,Z2241⟩,⟨Z3220,(R (R Z7203 u82 82) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z741 15),Z4853,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u22 Z1517 22),Z5856,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6720,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,Z7351,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,Z7690,(R u1 Z104 1)⟩,⟨Z1069,(R (R Z5038 u76 76) u112 112),Z1069,Z1069⟩,⟨(R u102 Z1951 102),Z6148,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u120 (R u102 Z2793 102) 120),Z6937,(R u120 (R u102 Z2793 102) 120),(R u120 (R u102 Z2793 102) 120)⟩⟩,⟨⟨Z377,(R Z4100 u76 76),Z377,Z377⟩,⟨(R Z1285 u90 90),Z5267,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2135,Z6316,Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z7083 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4706,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1411,(R Z5604 u112 112),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6540,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3248 127),(R Z7226 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4899 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5968,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6760 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3531,Z7437,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z162,Z3858,Z7775,Z162⟩,⟨(R u22 Z1087 22),Z5067,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u102 Z1969 102),(R Z6188 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6975,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4210,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1302,(R Z5420 u90 90),Z1302,Z1302⟩,⟨(R u44 Z2152 44),(R Z6374 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3127 63),Z7127,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,(R Z4746 u76 76),Z690,Z690⟩,⟨Z1468,(R Z5728 u112 112),Z1468,Z1468⟩,⟨Z2347,Z6588,Z2347,Z2347⟩,⟨Z3264,(R Z7256 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4924 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1656 u88 88),Z6024,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6796 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3578,(R Z7505 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7544 u88 88),(R u65 Z25 65)⟩,⟨Z964,(R (R Z4966 u76 76) u90 90),Z964,Z964⟩,⟨(R Z1812 u100 100),Z6078,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u120 (R u116 Z2684 116) 120),Z6854,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R u22 Z261 22),(R Z3974 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1154,(R Z5174 u112 112),Z1154,Z1154⟩,⟨Z2028,(R Z6230 u82 82),Z2028,Z2028⟩,⟨Z2978,Z7021,Z2978,Z2978⟩⟩,⟨⟨Z482,Z4466,Z482,Z482⟩,⟨Z1371,(R Z5510 u90 90),Z1371,Z1371⟩,⟨(R Z2188 u108 108),Z6444,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3199,(R Z7184 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z720,(R Z4813 u90 90),Z720,Z720⟩,⟨(R u22 Z1505 22),(R Z5834 u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2384,Z6671,Z2384,Z2384⟩,⟨Z3357,(R Z7308 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,Z7639,(R u1 Z44 1)⟩,⟨(R Z992 u52 52),(R Z5000 u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1885,Z6120,Z1885,Z1885⟩,⟨(R u113 Z2744 113),(R Z6908 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4050 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1194 22),(R Z5227 u90 90),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2107,Z6286,Z2107,Z2107⟩,⟨(R Z3014 u90 90),(R Z7051 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4626,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1399,(R Z5566 u90 90),Z1399,Z1399⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6500,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3224,(R (R Z7207 u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z745 79),Z4881,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1529,(R Z5865 u112 112),Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6735,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3465,(R Z7400 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,Z7710,(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R (R Z5043 u76 76) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1957 102),Z6166,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6946 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z390,(R Z4116 u76 76),Z390,Z390⟩,⟨Z1290,(R Z5294 u112 112),Z1290,Z1290⟩,⟨(R u44 Z2139 44),Z6342,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3068,(R Z7091 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),(R Z4719 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1425,(R Z5639 u112 112),Z1425,Z1425⟩,⟨(R u44 Z2265 44),Z6556,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3252 127),(R Z7236 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4906 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5988,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6767,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3540,Z7472,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3866,Z7792,(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1091 22),(R Z5104 u90 90),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u102 Z1973 102),(R Z6195 u82 82),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2920 49),Z6983,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4246,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1306,(R Z5430 u90 90),Z1306,Z1306⟩,⟨Z2156,(R Z6388 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3152 127),Z7143,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z696,Z4751,Z696,Z696⟩,⟨Z1478,(R Z5734 u112 112),Z1478,Z1478⟩,⟨Z2352,Z6600,Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R Z7261 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u22 Z875 22),(R Z4930 u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6030,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6804 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3593,(R Z7511 u88 88),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z7520 u88 88),(R u1 Z5 1)⟩,⟨Z926,(R (R Z4952 u76 76) u90 90),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6046 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6825,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z194,Z3876,Z7821,Z194⟩,⟨(R u22 Z1096 22),Z5125,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1980,(R Z6202 u82 82),Z1980,Z1980⟩,⟨(R u113 Z2946 113),Z7001,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4364,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5460 u112 112),Z1341,Z1341⟩,⟨Z2171,(R Z6400 u88 88),Z2171,Z2171⟩,⟨(R u127 Z3164 127),Z7162,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z705,Z4773,Z705,Z705⟩,⟨Z1493,(R Z5743 u112 112),Z1493,Z1493⟩,⟨Z2361,Z6627,Z2361,Z2361⟩,⟨(R u127 Z3294 127),(R Z7268 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R Z7555 u88 88),(R u65 Z31 65)⟩,⟨Z970,(R (R Z4974 u76 76) u90 90),Z970,Z970⟩,⟨(R u36 Z1819 36),Z6098,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2706 49),Z6892,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z284,Z3998,Z284,Z284⟩,⟨(R Z1176 u88 88),Z5186,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2039,Z6242,Z2039,Z2039⟩,⟨Z2990,(R Z7038 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z503,Z4494,Z503,Z503⟩,⟨Z1387,(R Z5521 u90 90),Z1387,Z1387⟩,⟨(R u44 Z2197 44),Z6455,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3208,(R Z7191 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),(R Z4825 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1510,Z5845,Z1510,Z1510⟩,⟨(R Z2397 u112 112),Z6711,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3395,(R Z7316 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,Z7659,(R u65 Z66 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5010 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1899 102),Z6128,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u22 Z2771 22),(R Z6915 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4070 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1260,(R Z5243 u112 112),Z1260,Z1260⟩,⟨Z2115,Z6298,Z2115,Z2115⟩,⟨(R u63 Z3025 63),Z7061,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4658 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R (R Z5577 u90 90) u112 112),Z1404,Z1404⟩,⟨(R u44 Z2252 44),Z6526,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3232 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4887,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5958,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,(R Z7410 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7734,(R u65 Z130 65)⟩,⟨(R u22 Z1080 22),(R Z5050 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u102 Z1962 102),(R Z6174 u82 82),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2847 127),(R Z6952 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z401,Z4146,Z401,Z401⟩,⟨Z1295,Z5301,Z1295,Z1295⟩,⟨Z2145,(R Z6352 u88 88),Z2145,Z2145⟩,⟨Z3101,Z7098,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4737 u76 76) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1442 u90 90),Z5662,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2304,Z6567,Z2304,Z2304⟩,⟨(R u127 Z3257 127),(R Z7241 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4915 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1629,Z5995,Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R Z6779 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3561,(R Z7497 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7529 u88 88),(R u1 Z15 1)⟩,⟨Z940,(R Z4958 u76 76),Z940,Z940⟩,⟨(R u102 Z1756 102),Z6056,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2633 113),Z6830,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,Z5141,Z1129,Z1129⟩,⟨Z2004,(R Z6208 u82 82),Z2004,Z2004⟩,⟨(R u113 Z2955 113),Z7007,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z465,(R (R Z4406 u90 90) u112 112),Z465,Z465⟩,⟨Z1361,(R Z5490 u112 112),Z1361,Z1361⟩,⟨Z2181,Z6408,Z2181,Z2181⟩,⟨Z3177,(R (R Z7174 u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z711,Z4782,Z711,Z711⟩,⟨Z1497,Z5818,Z1497,Z1497⟩,⟨(R Z2370 u38 38),Z6640,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3317,(R Z7274 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,Z7567,(R u1 Z36 1)⟩,⟨Z975,(R Z4980 u76 76),Z975,Z975⟩,⟨(R u36 Z1825 36),(R Z6104 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2727 113),(R Z6901 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4022,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1183 22),Z5211,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u102 Z2060 102),Z6254,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2997,(R Z7042 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R Z510 u90 90),Z4522,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1392,(R Z5536 u90 90),Z1392,Z1392⟩,⟨(R Z2237 u108 108),Z6472,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3214,(R Z7200 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z734 15),Z4847,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u22 Z1514 22),Z5852,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6716,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,Z7343,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7671,Z88⟩,⟨(R u22 Z1032 22),(R Z5034 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u102 Z1906 102),Z6136,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2787 102),Z6934,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z369,(R Z4094 u76 76),Z369,Z369⟩,⟨Z1280,Z5262,Z1280,Z1280⟩,⟨Z2131,Z6306,Z2131,Z2131⟩,⟨(R u127 Z3050 127),Z7080,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4691,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1408,Z5591,Z1408,Z1408⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6534,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3241 63),(R Z7218 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4894 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5963 u82 82),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),(R Z6754 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3506,Z7427,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3848,Z7768,(R u36 Z159 36)⟩,⟨(R u22 Z1084 22),Z5058,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u102 Z1966 102),(R Z6182 u82 82),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6969,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4174 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1299,(R Z5309 u112 112),Z1299,Z1299⟩,⟨(R u44 Z2149 44),(R Z6363 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u116 Z3115 116),Z7111,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z680,(R Z4743 u76 76),Z680,Z680⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5698 u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2343,Z6576,Z2343,Z2343⟩,⟨(R u127 Z3261 127),(R Z7248 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4920 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1653 u88 88),Z6006,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2550 49),(R Z6793 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,(R Z7502 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R Z7537 u88 88),(R u65 Z21 65)⟩,⟨Z950,(R (R Z4962 u76 76) u112 112),Z950,Z950⟩,⟨Z1782,Z6066,Z1782,Z1782⟩,⟨(R u120 (R u116 Z2678 116) 120),Z6841,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1150,Z5167,Z1150,Z1150⟩,⟨Z2024,(R Z6220 u82 82),Z2024,Z2024⟩,⟨Z2965,Z7016,Z2965,Z2965⟩⟩,⟨⟨Z476,Z4438,Z476,Z476⟩,⟨Z1366,(R Z5504 u112 112),Z1366,Z1366⟩,⟨(R Z2185 u108 108),Z6420,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3195,(R Z7178 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z716,(R Z4809 u112 112),Z716,Z716⟩,⟨(R u22 Z1502 22),(R Z5828 u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2381,Z6666,Z2381,Z2381⟩,⟨Z3326,(R Z7288 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,Z7596,(R u1 Z40 1)⟩,⟨Z982,(R Z4989 u76 76),Z982,Z982⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6112,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2738 113),(R Z6905 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4042,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1188,Z5221,Z1188,Z1188⟩,⟨Z2084,Z6266,Z2084,Z2084⟩,⟨Z3008,(R Z7046 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z519 15),Z4546,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1396,(R Z5559 u90 90),Z1396,Z1396⟩,⟨(R u44 Z2243 44),Z6492,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3221,(R (R Z7204 u82 82) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z742 79),(R Z4855 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1518 22),(R Z5858 u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6729,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,Z7363,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,Z7695,(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R Z5040 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1954 102),Z6154,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2796 102),Z6939,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z378,(R (R Z4106 u76 76) u112 112),Z378,Z378⟩,⟨(R Z1286 u90 90),(R Z5288 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2136,Z6320,Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R Z7085 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4714 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1412,Z5606,Z1412,Z1412⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6546,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3249 127),(R Z7227 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4900 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6762 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,Z7440,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z173,Z3859,Z7780,Z173⟩,⟨(R u22 Z1088 22),(R Z5088 u90 90),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u102 Z1970 102),(R Z6190 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u120 (R u116 Z2902 116) 120),Z6980,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R u1 Z424 1),Z4230,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1303,(R Z5423 u90 90),Z1303,Z1303⟩,⟨Z2153,(R Z6378 u88 88),Z2153,Z2153⟩,⟨(R u63 Z3128 63),Z7131,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z692,(R (R Z4747 u76 76) u112 112),Z692,Z692⟩,⟨Z1469,Z5730,Z1469,Z1469⟩,⟨Z2348,Z6596,Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R Z7257 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4925 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1657 u88 88),Z6026,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6797 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3579,(R Z7506 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R Z7546 u88 88),(R u65 Z26 65)⟩,⟨Z965,(R (R Z4968 u76 76) u90 90),Z965,Z965⟩,⟨(R Z1813 u100 100),Z6080,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 (R u116 Z2686 116) 120),Z6867,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3976 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1155,Z5176,Z1155,Z1155⟩,⟨Z2029,(R Z6231 u82 82),Z2029,Z2029⟩,⟨Z2984,Z7025,Z2984,Z2984⟩⟩,⟨⟨Z483,Z4470,Z483,Z483⟩,⟨Z1375,(R Z5514 u90 90),Z1375,Z1375⟩,⟨Z2189,Z6446,Z2189,Z2189⟩,⟨Z3200,(R Z7186 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z721,(R Z4815 u90 90),Z721,Z721⟩,⟨Z1506,Z5838,Z1506,Z1506⟩,⟨(R u102 Z2391 102),Z6672,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3378,(R Z7309 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7641,(R u1 Z45 1)⟩,⟨Z1004,(R Z5004 u76 76),Z1004,Z1004⟩,⟨Z1886,Z6122,Z1886,Z1886⟩,⟨(R u113 Z2745 113),(R Z6909 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4054 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1196 22),(R (R Z5231 u90 90) u112 112),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2108,Z6288,Z2108,Z2108⟩,⟨(R Z3015 u90 90),(R Z7052 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4634 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1400,(R Z5567 u90 90),Z1400,Z1400⟩,⟨(R u44 Z2248 44),Z6504,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3226,(R (R Z7208 u82 82) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z746 79),Z4882,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1530,(R Z5871 u112 112),Z1530,Z1530⟩,⟨(R u49 Z2510 49),Z6746,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,(R Z7401 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,Z7714,(R u65 Z126 65)⟩,⟨Z1075,(R Z5045 u76 76),Z1075,Z1075⟩,⟨(R u102 Z1958 102),Z6167,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6947 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z392,(R Z4118 u76 76),Z392,Z392⟩,⟨Z1291,Z5296,Z1291,Z1291⟩,⟨(R u44 Z2140 44),Z6344,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,(R Z7093 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4730,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1427,(R Z5643 u112 112),Z1427,Z1427⟩,⟨Z2295,Z6562,Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R Z7237 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4908 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5990,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6768,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3542,(R Z7489 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3868,Z7796,(R Z190 u100 100)⟩,⟨(R u22 Z1092 22),(R Z5108 u90 90),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u102 Z1974 102),(R Z6196 u82 82),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u49 Z2921 49),Z6984,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4248,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z5436,Z1307,Z1307⟩,⟨Z2167,(R Z6394 u88 88),Z2167,Z2167⟩,⟨(R u127 Z3153 127),Z7144,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,Z4766,Z697,Z697⟩,⟨Z1479,Z5736,Z1479,Z1479⟩,⟨Z2354,Z6604,Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R Z7263 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z888,(R Z4931 u76 76),Z888,Z888⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6034 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6805 u88 88),Z2594,Z2594⟩,⟨Z3594,(R Z7512 u88 88),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R Z7521 u88 88),(R u1 Z6 1)⟩,⟨Z934,(R Z4953 u76 76),Z934,Z934⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6827,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3877,Z7829,(R u1 Z201 1)⟩,⟨(R u22 Z1098 22),Z5127,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1981,(R Z6204 u82 82),Z1981,Z1981⟩,⟨(R u113 Z2947 113),Z7002,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4370 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z5462,Z1343,Z1343⟩,⟨Z2172,Z6402,Z2172,Z2172⟩,⟨(R u127 Z3165 127),Z7169,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,Z4776,Z708,Z708⟩,⟨Z1494,Z5746,Z1494,Z1494⟩,⟨Z2364,Z6628,Z2364,Z2364⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7270 u82 82),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R Z7562 u88 88),(R u65 Z32 65)⟩,⟨Z971,(R (R (R Z4975 u76 76) u90 90) u112 112),Z971,Z971⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6099,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2707 49),Z6894,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4002,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1177 u88 88),(R Z5188 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2048 36),Z6244,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2991,(R (R Z7039 u82 82) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4498 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1388,(R Z5525 u90 90),Z1388,Z1388⟩,⟨Z2229,Z6456,Z2229,Z2229⟩,⟨Z3210,(R Z7192 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z730 15),Z4827,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u22 Z1511 22),Z5846,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2401,Z6712,Z2401,Z2401⟩,⟨Z3397,(R Z7319 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,Z7660,(R u65 Z68 65)⟩,⟨Z1023,(R Z5011 u76 76),Z1023,Z1023⟩,⟨(R u102 Z1900 102),Z6130,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6916 u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z353,(R Z4074 u76 76),Z353,Z353⟩,⟨Z1273,Z5245,Z1273,Z1273⟩,⟨Z2116,Z6300,Z2116,Z2116⟩,⟨(R u63 Z3037 63),Z7067,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4678 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1405,(R Z5580 u90 90),Z1405,Z1405⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6528,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3235 63),(R Z7215 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4888,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1549 u90 90),Z5959,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2524 49),(R Z6751 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,Z7412,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7739,Z139⟩,⟨(R u22 Z1081 22),(R (R Z5052 u76 76) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u102 Z1963 102),(R Z6176 u82 82),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2849 127),(R Z6955 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4158,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1296,Z5302,Z1296,Z1296⟩,⟨Z2146,(R Z6354 u88 88),Z2146,Z2146⟩,⟨(R u116 Z3106 116),Z7100,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4738 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5680,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2319,Z6568,Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R Z7244 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4916 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1630,Z5996,Z1630,Z1630⟩,⟨(R u49 Z2547 49),Z6782,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3563,(R Z7499 u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7530 u88 88),(R u1 Z18 1)⟩,⟨Z941,(R Z4959 u76 76),Z941,Z941⟩,⟨(R Z1762 u100 100),Z6058,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2634 113),Z6832,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1130,(R Z5144 u112 112),Z1130,Z1130⟩,⟨Z2015,(R Z6210 u82 82),Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z7008,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z471,(R Z4418 u90 90),Z471,Z471⟩,⟨Z1362,Z5492,Z1362,Z1362⟩,⟨Z2182,Z6410,Z2182,Z2182⟩,⟨Z3188,(R Z7175 u82 82),Z3188,Z3188⟩⟩,⟨⟨Z713,Z4783,Z713,Z713⟩,⟨Z1499,(R Z5819 u112 112),Z1499,Z1499⟩,⟨(R Z2374 u38 38),Z6648,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3323,(R Z7276 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,Z7577,(R u1 Z37 1)⟩,⟨Z976,(R Z4984 u76 76),Z976,Z976⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6106,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2731 113),(R Z6902 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4026,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1184 22),Z5214,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u120 Z2066 120),Z6256,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3002,(R Z7043 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4530,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R (R Z5538 u90 90) u112 112),Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z6488,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3215,(R Z7201 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z735 15),Z4851,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u22 Z1515 22),(R Z5853 u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6717 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,Z7344,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,Z7672,(R u1 Z91 1)⟩,⟨Z1063,(R Z5036 u76 76),Z1063,Z1063⟩,⟨Z1911,Z6140,Z1911,Z1911⟩,⟨(R u120 Z2790 120),Z6935,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z372,(R Z4096 u76 76),Z372,Z372⟩,⟨(R Z1282 u90 90),(R Z5264 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2133,Z6310,Z2133,Z2133⟩,⟨(R u127 Z3051 127),Z7081,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4694 u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1409,Z5600,Z1409,Z1409⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6535,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3242 63),(R Z7220 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4896,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6755 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3508,Z7434,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3849,Z7770,(R u36 Z160 36)⟩,⟨(R u22 Z1085 22),Z5062,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u102 Z1967 102),(R Z6184 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6971,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z406,Z4186,Z406,Z406⟩,⟨Z1300,(R Z5418 u90 90),Z1300,Z1300⟩,⟨(R u44 Z2150 44),(R Z6366 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3120 u108 108),Z7116,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z686,(R Z4744 u76 76),Z686,Z686⟩,⟨Z1447,(R Z5704 u112 112),Z1447,Z1447⟩,⟨Z2344,Z6580,Z2344,Z2344⟩,⟨(R u127 Z3262 127),(R Z7250 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4922 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1654 u88 88),Z6014,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2551 49),(R Z6794 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3574,(R Z7503 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7538 u88 88),(R u65 Z22 65)⟩,⟨Z951,(R Z4964 u76 76),Z951,Z951⟩,⟨Z1808,Z6068,Z1808,Z1808⟩,⟨(R u120 (R u116 Z2680 116) 120),Z6846,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1151,(R Z5168 u112 112),Z1151,Z1151⟩,⟨Z2025,(R Z6226 u82 82),Z2025,Z2025⟩,⟨Z2972,Z7018,Z2972,Z2972⟩⟩,⟨⟨Z478,(R Z4454 u112 112),Z478,Z478⟩,⟨Z1367,(R Z5505 u112 112),Z1367,Z1367⟩,⟨(R Z2186 u108 108),Z6428,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3196,(R Z7179 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z717,Z4811,Z717,Z717⟩,⟨Z1503,Z5831,Z1503,Z1503⟩,⟨(R u102 Z2382 102),Z6668,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3328,(R Z7292 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,Z7604,(R u1 Z41 1)⟩,⟨Z984,(R Z4991 u76 76),Z984,Z984⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6114 u88 88),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2739 113),(R Z6906 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1190,(R Z5222 u90 90),Z1190,Z1190⟩,⟨Z2104,Z6270,Z2104,Z2104⟩,⟨Z3012,(R Z7047 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z525 15),Z4548,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1397,(R Z5561 u90 90),Z1397,Z1397⟩,⟨(R u44 Z2245 44),Z6494,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3222,(R (R Z7205 u82 82) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z743 79),Z4857,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1519,(R Z5859 u112 112),Z1519,Z1519⟩,⟨(R u44 Z2465 44),(R Z6731 u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3458,(R Z7398 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,Z7698,(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),(R Z5041 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1955 102),Z6162,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,Z6944,Z2806,Z2806⟩⟩,⟨⟨Z380,(R (R Z4108 u76 76) u112 112),Z380,Z380⟩,⟨Z1287,Z5292,Z1287,Z1287⟩,⟨(R u44 Z2137 44),Z6328,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),(R Z7086 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4716 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1413,(R Z5628 u112 112),Z1413,Z1413⟩,⟨(R u44 Z2261 44),Z6548,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3250 127),(R Z7229 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4903,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5982,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6763 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3538,Z7442,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z179,Z3861,Z7783,Z179⟩,⟨(R u22 Z1089 22),Z5091,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u102 Z1971 102),(R Z6192 u82 82),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6981,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u1 Z426 1),Z4234,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1304,(R Z5424 u90 90),Z1304,Z1304⟩,⟨Z2154,(R Z6380 u88 88),Z2154,Z2154⟩,⟨(R u63 Z3140 63),Z7136,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,(R Z4749 u76 76),Z694,Z694⟩,⟨Z1470,Z5732,Z1470,Z1470⟩,⟨Z2349,Z6598,Z2349,Z2349⟩,⟨(R u63 Z3267 63),(R Z7258 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4926 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6027,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6799 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,(R Z7508 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R Z7548 u88 88),(R u65 Z27 65)⟩,⟨Z966,(R (R Z4971 u76 76) u90 90),Z966,Z966⟩,⟨(R Z1814 u100 100),Z6088,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R Z6884 u82 82),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨Z275,Z3978,Z275,Z275⟩,⟨Z1167,Z5177,Z1167,Z1167⟩,⟨Z2030,(R Z6232 u82 82),Z2030,Z2030⟩,⟨Z2986,Z7032,Z2986,Z2986⟩⟩,⟨⟨Z484,Z4482,Z484,Z484⟩,⟨Z1376,(R Z5515 u90 90),Z1376,Z1376⟩,⟨(R u44 Z2191 44),Z6448,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3201,(R (R Z7188 u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z722,(R Z4818 u90 90),Z722,Z722⟩,⟨Z1507,(R Z5839 u112 112),Z1507,Z1507⟩,⟨(R u102 Z2392 102),Z6696,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3380,(R Z7310 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7642,(R u65 Z62 65)⟩,⟨(R u116 Z1005 116),(R Z5005 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z1892 u38 38),Z6123,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,(R Z6910 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),(R Z4062 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨Z2110,Z6290,Z2110,Z2110⟩,⟨(R Z3016 u90 90),Z7055,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4636 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1401,(R (R Z5568 u90 90) u112 112),Z1401,Z1401⟩,⟨(R u44 Z2249 44),Z6508,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3227,(R (R Z7209 u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z747 79),Z4883,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1536,Z5883,Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6747,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,(R Z7402 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z7716,(R u65 Z127 65)⟩,⟨(R u22 Z1077 22),(R Z5046 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u102 Z1959 102),Z6168,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6948 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z394,Z4122,Z394,Z394⟩,⟨Z1292,Z5297,Z1292,Z1292⟩,⟨Z2141,Z6346,Z2141,Z2141⟩,⟨(R u44 Z3087 44),(R Z7094 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4733 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1429,(R Z5648 u112 112),Z1429,Z1429⟩,⟨Z2300,Z6563,Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R Z7238 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4909 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1606,Z5991,Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z6769,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,(R Z7491 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3873,Z7801,(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1093 22),(R Z5110 u90 90),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u102 Z1975 102),(R Z6197 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2932 49),Z6985,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4250,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1308,Z5441,Z1308,Z1308⟩,⟨Z2168,(R Z6396 u88 88),Z2168,Z2168⟩,⟨(R u127 Z3154 127),Z7154,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,Z4769,Z702,Z702⟩,⟨Z1480,Z5737,Z1480,Z1480⟩,⟨Z2355,Z6608,Z2355,Z2355⟩,⟨(R u63 Z3274 63),(R Z7264 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z917,(R (R Z4933 u76 76) u112 112),Z917,Z917⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6036 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),Z6817,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3595,(R Z7513 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7522 u88 88),(R u1 Z9 1)⟩,⟨Z938,(R Z4954 u76 76),Z938,Z938⟩,⟨(R Z1737 u38 38),Z6052,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6828,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,Z7832,(R u1 Z213 1)⟩,⟨(R u22 Z1100 22),(R Z5134 u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2001,(R Z6206 u82 82),Z2001,Z2001⟩,⟨(R u113 Z2952 113),Z7003,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4374 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,Z5463,Z1355,Z1355⟩,⟨Z2179,Z6404,Z2179,Z2179⟩,⟨(R u127 Z3166 127),Z7172,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,Z4778,Z709,Z709⟩,⟨Z1495,(R Z5748 u112 112),Z1495,Z1495⟩,⟨Z2367,Z6630,Z2367,Z2367⟩,⟨(R u127 Z3297 127),(R Z7271 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R Z7563 u88 88),(R u65 Z34 65)⟩,⟨Z972,(R (R Z4977 u76 76) u90 90),Z972,Z972⟩,⟨(R u36 Z1822 36),Z6100,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2717 49),Z6899,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4006,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),(R Z5189 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6246,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2992,(R Z7040 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4506,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R Z5531 u90 90),Z1389,Z1389⟩,⟨Z2235,Z6458,Z2235,Z2235⟩,⟨Z3212,(R Z7193 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z731 15),Z4836,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1512,(R Z5848 u112 112),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6713,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3412,Z7332,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7667,(R u65 Z70 65)⟩,⟨(R u22 Z1025 22),(R Z5029 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u102 Z1901 102),Z6132,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u120 Z2781 120),Z6921,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z365,(R Z4078 u76 76),Z365,Z365⟩,⟨Z1274,Z5260,Z1274,Z1274⟩,⟨Z2121,Z6302,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z7068 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,(R Z4680 u112 112),Z579,Z579⟩,⟨Z1406,(R (R Z5582 u90 90) u112 112),Z1406,Z1406⟩,⟨(R u44 Z2254 44),Z6530,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3237 63),(R Z7216 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4890 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1550 u86 86),Z5960,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2525 113),(R Z6752 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,Z7421,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z7752,Z141⟩,⟨(R u22 Z1082 22),(R (R Z5053 u76 76) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u102 Z1964 102),(R (R Z6178 u82 82) u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2850 127),(R Z6957 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4162,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1297,(R Z5303 u112 112),Z1297,Z1297⟩,⟨(R u44 Z2147 44),(R Z6358 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u116 Z3108 116),Z7106,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z669,(R Z4739 u76 76),Z669,Z669⟩,⟨(R (R Z1444 u76 76) u90 90),Z5688,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2327,Z6572,Z2327,Z2327⟩,⟨(R u127 Z3259 127),(R Z7246 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4917 u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1644,Z6002,Z1644,Z1644⟩,⟨(R u49 Z2548 49),Z6786,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3564,(R Z7500 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7532 u88 88),(R u65 Z19 65)⟩,⟨Z948,(R Z4960 u76 76),Z948,Z948⟩,⟨Z1765,Z6060,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6837,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,Z5146,Z1141,Z1141⟩,⟨Z2016,(R Z6212 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z7009,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,Z4422,Z472,Z472⟩,⟨Z1363,(R Z5495 u112 112),Z1363,Z1363⟩,⟨(R Z2183 u108 108),Z6412,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3189,(R Z7176 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z714,(R Z4799 u90 90),Z714,Z714⟩,⟨Z1500,Z5822,Z1500,Z1500⟩,⟨(R u102 Z2379 102),Z6652,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3324,(R Z7277 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,Z7584,(R u1 Z38 1)⟩,⟨Z978,(R Z4985 u76 76),Z978,Z978⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6108,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2732 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4030,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1185 22),(R Z5218 u112 112),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6258,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3003,(R Z7044 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨Z1394,(R Z5540 u90 90),Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z6490,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3216,(R (R Z7202 u82 82) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z739 15),Z4852,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1516,Z5855,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6719,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,Z7349,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z7688,(R u1 Z92 1)⟩,⟨Z1064,(R Z5037 u76 76),Z1064,Z1064⟩,⟨Z1923,Z6144,Z1923,Z1923⟩,⟨(R u120 (R u102 Z2791 102) 120),Z6936,(R u120 (R u102 Z2791 102) 120),(R u120 (R u102 Z2791 102) 120)⟩⟩,⟨⟨Z374,(R Z4098 u76 76),Z374,Z374⟩,⟨(R Z1283 u90 90),Z5266,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2134,Z6312,Z2134,Z2134⟩,⟨(R u127 Z3056 127),(R Z7082 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,(R Z4696 u112 112),Z618,Z618⟩,⟨Z1410,Z5601,Z1410,Z1410⟩,⟨(R u44 Z2258 44),Z6536,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3247 63),(R Z7225 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4897,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5966,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6757 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3528,Z7435,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3854,Z7774,(R u36 Z161 36)⟩,⟨(R u22 Z1086 22),Z5066,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u102 Z1968 102),(R Z6186 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6973,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4206,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,(R Z5419 u90 90),Z1301,Z1301⟩,⟨(R u44 Z2151 44),(R Z6368 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3124,Z7126,Z3124,Z3124⟩⟩,⟨⟨Z689,(R Z4745 u76 76),Z689,Z689⟩,⟨Z1452,Z5725,Z1452,Z1452⟩,⟨Z2345,Z6586,Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z7255 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4923 u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1655,Z6023,Z1655,Z1655⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6795 u88 88),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3575,(R Z7504 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7539 u88 88),(R u65 Z24 65)⟩,⟨Z961,(R Z4965 u76 76),Z961,Z961⟩,⟨Z1809,Z6072,Z1809,Z1809⟩,⟨(R u116 Z2682 116),Z6849,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z247,Z3895,Z247,Z247⟩,⟨Z1153,Z5173,Z1153,Z1153⟩,⟨Z2027,(R Z6228 u82 82),Z2027,Z2027⟩,⟨Z2977,Z7020,Z2977,Z2977⟩⟩,⟨⟨Z481,Z4462,Z481,Z481⟩,⟨Z1369,(R Z5509 u90 90),Z1369,Z1369⟩,⟨Z2187,Z6442,Z2187,Z2187⟩,⟨Z3197,(R Z7181 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z719,Z4812,Z719,Z719⟩,⟨Z1504,(R Z5833 u112 112),Z1504,Z1504⟩,⟨(R u102 Z2383 102),Z6670,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3355,Z7296,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,Z7617,(R u1 Z43 1)⟩,⟨Z987,(R Z4995 u76 76),Z987,Z987⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6907 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1193 22),(R Z5224 u90 90),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2105,Z6278,Z2105,Z2105⟩,⟨(R Z3013 u90 90),(R Z7049 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z530 15),Z4550,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1398,(R (R Z5562 u90 90) u112 112),Z1398,Z1398⟩,⟨(R u44 Z2246 44),Z6496,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3223,(R (R Z7206 u82 82) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z744 79),Z4878,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u22 Z1520 22),(R Z5864 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2478,(R Z6734 u88 88),Z2478,Z2478⟩,⟨Z3460,(R Z7399 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7703,(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R Z5042 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z1956 102),Z6164,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),Z6945,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z383,(R Z4114 u76 76),Z383,Z383⟩,⟨Z1289,Z5293,Z1289,Z1289⟩,⟨(R u44 Z2138 44),Z6336,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),(R Z7088 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4718 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1414,(R Z5634 u112 112),Z1414,Z1414⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6554,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3251 127),(R Z7231 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4904 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5984,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6765 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3539,Z7443,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3864,Z7785,(R Z188 u76 76)⟩,⟨(R u22 Z1090 22),(R Z5103 u90 90),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u102 Z1972 102),(R Z6194 u82 82),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2912,Z6982,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),(R Z4238 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1305,(R (R Z5427 u90 90) u112 112),Z1305,Z1305⟩,⟨Z2155,(R Z6386 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3151 127),Z7138,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,(R Z4750 u76 76),Z695,Z695⟩,⟨Z1471,Z5733,Z1471,Z1471⟩,⟨Z2351,Z6599,Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R Z7259 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4929 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6028,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6802 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3591,(R Z7510 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3668,(R Z7550 u88 88),(R u65 Z28 65)⟩,⟨Z967,(R (R Z4972 u76 76) u90 90),Z967,Z967⟩,⟨(R Z1815 u100 100),Z6094,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z6887 u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u102 Z277 102),Z3982,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1168,(R Z5179 u112 112),Z1168,Z1168⟩,⟨(R u36 Z2035 36),(R Z6238 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2988,Z7036,Z2988,Z2988⟩⟩,⟨⟨Z485,Z4486,Z485,Z485⟩,⟨Z1381,(R (R Z5517 u90 90) u112 112),Z1381,Z1381⟩,⟨(R u44 Z2192 44),Z6452,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3202,(R Z7189 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z723,(R Z4819 u90 90),Z723,Z723⟩,⟨(R u22 Z1508 22),Z5842,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2393,Z6698,Z2393,Z2393⟩,⟨Z3392,(R Z7311 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,Z7653,(R u65 Z63 65)⟩,⟨(R u116 Z1006 116),(R Z5006 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z1893 u38 38),Z6124,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,(R Z6911 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),(R Z4064 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1236,Z5240,Z1236,Z1236⟩,⟨Z2112,Z6292,Z2112,Z2112⟩,⟨(R Z3017 u90 90),Z7057,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4646,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1402,(R Z5571 u90 90),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6510,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3228,(R (R Z7211 u82 82) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z748 79),Z4884,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1542,Z5915,Z1542,Z1542⟩,⟨(R u49 Z2514 49),(R Z6748 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R Z7404 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,Z7728,(R u65 Z128 65)⟩,⟨(R u22 Z1078 22),(R (R Z5047 u76 76) u112 112),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u102 Z1960 102),(R Z6170 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6949 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z397,(R Z4134 u90 90),Z397,Z397⟩,⟨Z1293,Z5298,Z1293,Z1293⟩,⟨Z2142,Z6348,Z2142,Z2142⟩,⟨(R Z3093 u52 52),Z7096,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4734 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1438,Z5656,Z1438,Z1438⟩,⟨Z2302,Z6564,Z2302,Z2302⟩,⟨(R u127 Z3255 127),(R Z7239 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4910 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1617,Z5992,Z1617,Z1617⟩,⟨(R u113 Z2538 113),Z6772,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3555,(R Z7492 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3874,Z7802,(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1094 22),(R (R Z5111 u90 90) u112 112),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u102 Z1976 102),(R Z6198 u82 82),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2940 113),Z6990,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4354 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,Z5447,Z1309,Z1309⟩,⟨Z2169,(R Z6398 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3162 127),Z7156,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z703,(R Z4770 u90 90),Z703,Z703⟩,⟨Z1481,(R Z5739 u112 112),Z1481,Z1481⟩,⟨Z2358,Z6622,Z2358,Z2358⟩,⟨(R u127 Z3291 127),(R Z7265 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z922,(R Z4935 u76 76),Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6042,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6818,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R Z7515 u88 88),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27264 ok27264)
