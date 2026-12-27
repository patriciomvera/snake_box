import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s34080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050849) (lf 666609716570521612) (lf 57349)) (node (lf 100617059360903) (lf 927848738104918074) (lf 8117414170323392626744) (lf 100617059360903)) (node (lf 12101460473106039095364) (lf 954855485617045544) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 53332555800609) (lf 9298276025712291807322) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 5033271307) (lf 3178821) (lf 7748569336651822268428) (lf 5033271307)) (node (lf 7583686697) (lf 1080983770423492698) (lf 7674755369545411149892) (lf 7583686697)) (node (lf 8781650092566125265038) (lf 131948912148524) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15503777959) (lf 81370236518420) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537312403) (lf 3539297) (lf 1044916484390453268) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 131948912050192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972369429) (lf 954865381221597242) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584161873) (lf 1004403883382341674) (lf 7584161873) (lf 7584161873))) (node (node (lf 121506572181645) (lf 878304192388087836) (lf 8560199067492894195748) (lf 121506572181645)) (node (lf 16912982172) (lf 900805692213428252) (lf 16912982172) (lf 16912982172)) (node (lf 50033349713947) (lf 9298276015816687157320) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 1004423676336767044) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1204359) (lf 3375377) (lf 6936723446222775697420) (lf 1204359)) (node (lf 57728185999397) (lf 136352529055808) (lf 909828285704781880) (lf 57728185999397)) (node (lf 58829174317131) (lf 819750793317302316) (lf 58829174317131) (lf 58829174317131)) (node (lf 876645) (lf 801717705861644300) (lf 876645) (lf 876645))) (node (node (lf 42333143965709) (lf 3539273) (lf 6936714443421567451156) (lf 42333143965709)) (node (lf 1466419) (lf 92363272028176) (lf 1044942873474957380) (lf 1466419)) (node (lf 62128917192781) (lf 1080983764853276716) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905372803301) (lf 860288694903832612) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14429642899) (lf 3252619) (lf 747687705881919524) (lf 14429642899)) (node (lf 136901614297257) (lf 954876376337989648) (lf 136901614297257) (lf 136901614297257)) (node (lf 64327135043605) (lf 116553870311488) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 1004411580500721714) (lf 16577880275) (lf 16577880275))) (node (node (lf 1319067) (lf 954870334661230632) (lf 8560118003799113007142) (lf 1319067)) (node (lf 680003) (lf 1080949679992700956) (lf 680003) (lf 680003)) (node (lf 53332555817037) (lf 1117010363385823308) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 1044943972181205062) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1351813) (lf 3195173) (lf 828739303156154380) (lf 1351813)) (node (lf 129205167055019) (lf 117660831105100) (lf 7453367414664683094076) (lf 129205167055019)) (node (lf 44535388921925) (lf 1116992771199516716) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925315) (lf 105012756414476) (lf 1925315) (lf 1925315))) (node (node (lf 5301739535) (lf 3244369) (lf 7748434233061047418900) (lf 5301739535)) (node (lf 4094058533) (lf 113254932512784) (lf 990902974870650954) (lf 4094058533)) (node (lf 1080987069898670280) (lf 963865983540789294) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1958123) (lf 105014367027236) (lf 1958123) (lf 1958123))) (node (node (lf 10537361547) (lf 3408255) (lf 801730899531415588) (lf 10537361547)) (node (lf 138001260044443) (lf 1080983764853276688) (lf 138001260044443) (lf 138001260044443)) (node (lf 65426915254355) (lf 1117010363385823296) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147447) (lf 1004411580903374904) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362346525) (lf 113262784528428) (lf 7231970447087142141994) (lf 4362346525)) (node (lf 1026930679425286276) (lf 92363272060968) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 51132995575837) (lf 8265105228598277226574) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007727) (lf 1004423677142073424) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1368199) (lf 3424565) (lf 882782498684698636) (lf 1368199)) (node (lf 3154468903) (lf 1135020368882270286) (lf 936852082492309564) (lf 3154468903)) (node (lf 44535523139599) (lf 136347495432236) (lf 44535523139599) (lf 44535523139599)) (node (lf 15369543845) (lf 1004396185324437524) (lf 15369543845) (lf 15369543845))) (node (node (lf 3422773267) (lf 3211609) (lf 7674728321559367811092) (lf 3422773267)) (node (lf 11363716799950966112276) (lf 1008901980485435408) (lf 1044956067614490716) (lf 11363716799950966112276)) (node (lf 133605092925651) (lf 9150666020136072118318) (lf 133605092925651) (lf 133605092925651)) (node (lf 16913400036) (lf 860288695038050342) (lf 16913400036) (lf 16913400036))) (node (node (lf 85837127537679366701088780) (lf 13086851088) (lf 8117414159328276348964) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 900805692213264412) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287348809) (lf 8265069196502723313736) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926621024345) (lf 1004411581171810364) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1351717) (lf 981891932828155950) (lf 846774594265645106) (lf 1351717)) (node (lf 8486466157489772093634) (lf 9150404808059149271080) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298167940976811344028) (lf 8265123246295321624660) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1958079) (lf 127558314950744) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 548869) (lf 3162371) (lf 6567779557548658819084) (lf 548869)) (node (lf 8486285992611741450374) (lf 1008913531397734458) (lf 7453367412465659838520) (lf 8486285992611741450374)) (node (lf 114912455614661) (lf 7896134297435675148328) (lf 114912455614661) (lf 114912455614661)) (node (lf 106389051217826615441096736) (lf 122608700391487) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 10403029131) (lf 3293509) (lf 936825696092291084) (lf 10403029131)) (node (lf 4362444841) (lf 1117015865977405536) (lf 909834884653596740) (lf 4362444841)) (node (lf 53331750412365) (lf 1008919572671741996) (lf 53331750412365) (lf 53331750412365)) (node (lf 66527500509225) (lf 1044940126843371540) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295474325) (lf 3342691) (lf 6272640672762163413028) (lf 14295474325)) (node (lf 1515577) (lf 927851479636181008) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 8265069188806141919290) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952553) (lf 1004413778987139114) (lf 17248952553) (lf 17248952553))) (node (node (lf 8117288054694580748428) (lf 927848736091652124) (lf 8560226089090658467876) (lf 8117288054694580748428)) (node (lf 516143) (lf 1134992876326354972) (lf 516143) (lf 516143)) (node (lf 138003542139091) (lf 1008919572671742028) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 107764958265412) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597579) (lf 3326229) (lf 7305676342096147333132) (lf 1597579)) (node (lf 12416524455) (lf 954873085252239432) (lf 936849883469054008) (lf 12416524455)) (node (lf 99740291179273090748661770) (lf 927837185984806956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 942147) (lf 860290892316508172) (lf 942147) (lf 942147))) (node (node (lf 81000834017446539126980612) (lf 3293515) (lf 7674584206371291693076) (lf 81000834017446539126980612)) (node (lf 102816619585683) (lf 963862685005709328) (lf 936857580050448454) (lf 102816619585683)) (node (lf 53331750363153) (lf 1117015860944044076) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905372803241) (lf 882810541331480612) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237141) (lf 3473785) (lf 7305676355290286866468) (lf 1237141)) (node (lf 1531963) (lf 1080977167783411728) (lf 1531963) (lf 1531963)) (node (lf 121510330785989) (lf 136347495530560) (lf 121510330785989) (lf 121510330785989)) (node (lf 16309182643) (lf 122607492595762) (lf 16309182643) (lf 16309182643))) (node (node (lf 1826977) (lf 95668450738220) (lf 8560199068592405823526) (lf 1826977)) (node (lf 1728707) (lf 8043735265026314502172) (lf 1728707) (lf 1728707)) (node (lf 68725718605909) (lf 1117012562409111628) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599005) (lf 1004417079669555274) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 7231970430594467725324) (lf 13221601413)) (node (lf 1053937981793255562) (lf 123158389325900) (lf 8117450201319434911804) (lf 1053937981793255562)) (node (lf 42336231399437) (lf 954865381221548076) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876069) (lf 990868890211549196) (lf 1876069) (lf 1876069))) (node (node (lf 11745222795) (lf 3227987) (lf 6936804515414115024916) (lf 11745222795)) (node (lf 7852154917) (lf 123151745122320) (lf 945870278742392912) (lf 7852154917)) (node (lf 1080987069898670280) (lf 1116988373153087534) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040943819) (lf 990882084351082532) (lf 16040943819) (lf 16040943819))) (node (node (lf 14698111123) (lf 13086851107) (lf 7231952429390097743908) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 1117024657037197328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103367511432038939215151126) (lf 1135030259721961536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 105015709204536) (lf 16712130775) (lf 16712130775))) (node (node (lf 6510092321) (lf 123156241842220) (lf 846770194340085802) (lf 6510092321)) (node (lf 47834058006599) (lf 954855485616783400) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709890978005) (lf 8265123242996786741326) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 122609640079442) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 7453376395475658784780) (lf 11208417415)) (node (lf 131403384971431) (lf 1008922877850550356) (lf 8117513251714218213436) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 954873077803057196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7047274567) (lf 1004406080929234964) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403094675) (lf 3391835) (lf 8560172037099036901396) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 100059853537296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605361377491) (lf 1080963973643763766) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449960527) (lf 1004411579695415334) (lf 7449960527) (lf 7449960527))) (node (node (lf 85837127663781805736230924) (lf 119857706909712) (lf 7674728330355460833316) (lf 85837127663781805736230924)) (node (lf 35738221912093) (lf 963856087935975452) (lf 35738221912093) (lf 35738221912093)) (node (lf 66526963769429) (lf 9150539933640156676168) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 1044957721713770556) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 125355601207458) (lf 107214598045750) (lf 891810590539431986) (lf 125355601207458)) (node (lf 8486466157489704943750) (lf 954855485616947240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1826911) (lf 9298276022413756923988) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 1044956066809110620) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 7305649320498383061004) (lf 155659)) (node (lf 2751782949) (lf 13086851136) (lf 8117450199120411656248) (lf 2751782949)) (node (lf 15638012103) (lf 8265096200508301541416) (lf 15638012103) (lf 15638012103)) (node (lf 141302345474257) (lf 666609717040283660) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624270987) (lf 3227975) (lf 990868890010189836) (lf 13624270987)) (node (lf 7583834157) (lf 756690501989793808) (lf 936856482417868868) (lf 7583834157)) (node (lf 62127843434569) (lf 1008922871206674476) (lf 62127843434569) (lf 62127843434569)) (node (lf 108807751456828358694338600) (lf 81371645861908) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5838659603) (lf 3309929) (lf 7231871364596804927524) (lf 5838659603)) (node (lf 35737953558569) (lf 1080973869248479248) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327672078421) (lf 927851479636181056) (lf 64327672078421) (lf 64327672078421)) (node (lf 1990771) (lf 122606955954218) (lf 1990771) (lf 1990771))) (node (node (lf 8117414157133615890572) (lf 1008913529384468508) (lf 1044925280483475492) (lf 8117414157133615890572)) (node (lf 4362575929) (lf 8043681221830785957916) (lf 4362575929) (lf 4362575929)) (node (lf 120410684874907) (lf 963886874261880908) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 1004413780866187334) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 6936777489418304241676) (lf 1409392645)) (node (lf 15637749925) (lf 1008916278633300040) (lf 945857082723811384) (lf 15637749925)) (node (lf 120410416439435) (lf 1008901980485435436) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990885) (lf 891789696731439116) (lf 1990885) (lf 1990885))) (node (node (lf 85771370446980) (lf 3359055) (lf 8560036929110215540756) (lf 85771370446980)) (node (lf 1089973376620322978) (lf 1116985074618007568) (lf 108859436499014) (lf 1089973376620322978)) (node (lf 101553310987325458780586000) (lf 1135043453861691436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8855486620552901755048) (lf 1004411579561197604) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1515669) (lf 3219847) (lf 765702104391434276) (lf 1515669)) (node (lf 103916399648939) (lf 1080980466318344208) (lf 103916399648939) (lf 103916399648939)) (node (lf 120960574963908) (lf 1080977167783411776) (lf 120960574963908) (lf 120960574963908)) (node (lf 8389599349) (lf 105015306780722) (lf 8389599349) (lf 8389599349))) (node (node (lf 1826971) (lf 4295327779) (lf 1044926379995103270) (lf 1826971)) (node (lf 97926681115943860034904130) (lf 8043744272225569259548) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68725718605853) (lf 1135030259721961548) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050813) (lf 990902981514461258) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1105927) (lf 3162411) (lf 7748479264659274694668) (lf 1105927)) (node (lf 4094009387) (lf 954876383787122766) (lf 7748524327043827548220) (lf 4094009387)) (node (lf 51132727140365) (lf 109955995140140) (lf 51132727140365) (lf 51132727140365)) (node (lf 7852564549) (lf 105012756643852) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892968591) (lf 3424597) (lf 828743703081713684) (lf 13892968591)) (node (lf 7852236857) (lf 819750793317302288) (lf 8560280156475442823248) (lf 7852236857)) (node (lf 47834460741651) (lf 8855337970971087274030) (lf 47834460741651) (lf 47834460741651)) (node (lf 15772246187) (lf 1044925280483532836) (lf 15772246187) (lf 15772246187))) (node (node (lf 8043618171440365453450) (lf 13086588944) (lf 8560118002699601379364) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 7822176177757792567324) (lf 35738222026797) (lf 35738222026797)) (node (lf 1108007568553951430) (lf 954873077803089992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 1044936275599810616) (lf 16577781975) (lf 16577781975))) (node (node (lf 303139) (lf 138551552344108) (lf 1044928579018358826) (lf 303139)) (node (lf 98531217785703672605851654) (lf 1080956277062205480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 121510733455517) (lf 9150593980134220103758) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 1044957723190165586) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1646727) (lf 3522875) (lf 8560181039900245147660) (lf 1646727)) (node (lf 1071961176664227982) (lf 981902379597906006) (lf 103361878360124) (lf 1071961176664227982)) (node (lf 114912858300559) (lf 1080973869248479276) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040927463) (lf 891794096455729172) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 3244381) (lf 891794097865015316) (lf 14161207443)) (node (lf 135802102669491) (lf 102258876825616) (lf 135802102669491) (lf 135802102669491)) (node (lf 8043744303020015894674) (lf 8265042165009354391606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194319) (lf 122606687289382) (lf 16175194319) (lf 16175194319))) (node (node (lf 103914386186381) (lf 131954482479120) (lf 7453376408669798318116) (lf 103914386186381)) (node (lf 8389107757) (lf 1116978477548273692) (lf 8389107757) (lf 8389107757)) (node (lf 12691792317210438565960) (lf 8855401035659521736776) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140754200477928) (lf 909834883244310596) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 30239724216359) (lf 954870335600754742) (lf 8117513246216660074546) (lf 30239724216359)) (node (lf 57729259987013) (lf 1116985074618204200) (lf 57729259987013) (lf 57729259987013)) (node (lf 778319) (lf 9298140915524447191126) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 127556167565416) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 738667310608580620) (lf 1204357)) (node (lf 7046766631) (lf 119859854393408) (lf 891813887195267128) (lf 7046766631)) (node (lf 15638077641) (lf 8265105207707556298792) (lf 15638077641) (lf 15638077641)) (node (lf 1153045214564941984) (lf 1004392886252634124) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7453250302387237781643) (lf 3375433) (lf 1044912087149379596) (lf 7453250302387237781643)) (node (lf 7583637521) (lf 954848888546885648) (lf 990899676335767620) (lf 7583637521)) (node (lf 62127843434513) (lf 1008923970718318636) (lf 62127843434513) (lf 62127843434513)) (node (lf 132506789404873) (lf 1004393987374891044) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1237127) (lf 3457393) (lf 7748380198661611896868) (lf 1237127)) (node (lf 8120705081) (lf 119852807847952) (lf 8120705081) (lf 8120705081)) (node (lf 64327403610133) (lf 1008916274136809536) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896947) (lf 882810542271004722) (lf 7986896947) (lf 7986896947))) (node (node (lf 778273) (lf 107213658357800) (lf 1044925281288912932) (lf 778273)) (node (lf 1597507) (lf 954848888547278876) (lf 1597507) (lf 1597507)) (node (lf 9224371956933029609626) (lf 1117009263874179148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 108858027212870) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 7231952416195958210572) (lf 4630683653)) (node (lf 32438747504683) (lf 1135017070347386952) (lf 1044936275599753272) (lf 32438747504683)) (node (lf 981897982089117834) (lf 100059853537324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990887) (lf 1004413776973873164) (lf 1990887) (lf 1990887))) (node (node (lf 85771370446980) (lf 3490127) (lf 6936777493816350752788) (lf 85771370446980)) (node (lf 4094107699) (lf 102258474057744) (lf 945866978328461386) (lf 4094107699)) (node (lf 123709085573321) (lf 900815587818078254) (lf 123709085573321) (lf 123709085573321)) (node (lf 1925227) (lf 1004417077119418404) (lf 1925227) (lf 1925227))) (node (node (lf 3959660571) (lf 3506557) (lf 7305712384087305895972) (lf 3959660571)) (node (lf 138001394393259) (lf 1080981565829988368) (lf 138001394393259) (lf 138001394393259)) (node (lf 990909030104334484) (lf 1117009263874179136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 882810542673657912) (lf 2023543) (lf 2023543))) (node (node (lf 1564815) (lf 109964249595948) (lf 1044926380800540710) (lf 1564815)) (node (lf 97926681115943859833552900) (lf 9150593952646429409308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68725987057741) (lf 8265096221399022469198) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056891) (lf 111058459811914) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 7305793435686459179020) (lf 4765048839)) (node (lf 3020201997) (lf 1008919577168183374) (lf 7748542341442337062972) (lf 3020201997)) (node (lf 12249052440094493409292) (lf 117653516058668) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15638241477) (lf 738671709124853780) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389081661512728588) (lf 3473751) (lf 846758099712180244) (lf 10035389081661512728588)) (node (lf 4093943829) (lf 927837185984806928) (lf 115456506265682) (lf 4093943829)) (node (lf 102158438002440724053245970) (lf 8855401021365870575662) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554573144292) (lf 122606553301028) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 51129237020685) (lf 107214866432016) (lf 7453331372673524531236) (lf 51129237020685)) (node (lf 4094124061) (lf 783712100156801052) (lf 4094124061) (lf 4094124061)) (node (lf 9076798001593970114710) (lf 1080973869248512072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 122607895478328) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 107214061273134) (lf 828760193877082162) (lf 1351843)) (node (lf 113812943986823) (lf 7379481348182792060968) (lf 113812943986823) (lf 113812943986823)) (node (lf 139103322218653) (lf 8043744303011894837332) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 120952655151192) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1646761) (lf 3440961) (lf 909804096448970764) (lf 1646761)) (node (lf 3154485265) (lf 1117010368419266646) (lf 7674737355146901635140) (lf 3154485265)) (node (lf 113813078204559) (lf 116553870311468) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911047) (lf 1004417076045676564) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 945837291514511380) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 116553870213136) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 9150539923744552026166) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 105014501474342) (lf 16040911055) (lf 16040911055))) (node (node (lf 103914654638221) (lf 89620667007004) (lf 8560181053094384680996) (lf 103914654638221)) (node (lf 12685099164) (lf 819740899189112860) (lf 12685099164) (lf 12685099164)) (node (lf 1794139) (lf 9150566955237920948296) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 1004418178778546244) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 96218610196615) (lf 1080971125167358006) (lf 1044932977870307378) (lf 96218610196615)) (node (lf 48933703852101) (lf 8265042157312772997160) (lf 48933703852101) (lf 48933703852101)) (node (lf 1827023) (lf 9150666042126304673878) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 6789068428839538032652) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 90117) (lf 17249018097) (lf 666609718449569804) (lf 90117)) (node (lf 127005875364007) (lf 954870335869190202) (lf 8560136028093227171896) (lf 127005875364007)) (node (lf 12101532535098123534404) (lf 963862685006004264) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 70925010280529) (lf 9298276029010826690656) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 5033385995) (lf 3195205) (lf 936825694213242892) (lf 5033385995)) (node (lf 4362461201) (lf 1117012567442522202) (lf 7748542345840383574084) (lf 4362461201)) (node (lf 8781650092016033906830) (lf 136347495530540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9076870068535266164902) (lf 122605479329812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408787) (lf 3162467) (lf 81371645804564) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 136347495432208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995625029) (lf 1116994970222854202) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323209296) (lf 860290894329774122) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 121508719730837) (lf 107212853215260) (lf 909817292467552292) (lf 121508719730837)) (node (lf 532543) (lf 85767007764508) (lf 532543) (lf 532543)) (node (lf 104576584825608357357961242) (lf 954876376337989708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 1044942878508122180) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335431) (lf 3457297) (lf 8560036924712169029644) (lf 1335431)) (node (lf 7046897705) (lf 138551552344128) (lf 8117477220718175928376) (lf 7046897705)) (node (lf 58829979639883) (lf 95661806960684) (lf 58829979639883) (lf 58829979639883)) (node (lf 876647) (lf 1004400582834143244) (lf 876647) (lf 876647))) (node (node (lf 42334217707533) (lf 3162443) (lf 7231862348601457147924) (lf 42334217707533)) (node (lf 3959873587) (lf 900812289282998288) (lf 7674755370644922777670) (lf 3959873587)) (node (lf 53331750395921) (lf 1117012562409111596) (lf 53331750395921) (lf 53331750395921)) (node (lf 132506789388457) (lf 1004403882979688484) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282159239) (lf 3375481) (lf 6789167521225479897124) (lf 12282159239)) (node (lf 16711622839) (lf 963883575726948368) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632900) (lf 117653516156992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 1004417078058942514) (lf 16577880243) (lf 16577880243))) (node (node (lf 1319063) (lf 963877533915988008) (lf 8560136018197622521894) (lf 1319063)) (node (lf 1614019) (lf 1116978477548535836) (lf 1614019) (lf 1614019)) (node (lf 68725987057755) (lf 1135024762163740748) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227422780) (lf 1044957722384859206) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1613957) (lf 3227941) (lf 8117396131735627300876) (lf 1613957)) (node (lf 129205167022219) (lf 119857706909772) (lf 7674728343549600366652) (lf 129205167022219)) (node (lf 51132727140427) (lf 102258876825644) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925283) (lf 76972190007308) (lf 1925283) (lf 1925283))) (node (node (lf 5301723147) (lf 3260753) (lf 801722103438393364) (lf 5301723147)) (node (lf 4094058517) (lf 116553870049296) (lf 111058459754570) (lf 4094058517)) (node (lf 123159329751240) (lf 981880382318706734) (lf 123159329751240) (lf 123159329751240)) (node (lf 2056427) (lf 90166329540644) (lf 2056427) (lf 2056427))) (node (node (lf 12550643867) (lf 3441023) (lf 8560090981101837107236) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 1135026961187029008) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 48934106587159) (lf 1135024762163740736) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 1004413779926663224) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830173) (lf 116561319460908) (lf 7305757423382114566186) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 900812289283031080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68725718556701) (lf 8855401038958056620110) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 1044957723055947856) (lf 974959) (lf 974959)))) (node (node (node (lf 1630343) (lf 3359031) (lf 8117450174931155845132) (lf 1630343)) (node (lf 7449468971) (lf 963886881576763476) (lf 8117504244514963456060) (lf 7449468971)) (node (lf 61028331806791) (lf 138546787123244) (lf 61028331806791) (lf 61028331806791)) (node (lf 1892455) (lf 860285395295158292) (lf 1892455) (lf 1892455))) (node (node (lf 5570256915) (lf 3277145) (lf 7748515297854340235284) (lf 5570256915)) (node (lf 11363716799950965997588) (lf 1080959575597105168) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 118211795902611) (lf 900819985864589366) (lf 118211795902611) (lf 118211795902611)) (node (lf 1957999) (lf 1004403883113906214) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663781805736280084) (lf 113262784528400) (lf 8560136017098110894116) (lf 85837127663781805736280084)) (node (lf 4362575917) (lf 85767007600668) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769431) (lf 9150512912042392404040) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 1004413780195098684) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3020234789) (lf 1008901984982138926) (lf 7674728338052042227762) (lf 3020234789)) (node (lf 7896134315035445444742) (lf 900812289283194920) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135030266232520860) (lf 9150566961834990714964) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1827007) (lf 12818743384) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 90119) (lf 3187075) (lf 6789140486433576091660) (lf 90119)) (node (lf 8486322021408760414342) (lf 1080971125435793466) (lf 7674728341350577111096) (lf 8486322021408760414342)) (node (lf 128106595147973) (lf 8265069178910537269288) (lf 128106595147973) (lf 128106595147973)) (node (lf 106390194929471084095537184) (lf 107764958093380) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 11476770955) (lf 3342661) (lf 945832893468000268) (lf 11476770955)) (node (lf 3020234769) (lf 1135030264486920288) (lf 936856480538820676) (lf 3020234769)) (node (lf 62127843434573) (lf 1080977167783411756) (lf 62127843434573) (lf 62127843434573)) (node (lf 108807751488355205487820872) (lf 1044916484390510612) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14295408773) (lf 3178857) (lf 6567788577942053109796) (lf 14295408773)) (node (lf 4362543159) (lf 954873077803057168) (lf 4362543159) (lf 4362543159)) (node (lf 46734814781461) (lf 8043735281518988918842) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175145169) (lf 93464864423978) (lf 16175145169) (lf 16175145169))) (node (node (lf 8117414157133615939732) (lf 954870333855924252) (lf 936838890231824420) (lf 8117414157133615939732)) (node (lf 1564859) (lf 900805692481929244) (lf 1564859) (lf 1564859)) (node (lf 121510733439131) (lf 1080977167783411788) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 107759924928580) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 3375389) (lf 7674611223571009454092) (lf 1597587)) (node (lf 128105521160359) (lf 963880277192015907) (lf 8117504242315940200504) (lf 128105521160359)) (node (lf 99740291233316286277107722) (lf 954858784151683116) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 106994141370981130044981282) (lf 846753702135431180) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136398098442) (lf 3375437) (lf 738671708655091732) (lf 81000834017453136398098442)) (node (lf 133603213631667) (lf 981877083783626768) (lf 8560226107782356140102) (lf 133603213631667)) (node (lf 62127843385361) (lf 1135030259721961516) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506789159081) (lf 882795693293994020) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1515671) (lf 3506553) (lf 7674611236765148987428) (lf 1515671)) (node (lf 94902964506261946789871642) (lf 1117005965339246608) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510330785941) (lf 963883575726948416) (lf 121510330785941) (lf 121510330785941)) (node (lf 1126035163082014898) (lf 1004423675128807474) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1269911) (lf 107214061027372) (lf 936839987864404006) (lf 1269911)) (node (lf 1613893) (lf 8265096193911231774748) (lf 1613893) (lf 1613893)) (node (lf 51133398294557) (lf 1135026961187029068) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598973) (lf 1004418179181199434) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 7305757406889440149516) (lf 11074183301)) (node (lf 1053944578863022218) (lf 131954482479180) (lf 8560172059089269456956) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 1080966172666970156) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852597349) (lf 1004423672578670604) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892706443) (lf 3277139) (lf 7674674278363839266836) (lf 13892706443)) (node (lf 7852154901) (lf 131948911886352) (lf 990906273405534288) (lf 7852154901)) (node (lf 131956429430984) (lf 1135002771931004974) (lf 131956429430984) (lf 131956429430984)) (node (lf 16040943787) (lf 1004423674189283364) (lf 16040943787) (lf 16040943787))) (node (node (lf 12550627467) (lf 107212852920336) (lf 7305739405685070168100) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 756690502258327580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038939215052822) (lf 1117024657037197376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 122607895248952) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319069) (lf 123158389325868) (lf 8560136020396645777450) (lf 1319069)) (node (lf 56630151028807) (lf 963862685005742120) (lf 56630151028807) (lf 56630151028807)) (node (lf 139103322218715) (lf 8855419053356566134862) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 990907373118521426) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 7674737324360576057356) (lf 13355901063)) (node (lf 855780147877691534) (lf 1080980471888609364) (lf 945859283626115132) (lf 855780147877691534)) (node (lf 100949364644900102929465358) (lf 963880277192015916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7047274535) (lf 882810540257738772) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 3473755) (lf 882786898610257940) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 900819985864507408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410953375891) (lf 1116992771199598646) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449731119) (lf 1004413778718703654) (lf 7449731119) (lf 7449731119))) (node (node (lf 86322065875085) (lf 119859854393360) (lf 882795692824231972) (lf 86322065875085)) (node (lf 68723839311917) (lf 981870486713892892) (lf 68723839311917) (lf 68723839311917)) (node (lf 66526426865737) (lf 9298113886230101524552) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445145505848) (lf 122608163913788) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1026913085091496068) (lf 900827140072210486) (lf 909824989048946738) (lf 1026913085091496068)) (node (lf 1646665) (lf 963862685005905960) (lf 1646665) (lf 1646665)) (node (lf 794719) (lf 8265123247394833252438) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 1044957723861254236) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 7453223273088327909388) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 113262784528448) (lf 8560172056890246201400) (lf 31338833174565)) (node (lf 128107132035269) (lf 9150539916047970631720) (lf 128107132035269) (lf 128107132035269)) (node (lf 123709890896033) (lf 1004384090159480844) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11476885643) (lf 3260743) (lf 1044912086343942156) (lf 11476885643)) (node (lf 7583670289) (lf 85764859985936) (lf 945863679793578052) (lf 7583670289)) (node (lf 44535523123217) (lf 1080980466318344236) (lf 44535523123217) (lf 44535523123217)) (node (lf 108807751488355205487591464) (lf 122605479559188) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5838659591) (lf 3342697) (lf 7305658340891777351716) (lf 5838659591)) (node (lf 66524816023607) (lf 113254932774928) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133264076821) (lf 954873077803057216) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679251) (lf 860288695843356722) (lf 7852679251) (lf 7852679251))) (node (node (lf 270363) (lf 1080971123422527516) (lf 90167738826788) (lf 270363)) (node (lf 4362543137) (lf 8265042150715703230492) (lf 4362543137) (lf 4362543137)) (node (lf 9224371956933029675210) (lf 981901273039798348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 1004417079401119814) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 8117369110137863028748) (lf 2483134469)) (node (lf 15637881001) (lf 1008916280780783688) (lf 8117513249515194957880) (lf 15637881001)) (node (lf 129206509461643) (lf 1080959575597105196) (lf 129206509461643) (lf 129206509461643)) (node (lf 1876163) (lf 891789698409218060) (lf 1876163) (lf 1876163))) (node (node (lf 85771370446980) (lf 3408207) (lf 747678909788897300) (lf 85771370446980)) (node (lf 1089971177395601554) (lf 1134999473395925008) (lf 7748569370736682729546) (lf 1089971177395601554)) (node (lf 101553901283135817486237712) (lf 819750793988456494) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9150634525732254580904) (lf 909832139095752740) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1515681) (lf 3375485) (lf 6789203550022498926628) (lf 1515681)) (node (lf 103916399648923) (lf 1117009263874179088) (lf 103916399648923) (lf 103916399648923)) (node (lf 990909030104334484) (lf 1135020364117164096) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131093) (lf 97864320278578) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237135) (lf 10939269164) (lf 91267250454566) (lf 1237135)) (node (lf 97926090784102505085681668) (lf 8265105201110486532124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555767885) (lf 1135043453861691468) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224522429) (lf 1004423676739420234) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764852231) (lf 3195179) (lf 846753701665669132) (lf 4764852231)) (node (lf 3020251149) (lf 963883583041880142) (lf 891816086218522684) (lf 3020251149)) (node (lf 51132458639373) (lf 5100797996) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852564517) (lf 76973599350796) (lf 7852564517) (lf 7852564517))) (node (node (lf 927837190347636870) (lf 3359063) (lf 7231970434992514236436) (lf 927837190347636870)) (node (lf 3825508373) (lf 95661806960656) (lf 990906275016179792) (lf 3825508373)) (node (lf 50033618214931) (lf 1008901980485681198) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980517099) (lf 1044957720103157796) (lf 16980517099) (lf 16980517099))) (node (node (lf 1286173) (lf 95668450738192) (lf 828752499174735908) (lf 1286173)) (node (lf 35738222026781) (lf 8043537106642709839900) (lf 35738222026781) (lf 35738222026781)) (node (lf 999917328870719638) (lf 963880277192048712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 1044957721445335096) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 95668450885678) (lf 93466273710122) (lf 319523)) (node (lf 98531217821732469624815622) (lf 1116985074618040360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139103053766813) (lf 9298167932724164952142) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 115461539659858) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13490266247) (lf 3350935) (lf 891789699818504204) (lf 13490266247)) (node (lf 8781505959233624260750) (lf 1008923975214694486) (lf 990895279899902012) (lf 8781505959233624260750)) (node (lf 131405666967751) (lf 1117002666804314156) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577798375) (lf 1004411578487455764) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013756563) (lf 3318163) (lf 7748542319452104507412) (lf 12013756563)) (node (lf 101717107859607) (lf 109955995140112) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 9150485880549023481910) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 1004423674323501094) (lf 16175194287) (lf 16175194287))) (node (node (lf 121508719730843) (lf 136352529055760) (lf 7674737337554715590692) (lf 121508719730843)) (node (lf 8389107741) (lf 1134992876326191132) (lf 8389107741) (lf 8389107741)) (node (lf 12691900403601495457864) (lf 9150548940839411433544) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1153058410315186360) (lf 1004413780731969604) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 30239321546759) (lf 963877534855512118) (lf 945853786067976242) (lf 30239321546759)) (node (lf 48933703852103) (lf 1134999473396121640) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843423) (lf 8855446079352376918102) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 127551134302303) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 8117306059743079727116) (lf 1335429)) (node (lf 57728185999399) (lf 123156241842240) (lf 8560181064089500958776) (lf 57728185999399)) (node (lf 1044949476249747652) (lf 9150548923247225389096) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9445746397716005126304) (lf 1004393985764278284) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1155085) (lf 3408201) (lf 6125057704176870785044) (lf 1155085)) (node (lf 7583834129) (lf 1116978477548142608) (lf 1044942872669519940) (lf 7583834129)) (node (lf 53331750395977) (lf 1080981565829988396) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789404841) (lf 860280998322323492) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1499287) (lf 3482023) (lf 747687704002871332) (lf 1499287)) (node (lf 8120639529) (lf 123151745384464) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045637) (lf 1080973869248479296) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332403) (lf 1004410480989077554) (lf 8255332403) (lf 8255332403))) (node (node (lf 221207) (lf 107213658521640) (lf 8560090982201348735014) (lf 221207)) (node (lf 565315) (lf 963856087936237596) (lf 565315) (lf 565315)) (node (lf 9224371956382669815962) (lf 1135023662652096588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 122608834773062) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 7305739392490930634764) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 113262784528460) (lf 101162855104568) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 900819985864507436) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1892547) (lf 1004417075508805644) (lf 1892547) (lf 1892547))) (node (node (lf 10470137988) (lf 3539279) (lf 7231925398996240449556) (lf 10470137988)) (node (lf 3825623077) (lf 4295327760) (lf 8117513259410799607882) (lf 3825623077)) (node (lf 132505178595529) (lf 95662612414510) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449960523) (lf 945860936114782244) (lf 7449960523) (lf 7449960523))) (node (node (lf 6107144219) (lf 3539325) (lf 7453286336677250744356) (lf 6107144219)) (node (lf 102816351084699) (lf 1117010363385823248) (lf 102816351084699) (lf 102816351084699)) (node (lf 120960574849172) (lf 1135023662652096576) (lf 120960574849172) (lf 120960574849172)) (node (lf 8121147507) (lf 882806688410271800) (lf 8121147507) (lf 8121147507))) (node (node (lf 1826959) (lf 5100634147) (lf 801734199945347114) (lf 1826959)) (node (lf 117111478853765) (lf 783718697226567720) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332555702301) (lf 8855392031758801862734) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056887) (lf 122609103437898) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9666409167489918418951) (lf 3408175) (lf 7453367388276404027404) (lf 9666409167489918418951)) (node (lf 4094009357) (lf 1008919579315667022) (lf 909830484728037436) (lf 4094009357)) (node (lf 1695823) (lf 119852807749676) (lf 1695823) (lf 1695823)) (node (lf 15638241445) (lf 1004392886789505044) (lf 15638241445) (lf 15638241445))) (node (node (lf 1204243) (lf 3490135) (lf 8117414150532183326740) (lf 1204243)) (node (lf 7852236837) (lf 954858784151683088) (lf 990907374527807570) (lf 7852236837)) (node (lf 102158438020455122562727954) (lf 9298140893534214635566) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16108044516) (lf 1004396186532397094) (lf 16108044516) (lf 16108044516))) (node (node (lf 51131384569877) (lf 10939269136) (lf 7674692301558441803812) (lf 51131384569877)) (node (lf 8389107771) (lf 819740897712635932) (lf 8389107771) (lf 8389107771)) (node (lf 53332287348821) (lf 1117002666804346952) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 882808887433527356) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1368227) (lf 927848737299611694) (lf 828760195756130354) (lf 1368227)) (node (lf 127008023060679) (lf 8855220874082240544808) (lf 127008023060679) (lf 127008023060679)) (node (lf 139103053717661) (lf 8265105231896812109908) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023647) (lf 122610311200856) (lf 2023647) (lf 2023647)))) (node (node (node (lf 109962438164612) (lf 3506497) (lf 8117477196528920117260) (lf 109962438164612)) (node (lf 7583686701) (lf 1135024766928781398) (lf 891820484265033796) (lf 7583686701)) (node (lf 8781650092566125297862) (lf 117653516156972) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911015) (lf 945837291984273428) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3473761) (lf 8117513229723985657876) (lf 1220629)) (node (lf 135801968418983) (lf 117653516058640) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133264076883) (lf 9150566945342316298294) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911023) (lf 122606687518758) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506840682637) (lf 107212853051420) (lf 891802893958037540) (lf 121506840682637)) (node (lf 16912982202) (lf 7379535384781250838556) (lf 16912982202) (lf 16912982202)) (node (lf 51133398278219) (lf 8855446071655795523656) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754200363192) (lf 107758515585092) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 127005338443943) (lf 107214866481210) (lf 7305757431078695960632) (lf 127005338443943)) (node (lf 57729796874309) (lf 8855337967672552390696) (lf 57729796874309) (lf 57729796874309)) (node (lf 1843297) (lf 9298239994716249522262) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 6936642381429482881036) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 155653) (lf 17249018081) (lf 6125057699778824273932) (lf 155653)) (node (lf 6715398561535624495238) (lf 963877535123947578) (lf 846777892800528440) (lf 6715398561535624495238)) (node (lf 12101532535098593321030) (lf 981877083783921704) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 53332287299617) (lf 105012756471820) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5033517067) (lf 3227973) (lf 8117504218126684389388) (lf 5033517067)) (node (lf 7583834159) (lf 1135026965952036954) (lf 909834882774548548) (lf 7583834159)) (node (lf 1712209) (lf 138546787221548) (lf 1712209) (lf 1712209)) (node (lf 1908841) (lf 990873288258060308) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 3195235) (lf 990873289667346452) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 138546787123216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045651) (lf 1135009369000771642) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194345) (lf 882798991828877354) (lf 16175194345) (lf 16175194345))) (node (node (lf 121508719730829) (lf 900827138327379996) (lf 936838888352776228) (lf 121508719730829)) (node (lf 516155) (lf 954848888547180572) (lf 516155) (lf 516155)) (node (lf 104576584825608357357895706) (lf 963883575726948428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 1044942872669577284) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1597575) (lf 3490065) (lf 6936741460621285212172) (lf 1597575)) (node (lf 101716168335525) (lf 109964249628744) (lf 909828287583830072) (lf 101716168335525)) (node (lf 99740291233317385855918146) (lf 900815587817930796) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 942183) (lf 860288693293219852) (lf 942183) (lf 942183))) (node (node (lf 42334217805837) (lf 3195211) (lf 7305649324896429572116) (lf 42334217805837)) (node (lf 7718002739) (lf 92364077334544) (lf 7748542346939895201862) (lf 7718002739)) (node (lf 62127843418129) (lf 1135026961187029036) (lf 62127843418129) (lf 62127843418129)) (node (lf 136904835899593) (lf 860290893927120932) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429642887) (lf 3424633) (lf 6936741473815424745508) (lf 14429642887)) (node (lf 16711622825) (lf 981897974504865808) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400632852) (lf 119852807848000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315731) (lf 1004418177570586674) (lf 16846315731) (lf 16846315731))) (node (node (lf 1319055) (lf 1008913530189774888) (lf 8560172046994641551398) (lf 1319055)) (node (lf 1630403) (lf 1134992876326453276) (lf 1630403) (lf 1630403)) (node (lf 53332555816989) (lf 1008926169741606988) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020088513050675216444) (lf 108859436556358) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 8560117989505461846028) (lf 10000375941)) (node (lf 837765199679471754) (lf 119859854393420) (lf 7748515319844572790844) (lf 837765199679471754)) (node (lf 44535388921869) (lf 900822184887795756) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990851) (lf 122604942458892) (lf 1990851) (lf 1990851))) (node (node (lf 5301723143) (lf 3162451) (lf 8560090972305744085012) (lf 5301723143)) (node (lf 7852236851) (lf 117653515894800) (lf 990902976481296458) (lf 7852236851)) (node (lf 131955422773448) (lf 1008901980485582894) (lf 131955422773448) (lf 131955422773448)) (node (lf 1925323) (lf 122606553071652) (lf 1925323) (lf 1925323))) (node (node (lf 14698127515) (lf 3506559) (lf 801730901410463780) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 1080987063388209168) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 65426915254343) (lf 1080987063388209216) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130803) (lf 1004417078461595704) (lf 16712130803) (lf 16712130803))) (node (node (lf 4362346513) (lf 117660831105068) (lf 7453331375972059414570) (lf 4362346513)) (node (lf 1026937276495052932) (lf 92364077367336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68725718491165) (lf 9150548944137946316878) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 122609506091088) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 8560172032700990390284) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 981901280086278228) (lf 8560226102284798001212) (lf 91277957943849737030778894)) (node (lf 61028197556295) (lf 109956263641132) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449944167) (lf 1004400583371014164) (lf 7449944167) (lf 7449944167))) (node (node (lf 5570453523) (lf 3293529) (lf 882786896731209748) (lf 5570453523)) (node (lf 31339772796967) (lf 1116988373152940048) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361361107) (lf 954863182198341686) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584211023) (lf 860290894061338662) (lf 7584211023) (lf 7584211023))) (node (node (lf 85837127663781805736280076) (lf 116561319460880) (lf 846766897684250660) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 927827290380140572) (lf 4362575901) (lf 4362575901)) (node (lf 66526426882121) (lf 7896161336625625464904) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 105015977639996) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88255274378863047984037892) (lf 1080971124630487086) (lf 882803391284674610) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 92364077531176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135028616763703452) (lf 9150593983432754987092) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445859000902036996286) (lf 7785406552) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 6936714439023520940044) (lf 155655)) (node (lf 8486322024707295297670) (lf 1135014320964337722) (lf 7748515317645549535288) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 7896161319033439420456) (lf 13490512069) (lf 13490512069)) (node (lf 106390194929471084095471648) (lf 12818571352) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13624254603) (lf 3162439) (lf 8117513225325939146764) (lf 13624254603)) (node (lf 7583670313) (lf 1117024662070427760) (lf 8117504248913009967172) (lf 7583670313)) (node (lf 44535523155985) (lf 963886874261880876) (lf 44535523155985) (lf 44535523155985)) (node (lf 108807751488355205487820840) (lf 1044957719029415956) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 954848892909928580) (lf 3211625) (lf 6789149506826970382372) (lf 954848892909928580)) (node (lf 3825655849) (lf 981894675969933328) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158293) (lf 8265105217603160948794) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248952529) (lf 990885382885965866) (lf 17248952529) (lf 17248952529))) (node (node (lf 8117414157133615939724) (lf 963877533110681628) (lf 8117513238520078680100) (lf 8117414157133615939724)) (node (lf 1564855) (lf 7822320292945868685340) (lf 1564855) (lf 1564855)) (node (lf 138003542139083) (lf 1117005965339246668) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 122608700784708) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 765688908372852748) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 963880284506996808) (lf 8560226100085774745656) (lf 15637749927)) (node (lf 99740291233317385788735498) (lf 963865983540641836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892581) (lf 882782499154460684) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136196747268) (lf 3391821) (lf 8560027921910960783380) (lf 81000834017453136196747268)) (node (lf 133603213598867) (lf 1008898681950502928) (lf 945864779305205830) (lf 133603213598867)) (node (lf 62128917192721) (lf 1117024657037197356) (lf 62128917192721) (lf 62128917192721)) (node (lf 9150666052579048063176) (lf 1004410480049553444) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1319061) (lf 3539321) (lf 765702102512386084) (lf 1319061)) (node (lf 94905178124558541550665754) (lf 1135020364117164048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 117112149942421) (lf 981897974504865856) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415253) (lf 1044940128856637490) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269903) (lf 107214597963820) (lf 8560226090190170095654) (lf 1269903)) (node (lf 46734412161093) (lf 9150539909450900865052) (lf 46734412161093) (lf 46734412161093)) (node (lf 68725718605901) (lf 1080987063388209228) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067049149) (lf 111057050468426) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 7453331359479384997900) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 136352529055820) (lf 882808888842813500) (lf 8633913991695749628042)) (node (lf 51132727140421) (lf 1116994970222805036) (lf 51132727140421) (lf 51132727140421)) (node (lf 7047258181) (lf 1044912086343999500) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222791) (lf 3293523) (lf 828743701202665492) (lf 11745222791)) (node (lf 4094107685) (lf 136347495268368) (lf 1044949469739286608) (lf 4094107685)) (node (lf 1728595) (lf 900815588086579246) (lf 1728595) (lf 1728595)) (node (lf 16846250187) (lf 1044925280483270692) (lf 16846250187) (lf 16846250187))) (node (node (lf 14698111115) (lf 107213658325008) (lf 7674674287159932289060) (lf 14698111115)) (node (lf 1548349) (lf 756690503600504860) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 1135043453861691456) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 1004423675531460664) (lf 16577880279) (lf 16577880279))) (node (node (lf 15100813469) (lf 136350381572140) (lf 846770196219133994) (lf 15100813469)) (node (lf 47834057990151) (lf 981877083783659560) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709890977949) (lf 9298140911126400680014) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 1004423677276291154) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 7748524300655548481548) (lf 13356032135)) (node (lf 1071961176664260774) (lf 1117009268907638868) (lf 990895278289256508) (lf 1071961176664260774)) (node (lf 100949364644900102929432590) (lf 981894675969933356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927751) (lf 882786897200971796) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3490139) (lf 7453376399873705295892) (lf 14161191059)) (node (lf 101717107957927) (lf 1080963973643681808) (lf 101717107957927) (lf 101717107957927)) (node (lf 133605092909203) (lf 1135007169977516086) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194347) (lf 1004417077253636134) (lf 16175194347) (lf 16175194347))) (node (node (lf 103914386186389) (lf 123156241842192) (lf 8560172045895129923620) (lf 103914386186389)) (node (lf 68723839311901) (lf 1008892084880769052) (lf 68723839311901) (lf 68723839311901)) (node (lf 66526963769417) (lf 8043744296414825070664) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955257345633878072) (lf 891820484734795844) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 125355399856260) (lf 107214598144054) (lf 936846584934170674) (lf 125355399856260)) (node (lf 44535120453701) (lf 1008898681950699560) (lf 44535120453701) (lf 44535120453701)) (node (lf 778331) (lf 8855419057754612645974) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 120954064461916) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7674584201973245181964) (lf 1106053)) (node (lf 57727112241189) (lf 116561319460928) (lf 882806689819557944) (lf 57727112241189)) (node (lf 14027399365) (lf 9298113868637915480104) (lf 14027399365) (lf 14027399365)) (node (lf 1153045214564942032) (lf 860277698176778252) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624369291) (lf 3293511) (lf 76973599293452) (lf 13624369291)) (node (lf 4362412049) (lf 85766202163216) (lf 8117513256112264724548) (lf 4362412049)) (node (lf 62128917192783) (lf 1117009263874179116) (lf 62128917192783) (lf 62128917192783)) (node (lf 108807751488355205353373736) (lf 747687702325149732) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5838921751) (lf 3285391) (lf 7453232293481722200100) (lf 5838921751)) (node (lf 66524279136297) (lf 116553870311440) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327403610181) (lf 963880277192015936) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679219) (lf 1004403883919212594) (lf 7852679219) (lf 7852679219))) (node (node (lf 270359) (lf 1116999920441557020) (lf 8560280132286187012132) (lf 270359)) (node (lf 8657575993) (lf 9150485866255372320796) (lf 8657575993) (lf 8657575993)) (node (lf 8191345281055680184474) (lf 1008922871206674508) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 945864779774967878) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 801717707270930444) (lf 4630618117)) (node (lf 1044936279962468516) (lf 1080973874818842696) (lf 945857084602859576) (lf 1044936279962468516)) (node (lf 129207314768011) (lf 1116988373152940076) (lf 129207314768011) (lf 129207314768011)) (node (lf 1876131) (lf 1004411577950584844) (lf 1876131) (lf 1876131))) (node (node (lf 9463480452) (lf 3440975) (lf 765693308298412052) (lf 9463480452)) (node (lf 1089973376418857106) (lf 95660598984720) (lf 936859779073704010) (lf 1089973376418857106)) (node (lf 101553901350691461298454544) (lf 9150404811357684154414) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9150666052579047833768) (lf 909817291058266148) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 101165808402580) (lf 3391869) (lf 6936777502612443775012) (lf 101165808402580)) (node (lf 138001394393267) (lf 981902372551442448) (lf 138001394393267) (lf 138001394393267)) (node (lf 120960574963860) (lf 963886874261880896) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389566549) (lf 122607492825138) (lf 8389566549) (lf 8389566549))) (node (node (lf 1564823) (lf 13086752812) (lf 8560280133385698639910) (lf 1564823)) (node (lf 97926681079912863791333380) (lf 8265123215508996046876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68725987057749) (lf 7896161339924160348238) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980353213) (lf 1044946171204460618) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2617434119) (lf 3309867) (lf 8560136003903971360780) (lf 2617434119)) (node (lf 24741897609229) (lf 981897979403911246) (lf 8560181066288524214332) (lf 24741897609229)) (node (lf 12249052440094493458500) (lf 113254932676652) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 6778560549) (lf 122604942688268) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731789) (lf 3408215) (lf 7674692292762348781588) (lf 2214731789)) (node (lf 7852204069) (lf 900815587817930768) (lf 1044949470544724048) (lf 7852204069)) (node (lf 102158438020456222141603906) (lf 8043708253324154880046) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980517093) (lf 105014367256612) (lf 16980517093) (lf 16980517093))) (node (node (lf 15944730714125) (lf 107214061027344) (lf 7231970443788607258660) (lf 15944730714125)) (node (lf 68723839311931) (lf 8264898035527627112476) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108007568553951382) (lf 981894675969966152) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 105015709433912) (lf 16577650871) (lf 16577650871))) (node (node (lf 352291) (lf 107214061174830) (lf 6936804531906789441586) (lf 352291)) (node (lf 118211393167559) (lf 1134999473395957800) (lf 118211393167559) (lf 118211393167559)) (node (lf 139103322218709) (lf 9150666037728258162766) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056415) (lf 115456506323026) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1384581) (lf 3375425) (lf 7674755338759085572108) (lf 1384581)) (node (lf 3154485289) (lf 1008923977362178134) (lf 1044938475428446268) (lf 3154485289)) (node (lf 114912858267791) (lf 1135017065582231596) (lf 114912858267791) (lf 114912858267791)) (node (lf 15638257863) (lf 909808494965243924) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161240211) (lf 3375457) (lf 909808496374530068) (lf 14161240211)) (node (lf 135802102669479) (lf 5100797968) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206032956583854226) (lf 1008906378532192310) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040943823) (lf 1044926379995160614) (lf 16040943823) (lf 16040943823))) (node (node (lf 103914654638229) (lf 138551552344080) (lf 891802892078989348) (lf 103914654638229)) (node (lf 68723570745373) (lf 783712101364776988) (lf 68723570745373) (lf 68723570745373)) (node (lf 12691900407449987498056) (lf 8265123239698251857992) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754200477880) (lf 1004417079266902084) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88859811084653856798556166) (lf 981891933365026870) (lf 97864320221234) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 7822320299542938452008) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827035) (lf 9150593984532266614870) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 127558315049064) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 8560027917512914272268) (lf 1597573)) (node (lf 3825541157) (lf 123158389325888) (lf 891813889074315320) (lf 3825541157)) (node (lf 1663051) (lf 9150593959243499175976) (lf 1663051) (lf 1663051)) (node (lf 1153045214564843680) (lf 860280996711710732) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 15944059559947) (lf 3424585) (lf 6567779561946705330196) (lf 15944059559947)) (node (lf 11216124835161132335144) (lf 92361929850896) (lf 107759924871236) (lf 11216124835161132335144)) (node (lf 62127843418185) (lf 1117010363385823276) (lf 62127843418185) (lf 62127843418185)) (node (lf 136904835915977) (lf 860285396368900132) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1761431) (lf 3424627) (lf 8117315080136474017828) (lf 1761431)) (node (lf 66524816023593) (lf 131948912148496) (lf 66524816023593) (lf 66524816023593)) (node (lf 51132995510293) (lf 1117002666804314176) (lf 51132995510293) (lf 51132995510293)) (node (lf 7718199347) (lf 891817741525762098) (lf 7718199347) (lf 7718199347))) (node (node (lf 221199) (lf 900827139132686376) (lf 801732000922091558) (lf 221199)) (node (lf 581699) (lf 981870486714155036) (lf 581699) (lf 581699)) (node (lf 1810525) (lf 981902372551442508) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 990900776048754758) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1155205) (lf 3522847) (lf 7453313345080875483148) (lf 1155205)) (node (lf 90068884532266470469812234) (lf 116561319460940) (lf 1044936276405190712) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 100060658843692) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1892515) (lf 945832893937762316) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3178833) (lf 7305712375291212873748) (lf 1171471)) (node (lf 3825623061) (lf 109955994976272) (lf 8560235117180634153034) (lf 3825623061)) (node (lf 132506252353743) (lf 927837185984954414) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255266891) (lf 945846088077295652) (lf 8255266891) (lf 8255266891))) (node (node (lf 6107389979) (lf 3359103) (lf 7674647265562168016932) (lf 6107389979)) (node (lf 138001260109995) (lf 1135024762163740688) (lf 138001260109995) (lf 138001260109995)) (node (lf 1761367) (lf 981902372551442496) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1004410481391730744) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140627507527822) (lf 5100822572) (lf 6936804527508742930474) (lf 8191210140627507527822)) (node (lf 1026937276696404162) (lf 819747494782402600) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 68725987057693) (lf 9150539936938691559502) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 1004418179583852624) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1171591) (lf 3244337) (lf 7674728317161321299980) (lf 1171591)) (node (lf 33538124849165) (lf 1080977173353726030) (lf 8117477222917199183932) (lf 33538124849165)) (node (lf 44535523139655) (lf 123151745286188) (lf 44535523139655) (lf 44535523139655)) (node (lf 1876165) (lf 860278798225293332) (lf 1876165) (lf 1876165))) (node (node (lf 3422724115) (lf 3539287) (lf 8560136008302017871892) (lf 3422724115)) (node (lf 7852236821) (lf 963865983540641808) (lf 120954064437336) (lf 7852236821)) (node (lf 102158438020456222074355730) (lf 8855446057362144362542) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16913400042) (lf 860285396503117862) (lf 16913400042) (lf 16913400042))) (node (node (lf 51131384569869) (lf 13086752784) (lf 7748479277853414228004) (lf 51131384569869)) (node (lf 33539064438813) (lf 837755296490553372) (lf 33539064438813) (lf 33539064438813)) (node (lf 48934106603593) (lf 7896134315027861192776) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077753) (lf 1004410481660166204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1400995) (lf 954870335063883822) (lf 846774592386596914) (lf 1400995)) (node (lf 127008023109831) (lf 9150368779262130241576) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135030266232520916) (lf 8855401042256591503444) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023615) (lf 127556167467096) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1138699) (lf 3522881) (lf 8560199054298754662412) (lf 1138699)) (node (lf 4362461225) (lf 1008926174237950042) (lf 8117459212916736180292) (lf 4362461225)) (node (lf 8191291231262545068174) (lf 119852807847980) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577781959) (lf 1004418175557320724) (lf 16577781959) (lf 16577781959))) (node (node (lf 5704491029) (lf 3490145) (lf 945837293393559572) (lf 5704491029)) (node (lf 135801968320663) (lf 119852807749648) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 9150593966940080570422) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040714415) (lf 860285396771553322) (lf 16040714415) (lf 16040714415))) (node (node (lf 121508719763613) (lf 878297595318222876) (lf 7748542328248197529636) (lf 121508719763613)) (node (lf 138551150198940) (lf 7822257242551085383708) (lf 138551150198940) (lf 138551150198940)) (node (lf 67626206978123) (lf 9150593976835685220424) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 122608700555332) (lf 2056315) (lf 2056315))) (node (node (lf 100616656707719) (lf 900827140340645946) (lf 7674692312553558081592) (lf 100616656707719)) (node (lf 57730333745221) (lf 9150485872852442087464) (lf 57730333745221) (lf 57730333745221)) (node (lf 53332555800657) (lf 8855446081551400173658) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050873) (lf 7231790286609372577804) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 286725) (lf 17248952545) (lf 6272631652368769122316) (lf 286725)) (node (lf 8486322024707362447522) (lf 981891933633462330) (lf 7305793459875714990136) (lf 8486322024707362447522)) (node (lf 12101532535098593321028) (lf 1008898681950797864) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 106390194929471084095537232) (lf 122606687084582) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9597722763) (lf 3260741) (lf 8560226075896518934540) (lf 9597722763)) (node (lf 7583686673) (lf 1080987068958376032) (lf 8117477227315245695044) (lf 7583686673)) (node (lf 44535523156041) (lf 954876376337989676) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528037642313) (lf 1004423673115541524) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10537312389) (lf 3309923) (lf 1044916485195890708) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 109956263641104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995624981) (lf 1008908577555447866) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194321) (lf 1004410480452206634) (lf 16175194321) (lf 16175194321))) (node (node (lf 6936696433977169445004) (lf 107212853313564) (lf 8117504231320823922724) (lf 6936696433977169445004)) (node (lf 516151) (lf 1116978477548437532) (lf 516151) (lf 516151)) (node (lf 121510733439179) (lf 981897974504865868) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 1044957722250641476) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1204363) (lf 3522833) (lf 7231889365801174908940) (lf 1204363)) (node (lf 11342766245) (lf 927851487487967304) (lf 7748569360841078079544) (lf 11342766245)) (node (lf 99739700883462732043010058) (lf 95662612267052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 942187) (lf 1004403881369075724) (lf 942187) (lf 942187))) (node (node (lf 81000833945388945089052676) (lf 3244363) (lf 7453223277486374420500) (lf 81000833945388945089052676)) (node (lf 92487031319406406267060242) (lf 927833887449874448) (lf 8560199086184591867974) (lf 92487031319406406267060242)) (node (lf 62128917192777) (lf 1080987063388209196) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905372803273) (lf 1004406082002976804) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429905047) (lf 3449251) (lf 7231889378995314442276) (lf 14429905047)) (node (lf 136351858475176) (lf 1008919572671741968) (lf 136351858475176) (lf 136351858475176)) (node (lf 102762974726248130400518164) (lf 123151745384512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315699) (lf 105015306551346) (lf 16846315699) (lf 16846315699))) (node (node (lf 1564833) (lf 1080971124227833896) (lf 8560181054193896308774) (lf 1564833)) (node (lf 1663171) (lf 9150512887853136592924) (lf 1663171) (lf 1663171)) (node (lf 51133398294605) (lf 1080983764853276748) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025498824769596) (lf 122608835002438) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 828739305035202572) (lf 11074117765)) (node (lf 1053944579064422562) (lf 123156241842252) (lf 882808886963765308) (lf 1053944579064422562)) (node (lf 51132458688581) (lf 102259682132012) (lf 51132458688581) (lf 51132458688581)) (node (lf 8929278100447367282850) (lf 990896930777956364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301985295) (lf 3195219) (lf 801722105317441556) (lf 5301985295)) (node (lf 3422855189) (lf 119852807585808) (lf 8117513262709334491216) (lf 3422855189)) (node (lf 131956429430990) (lf 1080959575597252654) (lf 131956429430990) (lf 131956429430990)) (node (lf 1925291) (lf 990896932388569124) (lf 1925291) (lf 1925291))) (node (node (lf 12550627475) (lf 13086752803) (lf 6936804524210208047140) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 1117015860944044048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48934106488855) (lf 1117015860944044096) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 1004418177973239864) (lf 16712130791) (lf 16712130791))) (node (node (lf 6509830161) (lf 119859854393388) (lf 7674692304856976687146) (lf 6509830161)) (node (lf 1630279) (lf 927833887449907240) (lf 1630279) (lf 1630279)) (node (lf 105181121531399715726983244) (lf 9298122896727891165262) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105595) (lf 115455096979538) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 882782500563746828) (lf 13355835527)) (node (lf 96218744414351) (lf 1008922875703066708) (lf 936852084371357756) (lf 96218744414351)) (node (lf 43435743043599) (lf 927851479636181036) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986815079) (lf 1004403881905946644) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 3359067) (lf 8117450179329202356244) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1135002771930857488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410819158163) (lf 1008906378532094006) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584210991) (lf 1004410480183771174) (lf 7584210991) (lf 7584210991))) (node (node (lf 85837127663780156267462668) (lf 117660831105040) (lf 7305793448880598712356) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 954848888547016732) (lf 8389140541) (lf 8389140541)) (node (lf 53332287332425) (lf 8265096218100487585864) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445950812216) (lf 1004423675799896124) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 92370051022980) (lf 1116999921649516590) (lf 8117459203021131530290) (lf 92370051022980)) (node (lf 8486466154191170060422) (lf 927833887450071080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135030266232471708) (lf 9298167936022699835476) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 14966227032) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 286727) (lf 3227907) (lf 7231862344203410636812) (lf 286727)) (node (lf 1384489) (lf 109964249595968) (lf 882806687940509752) (lf 1384489)) (node (lf 14027399367) (lf 8043735271623384268840) (lf 14027399367) (lf 14027399367)) (node (lf 106390194929471083827036192) (lf 860268902083624972) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 11476787339) (lf 3211591) (lf 945832895347048460) (lf 11476787339)) (node (lf 4362444817) (lf 1135043458626453624) (lf 8560226106682844512324) (lf 4362444817)) (node (lf 53331750412361) (lf 981901273039798316) (lf 53331750412361) (lf 53331750412361)) (node (lf 108807456308923179341512744) (lf 105013293514772) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1237015) (lf 3260777) (lf 6936723459416915230756) (lf 1237015)) (node (lf 8120639543) (lf 1008916274136809488) (lf 8120639543) (lf 8120639543)) (node (lf 51133264076869) (lf 109956263641152) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731804368) (lf 1004423674591936554) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 8117414155484147122316) (lf 981891931620196380) (lf 8560235096289913225252) (lf 8117414155484147122316)) (node (lf 1564847) (lf 7896107269240841109532) (lf 1564847) (lf 1564847)) (node (lf 121510733373595) (lf 1135020364117164108) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 909835982755938374) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3473693) (lf 765688910251900940) (lf 1089541)) (node (lf 12416524453) (lf 981894683016511560) (lf 936849885348102200) (lf 12416524453)) (node (lf 129207314800843) (lf 981880382318559276) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925349) (lf 1004410478438940684) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136398098436) (lf 3457357) (lf 738671710534139924) (lf 81000834017453136398098436)) (node (lf 837769598262853778) (lf 1080956277062172688) (lf 1044943972181147718) (lf 837769598262853778)) (node (lf 101553901350691461298487368) (lf 1135039055815114796) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9150666052579048063144) (lf 891817740586237988) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12416458901) (lf 3187075) (lf 8560054952304818077732) (lf 12416458901)) (node (lf 94905178124558541550600218) (lf 963886874261880848) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510330671253) (lf 1008919572671742016) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867093) (lf 1044957721042681906) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1564827) (lf 107214866432044) (lf 8560235097389424853030) (lf 1564827)) (node (lf 55531042086981) (lf 9298113862040845713436) (lf 55531042086981) (lf 55531042086981)) (node (lf 51133398229021) (lf 1117015860944044108) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050845) (lf 122609103208522) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 7674692288364302270476) (lf 13221798021)) (node (lf 3020251173) (lf 138551552344140) (lf 7453376421863937851452) (lf 3020251173)) (node (lf 44535388872717) (lf 1135009369000722476) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258149) (lf 1044957718492545036) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892706439) (lf 3391829) (lf 8117396136133673811988) (lf 13892706439)) (node (lf 4094107669) (lf 138546786959376) (lf 114356994637904) (lf 4094107669)) (node (lf 50033618231379) (lf 8043681231726390607918) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250155) (lf 1044940127917113380) (lf 16846250155) (lf 16846250155))) (node (node (lf 14698373275) (lf 10939105296) (lf 828752497295687716) (lf 14698373275)) (node (lf 4362575931) (lf 756690504405811228) (lf 4362575931) (lf 4362575931)) (node (lf 135804116066455) (lf 927851479636213832) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 1044940129259290680) (lf 16577880247) (lf 16577880247))) (node (node (lf 1843361) (lf 136352529055788) (lf 936842186887659562) (lf 1843361)) (node (lf 98531217821735768226848834) (lf 1008898681950535720) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139103053766869) (lf 8855446074954330406990) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 1044950569250971730) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1384583) (lf 3506491) (lf 891789697939456012) (lf 1384583)) (node (lf 1071961176664260750) (lf 1135023667417153620) (lf 1044938474623008828) (lf 1071961176664260750)) (node (lf 114912858300615) (lf 1008916274136809516) (lf 114912858300615) (lf 114912858300615)) (node (lf 6912794663) (lf 1004410478975811604) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 3539291) (lf 8117459186528457113620) (lf 12013723795)) (node (lf 101717107957911) (lf 1116992771199516688) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929206034056162730178) (lf 7600959378354602573878) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194343) (lf 1004418176765280294) (lf 16175194343) (lf 16175194343))) (node (node (lf 121506572230805) (lf 123158389325840) (lf 882795694703280164) (lf 121506572230805)) (node (lf 4094009373) (lf 1080949679992438812) (lf 4094009373) (lf 4094009373)) (node (lf 103972048137830297584173128) (lf 8265105225299742343240) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775456441) (lf 1004411581708681284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368103) (lf 927848737836482614) (lf 936846586813218866) (lf 1368103)) (node (lf 48933166964805) (lf 1080956277062369320) (lf 48933166964805) (lf 48933166964805)) (node (lf 778327) (lf 9150566962934502342742) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 122610311397468) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3457287) (lf 7748371178268217606156) (lf 1138821)) (node (lf 3825541159) (lf 117660831105088) (lf 7674737348549831868472) (lf 3825541159)) (node (lf 15638012101) (lf 8043744278822639026216) (lf 15638012101) (lf 15638012101)) (node (lf 1013431976714698912) (lf 738667311078342668) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13624500363) (lf 3342663) (lf 990868891620835340) (lf 13624500363)) (node (lf 7583834153) (lf 900805692213133328) (lf 945863681672626244) (lf 7583834153)) (node (lf 53331750412305) (lf 1135023662652096556) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905372803303) (lf 860278799299035172) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1237139) (lf 3441009) (lf 7674593222366639472676) (lf 1237139)) (node (lf 4362543145) (lf 117653516156944) (lf 4362543145) (lf 4362543145)) (node (lf 48933972254741) (lf 981894675969933376) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896979) (lf 860290894866645042) (lf 7986896979) (lf 7986896979))) (node (node (lf 270351) (lf 1135014318951071772) (lf 990882085760368676) (lf 270351)) (node (lf 96718788228421268288241696) (lf 927827290380402716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224371956933029675162) (lf 1080980466318344268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 1004418178912763974) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 6936804511016068513804) (lf 2483200005)) (node (lf 1400875) (lf 1117002671837872200) (lf 990893079266000952) (lf 1400875)) (node (lf 1053962173398212802) (lf 1135002771930857516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925351) (lf 909804096918732812) (lf 1925351) (lf 1925351))) (node (node (lf 10470137994) (lf 3457359) (lf 6789203541226405904404) (lf 10470137994)) (node (lf 8929061901273685835922) (lf 100059182366736) (lf 8117504252211544850506) (lf 8929061901273685835922)) (node (lf 101553901350691461164236816) (lf 837765192497971246) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9150666052578913616040) (lf 1004413778584485924) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1269787) (lf 3416479) (lf 7231925407792333471780) (lf 1269787)) (node (lf 103916399583387) (lf 1008923970718318608) (lf 103916399583387) (lf 103916399583387)) (node (lf 117112082825364) (lf 1080980466318344256) (lf 117112082825364) (lf 117112082825364)) (node (lf 112434676557187077582389332) (lf 1004406083345154104) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1826967) (lf 109962102112300) (lf 990883185271996454) (lf 1826967)) (node (lf 97926681115941660810297348) (lf 9298140883638609985564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332555767837) (lf 8043735292514105196622) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606779068) (lf 1044957722653294666) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4764917767) (lf 3326251) (lf 846753703544717324) (lf 4764917767)) (node (lf 4094009381) (lf 981897981551394894) (lf 891816088097570876) (lf 4094009381)) (node (lf 12249052440094493458444) (lf 116553870213164) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1908965) (lf 860277698713649172) (lf 1908965) (lf 1908965))) (node (node (lf 5435957261) (lf 3424599) (lf 7748479269057321205780) (lf 5435957261)) (node (lf 7852204053) (lf 95662612267024) (lf 990907372917162066) (lf 7852204053)) (node (lf 102157552558725185994768402) (lf 8043735274921919152174) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554573144292) (lf 90167738884132) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 33537050976269) (lf 107214597963792) (lf 7305757420083579682852) (lf 33537050976269)) (node (lf 4094124077) (lf 9150341751067296202780) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568553853078) (lf 1008916274136842312) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 101162855161912) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 900827139535339566) (lf 7674674294856513683506) (lf 417827)) (node (lf 127007486189767) (lf 783718698434543656) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709890928797) (lf 9298239990318203011150) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056383) (lf 122609640308818) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1646725) (lf 3408193) (lf 7748542315054057996300) (lf 1646725)) (node (lf 4362461229) (lf 1080981571400237142) (lf 7453376426261984362564) (lf 4362461229)) (node (lf 131405532717255) (lf 113254932774956) (lf 131405532717255) (lf 131405532717255)) (node (lf 15638257831) (lf 1004413777510744084) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161436819) (lf 3408225) (lf 936830094138802196) (lf 14161436819)) (node (lf 135802102669463) (lf 113254932676624) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929206034056095482002) (lf 8265069186607118663734) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943791) (lf 1044957720237375526) (lf 16040943791) (lf 16040943791))) (node (node (lf 121506840682645) (lf 878294296783290396) (lf 8117459195324550135844) (lf 121506840682645)) (node (lf 139100906021021) (lf 783712102170083356) (lf 139100906021021) (lf 139100906021021)) (node (lf 12691900407449987481672) (lf 8855419050058031251528) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905708339384) (lf 945863680263340100) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 100617059377319) (lf 1008913531129298998) (lf 990889782341763122) (lf 100617059377319)) (node (lf 57730333745223) (lf 7896107275837910876200) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827031) (lf 9298167937122211463254) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 6051198665889813790732) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 738667312487628812) (lf 1138823)) (node (lf 7046766629) (lf 131954482479168) (lf 7674755362948341383224) (lf 7046766629)) (node (lf 50033081294923) (lf 9298167911833444024360) (lf 50033081294923) (lf 50033081294923)) (node (lf 843877) (lf 765688908842614796) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 3457353) (lf 6789140490831622602772) (lf 24740957921293)) (node (lf 11216124825265393434640) (lf 783718697226534928) (lf 990899677946413124) (lf 11216124825265393434640)) (node (lf 44535388905489) (lf 1008926169741606956) (lf 44535388905489) (lf 44535388905489)) (node (lf 136904835915945) (lf 1004400584444756004) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12282159251) (lf 3277173) (lf 8560036937906308562980) (lf 12282159251)) (node (lf 12416639145) (lf 136347495530512) (lf 12416639145) (lf 12416639145)) (node (lf 64327672045589) (lf 1135017065582231616) (lf 64327672045589) (lf 64327672045589)) (node (lf 111830139851395719213236274) (lf 891810589130145842) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 86441664369572614215221262) (lf 107213658619944) (lf 828753596807315494) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1008892084881031196) (lf 614467) (lf 614467)) (node (lf 53332555817045) (lf 1008923970718318668) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227619420) (lf 1004423676470984774) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1220741) (lf 3178789) (lf 7674674273965792755724) (lf 1220741)) (node (lf 102816082649227) (lf 117658683621452) (lf 7305793462074738245692) (lf 102816082649227)) (node (lf 8634058124478159274122) (lf 1080963973643681836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891))) (node (node (lf 3154255887) (lf 3211601) (lf 7674647256766074994708) (lf 3154255887)) (node (lf 7852204083) (lf 5100634128) (lf 945866980207509578) (lf 7852204083)) (node (lf 132506252353737) (lf 954858784151830574) (lf 132506252353737) (lf 132506252353737)) (node (lf 7181262891) (lf 1004418176631062564) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537361555) (lf 3383707) (lf 7748434241857140441124) (lf 10537361555)) (node (lf 138001260109979) (lf 1008926169741606928) (lf 138001260109979) (lf 138001260109979)) (node (lf 48934106587207) (lf 1080981565829988416) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 891817741928415288) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830097) (lf 13086851116) (lf 828755795830571050) (lf 2214830097)) (node (lf 954873085387358340) (lf 837761893560320040) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68725718556749) (lf 8043744299713359953998) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007735) (lf 122609505861712) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1237127) (lf 3162419) (lf 7748515293456293724172) (lf 1237127)) (node (lf 1433647) (lf 1117005970372755534) (lf 909830486607085628) (lf 1433647)) (node (lf 61028331806795) (lf 131948912050220) (lf 61028331806795) (lf 61028331806795)) (node (lf 1876133) (lf 1004393986301149204) (lf 1876133) (lf 1876133))) (node (node (lf 5570207763) (lf 3178841) (lf 846758101591228436) (lf 5570207763)) (node (lf 7852040213) (lf 981880382318559248) (lf 127551134302296) (lf 7852040213)) (node (lf 120410953392339) (lf 9150593962542034059310) (lf 120410953392339) (lf 120410953392339)) (node (lf 16913350884) (lf 1004400584578973734) (lf 16913350884) (lf 16913350884))) (node (node (lf 85835946946058649289785356) (lf 109964249595920) (lf 846766895805202468) (lf 85835946946058649289785356)) (node (lf 68723570860077) (lf 85766202294300) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426882133) (lf 8043708267617806041160) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 891816085010505788) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1466531) (lf 963877534318641198) (lf 8560136024794692288562) (lf 1466531)) (node (lf 118211393151111) (lf 819747495453573160) (lf 118211393151111) (lf 118211393151111)) (node (lf 1008927827197329564) (lf 9150548947436481200212) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1958111) (lf 127550328922200) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 909804098328018956) (lf 2885787659)) (node (lf 3154452497) (lf 1008926176385433690) (lf 8560181070686570725444) (lf 3154452497)) (node (lf 8781650092566125297806) (lf 123151745384492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781927) (lf 105013293285396) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182981046450943836164) (lf 3514795) (lf 990873288056700948) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 123151745286160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610195) (lf 900822184887844922) (lf 64327403610195) (lf 64327403610195)) (node (lf 1974385) (lf 860288695306485802) (lf 1974385) (lf 1974385))) (node (node (lf 103914386137229) (lf 878301993364799516) (lf 909817290588504100) (lf 103914386137229)) (node (lf 138551150198940) (lf 9150422815860589019164) (lf 138551150198940) (lf 138551150198940)) (node (lf 51133398212635) (lf 9298167929425630068808) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615731) (lf 990899676537126980) (lf 8389615731) (lf 8389615731))) (node (node (lf 127005875314855) (lf 107214866579514) (lf 846777890921480248) (lf 127005875314855)) (node (lf 57730333810761) (lf 927833887450169384) (lf 57730333810761) (lf 57730333810761)) (node (lf 70925010313305) (lf 9150593986731289870426) (lf 70925010313305) (lf 70925010313305)) (node (lf 17249050865) (lf 7674512144379207122956) (lf 17249050865) (lf 17249050865)))))))
set_option maxRecDepth 524288 in
private def p34080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4059465b899a14c2314c78f0fc909763bd87c90eed07969ad923b101618a40f28649114648dc28d88510cb60ec44448815108e0974820808b237e197c42590cc84bb228c91b81e510a20972451d23b10161c4c91881e5004e18cc31888a3244202349a38587208213dc01a853d269a48a4227825ca69b48ec38992310b0e18a431286490c6618bc21b845b08de48641f883b7079e4c7c44048a3a476079400b88a32082197c8a7934105b647fa9a0c18501754336408914e9147112412e480b83ca197490790cd10a248dc40591bf0116025c9ab485188a6111c9a0480b8c92212c32f914f1022211c40a8889219a1974907839b03ca009c00f923b0c6618b44059221011a4d1c82083b7089e0fac1f8934d2451202e324884b0cbe453c408883f1016240c4518851049e433432e920f073607440f2807d003e18d4319862d1e923d2c22484410d7e4104914862b0476022404386690cd6097c90c919f041a103c1f383e5024e116c0de842d0c26072c2bc84cb0daa178a9a3c6330c6213e42849350a68b1ed436e50cd8cba483c32f914f1096079491d86490cb64d144448815108e0974820808b237e204610f824f25f90976324923b03ca1974907865b268a222440a88470cbe453c42580270c6a18c48669221268e46fc10f92fd04ba0b248ff881123b14d1e4448815108e220440588510cbe453c0e8865d241e01f400f86350c5a4d1c12a86bf041e085411d919f04be0822866cf491e96025404882df267e43329a2c39b076a00d4820808926894d66319862d081e0f920f2d23b03ca197c9ac914ea6b7197490753598c6a18cc16f82c9219a476401f80eb00594d5e8209355889248829a5c1cb0269079642581e4911b05fc058484b8cbe19748a7803b241d079642581e5269505c60b880b083cb01848cf81d3004248ec32486350c6208540f282db059247fc8ec82b50662093c8df484b80c648640288021111a483c4258661229d212e0288063243220fc405884b00c2467c0e98669042a07d49aa8261237d22364238815111220fc405888d0cd20e7491d86490c6618c41f883d3076e14f427c850909e648c29aac063243219a4030919f107e202c425805103a608540fa825f0c6a18bc124534fa69e214232dc3eb0cb54d4e10f92fca6834884046904090ab1d54093830290230cc415a465b90aa488404b808d237e410432d82552695196e42a922126a6222440a8847110a204440e808d20824d04324807d0cb602a242ac8552693195c91c4855a6822154440880b11460e6c316807d0052007c1f8921907ca116c21486bf237e022c32f9041229e09643249348a6833d247a58035007241049a090cca6870fec91c4855a4760e6c32483b909f218c401480271e923d2c99e8509219a48c427a814d10aa4d0a9a9c39b0c9218c40148027011a410401a83b909f248ec28d8509246e4d46918858709e94d3e4978880a693222440a884726924d2e32f914ea693007c00b934925f9196e0469041006a025c8df81d50c5a00a400f80d724524d2c0f2914f0cb648e41f8934da43211bc1f2534b803e005c9a4c20f00f54d06044934090ab05342bc801f002e01ec03e8f491e9604b409481bd0122023c91091bf10aa483c32e88a98052005c1e048558d7e07541cf820f089210ac45188a91016205441f8855268e453c113919f04a6098411d5347806a075412a865503c94d161cd933d219a3d247a583b5006a4d0e8209341810e4cfe096812903794cf632880390a420ee299dc7090e0a1f9299cc7270f320ad299bc755024e155299ac04907814cce3798270a6631e342cb532f8cb607a2996c1a9034615543f284e10d9e191a995c5f30c3903a61d380e885e719dc11582f300d2082a074c6d1012e10ea073c0e901ce06f2994c6fd08fd4c9e1c7826ea64b17e437e8482a64717e423f489591e62252990c92f11454c7e405888ca63b07640f5490d800e000433581f4915f246c45748cb925e2142447c11d0379204e40988ca80130024000866907a12036406890c90a72034447426b871e09aa426c84d1262214a98dc92f1095208e0ec81ec8dc323ec092c91b10450486090812500591b76370862f0db94c66091811f00594c5e08c811700594c563c681450b2d4c4e32b870e99d701b41054be181d60aca5efcbdf06320c2c18b8be097bf2f7c675830d17e12f7e187831b17bd4c460ed826704894c3e98784fb0a1e4832987d20f0a0648c2911d30f24221124911530f8896114c904530d8282051421e530b834a06b40c6530587fe492a97ec1d103c94bee0ed86390556083215cc2b925fa4bea818d031201a0b2482b52fda60a459415d91e085734bf416882b9059a4512984ca45099e2902983c7cf0f8e050c1a35305857e0b5489a5303a5e6287c4ae828713a94bce97989e5050625c2980c3a9074e0e8c926925f24d649cc223857b14894bee97d92fda5fa0b1416d9132a5fb454c16091daa5f7451c8ea82c924094bd697d92f525fa4bfe6ab84ad160d4bf625384911b114bee97d8dad163a12a46ac52fba5ee4be66bd84a316214bde24d849f090e2c9a97ac49d0942122c6b052f3850a0a6c4aa52f18f9e1f34977c06500d206f2976c28505362b92975c7cd0f8e053c2cb52e9808a0432973c4fd0a1e43ea972c39b0a2e0eca971c1c9072d) (ReplayFast.packedGroup 6 0x218246bc92711ad2276493889c922b24dc49a48e9926e23a2467c937119d22b649b88ac90db24dc4364903927e240a407c93f101d239e49f88e691a724fc46948b1927e22c2435c93f10d5218e49f88629213245448f48e3922a238a478c92111e1230649088c0914f2484453485d9242217240ec9211039238649888e0917f24c445f483d925e20f2404c92f1011231649788c48f8b25043e24907928a1f12482c9430f89240e49e87c48e3f247438f462b920a18aa41ec9030c5520ee484862a9073241c315419f9076067a41ac83d033d205e41c819e901f20d40cf405b902e016a009c80f002520264048012a7f3013429783c486570e14195432d870a0cb2197c385065d160e2f685828a9317bc2a4454b8bde152a234c5f108d111b62f8846c884f0e7c213442b873e10aa212c39f0849136e1d084da8c1717ac30546078bd6181a304c5eb0c114b9e28b92e6a7df0e8c9f753e383924f8a998c5f5266118762f9861ca76317cc9d853a983b64ea29bfc5f726fd340e0ee8d02a73f0e2c9cf53ad87524eb29b4c68126d14df635f937ca6cf0e9c9b3536d8e524db29abc3a726ad4cf61cd933c90a30734428535980c64d6299cc1df26714d1e1c29346a65f0764997535d874e4d723bdc39d0ef520561d18814a66b0e8c99a5333871e4cca98ac5d3262909b61c7826c84e70e3c13941e783b2079a0f4c1d903d1120e2fc8482848b0774122424983ba0922123c1dd048d0f0e1d183c287830e8c1e045938bea164a1dfc3a3077d0f161d183c4877b0e8c1de443f874e10fa21cc3a7087110de1d3843697c3077c5f0447d8bf211f223dc5f908f512062fc848086030e341804305871a0c12183c38d060d13be1d484ee86970e2c1a5434587160d121a1c38b0685082e0ed820a841b076c106424b83ba092a988c08f26210abe0ef82ae8567077c15944f7875213da278c3a909e108160ed820487cf0e941f345598bee15622abc5f70aad15562fb855485ff0e3417f4303871a0c0a15bc1df056d0ac60ef82b0856b077c15a424d83ba09321f4c3a507d10f961d283e487c30e941f043e3874a0f8a21dc3a7087510f61d3843c89eb0ea427a45518bee15422a9c5f70aa518662f986188b3717d42cd45978bea165a2cac5f50b2916662fa8598a61b0e9c98646178be6185a30ac5f30c29186e2f9861aa7d70e949f553e586464f929dac65f27694e9e1d493a6a72707749c941eb83b207aa99bc5f7266d06460ef819090ab0e3442a42f383b60bca9fbc6f30e1d09be102820b0cf609ba9fac0ed021920de41b819ea7e703b4073937f26d54fc601c83b6a77b04749de48db91fe236a432c92710c94fbe32e83c4a7db1b4c36a8646a7d701b434083e8a7d30334064802c876f0e6c1db53e78c76009410453e5871a1d2c08d8302a7c717ac3fd860aa7c3175430c536389424d8a9efc28b051a2c0287cd0f909fe146428a90e2a1f343e4286850921c943e687c852125254f763c685d30f6d13ce1d484f2a7b70a2c58153d9823a0f6a9ebc1c106a604e40b153d58a1a4a5246ac7f30bde4f3426788e711d224fc49b88f511aa4ddc0ca8548a7a7195c35953d18fe615a42db93c1279f070c4808163106721fc41953cd827a1e1c26785828c1f17ac30753cb8ad2157c60c53c98cee1aca9e3c6ef0dda191a9e2c38d02360bfa9e1c8f9124b249c49253c18bd6070c2db860aa77f43ac94e8501252d3136882929f0a164b6a279c72909e52e1e1d483a30a6d2dfe6268b8716fe0d445b843db8bee1d441ed8556a77b17dc67593a90ea2155a9ddd0df24d6142c92653b9839e04d2279c0f709e54ede3ff88a3274a191a681c3a70da2191a626cd0318c20d4c62653b5808e4c729d9c5f3039e200430c434787160d1a9d8c1cf0c31215e4398856a75f072c0d5818aa75b03b427a53aba74a4ea6030820aa74f17d42fb84eea74b19fc33d87e4a7470a1c6644d0386ba0da468153a1875203b4279539f8f1e0d1a451c7ff11454e761d484f2a737046c1825399a0e641fc22e9088840f076c33b820686930e2c1a4539787161e3c1a45395828606329c9c6d1012e092a9c8c5d909954e3e3f487310f4109c61c78270a71b1934348538b84da4e2637d86f70c8d4e1e29f857287670e6c1d9461d897e201c30e5385960e2e2c04f8c64a70711442278445250d4e063e887c70ef14dfe08e8554a6fb0754042823c83db07640f6488991e622220f5c661009e07aa0f6c04703d920a6439882899d71a04675537b81fa058a9bcc6570cee4d7a9bbc5690c154dd63f78396a6e74d7c3fe87e4a6e30e942fc85f707d14dbe042823a90bf24bc42f536d81ee13da173c38705cd4dae1d2806701a20fa29b4c2ed19d54d9e0468438a6cb17dc090802d027e06f29b1c4ad092a2c4a42cc93f10b105862f5860d02c24d8647b882d926e20b29afc78b0f12191a05dc5a518f902de05b8017017508260ed8208a6bb023421d4ceb83b633aa9adc13b0b094ca62fc80d126514d5e046843c88ff0e94138847f00da0fa29a8c6cd0c8d4d3632b86c50db54d2643d88fd91fe23f29a3c787027a0cb2866c38b0f2e228e37687e490a317cc2eb8618909717d41c587990fc9205602683c0901707ac027804b0a75064639480f70565063e0c781a103211dee337805907a507960f293488eef)) (q (ReplayFast.packedGroup 6 0xaec1638ee102623972a9bc38d071e0184102547f897a51faa9ac3671235218e1aa81150e860a8c18582e71236218c43a543ba8764bf2a99c1dd03b609b2a98c4cf083e169c95d54618e4e5182a97d0cb245e0b7c8a6552d814206fc0b2552b839e047430c87c90aad54a60d29322aa4f06ac2cd5465818e5192a68c1c701825344307552587fa4e32a91c14f0f32165aa90c7fd0ee953263f694c8aa3f20143ba551d8bae546e40293feaa3304e43c1832caa2f168420f8489256d545640284c52655544e3fd9510a5e31f2c9788270aa23071c254860e85d31d0c08a82e8aa1f19541db550da7561e9a9b0c1c3027616949b0860aa9cf04e41b0878329cd542e39f9503125623f446d860f032a1522a84c5a30b7a2daaa83c1270ab154163c093b6aa071cfc3b3413f827e061a07ac0f501e206f2a80c4e70bc52ede2dc85bb0b422edaa7fc4df0aa14e560c693950282092aa7ec415283553ee2dc85bb0b662ebaa7cc1cd0bae185aa7bd4f7168e122459554f7894612346e854f58716050c0de548f819e1bc4a4754f382860d226dec7c70f261e5c9898646966736f424b8b32a9e307dc13954ef8dfa034424054c1822a5302a10c35104725082a76d4cd057153ae04594e98d8e09229cbc377272d539e435832ea9cb538c58f84a91ab5538e24484a309362c22a70c143273d537e1858aeea9bb17640e693948d6f04ec2d5937a8d6b1ad431686b68403033410082708207040c085802ca5d71f1c97554db89be1552a6cc08d2901530e37e94c2a9af1b3c12554d58212062aa69c7810f4552d6a5a81629773534c5dc85c51b5d534e2de85b91745534623594cf916e23eaa66c0eb055d532e0938556a993182c9d587a0a76f1fb49db54c7a7d209c2a62c3a9074e1652a61c0d104e153063a182e6a97f4ca49c993dea73701bc03a9317273600b2a1fd43f116952f63e387cb0b3252ee0d69322a9731f243e594a8a96f50940b254b5906221baa59c64d076952c602280b0a95f04ec2c154ad835a1662a55c1f704da09ac3ec944ca95307dc138944d83660c12975c14f289a4baa9efc0d127bd529e05494a5903e222aa51c80d1105512e0e6944aa943025c124549f80924fbaa31c38b28c5527601f805f0059526e1ea847aa1b349c486c8521248d526633e83e6a92f21cc09d8781033e150c2c154958082524e32f8822a923235c47c548f87b21202a46c3d50835522e0e5818ca91323a447b548782ca5216418887aa907022ca40c03d016950664009418a8ff201c995547d8396061aa3dc1a5265551e646988f50c1d51de10082a9005950264009408a89f04e4a275475827e05040165473828e06f2a38c11d0aad513e1b0944ea8df23a4459539782864e5aa36c109026951ae3c183550f4551a63a687e4a8cf107ca32c6eb08d5518e3c9834728c31c8c3f2545f8096208aa2ec80d1081516e43d88fd0c1d516601a80aca8af1e5c1a4545582720d4c0b254538b7a1fb421454518fa60d22a27c783065d51360c88346a897201c30d54498d8e091a815c2592055223e2fb888ea88f245443b5445913e23eaa21c107020200b2a20c079098550fe46b854aa87b137c9bf543b9092222aa1cc5cb0c3150de3c3841f0b0950d6063846ca8671e642cd54318ac250be1e4942d8e8604542a5542b82360c0a156c793028e0ab41a5542991ce20aaa13c82d106d5096419893aa84708cc3875421827a1e1c197541f80c208229dbd3b70851507633b8208a83719741de5419839a176430d5417839a4caaa0ac1450b31504e372846aa8231a041f3540f839604240c4540d829e1e642cc540b865e08dc9934825904a21eaa04c5d927fd4d869b08164a80f4d242145405823604d2a01c08d017150060b2936108514ffe0e68618a7fb0f2420253fb80be01ea9f9c82711dd20864588820a7c31bcc99353df8dfa4c9a9edc06300f54f3632c83bc905f049441753bf9026221a9dec9150f894ede3d193ab922a23da42bc889107120ee42b883aa737040c09a538b901e23d202fc05d00be06f29bcc19f120d4dde1ea855691e71e0447953758de21c3a9b7c04103cd4d6e379826ca65b21c448052e590d60cb2971c0f70e520ad24a2c1dd2659250e1c793f29283076c9db447f871e11fa446c045111909be0ed826e927f076c9de48d58e7e235249ec38d273524de1c7938a926b076c9d5416183860582405c1d9101524c614493da925f43e49df49278fe64dda490c5f327c1247e14493de914717b49e6478b8f16228a48ec1db26f1246e1c1937491ff1afc9b748f38bda4d6a408c7fd0f6d18363278810847b075411e423b83aa08ea216c39f085910a62f5860c879f0e741e743d3873a0f4a174c38705d107d60e981f487130e7c21442eb870e0baa132c38904c90a9e0eb82a691db0e0c971439787060e5a1dac39b076921fe01c92e487630e6c1d843b987360ee226cc3a109b10f461ce83d089ab0e8426a44dd8742137226bc3a109ad16162f6858488d717c4235483590fe20d243ec87f10f921c643f887090d321fc434482790fe209a0cfc8ff033d20c647f8830917323fc45c487391fe23b2412c8ff104921264398848903f21cc40f48e591e62392466c8f31199016e48d805a9233246c48c48b7923622da44fc91b113d1c7e493871e91a3249c4684861924e) (ReplayFast.packedGroup 6 0x4cf67fa95c11f6e02042259593267a57a47468159015a207c44595eeabd3564c99e95c11f6e16747fa85f52be63e1c28d95e91fa215ec2988c8eab2700c401a8e8d2be63e1a99ecff50bee17d499e95f32b263f4407684f70c62517caf855938b3a133429895c11f6e3fd47c3851b2b2557ceae08fb70896300caf58fd10af657caac9c7d52b2557ce3e685f30fb617d47f087711b4a17d42b18da8abd714b4ae8533d9d1a4cf47c3865d2bd657c612c8ed2a67b147c0ac95c11f6e112c165933d1e5e222caf088291fa2037c07f55efab823edc225933d05be3e1c76995ed8cba57ae0278822abd317dc2fa83a926da3cbca4982c91da5579e2fa85f9012e1b4421f55e58bee17d49b6852b1e5e0b2c74655b78bee17e4adb40c58f7a10a2061c0c3018a2022af1c9090e6d57862fb85f52b99577e1988378abbb00eca1d83b8abb7114c1dc55d9aaa63b4a69ec6ff098d34ae0db81a90a5e04d2691c571182f23844414c09892e2cba601d5db0bf217ccaec8fc3098617dc601807918120a546954c038bee305caed85f90be657647e184c300f2300c14a8d22982f576c2fc85f32bb23f0c26185f70bea01e4ae08fb7083e305c14a8d3cabb717e42fb85f5162e2c8c59a841f2b823edaaecc5f30bee17e4aec8b37162e122459155d98bee17e4aec849709463612aecc5f30bee17e46e0848d1b3d575e40e8012ab9707243fd87810b460d9ca9a94470f41570e13081f4ab7339147278e550a2a1d6cadc55bb81da13daadcd5bb0c9a572cadc89111112570c1db55d58dfe1b62ae9c20f26dd57462fb85f52b9f03b427855cd87524db2ae5c20f26de087c70c55c98cbe571e11781e8ab8b38d49f58e1aab8700ec01c8e192926384aae0c5f50bf256fe3628436ab7b17cc2fa87b50bb956ee2fb85f907d60fc4ada8e34ab7319342fb85f9271a38d49f58e1b0cd61a44adbc3eb2b6b018c1f155b38f32053c1a455b183b6076411a541180da5042ad7c4bb090156b62f585b50e5e249cad5d3c30ecd56a640187788c531ffc31455a7863e0c12ad2d4a30d1d568e1fe864d0ec6086c34855a180b207d2772c6ff1dc955e6040844b2af1567e33a83e4ab3b1364006c00d07a5564e266859d2b25566e3da958eab33187436e55978eb615baacac78d0b25564e2c9857b0896364aac8c57b1b25563e36386deab1b1b1c36d558b8ea2191aac4c6c508755616368843caa7f517497e55078bba05142f354dd8bba179c789c1450b353b56176820a9d8f0bb41594ebb823a154a759c7552a0d3a76317862d08de0f9400f843a9cc70ddca6e4e57804e02e2728c21125f9383e1198134849b0adc1268e0f1cc60b7c7984e0f85920b1c74740e581ca1c7426d4d0b8d8a1b7a496c87d12590ade1268e9d1a160adc72b82c31d490ade12682b702623a82685c24d1d3a38541c58d0b1cae05fc1bc4d0b85963b5266bc57b09b50ade7898e9c849b56147078e15056e0e2c1c6838f055e533415880270c7e093474d8e5106f63aec7548e570a160e2c3f1838f06f2061498a8ec70a72556c759857b1a16335c11c8c8e9ca33b5472b82dd1d49383eac28e512afa554c7078e25045e54faac3d31b03e9383e16b8e0e9ca33b54aa98e50ab0b5614728957d2b0a0b7c707558587160e3415795838032009c05a5581803e02d2abfc7b50dbd55f61c5838d299955ee424860c9cd70b7c73555798af610aaabbc7010d1d331e13c828f198d55d61898aec9dfb19a43474e5d8e1e1c0406b8b28840b397477e8204aae706040594efd871a0e3c1168206840b397477e820490771afc41d937c9f0718dc36f4efd844e54da102c2051dfa3e0c327864d1d513e0e7c186551d9d3bf61028efd1cb955be5dd828317813d561d68c529e731bfc3474f1d8d8a4d7278cc58709dd3bf6ab78efd1d523c6415d8f551e713bf6ab78efd1d3a3c4c7aa8ea09e270afc76a4efd9dfa3c4c15d8f1c9eab08a4a9b4f1d9eaa08a47704f13aade3cc277ec03b2ade558416482d51e263c7479683f11dc2083c77e88471082222440683b70e664e3277ec60d1d2e3bf2770c38d1dc155c61648f18aadf0e2c1c6838f05620abc31c8021041955b603f80a8aad71b4404b824c840b39741c6838f040a18b4030820c840b512472e838d071e55ac03c8204aad7018472e55698d7e0e22ab3c3d309b255964098892aac7538c97b8d61091a2c3aab0c38d071e3f76340806d04193d267a495611fc61d747ee55618ec61d7c7f84f499e923d3c3ad8f54aabf1a9c3b8555d82fe1edaaadc6c526ad556620683bcaaaf11bc07455558cd20f3aaa8c58726ad551e03183e6a79b105c9e642b787160e3407b8729056d54ee36286d688271964209944980860f0277cc6572a753b963cd86d69dbb2c0c13c8cc8848b0e2c1c782449d2f0e2c1c794489cbb55441c58e9706f63b9472e4e979cba3b7474b95471dcb3b9416e8ef8aa8f554c1c581a7035e1ed4aa355538cbe07b2aa8cedd1d2e524e0259492aa9f0c943bc554d8302500aaa0c81d10853b76aa08edcaa9701e4aa255498cba54e2aa3c18906f109160458244aa8b010caa1c65d07814e361f88669271955061c5838d299a397416f8ef8aa7f0e2c1c682b1055e18c400c931c9dc33b84193553d808654ee20b83c0aa73010c1e24ee18f9e1f743b84edd9dba))) (q (q (ReplayFast.packedGroup 6 0x3df47d78fe71f921424afa4ba7a94a0ed2300c0511cee18045d38e7908ba39e408587df0f9a17e472e4ba79d062e9c737810b08920fc467d875b1d2533ee7378035021619341da8883101a202c2f985f91a7a1a2a5d3cba7082a2eb62f985f909852e9e73c844508ba17cc2fb85f91b0a3624741853f1cfa156c2948d828c0339cc30080512be2042c73995b71cee112401a864d0bf217dc9f58e5f101613e41dc8883101a086474986910eb63a0a300c4d11cdd014604d81a9036201447438e7703121802405c5f70bf219ac3348e5f27d639ca300c44b1d26042c3e685f30fb63a0c3b8875b174e15165d185a51b5d075e5ca85a51af9014602881d70a8a180422595eb0f9a1f6c2fa877110162eb467d857b09f6378a67dcfd70a2236625d6c5f3174e36bc08485a517452e9e2fa8da89017112c2fa8fc90af636a2300c10b026215fe2bf875d0eb63d2a2bfcfe70ec63d622a2c10b1f7615fc2a2875b1f5d15fe3e687db0ee115167dd95eb1f5614140858faf2bd63eac2a2857f0bfe0fdc2688f908bff17cc2fa8d791afa35a42d28109172915fe2f985f70bea10247c8853f1bde37d42d08da08a8b3ebc2f98fa908a217f46d744d38bee17e433586691dd64fac7c844238c4e188cace42e58bee17e433586691dce4fac7b741d780a2042c3e685f70fb617e43b884d31ee63e347be85110eb6075c77382e50af6108c7bc83eb07ee202c7b7863907c10b9677381b70bee1f6c2fa8de3150614c49b68f1b060e04c467d82e51e79108e33581d30eb6192c1cf857b1ef2574440584230e2218c4315880d0d22083c10a857e83af3e347be875b0a22192c1cf8e090bee17d42fc93eb1ede19a41fb84670a8a15ec7bc83a926da57444058f1b08461c4431881d70c562034348820f059215fe0f48eac8a8b06dc2fb87db0bea378c541853126da202c31c813100f20c0c9d444678be617dc2f485f50bf2358c6be8d791ae6119c23286010bfe15fc2be85470a8a4de2269c7db0f9a1dc4028810b1e4a134c3ae875b02623d2a269c0350c9a2eb4aed8883101a2e9c2694f298bee17e477893eb1f353c960858f250cd619a432d4f2582163f9c01a864d175a576c441880d0fb61f343b884d30ec637a60988f58975b146c2878fe6974f00d432685f30bea189433586690cb62e9c28d85312bb6378c6f288870b46578a5d3c5f70bea17e41d4936d174e4fac790949305923ac25d3cedf29260b2474c465b8bee17e477d93eb1f4d134e22980350c9a0e6c2fb85f509a63eec7f3850f2bb62204990865b175a0ea49b695d11e6a075c41e8da9084717cc2fc84231ba216940848ba6975b17d42988fd70af6378a405c5f70bea56ea32dc5f70bea189c38895792b763f5a269c0350c9a1f543e685f30bea146caed888712120f342988de31bca168c2d287371bd22eb438887150e261edc1bb8fa31e490f3628d864d0bee17d41d4936d01da13dc388863f0c621cdc3cd945f09a60b241e68f2889a7193476283cd87fa57543454051821617dc2fa8fb31fde192c1e6805109f2134c7db8f8108920ee4441880d0cb63f341d4936d01da3cac7ed84f70eb65494318820f0592202c765465b9f66014432d8fb782163fbc3e687db2bd63f343b88fdb0eb63fac746c5f70bea17e46f78dc5083e3682269c4f9079a000400280351f0257ac2688fcd1fb63e7c389853f07ee559a028cfef1f6657447e68051005e00d40198f811d9619841e184151d1a3f6a028cfef2ba23f34389810b0c963ecc0408fb71fea3e0428484490bee17d42fc8d911b26360c1dc84d3084601444404ff5809a4fba746c4ff1d193ede0e894931d950f362fb85f90cd619a477993eb1f3d0146990839f0712202441e8051079a3eda7f0c5f30bea16ac7f04e8d9f8217dc2fc84d11d1a3e7a7f5c53f09a23e7a7f0c5b71b493f461298e609f8720343454fb78cc64dc47cf4fa381d60ad27c3c3fd1fb53da602088229ea717d42fc93669da74c7c46284d909ae189420f83ce9d1b14fc22e8db487a3016433783d09c9f4f0c3b5481791ae205a601c06326e113462fb85f909a1042e0858e4f0be617d47fa8c031fd63a340c085e32aa61ed476982db1ed13a367fa810b1c9e3d4c7464f838c5a3e0a7a9c2df2bb1300e0858e4f2b823edc2f985f918063e1c32e93351fc210542068fc31f463cbe22185fd08ba3622601c59d1806042c72783ab2aa63b4c7fa82c91e5e57842984c038bee17d46018fd107524db4ae88f2f1d1a0b2c7fa4c038216393c2f985f51fea300c7f585df2b7a06047b482dd1d19300e7fa95c11f6e300c2bd85052be51346031840d07c5042eae08fb7010217cc2fa8ff5267a3facaf2810b2ba23f4426895f71f0e142401a86512bea22047f08f53020e177aafbc65d27f157d622483b889a357447e88c0309a2134caf9c5f30bea37843e687db1fc21dc42b18de2821757947fa95c11f6e020460187cd0fb617d427c810b0a5e14ac7c38fd11fc21dc422480350ca20ee44408f5309a636a42f985f50ac636927a9c5f90bee300c29f8fa327d63bdc0e995c11f6e0e7c404805126e20f8c316807902624c747a982d51da557967fa95f12be60ea4af255f3abe23f4429b8c030cba3f8429f9449081a3e8aaf8c09b2bdf17cc0d481b10bea177cade8186abd31974ac9c4152891) (ReplayFast.packedGroup 6 0x38247928ef31df63b8c1e6400d807200ec6b18e988017376427c8e8d1dce193421f83f71c123bbc29f800b118e204c429888707a600041db400b9dde10fc29f8dd909f23a34773864d078e1a1420d95c11dd60fdc70485f30bf2002c26386ff001a242c774400b887e0f1c3428e8d083614fc6ec84f91dce1934ae08eeb07ee381c1ce8e090be617dc2f485f907622204441931f264220341e983cf0846003c005805700a6119441e842b0e2e1e142c084c7162e367c37f81c70d16067c3b089069bb33a3477395c11dd610fc2fb85f51e42386c7768ef30a1e3d04777853f0af637627a0c5f70bea1a141d4936d2ba23b7c794cf2905c93c867468ee7087e1a14ae08eeb0bee17d402884491cba3c847778f2f87524db476f8f2985963bea790c53f1b213bb67468ee70c9a10fc1e3868508360fdc70485f30bea17e426385df0dfe06041728e5d00720edc441880d1dd33b8c3454e8dab823bac21f87cd0fb61a147768e1b1dd23bcc3b88ee31d1a527a774d5c11dd63ba421f4eedab823bac21f8eed1dd23bca776c68500a203ec04d95c11dd610fc3e687db2bde1dc47718e8d8a523bb47464467887e0fdc72e80fb0f9a17cc2fb81a903621f6c2fa86851e423bcc2338eeb1ea6386c0c48159171e2e4c5c885630ee2075a790c43f07ee1f342fb87db0d0a1dc47718d691ae614a4776c53f1ddd119e21f8e071de63bec1fb87cd0fb61a143ad877108cd3ba62f985f9082a3cbc7764ee39df61d6c7784edb80c208a4137c2ed1daa18e41374e5d9cba3b6c7c685191ef93b6e29085171fcd397627c95489bc717dc2fc8de296670ddc3db471581d60432137c2b1066209ba21fcf610c7a18ec31b8e090f9a17dc3ed85f90d0a196c32587151dc64fac2688063267a3ca43b88ee707d6103c3ad85151dda2ccc72e80fb1ac610fc74c82c91e41397632d85f70bea0b9429b936d05963c82599c5f30bf22ccc6f2443f873601446b182e5294e3a6401f80eb087e074401d802d1dd60edc04588811cba3b6a38ac5f70bea1c4c38a8f4126da3c82771d5911d62196c16f8ee91ec218e434282e505920b547908ee305da2f82ac8cee91ec218b49d3c22703d13d863428c03274e3c847b08ee32b223ac46b182d70cb556469d38f211ec23b8c16a865aa74f300c7748061036e1f6c15093a71dc60c0c105822705763ac29d3d3a70596196a9d3c685274d382634286630cd619a46018e0905ca564479095b702623b8aac8c6630cd619a47b08ee32b72196a7b0cc032b39382633586690cc63ba4ac88e09044e07a4318865b05ae0b741658ee31ec23c82ac8c2c705a63c84ac88ee2ab770d2c1bd55b78d0a0aec15e95b69ec31f7c0dd8ee91ec20bb415982b100420cc4993820c9e4317dc2fc8f20ab731a1416a82d72b6f358c704559d9dd25646114957980c23b52abbc1b703523e5e07d81349e433c849f58ede9e8317dc2fc8eef27d63e5a771c5f70bf23d049f58ee2a94f17dc2fc95c4a94b08a49d453a782620b929bcc63f0c621b7a704c5f70bf23822769c1d504a2098447f400d9da64c7c006533d8bee17e4ada4f398a06111cac84def8a7e37ba717d5b91c5d202e10f810a85cb01440858e1310160fac1728e6f1cc3197499a480b9d264cf42fa80511c26556c73b839f0216358c72d864f03a2202ca528e6f0076398431786311e720edc440937910793ce627c8509274e39f2730ce5b00763a4c99e85f52ab639dc3278e61076a0edc22384f91d0e56f416d8e689cc317d4aad8e77073e193c0e8880b1102220c41e880d0d7e3ce473054a5abd23a4c99e85f500a2384caad8e77073e042c6b18e5b0c9e07444058e79294a39bc32e94a70c562034ab3c64f043e55da79cc64f10161b1c10f8f390db5529e3ef87cd0d721c3c36d54a5a67a17d4aad8e77073e193c0e8880b007611041da8881107a1ae49bcc6bf1cc2022c12582c905b64de4732443f8bea17e4046843ea6f30cc4734533d8bee17d438987151cfa57347324f5d87ee0fc47be4e0185660d2a6b1c0512926554c7094cfb8b423802346c20f03d518060c185e287730ff4a9294a307690b96adb83f11ce50146ae080510c020ee40859353108e222417295f70066193c79295bd0d1a358c7dd82db1ec51a367c682db1eb90b96afb80330216193c79284f9267a1bfc10f9353108e2104444880d19f64de41728f8d0eb61a3299ed5f70066193c792933d26f2222c9f7c84926a700cc327825926a54de61db83fd19f54cf6019864f0be617e41728f8d1efa096410f875b25fa2104406869107d60ffc2608f748773014430083b9006a52921dcc0510c0217cc2fa83b92926096c753818309a71ed42f143b980a21804afb937909a64fbc2f985f90772113c22484c71f510ee6a49810b0c963c9475f8eb70a1202047f583b9267a3ae27dbc45d07a1134e02886ff26f218040858fb7294a112475b865f00963c947d5850909a6192c7d7931d0eb60ff4107868d29460edaa52d5f727df524c7564fb78f9a042c9bc87db27de3edc3b88c82a7df524c30053798c02524c76c533d81ae529a7e1cfc311053fae2f985f9098d3f2632792fc9f6f1d6c7624f9b8d8e092a7a5c3fd07f63efa792c52b2ba1397635f883c9ac7358c0854e098cd619a46f1ce9927d63ac26b1ccfb1a7b11241fe83b499f7)) (q (ReplayFast.packedGroup 6 0x561eac3883eacab595463384991579550601d9540acb351c464d5657838e15b430786e18dc20362ad0c66f2b4159562558491158158fe61c829b156d58de079963e923707041b6891aaa8350ec0fe4169aa824bf20b3c167032605a29e8c03725f92f4607e93d0955f02845e24281955e0a045e88acb04fe30caafac91f2bea58dab29c3e5019a09aab28c30f15d1593e148829315f1593614882931605592e1118217223d331e6638291052609ec569564980d2082aa65c12b037945ee8c294cb232142968bd90a5059644e2b1ed63d05220a4c57955db811a02d25f7cb49051e352a557caaf052609ec1468a9e923f2fbc48f82912bb5591e0368208ac8b1f2cb155615816a0324b0a564396522d142448b1cac83121c58e4bdb872e24b43b54ae38e6256ac3074aaf97b62abc13a8ae297b709e41458bdaac7f0ccc15a563d96220a3c68d4cc7998e2c0413b8ae297df2fbc48f8aaeac771fa43988766ac73464410c911aac6f2f4462f8295159558d68c582bf227958ceb0c8c4106163182426d12121360b2c8854281ac660a0414c8ab483eb21340fa4895909e22543bd5633953a0a1c5dd563190a20e02b17c1c928b505c60448170ac5b1314b15c1cf265558a61438c24ac4f51c462c56259dd22af2b0ecbc72c3a2f0aa22d4450c1d588e440931f07a5588644f8928ac3f0cdc125561d87922f2ab0dc87d072d586618783191871585e0e19602ac2b022c135454b8792152ab09c7712c1d58460e4856d28b54d269f1934911d9516e3fd945b11d9583e630960d85362b32b05cc970e623252b04d609050e0a1455d560998460a6c55a4185830a02dab03c7cb2c0b1f643b856038ada393e727860eac0307dcad355ff85362afaafec7410ed502be14d8ace815702bc00180aaabf71044031959e97df0a3c1458beeabf3125c64555f5abea2aec14b8a9cabeb0a6414d8bc0abe74f0c30755f186ce30da48cc8fb12321c0aaf7c367195d57961418c32abc71cc418c9204abb70a4c55055d986e2332a627d5d906ce0d3c62755d998860d6c63155d5811602d2ae2c3f1209556f603183e4921b19ac1fd868f1216244498d8889121a0ed2adcd5a507690dd65f98375169956de00f8248aa6f024c124447fa6d611fa1dcc64d077120ee1cf883aaa17158ca854dbd8fa636f2a3bc1df28ed34f601a8d3ca18b1fa486255058b465412a68c49729a123562b188d4926b54dc49a4e1b81e6386a3b0c5a50ec1568e01a95f48187141c061443f8c9a10fa314c38b0c51564633595a2a5e303349785467818e519aa1bc13d286d249e2f5892683fb1954ac84123824607f27f0c5c11fc1569e08d95a6ab5f1bc4ad755ad80923be2a8cc3612a31514e0e19452ab3b200449048ff83aa23fa476c7fb11d9523e07d8d62a62b12eca474ef78bea4c52005c00b1ded564601d83b4aa93095c12791caa38f095c12791c6aa7b123406081c51236209406c54cb87fe0fd48ba54b186f60e040a1834a97ff2ffc24b8c06a94f161c21e545583060432a05c0e702194fc6065847ca6db1d54a6552f78ce219cc3f251738cb254f2862c5692b593d862e88f60a17f022c0439326a17b10a47bed4cf08d93d8626f8f609e9f3d3c6ba8b0d092e357a7b0c1450b2d3d4e0e686169e9f3d3c25484931b913d3e59f848f16493d063ec87d30e564f1a797c06b07c53ca60d581a303113c867908f29092612ac6e74f299e422c9c2488b449e4312a4253848f16513bc633c83e49ddf019c0de4eeda5ee2c4c58d84931b112c4e254848f162534be69784a9094e126c58e4d2f9a5e2d1424e8b1a9a5f12ac24f8dac83fb07f41824cf79a5e124c68c4cf199ee124c6784eeb9dd6430c16090aa9dd70b6416191409dd30a4c14d8c509dcf0fc41fd91729dc73b8c16382df23dd3b8e87b82c9217d3b7e76f82c9058e43c276fd0bd05be47a274cce9923f20b7c8624e9985920b1c8834e8d84624cba109c205042a084c7a74e5da74a4bbc1054e1b836206bca3082b48b03158c2c04e078da2025c2e9843c9bb31bd43234cd7812a163c21e4c0d8116092a5d8c0c929612c5e3fe8770945704dc0d6940a8ec304ec3b047858386058a3b0c1c302c91c5e0e094548bff0a4414d8ac88b031fcca8144679f76579c788446585be0b2c74f443f87e24fc2211c5f70bea16ec2d28d9c879b17cc2fb85f517362ec42d08bb28187037c66b4057981a158c6084053924a1d9a007c0791ae50036113807a80173bc421f868507ee002c0068ee708ce17dc2fa85f900a20b9470d95eb1ea63bbc775853f1aba35b420f8d52801b002c21f83f71c121f343ed86850c9a00340078d6305ca3a640e880531dde574479284f91de61dc477185fe80a70e7429f84fd076e220498f88c5084620f43898efa801f1a14006864d001610fc1fb8e07073a38242f985f70bd217e472e83b71102222c443931f118a20a4471800f00a60f34777853f09b2135c5158d5d1ade0f4c38b87850186015c1fb80ff270e1d8409d81c3033e203c48388f508c610a21e6c5f70bea3cba029c5f70bea037c06e8eef2b9a3b7a007c43f07ee002c2f985f70bea003c6b68d6f0b42354a007c59d087e03ec1d5853f1dde14ec7a0400b887e0fdc2fb85f50d0a3a34773864d1bb213e400583a926da3b7c00683b7110e220c484880d1e52) (q (ReplayFast.packedGroup 6 0x1594b134a9fa56207941e4965f2c6522e637187d9063e04ac61c855718b20f2e2b28c3284eb124437988b904ea22e455a8277051e0f2c24886f30f961f6454f8ae50d46553a55ac8b90796124437987cb0fb22a7c3518ab504f2553c5814ab58f961f64aa78cc891730f2c24886f30f961f6445c820f2d2e5a424d8c1c90ff616e4a0383172a6922e645c83cb09221bcc3e587d9153e1a8c4d882832a9e2b324d8c7cb0fb2553c61a48b9879612443798c610d4220ec5eb8aba90b31fb4b56483b8f961f64aa74275851609d23bfc48f19711c5e05287168e3f16e462943cb89221bcc1e5820f17ae09d21e5cab509221bc43798a9f079609e413b8af700f22bcc247871f0daa2c1239ec8fd1172181c9e094650b3e2a5420e967f15f91c7e13c827715ee1f4c38f8af48e771fcc39985b32d0d1c7e3f985b92c7e543449c8a9511fa22e430394670ad2158c57e8af91ec22bea1e5c4910de62a7c55a85fb0de230bcb4584910daa1fcc3ac84910de2192437187d90e7a0c2418c963318aa2aec6318c511362569ca158123018e071c398856d03de0a8477894d10c1e23e447a885911620994a1a83cb0792316475984cd25c60ca441d877f0e761c7a39ec4910de2192439e8283157a2b3c1b396108e7b1fcc37187d918aa2aec6318c511362031c0e387310ada534430788f911ea249442c88b10ece1604a1a87410e761cf462c83c718723acc18f95a728564b8c0f7832910760992589c5fb2c252ad655a84910de21bcc54f8c2f16261b545ba4ccd99720a3c56a4b13a9c62c4c6664b758fe61f4c37187d92b562dd418c830f197a2b4c65c8cb3018215b4a88812311ea3bc4458846d07924db46604b758fe659bc1478b752bb2332c65c87310ada544447c9659124a16d42d18581197e5a5466155ab8fe60c2418f966f051e332c65c8cb30e6215b4a8887412b5559be5738ad315aa15b4b4d4b758fe60a3caec8ccb19722dd4398856d2a2216f4b2c4c2f89221bcc03c8a9e956b124437986f118521f6455a84970daa30baaf8c9252cdd516e0e483652ced30be6118319039230dcaf887312b96516c61785690ac630aca1e8c2ca5cb1b5424841939266064c97256ad8b72181ab55c11d2b7a155ab54c5b30b6e2d8ab0bc7f32c2d5a9e560848f1579596647c88f7124a24543b387bf271d584eb099658a6c302949b056a5811e09226c0c27d26922f3a6b5cd810e6635aab51d2cd25160fc495456a1a86e51bea379466ad3f031c619c1151865014e3a08052ad3b1e0409d87a1284b50940b153bd8f024ef4a69569b86d658bab4cc24f23095a5e3508770ad2b3d846604c3387921d0c619569386ce4d22b48cbd318c209f461a568d8eba4b32b45d68d2d1632242438c7ead17126cb45568fa45a485c1f8920aad1b31bc633848918c95a1ead58606a35b5a1c8d6568b891e31dab44c689080d46b68c4821123595a1e10f8219222d5a16050836d2a795a0e57f968184ee2b82b3fc5d3282959f66298283184d30de61b828318c530c662e8283186159665608abf09122b22b2bc331048d59563708428ac7f1fcc1b887310b721e9ab16c7f30c1d58960508b60ac27125c2518c769043208406c556f97ae2a7c13ad56f051209d4569556f957609f455a4a9f97ae2a7454f827715412f5e5eb828b052a09fc6114bd7aade0a3c13c8bd6ac1f049c1834bff8bf6128c5ff5575952609fc5ac550d8fe61cc42de945306e6543284cc25921314f3e9e78428a14b12b4852513d83ee08d2898d13104a6407a852c49515812fbe74c90a517de4662771cee3231642a4165913ca87f094c8074bef85960b7c8a14895912a5682248c4912be9245e3f685b50c15124603c86570f961f643b88917198e12445f786fd1dcf1f2cb164c33a87e11b25f7c62d198e1bf4ade865d0cbe195c3ec963d17de13247908c3304ae0964773828f168a58040e4856d2aea516a773cf211a8a34c458087f30182595a645c25704b64062619cee72311245e03c849118be195c31687cb0fb231c4565828318661bf4ade89170ee232b42b6962d194d245e37e87cb2c5a1f64b008c3f159631c437e8c8b194e544c47c88d728625962381c5bd06da4d22248d5f50cae1f2c3ec84910522584c248960900f21c0a3fcd4090db91c0e3fc829b05221bf431686e30fb256f4b1296550d0e1c0c48b89252c1e58fc18995fd0aca51c4562560f8fb25802248c6570f961f643b88079092117fe12c908289231244b1e96248923582437e85ff0cae1b742629419016e583c149964d15ee2bd454a868709220294843560f816e59546298abb2c1e2d7c34380a1210d58266639608ace70eb42e090628bff195c3e587d90bfe59cc3b8964cace70a4c1488aff198e1bf457b849500f258f426496618d0e15b496645ff8cae01e4b0486fd0f961b8c3ec962525ea59cc2ff96612c2559ceb1287cb0dc61f6462e8abb038e59ccaa7960e9dcf3b9c8b456618d0e0724b304ce995da0a3c674567b86c658bab3bc5bb2ced59e63fd9677a80e23b2b3ac7f70c1d429674c90ac9dbf3b7c85256738d0e5982b38c5cb0b3159be3998766acdb5414636566b86ca58bab34ccc72c12579656595e518bd599e2b69665891e58bab30c56d2cc1598e19d81bcacc31fdc48c860eacbf4db462c565d86ca4d22b2dc1270609) (ReplayFast.packedGroup 6 0x1d0418787f30de22bdc3e986e315e615b42478c2915f6489439e473b8ad21cea39ecaf90e661cf449587668d971bb437786f300a609d413c8277160a257432383710e620aac365837b15e208e48e651c78dda09d436f477f95a632f465991c7198a1dfc65e51c7a7e633027aac9d5051e255261bcae1051e22e2616c28f06262b42589c3a30a6126de8e3915b04a244aa4d3c9a715ca0a3c66449a784f209dc58146cb8d96091a4cdc6cb294120ee12c903685c30b8450f8289134d0b8614682911335064e4a68293134d014e029819305c21aa441d48618fb2048c42a81271de227342ac46a38ce21ac2029c6f7185e1bdc35181cf2c12014c3e589212bca18741718275244a30b42b288512d5e30dc1c0873106e649c2351c05304ea1f640c986ed0dde0b847aa89b7244a1bc437b86e30fb22f5c1718c2d0fe64e3c3518861063e569c18c923b2c5e089c16d914e8ed71dacb1f48619846315455d83c910c2533ca1a46a38dee30b437886e30d462c4a9c7c4a92d4d489637786f10fb21eec08e96130aae4f1c01183e49eab01e417046a38d465a1c9124c2d98b22b141418c2c9853031c2478c32936f26dc2b694d10f7627224dbcc6f137226dc2b186470f7631aa029c6f7185e014c0e786f7032618746148c2b0ad60b8a621d67d157d30a637b81930de2014c0e7861d05c630ac3998c250dde0f8413a87cb265651246148f55253930960e7861d0dde1bc4aec4b1398aa2aec2498b12977707041b283969627308c62a8c592d3e30e2171cc2518a1064eb0486f72bc9014e37b8c2f0dee5b14029856917ad014e37b8bd700a65b0cb6286ef0de21bb437b82750fb20b8c18483192c320c04a158c23136a315415089cd0c8e0aac62181931dee316c629859f286e1224a37419398861ccc6318c4f0b6a1e0c9c7819329910b8e17096c32d8a1ccc029827505c62eec0e487f30de21bdc91287410ece24ac47e8b130c1d48966108d8185062ada5ddd6c3063e1bc45898707245d0b8e39986f118aa0b8c61c874118a6122439d4861838e125c30742e393661bbc37689b50c8e1bc43ec811b063e0c0c4e682ab2d723bdc21b969724490b8637b956e80a75b0cb6286f704ea0b8c37786ed0fa61f64029830906325864a158301024626d45af95a70c8e5af497d8bd10272310a029c7330fe60b840298b5b16be1d043b3892b11fa5aa49f140538e661fcc2db805327810b86a8c87330dde1bb43e987d902360c7cad383030602048c1508bbb05c225ec5af86472a6e4bec1bc920485c31ccc3f985b701fa4f04b2e88f9136a218432396bd05c12eee1c08c6316e60d9490242e38fe61bdc39996c7177655d42db93c105c6014eb2e88f900a630e2171c7330fe61bb437b82750fa616dc07e93c12cba23e44d989b510c224949e387692d7a087c1714bbb96962f045dd85b706ca3602b63c31b06322f02a8cd6932a322d7ab62c6f718555b0e13a9690ad2716d4b49565d863259723e2c5f1286e1e1c3e246a38dde1bb437b82750d465b0c14189a8ad5f5abc54956c38dde1bb437b82750d464f1cb60c28313555a5e62a8c53083e316a647cc8718f2107c6474c2b98ae30ac1418ac2986f30dc56754678912519aa9bd6bf069a1bb43e995372d2e0d944bd56978fc21f4c3ef87d9278e25040ee81df2d2d5afe1b2834f16b95af61a683592a6e310ab5dc5b919015ae61bd8c4f240954de15583452a6e0d1ab5bc34d29e55ad610890b2ad2f5a5c18356b38b763202617cc2f18c15ac63818acead5f2d7c1418b58ad5b13842aa55198fd2070ca8c537b82720d649bd569783560d2ab2cc6c10db10c060ed81df06014f0e9e18768aa330dcc2de87312cb2182a3e2c8e90f8952d6a8c8361027252d2b4ac6710d595a4636086daac131bfc37b9608ad170f542484dd98df23762b43c1c90ff60c4c2b1860f25ca23e2b3bcb6f06da32bab37c7e90e5e1d9ab35c01d005202e2b2fc37316bd5196a328c6b18e6157c63456458e6603f40509002ac7f04542a55639861659aa4d6c3a9074a271475989acac67584c32346f78de61bdc13a86daac270ea41d28550939b077c1d487290c8d272e4e689cf0c8d27264e489cb0c8d57663ec96aaab570c4cafe52e58e8604543e987d911ae2194972554f85964502a71d4d11952158464e54d18ada159464c5465a8ca15942ae8c94a8cb32342b58c9c8ed7234c491876aa80f42c410890aca7e7030461951b1ac72087c8d852e58a925304266872b85421caa8d8c21123612ad62b1860f11f2219449282e9043257f23ddc4e126fd1db69f980d88ed31db43dd87688d4725444a78646892313842a8427589221a8c24286f304ea2ad461886f12c8a3bb2618cc31051e09dcb418ccd186b073c30e4c319172073c30e8a9f997209e457946a38d462ad4147827509221bcc3e59683039e2a7a55ac4910de609d455a8bd6985f2b341418c3498533094a7e8c2915822afc5628c2f158530a6141967d185230ac6168c2f8ad60eb41e4927a984b30941418abc97af30c456446a389221bcc13a86a3156a22e6b41827919891a8e24886f30fb22aec5eb86a3117231845bac3252b5122e6248827518ba1bcc55d8bd711724b946314ab5839e1f2c54fc707265522e63ac81cf0c3a31443798c230de23154063862d0fb21cc4ade88b9153e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd2239c4731de12ff63828bfca5834a64848844925812fde972856917ed19c633886590d614b966b38d690ac63592955ca771502133c535528f8d9210da93cd2ab24f20fdc94752ab87fa0fbc95552e1a51649762299082a4b749bc1fd9246a4930fbc1fe83f92555489684192b508924a2a90fc92f21f2145c27e90fca43b195c36d467b80c219ea8fdc44720e946de2d785bb1bc145768ae850922c9465e9709197042a46da40dc8bf103524663fb8919085147565e08bd306262ef28e9c0852ad14736280851325b5312662b8b6706a631228e3d05322be09548e450cba2aa11248ac4b538b3e2d4a85ec6512331395e18e8315187119ee33d8208997f006472b4c198aca15ac5314bfd8ce22fe632b86b097ef157c6b74bf597fa2fe42b18bf6832f065c2b2856d18312e065fe8bf50ad22fe25bdc729197d2b4e5bd8ad3170131162d28d9296f72dec1b4835318892dee5b0835116f53df6b4783fb07ea481a07ac0f509e13d5687d850921cd1e1609d85a50f093d0632a95409c9f393c22684432481393e92e84412491380e07b85369b9f50943d14db3a8a64cb4a274d49a9b6178a495c14912553516224921e8f771eecb194ae38fe62b8a2c0c7f30ac657cc2c04d3f835606cc04c93169a2b071c68a4d318e5e15a42da94c89a2b02842dd940099ff125c688492d925a58ea67dc41f20e930de050848d209d286e2e6941493c725b450d828313c52b7e3fa8ade968f30dc5a34cf7897e1852679c48d1b9d33a616c90f699c348b43ad922e99bf48a4b4692ce99bb0c3c6764cd98392183a668c9150f3d333611a8cc580de0832661c7fb28b520be41780d899831fcc39f85631c9d32fe07b84f48dc31b843044cb5861632d2436c70510d932f665e9651160532f618c94de996f558c7768b0692830db43a08313128130ce3f690bc9863071c3f984a92c0506860d0861a985b275c1418a0e95fb12e4b15486195fa21825edc1c117b52ee61b6894096732bcc6188b1095bb2ee459c8adc968b30b45a24bb997720a1c1418d3e985b30cc14d8c2c9773330414d8cd8968b2ee45a24b3995f60a1459c4c3799be0a0c6a34c339a8a0a0c66e4c31850a2b52594cb291862352c1418ce098634bb49d14b2996522d22616c287198930962478b2c97ff33dc57f4bdb86ca25025dccae1050a2bfa594d2ed16052c063ec968b1bb12bf614d828719712bc6076853090c333441418d1a90b7216c4308a27093628ea576d22f21960b748fe4ae987e23bf2573c3f11dbd2b7e3f48d4895b7486491c83f1241d2b4e1ac8cfe880b51142024ad195a22b4a56cc7f5072d2b4e5dc8e0295a32ee46d98bb919f52a56829925b0892491a4e6c67907d124ae495859a92831fd45ed492b8b32139c2f349238cf20f82482c2c323b5234e90290c90596475245ac8d3116a24142b18a2c91a7234c54449058ada22d2173c31919e50aae15582e70aca157c68948d394f2158451b48b594ea159451948b38e5e4a7a436c6572d29218624784891449216e5248a5b090e28ca3bfc3672bc5057e0e08365177652140af476b83820d94a438bba8e7b1b2421d46f7941e0d944c246ed8b7a5972063c6f7018d022604480870379031e063956e87972ffc1e58aa68d97425412991d287971224552432d955a123c553432b80ce0f920cbcc1d0ac2306a063c079018e014c1968291051e2d243ec8cc72c022bb437e963d0e820c4c3fa8b290dc60cac1b18b390aca59040cb432d80a6031c66387d92c020cb4149964d15d201e4149830f0e821fc466386fd15ee58f4195868715f615943b5432d80a6031c66387d92c02352c67480791602331c37e8d3101821b8cb1e832b09260f2c69f4197986658fc0cb961b11b90cae3ec826528e10b9e68e855d1a710aae6a08d150ad634d2132c6792b79031e02982750fb21bc437986ef0dda0cac2fd81cf0c3a269c6188c2507c2031cad3831f02360c041818265051e09dc7aa8ad915ba191c1e482ab06c60c6490e91fb0e7a0dea132c2750dda1bbc3ec811b0606273415083010de617ec0298c310de21f4c3e586e304ca3d545698cbd1982191c24980c10e7e15941e482ab08da32dc45a88b306ae235c436854b268e066c661832d0f06332c2e58ef706f21eda132c7d902360c0c180805304ea099436540c7984a1bcc2fd8c310dda1bbc37886e3018e0e0c1478277185a1fd45688f5515b2254c56e87410c8e17c42b281152c7e4b9446e88d3120a21a449182e72a060a847a0873d15ce1e04b378adf09ca2b6a39ec6f3039e1f2c490873315b5031e37985fb18621bc437180c715a632cc65e8cc1092603041e540c78de617ec61886f10dc609e457b8ae915f6031c2b28c33090e2bd2195c6f30de2014c13a87d9238e269c39e95a7063e099461b8079199a0cac2b6828f15b20d8c18c966486571bcc56986f1197a125c06087f30dda1bbc02982750dc621846668cc10ada54441e48f7c84cb1bb437787d92856273415081ef0de21f843e987df0dc609e413b8af712ba031c4a082ab15e20d5c11c826510b621b49a3832b15fa04e477b8a948e7b014c13a873d00f21bcc61b86f1199a15b43bf828f185a2b64247967a8eff15b43f986f30de21b8c5698cb30efe54441878741244a23e4af88cbe8e7b1bcc029827504f209dcb418ae900f2) (ReplayFast.packedGroup 6 0x45cc0028e9110323f9406d8fd50cba4cd42cb8e529033001474888191faa3f9406dc5ef0bd614042b880db11e3231446f48198cba3fcc1d183c30e02165c7298049078a14a47f684431f721b14aad935d011a139c26f84dc8b2f0f0c22284511f723fb43628529294e005c1e244dd8bde17ac24280b31ea637cc539859687870f0c26e8ff287870f0c8b98f8a89bb13747ab83c31f1604142f785eb103210347f28fa50ec619642ba88c191c6224a40cc3c32a8a3e2a330c661078119c6043808d264513761e18f8b0086137477c8ff289bb041426e88bd263e230c47183c31f1617bc2f586591f4a10347f2857109f2506a32cc5f10bde555226ec3c31f16010c08285f10bde17ac24284af0dfe52cc7f98659082e08cc35886b50ce2303c095944529ae51bc6e043c39fca04140028e910bde17ac28b8d2310fd041608296cb1f1504167f283ff1181036e2f685ef01be135a002c0051f16013408280db1f72137440c954d1fe619647f2967107d60fcc73083c31f4a394c29688f1010208c476b825901ae00cc0545671800a3e2caa68ff3020a036c7dc84dd117a17c42f584b12b5a035c729554d800a3e2c08280db1f72137445e94b38be217ac7f283ff0e0212ba26ec5f10bda17bc99088c5084a109c3138011010213747298fd50a5a527a06dc0051f1657dc06d531581da00b2799c5f10bda17bc2f58da51b0e367440a861707aa068c2a94ee5900e1852478c6752a8e1acc464c74926fd23068b98ff281b73fb408280051f1601341d185ed0bde19743628815078a0fac27c852d1faa171c26a80e50e223ccc0ef86471182548c06d48c18bda17bc21b8d9d07ba1d442a840db89f2036c7ea45c78be217b42f588c7119222fc47884af1dca171a06dc5ed0bde135c26a80e501b61c4415a8f328b2f4c5401641058b2e04147dc4597800a3e2c2218596820b230472980051f1604142068e60918300147c584510b2f57dc7f64105800a3e2c02683a30bde17ac242808d118206040b5865d1fea556c3628e612b1204142968ef70b2e53e436b87d1262a1544539802c918300147c5804d016522162f885eb110900160028ed70be217ac4608e53089e035cb65888583fa221425848c1ad96001476b86550be217ac46081fd0096220c45f84b105260a64aa048c1807e553238ec4b51182210a025c5f10bd659c2002c5f10bda17bc2f581d9009652cc72996792d963a347f9864d0e0212bc45e88bf263e4c844628883076a000c0028009084e3e947dc83a500c6023401680ed01d63f54799871d09b952cea5996cb87f23f92a59c035089e012c2f885eb01ae12c40f388bf0462220ca598ff2acf3012caa6c44d08823fb4aa68fb89ca319547285563900a4ec26a7c1c92cf100360208061001932de65b95631aae125c6a756c9871a1d2c3f256c78de650d2ac2c0972b095abe03696aeaa5354a430b56c5839e185ab5ec6a10d2e191a989c7490ee54bbe0d28480a26309d4989502fa2620964127902ea1774bbc10650a3a1460b7c16490baab370f94b57862d2b355ae6830906f07e2424ab12c0a32c4940ce80d82c920655abe34083e4ad5b2fbc1fb8edead5331d43988c72a9af1d442ab44e38752138c9f451378672535a851d0a3059644dab3ec6f3266659f413656a78c6e18bc359569fa8c20ac26b5d437285254b26b4cd6b0e6a1cc46b45697ad2e29bc3998a8ead2f1cd43988a6cad1f007c064820b266510ee074967f08755a3639287210fc95a2e3a687e50e4a1562b43c78b04955a0eac480e92cff0324993429d84b24d4c10f884310ba0a72b3ec0c9049559c60fe8885095d567eacf8675065601b4999565b8de6594685f9480ac9f19dc10556478262440a442c8c11109566eacd826cac8308ac9e4563f8f1e0d2ab19c7470e8a191a918d23124761424907561b8e960c8ca8f5619864624f2b09c5d50c2958263a48770ac071d241ea937703661202b00c6a72b5157ce1928234abe31d2cb0055e5897a1bc4403870eaaeb1a74aba55e38fa22c5aaecc4850e1d55d6352935eaad30f54a7755378f6a0622a8cc7ff0f161f943c69356aa07476491d82c9229d53860c4809b0499537e3a48556a6cb0e94031807526c9534633e87e4a99f08bc0f54b3990c22ce2491d41104e21bf449154c9900a18620a0c10702020e3c9f481bd0282510aa50d533005a4fa40308270a343084410e91a08047006c011807a9a6f16a426792da9663019c23d4af995f234dc14d828f19252be65988af89dd358f455e8ee918e12d265a4828f19592cc65988291158534de62b964f1a6d352e630964d1a95525ea4b8c5106ce31d2a4bc36306e2347aa43c55d14d9152e39f85650a9520960e280d9104a0e5aa42c639065551be03d805d00c61202033c3e700ce4c8a1dfc04d077d516e3668436a8a71f1ca27c7d10ee151160e78805265550d6354942590061c3aa00c04300f5303e33a84110d612d4e5a98c150b46303a33dc2690cf52d4e2db8b52a7e7482c1fe922c9efb5a3c7be921307da486a69ec64d1a7923562cf88d495bf1fcc56f53a38e9a5ab29c7c78d2ce112463a684909243073c49053478dd650d2996c78d2cfd4bb63aa965aa5cb1a04b234ef186ee53824a2c1a7128935ce2f6949697ef411481d83f120712fd69728bf71afa156c6b94197832e)) (q (ReplayFast.packedGroup 6 0x17ac6e485ef1bd61bc4b0187331bfd22f659f849f1b49229e23d847d0fb206cc2ac48a58bde17ac6f985ef0bd62cdc44bc4a51b3d224e3c6859a912311ec23e87d3295922162c985950fa652ea40cc14f2865204e4b6849f148d13762f885ef09b9068640081a08f2b3ed42208f848f232cbc2528ddc8ddf36846d1872f1b2106862e581a1271d19663c887950c8d171e37893228aeb2cdc2528df289bb36d46e2872f1b8d12d62f785eb1b3e35bc24f8b3689632cf43978b3a895f025421e442d8ce61d3432344259b1e1cbc6c643c387d65122023c5111efd000e025890f00061094a9c8005009613e42168529008e12c41e188df118a13542578e3c896313e40238e43095f103499a442d89f20e8c0258005090a010ca24840d096212d47218f990cb2224c4488813114e13547e384af29de53ac785842d1f5a556c04684e709be1c0426e44af890a12bc2218f1d1f5912be2f885ed095e361a25ac00509f2012ca24840d0962010c1d185f10bda12143ad83c311be4c7c2ba86590a5a38cc73882cb1e3e077c07b87290b8e12d426f955b1b0e110c7c745c79bb211ec240808d0b2f033c01644b58be217bc2f58dc51b82201430a4425921e000c1d1804b000a010ca2483c5081a13e421284b5096214a4023c57511be0f0c7cc80471f8d15d698f88c50cb213547ca44b19f3a12c47ec44b5809617c42f685ef0bd612142ce84510a6a12bc5218d871b3a369458092ef0c2d12be2f885ef0bd6139426f8a3f1b3e361430b8dd925dd10960258043078a13e4a24840d000a12149fc852d084a114479984af0b8e13547ca8fc70963196446083c2895f1b0c3628592884b3f647e583c311e213521afce850a323f620ecc5110a3e3a02023c6592aca1352001c90f06be001402584850006113c226844103b2011c3258425112e3eb2212c03b00723ad4a2f8e74808f192c2f483a70d8a556c9ae86db0dbe1bc43ff95db003600bc02380450b2e0934a8c8b91084a5544b468ec90c8e19f444244258bde17ac7e58e7b0b96173c2908dda83b317a471b8e051c921b1436d86df0ffe1ed43d48e2b084a076425787e50de6266c70f825100a512be39182c51c4110963ff8e050bd217bc2f586ef0fca19f43a884250902024421e94a70b96173c71e85091bb510962f885ef0bd610dc2e58dc083b30e9c32381d903be385c1608e2080071a1402580050be217bc2f584851032109400184b1095e1bfc36d96910d8a15d405b84b5013e4e145cb949b173515d62f685eb28324cb46d244b58c96305c72140038c96305c2f885ed117a22fc9908883076a00bc0018035084e3eb4aed8e42884b00143258c17009617c42f685eb0dbe1b7435c86c50dfe12bc45e9321084a3eb21afc90f14360d7c71680051ef61d6c2f885ef0bd61c0406b857509690d7e342804b090a2e4c1af86db0dbe1ffc05b93750be217b42f5935d265a3722216c5f10bda021435f842c86bf17c42f686b90d861b143638f711e0a021421688a510a622fc32c8f6d016e34247b8932d06bd34262f885ed0bde17ac6f583d51b910d7e2f885eb0dba1bfc25784431efe06147ad94f31a460f546448dd306be3422691c5ef0bd6343464c835f1bed2e4e24280b7039a5064acc4a1b921e348c50d95531c592e4636d86df0de21ffc3c687e50e9a562a50dc04b0bda17ac7298a1b1aea355c22280a508a23dc45c98f7f0d8a174c36f4a1b8bda2e4436186c51ee211146aa8a1b27092e4672984850dbe50649c28485283217b405284511722172c7bf4e538bda17ac6328c6d18de11142288f711efe1b142e586de9a4700147558d2305aa3cea691c2df026239b2607c6370db5243e02583eb07f60ffca248f7a8097197402548c39006582238ec8052c1115d646188e30ae9135e471890e878717bc2f595968097001402584d70786195c7c2865f1d56303c71685f10bd61c049a980d70e39303e60781851eb5303e32f82db1d5520662f885ef18f63194a468c7689af012c26b86571f09135e0258f7b00963dfc002865f1d560f0c32485ef0bd61d6c288856f11c6243c380821f0d29012e00284d710320f0c324865f00961134764803b1fb2225e2f785eb0a2a1d6c60783b6910b00ec7ce94ef0cb253ac44b957b1e19012e32483c3182e197c0258ec29033135c00283c30c922064442844f182e197c7614885903200141e18649110a348c284859709aa00e440988870762110432f8e591d6a38460c081049a4700141e184d71032221431786490cbe3af4aa88eb508823b0c60bc5ef0bd614543ad83b1181f305c2b748858cbe385a40cc4d7000a0f0c442804b0882192401d85970c5e303c05b818105be2062607c6490076165c3188e3d1c6e161c2b882df1c21012e380804a910b0f0c22780d71109206673a95511cf5135e00283c309ad15c629593ac89af192440c803b0b2e135c32b88191fbe07f444388e30bde17ac28a857089af113426b45978a12165a40cc6570cbe3b4226bc44f0882135a2cbc3b7277e135226bc62f0cae39347f48fb52aa23f3a26ac5ed0bde1c4c26a43c38cae0f0c1fd83f91fbd0f0e32b8f8507fe3dea082c03d2805036e046802c800b04141e180051d2217b42f780db1f1600e4227844d0882394c7f68fb90d8a55447ea80df0a16135c4098887076e1954aa98ed681b7) (q (ReplayFast.packedGroup 6 0x37e46d084a516750526242962b0035008e00d84ab009600142f885ef090a05240cc872f0046185499585cb034a371c0239322804700140cc872f003617bc40388010046368a023c1d9008d0666242801b095617c42f781991b6a172430a88071b862c8c2528d848333006c255804b090a06642e489450c2a52f4403953a8333006c24285ef1b2258ac403879082931d6400d84ab000a17bc24287cb0c2a172c2e486ef09ba1bc43c880238eb21cbc25884a51bf5006e00d8199004600140018149082210b2011c4850046001425581490332011c00d847b08fa1f6437881b326ee22920ccc1490046006c255804b0bde17ac24281b906be0e941ea83d907ae29cc6ed86590a6214dc270859d0b9e174407d8df71766066421885eb0bde29cc08141998bde17ac539819910324c8c68687d91bb21caca5a435f8372008c25585ef0bd612142a88ddb06be10c49f8435f890a006c01181490bd617bc2a885371b3e0d7cad7857486bf17bc2f58a7314ea033c08141b98292008c255804b0bd217bc2f5848507520d7c1e28a731bb6139c2728dd908f6120421885910b0e06940dc949d0a750d7e1d481490046006c2558003009617bc2f583d507ae29cc6ed84e50c8e10bc6cf84110f290526011801b0956012c2f785eb090a0e8c0a4835f079e0f541ec8a731bb6139c27283bb005a376421880cb26450f3e1d185ef0bd60f145398ddb09ce13941dd85291bb2224424084310b2d0f1627484df14ce0f7a1afc1490046006c0018005090a0fac2f885ef0bd6103420b94ef1fbe3e847e784d5118e214c47083cf0ef615bc3318ef50ebe507c1148f5082930d7c002804b0956008c0ec83a30036000c2428149086a102c23d847d0fb20f140d9937700461bc42f785eb112e37ca21acfdf0a323a2a0a4c4f902910f162f785eb12da2cdc1ea84e907bd0d7e002804b0956008c0ec8485086a4fe444241d989f20f1402681d906be161c21ac4350a3214347e344359d0213fc73d4149809a0f12090c1490059011e02385150a2213fc7bf85871eed011e7bd85090a363f1c2c38fd8804717c42f58a5b14b217bc6e0801b0956000c02580470242137c29b803f1b12008c2088f850f2a113c78e8e4c8243001402580030956006c02385f10bd636e421695fb024110b64cd8fde824317c42f58db90bde370408e80050bde17ac2f88dc129be1ccc6e840478be217ac52d8a590bde37042068043078a008e26f849129fe154c3e887510356048432384350b35006e02585f10bd6006c6b080232892011a011c5eb0be2006c6b08023009610b2011d5bd003712ac02580050bd217ac242801b075212d426f84e9004628c46b38dd907be15341ee86590c8e10bc99181b90fca2c3c3518d7b094a355a351c5e90bd61e2c4018d7f0e5e35f21efcdd908f6120421781b329ae191a011c01b095612d426f804b00460ef4023c0471ef60fb47cc404787e60fe47b64023803612ac25a84e909be0ea402580050bd60f74011842f0b0e0ef43238a4714ce0eb40238f7a804712d400d84ab09be012c1de8485265212d41ef83dd0036153425584eb0752012c2f58a1b10260fe4351932301962d1470585e90bd6008a409ca1b090a4ca425a83df07ba006c2a684ab09d60ea402585e90bd6383435193230196204c011c0230d66278c03a802c8047200c35487e500461962409c5eb16891a8e3e586f10d465a54119877488ef19d4aa3401b803612d2216c6752892286a00dc4ab090a154400d87d90fa611dca93855480370474242855107ba0e94255804b0bd615543e8874d09c24c8c217864700360f045188a1b090a15440258555095610bc1d285eb102610b2270c1ad08f2166a255c5f10bda17bc2f58485095613846f58dc90aa2342445e8d748aa3154c2a881b30fb21202270c4e1148617b42f78a3f166a35b424f8d9c89c312ac9bf84850f9258aa255c4e111be12ac51f8a438bde17b44038ded1b3a129459a4a3f8bde17b42f88afd1b7d138624288df095600142f885ed14860f542708db7147e1cd46e64a3f890a237c4b4c8012c552516400961289c317c4255848511be290c1ea85ed1b0e17c425584850096237c4b48a4307aa17b46968a3f164a06942708a550a9a0ea42528dcb100e4f1c141894527c2335251fc5f107aa17b4696861d147d290e2f885ed039e187499587c90f96155c0d984811a5a28fe592829b1b9525a64b4932b0f964f6431c86370be217b42f78dbf09ee0f5c013843d08f525a62f885ed0bde068c0d283db1b7e0f5c37c84808957237c2f68969100e12aa50dc003147d25a646f8a1b090a0ea402585ed0bd217bc99584ab034e2c0453e86f12d1a4c8c2408969093e36745218b0c92d317a4b4683a90bda17bc4b48b35161b15341ee93510fc92c062f885ed1abe345c58686f12646561414193df199d29f62f885ed1b0e127c59244ab895629f46bb44ab89562d0424e8b188957127c2558da6947f3f7c1fc8f84943712140d2932b100e17b450d8a3f14fb35542528b0c947f17b424e84ab1631286e2f68d771b4e127c5a0499b8a2a3e1246fc5eb0bda237c6ba85eb0bda22f246fc5eb0bda29f42f88dc90bde37ac1d4804b090a342446f8de1160211ec487c481012223c6362843c91bf17ac2f68485000a369446f8dfd094a2cfa46fc5f10bda) (ReplayFast.packedGroup 6 0x2cb40428624967b1044595911f236244843ad86672212163c20791ad0e022cf459f4b37806a2cda59fc0531926509464a4b3d8822103459a911f0c9a44841f583b11116207c44088cb04462c8c59e910b0262077c208840d166a103c8d68063074a426c29b803925c603dc59b8329200a4df406d8b2c8ccf0fac208840d166a163c595911f04462c8c20791b10cce014c52a83312216448459ec2cb126304c484d4667a23e19341d88883117e46b4380828b096e17f488e87b5126118963ad868b0c461894333842b277a1cda498c6dd2b1e44c440191210eb624c252ac6c714a92cde06b956c965710445954b2f810202a2595cb010422087c09890b105be46e22c7c411081a2cd420791ad07d6018c1d2844f089a11045978b2d0bf211e43628b2b0caa00ec10f821116020edc8da820520462204aa8803d011a4d5c46291af0af2163c072919b03be00b4077813303792cae208840f235a103459a8441165a1b145978479089a113c59582b7011a4d5c59e911f223a088c2c78b23007a2cdc0594b3d8822103c8d6840d166a110459686c516564d5c5978479089e0adc226821704322c8c8ca858f166e041259dc2c322852cde2fc817b29952cd659a9111043245b259ac21f04224692597d1ad089e11045968f1d1656087c1089022965b2cb410f821123512cb68c0821922292cae8d6844f200a2c9610c901c95f72bfc2b18afa95af0a5413e8ad6921b193448644ed8de60e94999826d03664dac363855509da191a591cb01221a08648a84b21818e1b7c58cc7ff0e1d2c365e28c53052a2afa580c21f234129ce8a8875b22a5299e5398a6694fb113492e4a73888211248414a67a56a113c83c4a598f921f643874a559f36091c0478270886710cc9914a43a5ca33ac9ef885527d528fe0e185a5085128c63638c0c9437071cb1649e3823659224cdc7552c1d25b63e387b12b7517ae2f5916e89bb13749f54945ac4a2af2470c1bd02660c0a46fc46f2d5d22f63509632914b56149ef84388b1b1634a2d42078416081c0329326912f4fbc48948918c5e564a442c2c905b60b7c85c486d90da0b1c16c91e090db437c16090c6902707dc138480b8e9658620b2c13906c205923cacffb04b242823c8d2cd046648a2395c72b1cfe1e4404d87951eca0b747f147958716069c0d783792a6e0dea395d4930e551e4639595531c811cae3958fe28f17195c38586d68e573b0439582c91e4d1cae7f1838b071a533416f8e7e8e3351e4a1846fb8bee51a2377c53b294e14da35ac22d10da09c2357c03f2629182e013801f056a0abc9718639266e0f9c1f4840f2651149e3058527119e23da2c2c5a1083e10a4a4485848d47128c68a46639cb6119476c46618c8618d436f46598cb240e481f84412079196632c920b088a482232cc44f1a8917ae0f090a323ca0b1c87545978c9a42f22bac4fd0a2a423a2b7c6370c5e1aba2a8c63b0c661aba274c6410c661b5a270c62d07cd137e1e492ac89bb4cdc67544d5871e201c37987e486431aa440183210ef112d63a58302896351d40c344ab8e32241a248c46f2bf502b60188157015910d661e8c530626320a217d4951d523e24735838b071a5334ab8442d807e502c0b7933e884b046c1c687e5060e0cfc70d43df9732366c2de8d94809f013c33043d987be0f647658d632b923fbc16b8f4c87bf0f647468eca87b310b4085864f101610941f583d907be1c047e043df87be10547c04425884a0f7c7308f8087b30f7c7c083d91c121a3c4858913263e212497e8001006e3a1c26895eb1f3e3f341e9853f1fb510b61ef8f812b5a10921efc655007610941ec85f50bf20f7c085880b1c124bf44238841111220347c383b50d1e1bfc7f593671f8211047d943df8be617e41ef840b8832130a1efc5f9084a17d41ef93671f650f7e2058fc10bf257ec7cf865500760f64220845d076a5504440820f263e0f4477980610cee08747a681311daa0f7c74344259c9600cc1ec842d101610d420c8fc1085e3e042278655084a0fac1db888b103e035c054956d01023c3caf38fb2886b10bc5d68f810be617e47e0840b196d10be2169173101510b6725842d1f0210bc16f8fee885f45cc028442d9c9600cc1ec865525fa211c44484252b4657047d944259fde14547ed440b8bf23f047a583ed021657ec7cf43df858e3caa1ecc3d9049e3c3a1eccfef05be0f6474382591c96022c44643d984ae3d9a1ebc3d7218e142486043d78a42142c8f9423b8cba54ea03fc07f07ae188430f81f583ea08ea1ebd2fd07ae20fc31188cb04750f5eac392fc87ab4b9406896ae879f16aca5743c58b561adca1488a287770e3c37d87e486bf4f1c38741d98cea0f820dcc03f021904860a6812081b700f406d4199828a072c0c44149a96e1e82025c22d0d69011e3d0944715b1008e0a78799068d006e3a49376800b073ca3f400380361214b1584850956006c01187c9008e000c40385f1000a36ec6c184a5164100162f88005003620144008003084a201c0a484a5009505266eb872f1ba9012e596872f1655011e2e494db0346185a001c04b0036201c400953b090a001402580030956008c3e5801b100a201c023952908f617241ea83dd077a1ab450d87951aa1011e27c804708f60f541ee83bd0d5a10b2011c01b0bde008c0a48805100e)))) (q (q (ReplayFast.packedGroup 6 0x1ec01f86c716fe092c9e9936f071e096c5cd90ad02ae2cec42a915110be0e440e58b5e96774da459d4bd980062ecc9e9936f173640725d9c03d27b52e6e001933d2ade56f4a618ceb16464f7c3638b9101a22dfc1258127071e2e6c5d4c331066e23825cdc21d043e55bc00195bd29864f4c5cd8ba902624da474c4ba985b648f25cdd5bd2986480c098936921ba0b1c8ef4b8197022e6c60e856b18212e6e2b6856718252e4e917918b059a499a5c8d411298656d25bfc01727b50b0e16182db10d90b0e16190af058a4272161c2c305ba45125aac04127b52d4e3d787a90fc92d266a485e69683458c10c910e967f11bcac446ed95462a44550856d0dd92cf65f1828317b12cde40393fe965751fcade4b258ada0c64b174b238cfa1d54aa34b198f563e0a580d199042246e2570d33f031129f63e4893c9487070c2d293ce880b15b43448404939b16842dd85b3175125b633e87492a8d250e39583fd085d207e580964b16451b0659a8b2d08921986330821116491986811821f2009182e22984491f6117ae1d6840084cb1bc413244eda14617aa001d5f5081e000c20884e390065814387447f8d821b0c3f2429d94fa4b842289060800701dc0014039851e2fb2001d5f5186a290c4b6847f0006103c206841107d60e949b780c70e1e1f9c3e487c70f9a1ffcab78f830cc2097ca619333298e4d6c9b584ed2d0602f40d681a5036603247cd937f09d619244a184e301ee04d42ee8347061206241a689cd0c1600e440f8bec8073071c1e58b53007259546a7829d25a127365568aa7139a2a9256bcab1112e2f4a555cbdd05062fc2521c03d08fe5854ab749cdaa2e2aaa25bc655096d25b637f95f48e7b530c97689cd07d209c433e944c8cf71bcc58c4667a20642ac16490c289bb0b54166927088ff33ac3338323026604c49b483a500c611fc0ed8077005a1a044f1937125ca558420784112bea031c387867b27c206b44b684dd016a12c226ed56125ca018c340937108fe278c1d281db00ee00b433381330cf633ac19180c70822103cafa870f0f8e1ffc098936926de1ddc1c0834509ba21fc5bf8ee301ae40c226ec40f081a11fc3bb92e52ac2018c340937113c60e940ed8077005a199c099867b27be13749f584eb19d60c8c06384112bea1c3c3ff8c3527c2138c2f087c726d20e041a2843902624dbc5f7873d0eb640bc4368c4f22c91cf6775835f0e7a471c63c467b84ce51cc7cd46678d02278c675840f0822199c52183030cf61f2438795f48ccf0e9403181db25ca11fc03b802d19d6103c07b82a9297e1372305cbc5051e2f9223fc68100c6278c97280c9004e4dc46759561081e199c993823f012e024c30582b508fe06f409988548ccf10443ec86668c171d3c064823f012e024c30588e093374e2432386c7264d24c636286ee912f0a2c1478bf090ff2c0c55882891599217e17c9662903f2d546059685183d1cf672792632486114c827471b8f5214ea333c7cb0ee2031a332d15f04b2414a312cacb2bf2329a2c7d4c30e7a163a01cd1852152445c8b491890a2e00e433595a5076d18164cd860381ee4cda2c7c0e904d9161e40294168867032c21944b7807650ec1db44ab8396050409a4461834a04d222fcd4b16925934b06435fa1b20d7c869851521bd0d7e28b851924990a9e2b4855b183507ce90684ff2429074e875851121cd05562ba908b0a124252072c44f006a0ed206ec8972acd000e20684110006574c8d88b350a2a037410c821123310376890821f2371000e107936f000502ae401835e814f179c2f185870a6d01f6a8085e680ab24ac2f14003841e103c20891b1235a163c59586250432000c332912f04c201f402a828b014e00f49a091952d8a17f457040a784da1bccafa407d8c4a2cac10c84112362085c59180030cca44bc130858f081a2cd41f5916300fa4f7c0988f1d215a2cb443f934f1da501f656b8cba80ab014c1368c268007189410c8b2b0b1e10442068b35081e46b48d883eb203a00d406b83b3110622fc00191950bfa12dc14b828d1575000e312821908222cac20791ad081a2cd42c7901d07d600d41d98881118a222c40f80ab22c6015489781dd0006005c01f80e480ab094c59b40038c4a08642088b2b081e46b42068b350b1e40741f5803507662204462888b103e02ac8b187b5110622fc06b821716460e6c00191b100c60e94333802d00fa02a4053828d04a612cc25b912f0c0618143638097011e2cb4230845f04ea015409890ac80ab595c8a1885f1d9a074c0aa80dd101201540f9819f054d09d6138933304ea5962153cecd2cae091c8a18329054e1c6c25546678c4a08642088b2b081e46b42068b350b1e40741f5803507662204462888b103e02ac8b180d7042e2c8c01381310cce02a459b8081225e2cb436394a70a6e31e2333c21904a644bc072cf9b06622fba055c0d7006a018c1d2825b01522cdc055807d010244bc0ae8157165a07743639195215a529c01f9585231e00b42bc80eb01ca450a312cb2b0822447c1118b230c4a443c89082dd126119960ee8063074a00f4045958300591896595866722120d341f58411081a2cd42c7911f0c9a0ec444188bf101a221c48488812642103c8d687011d2a000c8d891210eb61a2c3328b3d0516094c25984b7200a116c30185fd1e3a) (ReplayFast.packedGroup 6 0x17642e585d5097e260c0598a19142a283c050841f075a416a1adc59d13aa284c24680c106b6260c050882f02c90d6e3c1859d13aa284c24680c1128e2dfc2eb8a19142a107ca1b88eb11ce22bc45b893308d211ac3de83ae82cb02840b240c5976616744ae89d51426284424681c708ae288c3f6842911ee24541d483a7018a286440c89fb0f060d6c3d1445787520e9c0628a19103227ec1c285f5176616744ae81c713aa284c508848d143e03042f8838f0ffe3bdc3c685cf13061f9450a80a10272115c51087f32ca9115eb64874913d2285c2ad81152716182222ac4fd20ed0ebe33686e90dfe0e641d383a908aa1e7c1d683af0a121cbc396883d2566242c385868b257903165d9859d12ba071c4ea8a1314221234060841f018a26d422b40c5915622bc45888fb018a11aa5d9c95d1422287c014801d016a2754509848d074e2ecc50c85a1083e41ec4dac0a313692ece1d383a91032210ca62859313f6260c0d6878d27c2288c11b8db2943f287c4ae829313692e060509654834328444ae8029003a0e9ca0c81a1130602cc50c80a119f52dfe2e6884293ab1bf41d283a701a2120a4b6c3a3075224ea4a8c3a5074e1bc4241493ba5ae4a6428492dc92630e941d48eba91c30e8c1d484cf252a0eb452448c38752159c2b5855d1512232453a4897937e0a3c4b0485f8de211ea42ec18d074a2cdc42e952b1319217642e8985100e00a41d1801d074a0e9c0e7861b097a261c0598989075a0f2482c927d089649da42ec80719ed210e0a294c48f2b16fc2d38a848e7b25744da827913a916162c2895104ee25522c2c28f2d8106364c5818d028a29940a18a03035a04dc39e8a69142a25943fd81c90f0e1e5452884970b0a28f23cac3a5074e120c37e86f10ed327741438a6a8e7b259450a829b166e29aa377c5a11479100e068932487ab112451e437593e23acc531418da9160634537837506ce28521bac18d298a0dd453481cd29925a5c9804375831a29bca628a650b4649cc3f685a30f02554c3d1916112760b5443e88ed142906363198641031a1e3c3db87ff0db50636322802b056a072c0c5818d2aa604c415c434185b64502093c6a7118500be19194048007018c001933d2ade0e3cafa826511c20f5401788030fca1b3c1a094c32cfa0f943148374805f00bc001956f07aa25b4afa826511c22e441c7933d00c601ec00b803d007e010c0208127034a04cc0e781cb26665abc675834110aa1f943ff84031f360904198870d26461bbc5c086ed9916457a201c23717862f4c54e8bc1179e2d2c5ea856d09520db46d9915f06622efa1eac67d164656f414fcceb2985049e031800300f6005c4b6956f2bea0994470838f267a0a7c09386292d0d049e54e933d04ca2384031807b007e00f45c88bd5024e2f3c26a8b2b0d9e0dd631686de824f2f045e98bc311c215b4a898375035a0f540688bc7024e0c2439e91d486eb240443e88f510d604741c79333111e33ac1ba8bbf10be53d41818b4b0612246a1bac3550ed10a7e001933d2ade0e3cafa826511c2018c03d8017005e25b414f8403298603441a0947f0fca1ffc3768be317da15b41ba8f9a8ed31e0c5154375871e2e44447806300f6010408e826511c24cf4a7a833706ea457a376d5f500060994ab7838f267a100ca6183410fca1ffc5c880d128fe25b4470806300f6005c14f811d051e2ab455986c7049653d4376440380064cf4ab795f504ca018c1f296af0c5a18dc201402f800655bcafa8265267a018c01794c307ca18b431b867d080759f431486de807300e4556429f912e2ac2093c56d2cce1c0c1a68187169500be0018795024e0a7c01793da824f1e54001933d2bea33ac591956f068213545c8812704ca2ecc34083d512da54cc1e383a50c92193c32a86530d66100c12c906513364e8caac440397862f3c5e9856d0ed25884201479592da1e5441dcbc106322f4a3cac0032ade2e4467595f504ca23845bf8bb3074a095c7cd830910aa0784a3b8331007e0b4c3ca429fabea000c132956f071e4cf46758b2306821f943ff84d517220f544708b7f2d5e2ecc4b686ff04be018c41d813126d20a7c12c82570e1a4c8c7cd8127175201ec1c0804320a624c45c0429f826207845e18bcf17822f4c97e856d1086217414f84a91dd6584241dd5f500060994ab7838f267a33ac59183410fca1ffcb578bb312da23845c8870d10aa52fc1988bdd04ae20ea5eecbc117aa1dfc5e94ba9839653d21a0cceb1646099447086cf06812cee55e829518a125b6001956f2bea0994470838f267a018c59d86c712da200c3f28341298629545d483e4868309944708b91071e4cf41a048e1a6b60f54993434187aa33ac0938b7f04960cf41a088e09677000cab795f504ca4cf459d86370cfa1a04b3e8ba98c523e0a5cdcb5f052a2a4a59dc0032ade2e441c7933d2b7a530c06893df19d61b1c591812716fe092c5d480032ade56f45d994c326de2cec10f822317ba2e6c805813126d2305e7fb90090596407a5eed5bd2986451c098936917b3428489a82cb22c92e6e59d8223043e000c99e956f2b7a530c67593df0d8e03445bf824b26de0e3c031825b00f600fc16182ed10be427c0e5915302ae453c3ad8b709677000c9e9936f17b22e6c8b1806300064cf4ab795bd01a22e44a618ceb27be)) (q (ReplayFast.packedGroup 6 0xe9c1d480e314f6200445785d5148229c45318c19145a2bf44b38a530142107c22a905a81c7259c0718a77050e0a6c06289de81c70dcc52080a111d6294c1d183a5186e412c82484bf07de28b2054c93114220e9c05483d501c6298c2ea85c9148229ec5388373084e294c20f904d0142259a213c9d511d6277c4b3828714ed038e0a98a1d09f200ac1d1801d01c6109c08690d28a830e8c1d484db8aea417c27f906687ab28740548a111ace0a1440d844907aa10ae2e485d507460ea429b80fb0e7a291409d8a4f0f0216740e087ef1b9d0f560a9881b084e0f546b34427805600741d484f909b502a60a98931142200ac00e83a90152109c2158d67050a206c2248a3d09b7038c27e810d21ad10ae0a983a70752136c39e83530856280a26dc153074e0ea42ad873d06a610ac504442782a616741d383a914c629e453a88c3145a1cf42138353140a10ae40c85de884f1cf43fd83a3074a151c52980e3084e29c409d8a43090a125420d86a714ed109e0e183a7075220645028139279e122452040e387460ea42808517248902a6498859d074e0ea405480e314ea29c40e188190b9e281453d836191d252d2071c0a914220e941d4836101c60a14213853f20220b6c8394427a02e0b6c84740e3943a038a1d9d2830a7e49da0b1c3a5074e0ea48b8853f22f9038e2b081c309f216741d283a91ace020440d803508920ecc440888726422314484842b084e188431386bb0d7a038c928845d276e1cdc93540e3838617bc27c859d0a7e150426d8f5f01be038c0b1882b1206495c3f6873690370e8c1d283a910350d861d183a5074e0ea453f88190b9e28245248a8b06c2359c14284491037491429f923e815324c450880a914ea1cf41b28285101f25bc0508a4881532724498873d01521d86529854792ce275414189de815328444e4873d01520d94142854712c6028451d454793aa255405089d881530a0c1b280a9017a1fec0e1813b0b3a0e941d388e9279e121423e8962850b0e941d4904b0a7e4142054c5471ace15843fd8383038604ec2f68277050a20dc407882d11ea1d843c28a3f010200c422280a9103612ca2a3c3a50752150c2a392509aeb0a1c0b08485094624cc5254d6d86da1fec0e1813b279e23a607d8b868b0717b40cf8837120e23a42c149c9926228442ce8d6114ea292439e841f1ace191431986410c760da44e44d67874a0e9c1d4924f0a7e49626b0c13b07460ea40e18d610a6e1cf407d87fb06ca4f3c24b89609ac31cf4244813b0ff6070c1d183a90a6e03ec1b293ce9abf107c4794d518c3a13a26a5c1c10276058a6a4c3a7075220642e8837c9a8b060c5c34d2d874a0ea489f853f2271348e147896e9a2f093c12c902c9a2b06c43f24a1f82aa418250ccd150542286416382c92c8e287a50ccd091a2a453c8c982cb1431345668482bf0576464a10bc21d042e446a686c2890189285650a8d098c6600744114cfb82860d0a67bd25307e249ba66ad6a307da0fec9574ccf804a007403d4c2785361cf260fc93114812f7647592f2977f1954aee4a158052520450a4bb3821214ca370c4a3038e1b8250ac9bf0c6619041d183a7141e2854abf8a2a942b26fc50a82db13a30e8c1d389d125392a361d183a714cf299c9129285088a4182515c3a3074e2a52511cc3509d1283e9608a0f250a112c8304a21821a260a50fd1d9059248ea50ec3650e79285650a89be943304c48554a1780560074a2a4a15874e45fc1d1916b00521124a409018942700a400e957280ff00cc03f4a118c661904abf4a0f888e114c83c49fd87221cf24fdc70b0db50c863a5832093d3195497e49d1a12a112496149cf8dce1b944dcc9d913aa28ea4dac3a3074e0ea49428509257126b63e887c70ee9260e1d183a921f24a744bfd1030a164b624aec89d0bf62754261489d838e1fec4ae860f11f2249444e8079126625fc2c286f3286a19ec3428983051e27024c1c28f139e26e4ad593fd135925fe14789d092bb121424b84a3126628ea449c3a70752224a39ec0c50e79251e0e396548b0715042c14933874a0e9c42f48fb82122e1a475c3a5074e1bc425e847a915f172c22b48858c8a00ac1598ef090db221443648ab88321322417c3a7075227f440c8a2e8fef054c2f147839d6627b22a8c0790aa11cb63968a890fee2a32396c7f10fe62a1a374c3a714c22a145459517149d19b631986410dbd18264bf8eb3131911ae819909688af0e9c1d49594875f128c2468a5a86b7190436d41a18342170c2de8a688343262c2da8990818b03143798a1e818b2754509895d074e0ea450f8a11091a031450e81a113f6206450c841f0c1226d41d183a5074e41d4834905b097e283c1f790788343031450e895d13aa284c508848d143e0d6c1d78a23034212fc507845713062dfc50c841f0c1226d423546098052007405a446b87460e941d3906920b61c2c1f8907c88af12fc50788071422257401483a3003a054c05080b32ce6248450a43af86b6031450e895d13aa284c5088a1f005200741d38783166e260c05981bf014217141b0816520f620ac20f886b1456531450c435b818a28744ae89d51426284450f83a3074a0e9c1d483af14460d6c0df898316fe175c61a8a19142a283c20f83ad24ee0f2475d8a16875f2574508848d00520e8c00e83a70342) (q (ReplayFast.packedGroup 6 0x18742a8445586c2038c31986410b061b5c3da84548b07038c2b1855b06c202a4150859d07460e942c1841b090a12ec2f781c30c4e29b452f897301820284b2a88770fda107c54785cf1505189e1d283a308361214313873d0142070c3fd9655033a0d943514627a7ca01e44ab894d0e7a0c4466145ef81c60d841d183a50b06106c242855b0bde25944a585db00f225d44a689b10e7917be2f7807902ca25da30ec5db0d7917be071855b0e7a01e447d86268b07038c2b183610272191431986410c761a9c385893312e653dc2c180a31395160e1d283a9210214fc835454187fe49fa1d9c1c30fed0d8609c80e314921584512807912c2267c0b2c2950e7904e609c8c3502ca13a205fc0c1017e26e20b2c0e3027230d440088af0baa2bf41d9854106c225944b58963083e05922a0c5830a8229421b0c5d528120e8c1d480a106c21d844c5458381c621dc20f854114c90ece5258c2712c104e607180a9027228942ae83b30baa28f21d9c2a1144a15942ce83b30bae17244c38a4d148a293c9f2944513da12144b08115070e1e0409d81bf0bde28ec4ea88eb13b2292c37380bf0fd6160a2f7c1bf022a0e1c3c0813b0bde03041e48d73106a24e445d934708da27643de80c506da1e8a1d9ca250293157451e41398292038c09c89650aba257a0b2c163074e0ea42678515257d0526071813902921754274416387460e941d383a9076505260e7864107460e941d388eb100e4cac4af89630aba0f244b285d50b9225ac20f927707fa1e2c953413981c604e40a481650aba150c47584e9281217540b1454394a2175c4c44165930a289ca0488eb09d1052609c80e30c820e8c1d280a1029217540b2849f0a8614fc82c906b07fa1e2c838454387460e941d4906d07de417a0b2ca2713aa23ac4eb82871469052607180a1027205942ae8a5113aa23ac3b4413981c616741d383a9029220642e488af16fe058c050813902cb15045144139814206fc06085ef074a0ea42ae83c9140629bc8368e31027205942a1942682c726142ae898a8293123407181cf01520e8c1d4878506c215d420f81630c3a23145148149130923161d283a70aba0f244c58183058e43b230ec45b07460e941d384f906aa15941e4861d24ee4a8ca8a83fd0e164a9a2bac98f0bae15d23c2c48d07460e940508877083e28bc1e4878520b241ac1fe870b20e121de1d283a7075241a429f90768f0b1e1454040e39262038a3fbc4950dca24623c2c287053603144f0461d94da175c4ca43559452175c4c240e387460e9c1d480e314c60d5453a8785131a2dfc0e68a7114821e84475861d14a628b420f83ad250613fc94447a1a81213a23c2c0e314c6259c52080a10a811d8650b921e884f107ca09435581c6298c05482a10b3a15a42b38a79145a4f944f98355131a287439e83d58a8e294c03c89671346125c1888d4e86ab038c531856914f202a415093e513e60e9c1d4835510320a8c50243558bf60d5446285dc86ab298c1d183a90293060c90f40e381c60d343da835514f205241ea8d4513190f5653a8a7b0fd20e9c1d487f71032281452081390d46259a0a4ca7b0fd20d342ce85d70b9226345208a710f0204ec4b381bf01421cc40a4435581c61ed453d834d0b3a0d5453a85d70b9226345208a71084e04ec529841f11e623bc419952d12cd0d5605480e30f6a1cf40e48a7b069a0a841d183a91a9229c41aa82bf059614dca9a818310f62634418878486ab29c453d95cb27ca0c2c4f940e386aa29e40718a7b0baa0f543f98a7481c70d54071898d01520a845208a7907460e9c1b9873120624934224925e87ab038c4c685d514ea0f54520435581c62634054859d0e7a0d5453d85d50b9e29d45388d610ec10d56150835527ca27ca1aac7ef06da0e9c1d482a30616281448d881910f621dc5388831122a1e046a582cb0f41038e054859d118a175c2e88a7b14ea2904538873d074e0d9c2a38a530912107c6a782bb22b102a6508893101520d544c688fb118a23a40718a7a91d31cf45208a6311d227145bf8a71083e294c4ea8bdc91d30e8c1d383a911d127164628a7b0b3a0e9c1d48a750bba07242a38f1314a61df424493b6918b0e8c1d383a90bb64cb45318a4114e21cf4462854714a6107c474d25909fa4902462c73d06c627121aaca1101520d841aa88c511f6261a462ca490ab628f241bca8b0ab629ba1aaca1101520d841d383a9050a20dc46284f90ab61774545881906aa2822462c83714220a1446280e314dd231650880a9050a23ec2a8435586aa1cf241bca1101520d8414285510bb61af4461855b146620ae39e881b80f225bc14a89a48d7b29a42b08a290e7a1aee03c89650c4f0a544d0462194a227544ee828712c9154639e836312f50d862a883612812262c2ae81cf130a18744a58c2713250d862a88361132e29bc0e6855d1aa228e21b0c55106c2073c51e855d1aa228922baca650aba28ba2a8c5d70baa265c4c38361850a038e1b3873c815302a4071855f142228741428361147910ae2a8841a86c3038c5088285085602a40718a1106c2115650e82859ace0a14224881a86c3158c52440e3815224c450880e314ea15a43f98a63148229d40e181530b3a0e9c1d483d514f6178c40c836114090f564b385cf14e204ec2ce80a1094623a40b040e38746) (ReplayFast.packedGroup 6 0x154628490888a8f0e9c1d4953088ab028c37041498e7a011c50a8149051e25ca18ac689062a30c2215c63306b5109e326843f0cd2215a0a4c66d0292150c1b0c047142a348c39e435587d6132a0a4c427029212a424d896082931fcc0a4818d0cda0d841aa845508550d5613c83550a730a3c0624355808e27641aa89e0885705240c68539018a09e44be4149831a1fcc3368361008e25ac0a485db12960d544b041498cda0d844b580470292252c2d2965d0e79109e336842b0a8e2894023895f143623d44588361145e1e6c61680c5084e0a544ce442792be011c4ea80c512ba289c51a80c1084d151e3368047142a01e46848029074600741d380b50a8e283c3da8c8b1455151e4b0828b133d10ae0238029003a12142a3842b126602d45468961092e28ea2a3c95f094628922a1c801124114e6023866d063259ec4bd845587460ea408485db0a710f560e483190b010d862e7845686ab0dbc9b0434f86ce0c6447641a1874a0ea44f78eb314a506360238a1482c70e941d4873f0e821822071ca711d6627d2054ccd111ed011e498804707460ea4298801d01c600ac1b080470152558c5348163031a2a2a0b1c361008e02a4ab18a6901c62644015801d08ae29fc2d58162831b06840b140a9869e011c1d183a90a6206342af8361008e02a42f0434f81c600ac00e834f14da04341aa4361831a011c1d183a90ab6158c1b0853114d90d860c6855b01c6011c1d183a906c214c44c5436186c216941a7818d0ab6158451480791342038c322802b0c660074086931d08aa0f5415983230e9658044b2829914d5115602383a50752115429f90fb058e463222ad0ef058e45da1eac047074a0ea48f8853f23cd0d860e1818d0ab617ec02383a3074e0ea42988a651032115c2c98a03106e26b4191873d10c627c20c6c04707460ea40c6853114c50d3e1d4804716250636071898d008e0e9c1d4818d14ea073c30c873d29921f9c3e38801038229e42c98a7b14e20db42e1872f239a5a720c6c4f901c62634015801d0b6e058e086804707460ea41b040e3808e0e8c1d4884302c6038ca8d818d14e2298c53a859f069e0d8697390e70a024a521a7c0e302c6011ca8d818d0aa201e453a884314e2298c2cf834f13e6268c1868131008e0e8c1d4923309fa48421a7c07913460c8c3a5880b2c024f9c53b829701890636023951b02c6210c0a98645005618cc320836107aa29a40c6834f0ac24f94191874b14520ad4b0083770db10f5602383a30752156c2ae8a7f1466133c03c89a507aa0c8c40593e7018a0c5c987923287ab269402383a913ee0c341ea813124650f561d183a902624c3a1b0c0472a36072c42183a3075200bc1a7855b25ce29fc26790e30a264a521a7c0472a36058c0a98645005618cc00e8a69031a27c42b08a2900f226841a7837714060ad498e89c30546078c696434f82c6011ca8d8a690ac228a40a9818d069a210c532883709d20e8c1d286a70836259424281c72a09038e0b1834f01c50d561d183a9243d0d3e0b185ef0bc2011c42183a90152157c5448a8327662a3cb4b8d36815302a45344163808e05261d183a91765038e53c80470b06306453a8a2d01534ecc51140478292058c05480471466230c53483d5069d011e07181491262058c45a80470ab61584514873d06c20d54242893310b50d8630e8317064226721aac59d0e7a1fec0e48429120221f46a795350dee176c51c40e39262058c02380e30ac228d4613895e81c7052454380e30292058c54384cb029224c40b188b5064a28cc02380a900520074524849d06aa02cc3b483610e7910ae1d183a508550d561d283a9242e14fc9134163805202a400e80b307aa1cf435d873d029224c4023855b1035052622a8c35015211544758931008e00a400e8a130166054c5bf8575029228941aa8163144d052605485470a8605222a3c029003a151a0a4c9310292011a2a1c931008e157422a880711d602a404d8029003a02cc0a985d716fe505c2ba854312ca121439e841f01820f240e2882108d117862f08a370abe28a22f0c565290d151e2eb80b288ab02a4014801d0f4202ca0b1c3a70752133c20f81630a2e43ca1a7d66b0151011e39e80a9013616743b08a750ff60d3c2c18a7906320f544c680470ed6115453d43d583022e1a1a7c76114ea02a42ce86450056151c2f082b313e60f541a78365140a3bc44c645e18ffa0c8c3a587748a8f29d42ce864500560e9c1d48a7b06ce151c52983d513e64f9415a881914e21da44c685e10dce35b42478a2c8ed306040bd802e87ab151c52983d5061628b42478d4e8ec302a41d183a92cd606042eb921f14c5011e1b3873106321fd41d383a903821dac023813702761df42cd8a708dcf01e44d1829512cd07ce0f9851509fa48d235ec1cb030e189e0d581348c3b0c2c4f545ef8ab6158c536458394c615a453c455194c6230c51644558276173c5384361861627da142c6a904b902a668480a8827324c453a40e3934a0a5c39e40a981c602a409c882a81c718cc32086df015204e451988c314d2038c1b087b50bb60a1450e89908153038c1b081390a7a02a42ad856108aa22d451485510b061ed437b82848b070a849f289eb0bc615e4151882e8aa318cc32085db0dbd1156071855b06c204e431986410b061b5c3da828508aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec22a85df04924e5a22ac933097628cc1d28029074600741d488e114ea3acc44289910166203cb39427b86ea160c0a483a30bba22cc545410f81520dd40a4804701c617744b640e3808e27540a480290c820e8c00e83a701c6092405a93970bbe283a071c0b912a202f405f827b12b102a61ba80bf0b060524023810f0fe6181c47b88ad01c6280452b80a90bbe17741bb873313820e8c22a845904b6493222ac029003a0ea4224893114a6133c05a908e8153160c3f98375008e0e8c22a8a610e5e1e04054929e88ab02fc50080b906ea160c0a4802b074600741d4878f0ffe1edc3998377021a3132071c41f0b060dd4071847d0e7909ee02384551429043e53f841f14b502e613d83a9074e02fc5058819029202e449892aa817309ec2f0827b09722a1c39680b906ea0ea41d380bf1416206454085a70b06011c39f873309d21214303950b11f20c2446b88d103961524292810f1f2d13a62c1837507521ccc1d192970b060dd439983a707524afc22092c8897302e425c941909d112e61d483a7017e09ec5058819029224c4955855114ba0dd402383a3097228d41d692928aa309ec1d483a7017e282c40c8a8106ea011c20f89b5258503161d483a7008e4ae205cc029003a02e413d8993008e164c13d83a9074e02fc50588191502031452e841f008e41e2062c27b018a2a1c1d483a7017e282c40c899306ea052401483a3003a02cc4b884e9014220044988afd255628d41d6905e8a73011c1d183a7141d031613d83a9074e02fc50588191502264c09d83750b4e160c0a4804700520e8c00e85fb0fe64f042ef88f5116203144f2946714ba02cc4b885390142418c2858d74818b011cb2e80c486a70e8c1d48550834306842df8353132d17b691190428a730e8c1d383a925764a54224908c89bf160c1a68bd084f7011c13d8a1488fb0c6439d442b8fa21eda13dc29104f60a4c0628954879f16cc2d38a7e86eb05244e18375029203144ee896504f2270a1d7d46b27564f8a1c2c0470f3e24e447e93e30e7902a62dc8441015221621b0c04712da179c02389d10302260a1a9c59d10861e520d0c1a10b8a170453741a1949e170c51e4163942228aa05fc66d017e0ea477b81630292262c00e8047005628820b1c0bf08ae16744578583008e058c0d08a490fe6070c9e088f7105a4dea0d0c0bf112606b445783a5074e0684242847d04730ebc4b7848912c5068605f801d07523bdc0a4802b0e7a04340b18029017e00741d48ef7016622bc2c18319198659144b74163817e224c09b88af0b0605245348a3d12ca1fcc1ac86a2817f068411c816306a60f3c1b0813d0f0e17b41c2858302920e941d48a3d12c216ac0df80bf085612fc525853910e6067c451810f0aa62902215ca3d008e0e941d48a251262290426784de879f0d4c0d08a3b13aa23ac4ec8a4b050e25821a9c42b06c208e40b181a1005200740a980b3097e23ac0a483a307521cf41a983cf126218244b18a2714a602841d684cf20bd18262d78047286e23bc419871714290f3e2d7813d14a235ac4b24375851e25921b0c73d03425024304426387460e9c1d49287252a107c2678a5282c7068440086150342506411c85830b3a0f3c0b1898706c2276439e835304c6307a1b0c8970189058e1ba859d04721e1c2f683850b0605241d283a70752058c4ea80c50fea0d8452e8931083e50dc53b92ab10e61cfc95292b308c6241a1b0c163018a0e3c1e7859d0342506411c85f30de61ed45a983610c13252c147897a86c30ca401486410496160c06286450c7607041a9893106c21d5c43d8ad906120c74a558999051e25320b1c3750b3a0684a0c823902c627944be88eb13b650dc47788330e7a1c5c4d5416386ea16740d0941904720e142c186091326058c47589890dd61f143fa873c8c130f3c2ce81a10472160c39e8353260623ac498826314a65a842438c351459098e3fa813d0f0e17b41c2873f114623bc4398871120e098c19743cf86ea16740d09419047205245358a3d131623ac528943711de20cc1e789dd2d4212344b243cf818a1c5c4e143758b3a08e42c18149074a0e9c3f883cf06ea182437186e508f629421bac58302920e941d483748c1328f41c287c50c410f3e2c187f10b3a0684a0c82390f0e17b41c283a5074e0ea41e7898702c6182448387c510e6262445188a7131918261d283a70dc61b9423d8988879f0f3c39e4551a0ba154484045398fe20e941d489cf120e1cfc3a0878314810f3e2c186ff0b3a08e409e878703820d4c3da836110de21ec1978ad9046e0a6c14b930306120c4c4a694ab12ad0d861a9878707460ea4418887327ae0f3c07d850d277508e6215814914ca06841948583005219041d1801d138e092c29c84bf12d602d45178a4501460eb4813823906c114e64e388eb14ae0e941d39419131e2914b3580a50e664e620d0c047034228544b5827906c314e44f041a186c21cf40a485ef008e4f8c47a88e70c1250dc0d089d50b0918260a485ef0b06011c1d283a9147a23545208eb313da0c4c9a48351137d17be2cf86ee8343160c0a4804714a223540d0831326920d444e043758e7e1d041ba45e1926229da071c3a507521cfc3a080e28b27029450a458392e6063413c853913cd15d61d383a90b36541c2c9436b8fda0dac9f193ab29a5) (ReplayFast.packedGroup 6 0x394222aceed196d03162b080c482c7051c0b14433807627a21e7c7fb19b10ea63798812874f19542cb43a58be613521d1c745162d0e6637a8432872b004c12f81cd27d10e4e18c8bda870b17048db43758d522dd21b0c1cd06ea07341b089b286eb09dc13c895a86c30a0c4a7435b900e58aa1a9c80710a10b860a281cb29a909ee08e94de84c715a448b4239881e155a0e6c1cd03b607749ad86350c861b6a0e6c9a913a60a3c4a941a1a01a094c892419b849e096481241938f1a1eda0c6c1cd0bae06220b2c7a70f721e920b1c2a9069505863f995fc82932ac45548563155904e633b822d2751015e9e58056826f12b42508abe822743e4497921f12fd044668784a915e9043e00987930f2e5af2071c51509fe4a5205cc5110a1e13ec94b40ad838616ec2518b80808f166c2ca878d0bcd00ae00981b30196033c357813480530d9c1b28bae804b30445a88be90e063052009c63300261bfc1ad401d89da2b9c5f740138172191401582b30026011c50c801d015a0c948ec401d803a009405c863b0416038c0148cce81c725c40b2801c8053011c0098d090d4e46c200ec94d008e00a41d1801d074e285468480b5133e283c0518a112032095c82940c58dd630a205fc8032abd02e6009874b004a007419180b92c020c8403d40b9808e02e451a807905c2285205cc01310160c8c1d280ad008e18cc1d1863b07d62b6c11686b0815b1cf400e8025015a0fac03d801313fa011c014801d0172063414780b512c2073c0b194c8817316144ea8395072602b41f58013075202fc97a80b9184e297446495f1018902e64ea80ad07d64bd400980470752258c4b78971119257c4b3a89670172255a05fc58513aa02b41f580bf0025031602389f9150e1c6453b40b9a92250c2056c0ad00f202e205fc4c32d8d02e64af8047142a0a3c39e40ad804a007403d80ad00261a9c184825c815b011c50a8193015a011c68493e7042d02b60238d0d142902a640186a90ee502763e987b6802704dc1f5810f015202fc2c18149008e00a41cc83a3003a0e9c1d489ff147a252452480e3103217bc4988a4101721cfc4b081c7124e23e446b88d1018a15244c385df0166066c0888113252a423401a809f013a004c40484df103a220493483b5015a194429240c5815202fc4ff80c506ee160c39f8149021e292407185ef0fe628f402383a911a22494399926b0ece0b3c2924137826e02a44b086330c821b6c08780c5015202fc014864113fe4e5c39e824913aa130c52480c50f3602a40238295113a267a09bc0a9130e043c05480bf02920e941d383a913fe28f407188190b56177c09b811d0ab21f24071813b018a02a405f89ff0f1e043c5248149147a137c3db4137808e0ea405c92d6821f24c408780b98152052405c8a3c821f031405480bf005200744ff810f130e02d4731410f815225840238029003a0ea40a980b3142a027c84540e3815202fc1d383a913fe206452240b981724c22062c0a9029228f405c80a90b06293c522872f018a133c60f40c5808e0ea496c40b9815202fc1d383a9103227fa054c0bf074e0ea405c80a9090a24cc07180c50af220645008487186a20ba062c375017202a40a480c50342038c0878807090a505c2f2410f890a00a41d1801d074e4e0c09b944b088202cc83140e382920dd406281a1017202a42428933017e160c1d183a70752038c40c85dd0dd204dc3978441253d031605c80a9090a24cc062823881c728242448a00818b02a41ba83a707520314071844f021e41dc284907e821f02a424294192cd5038e1d383a3018a011c94240c58152121445780c5017224cc1ba83a3074a0ea4220844504f6416482f845d021e295a062c0c50152121401483a3003a0e9c9c180e3283202cc83d844120c5038e22b80a9018a02e4242893306ea038c2448a570272110449882628273115c05c80a9090a24cc071848914ae03141ba83a707524aec087c4cf1262294a071c0b901521214499845706ea29fc52d8547027103161ba859d0b66169c087845714fd02a61ba8149018a038c06280a906ea02fc2c18149074e0ea40b081370bba20642ba8a09141a1df43f9872f0709058605483750b060e8c1d381610e664a220b0c04706ea02a409b8a15074e0ea40b092bf0a4243cc50990770f6a096c92c4161874e142428590f5142641fc3da825b24bd04de1d183a707524a1c95d8509258903160548047074e4ad402383a3074e031494280b9097e0dd41d680bf105e133c4988a2c815302a409b88af0cd904de33680bf017202a41ba804707460e9409b85d904f6058420f898f138e02941a984bf0e165ae4417427b8bb259aa0b0c0b911d617644c48375008e0e8c1d289c1014a0d4c25f870b2d72289a09bc029003a02e459b80b30a71043e05c8375017e05242ce85a70b82068442e8457140e0ddc4c740a986ea052405480e38b3a0f3c22b81a081530dd405f8583074e0ea4054881914121fcc0718ef71126260409b810f089203f40b0410f875202fc77b85830fe6011c30388f7115a0ea41d38819130226bc052845881c7160c05f83a9074e02a440c8375029228343978360815302e41ba80bf0b0605241d180a9126612ec0878a7f105e038c1d685dd11662a12087c0b9015224cc25d89d506ea02fc0a480290c82043c5048a33075a)) (q (ReplayFast.packedGroup 6 0x2e0c1b18383079a030c2ce823d073a02fc5d1873f0fe6158c2fa8b9d0bd217e44768875120656fc2be8fae817f1f543ed88112a4202fc1a68309170616c45c543938412030c3ed85f502a613442d28423047a31f46928369072636a4a9080bf061235542d8c5612cc90e4e2b1873f0bea31f43ef87cd06320e4cb3d86852bb10a46ae481348413030c2fa82090b620a422d4c09f163516861648ea2873f030c2f985f50b7236946d885a91b290826104839e898317d475f8ead1e723ada104c2090212030c14885a118f213046cb45a1818617d42cf85a0852317cc6d68d270be60a4463f45b98b7216d42cf8daa8b73366c2d18d92873f030c5b185b917410826061859d035206c41cf818904122d8c5d080c30b730a445c142098bea030c10485b18b4a16866d38c7d05223492104c59d036206a41cf81890412030c2f985f50bf236945cf81592b7e38e472a857b1c7e57841658e22873b030c2f985f5073a36c46d285b1173d0e762688ba50b462e72104c2e50b3a06c40d4839f031208f406185f30bea17e42d0839d041116861cf8e1305ca030c2f98c7f0cae1b6c3638fd089a316942de8daa89830a44690439f8bea17e49b380c30bee554c20495cd073e527c232849508ce3eec16f8eb6892b3f5c16f8ebe88cf15ec2838d9288cb17d473b8e7d1e7239ba204c3e91d26396c1648e6487d3119479a82c71db10e7e2ce8534873b12545d085a51b4d0ca606185f50da20a9615285b718890a965ce859f173109e631f86310db508f606185f30bea17e46c38d890b4a2e5a104c8ab1cf1030e2f985f90186570411e820904f23dcc22688ab1f5109e68b9823c8413030c2f985f90886112c22382790982082213cc447088608f48b984191ee908f6ae080c3047a110c22382791fd63dd213cd5c1047a110c0618279054a13447c942a58be617e41524279ab8208f406185f30bf209e4152c415098109e6221810b0f9a1f6c7df8fc50ee21d6c13c8fbd2bd6578417282cb1e4509e62fb85f50af637ba11ec0c3047a3dcc2268feb1f5108f606185f30bf208f42608fa91cc2114471c423d818606ec2f9823d0c6e18bc31f8643082a3ea47d785fd0bde2d1211ec0c303a3197436d40c3847a1f7c3e6870f03a217e42fa80c3086e09e4af48f7284f307442fc85f5018610dc11e85f308a638e4261810b0c9a17e42fa84371c121bfc1f595531d6e087c01d868f1222244c4448849076e183428d8466847b07442fc85f5018610dc8b98f73089a1c2c7d4420984123dd20e8c1d1088e112c22185f30bf208242618f74841317cc2fc8e61098638ea0e8c2090e16112c0e895e91c5d0746104870b021638241f58447073e1bfcaa98415007a3ab4aea81d10c9e087c783868f0d7e0214127890b101a18ac4658711047a0ca41529583056a3c6a104c44708861f7c3e682091ee9030e3ef87cd018609e4221844b088e3dd471d82091cc109e636280c31f52114471c844d1ee639843ef87cd0413105c38740c38d8e1b1431b863f0c8615440dd85f30e164f840618f09041210241f48f9104f20e74a47817f1d6e3d8c7dd824f0f3a32aa13cc5f50b72168466d8ca504f22d0a1f4c5f70bf20fa4213c0152b010e7638582e50c6e190c31f85510d8a030c3638f090412042c31786b90bee17d4ac184f71f56141c1ce95931ee50e761ce81d5084e1c4c7dd44098c6e190c31f85510d8a1c2c06186c71e1202dc104c59d0be606a40d885f51c72014412980fb02b206245db8b6c81871c2c08586370c8618fc2a8859d0be606a40d887db0bea17e422580c31c5e130c2048e351c8a082471f95eb1caa02fc0c4875b15a108262f985f70bea0822061c891018508262bd853f1be216e46f540c3975a00f422386c71e0e07540dd93e10e1618fc37f85f70bea0facac180b509ee007c7bc8f8d073e042c70486370d72192c389883d1072242c466868f0186083c10f82191ac6082488846d18be617d43688bab173e169c5da46d18be617d47f083851b2913d627a87890f6d086e1c585f310021e3c30342138426086a35dc5830bc11abe0388077026604aca39802c8d4b024c09994ca8d3b16e46a746958196033c081469385be42da33cc7490ee9189e0e5940f0212189a1eac73107a919b61f790708ca306bc0d394e08c8f01ac77746458d4a1a7426f44e589ca14c2320c5b3031118ee04b86d1049118ce067802c8c43071c698461f851e2a8a170c5d105c1012602480b48c3b14ac9d046158cee08b420c86b08c131a5430f86928c0f19e4a6840ab863224b4a9a4013802602aa255c013095517be009899a8bc3004ca6345d9802622f206dc01301b5048600981208963004c25845bf802652822d9c01328e916b600995748b2f004cb194141802605022cac0131a7d164e0098dd88b0b004ca2141038026040a2c1c013271115e60098dbc8aeb004ca4e455980264e6a2a8c01327d9152600993c68a8f004c49b453980262472285c01326e51426009935e89f7004c98c44e980264c5a016c0130059137e009864682cb0db448d944702c9135626a824f2055135689582532029133e07488a5251e59fa25cc7250b1213da1bed33106f9086e1028ecf04363a82243c7d30e1d11f60d78d14875f1fbc1d740e38a22038a22cc5ad1abd0c563a0831485870d3416144578076) (ReplayFast.packedGroup 6 0xecb11950e821745cc17240bf836e04c40058e830bf2067c172853f2bf639ca005c23d0bf203ec24a8329001657ec8b98537017e14fc7d382df1d6102fe11e84950a0217cc2fb85f91b6a376c0078d6508323024137400f8bee17cc6ed85f91b6a06a41a6800f017e123c6a78d3480170ca407d823d0016552c3e687db0ee2042c2f985f70a6e082403c8bf480170fa43e687db0ee2057c0dd87df04e2002c19480fb047a17cc2fb813d032e14dc20a870f05010ca67f382df1d8909be7e282df1d71057e0d481b70fc606ec76d400b87d206a40db87e30376083c0af800b00c209ba104c3eb07fa08220d4c1d503523b647b582d9054e3a4a0d4c32903aa3a9c16f81a88653075416d82dd054e396a115c22b0cee55e2153c131036d08f605f83d9099a3c940cf41d5ab9206de0078f59036e3cdc16d82dd054d06de00780bf07b23d640db8e8d001e17d42fb823d1e2a57347a38f590e260e842fc810b1c12192c194832f06ea3a8c6b181ed0a1a389c1c98f0103aa56fc7a195ed0d7e3cf441e88812b450e4e198837a86eb0cbc0078f590bea02fc1ec85f305be1804733432f817e1ed41ec410d81d6060c08643298cbe003c7ac80bf07b206de75182df1cce060c0db42a79d463a346b1423d847a55dc11e80fb05425724204423d854208f42048e8d05c908f6007823d054e04c47468ea2854f0b240078de8847b003ca4781310b423d620dbc0bf07b217cc2fa84d2835339a400781311e6d04f62f985f7027a015c028c2a71839003e0078e8d061206dc007948f0351003e11e8309001e0c5c18d87db0f9a02fc1ec877506ea3c9410781b70bee2f7c6a0830503de087475f853f1bc5003e11e80bf07b20cbc76c82d11d4e060c0288de31e4a3afc19480eb06121f342fb87db06ea1dd429f875f0372306c2978ead07de003a197c23d065203ac05f83d91e4a014418485f705aa0b347eb8efb0cb63dac0c183750a7e06e427c852f1f1a195401d83ef076e221c47185730afe0c64085822d17d50ca6194832f1e6901460288309036e06a60d48134847b08f476c82d71cb508f616982d51d2501461ba83090fb606dc0f78305065202fc1ec8f2500a208f475f8ed91d3e13fc168875f01d63a9c0c18393007e3ab4086c52f02190e4e2fc95fb1d620fbc0d888c1270d08f605f83d905aa0b3479a8f6b01d653340c183311e22093c0dc80bf07b213e42978f8d096e0fac1f7823d1f4d014618487db036e07bc1828329017e0f6479280fb021601443b1839d05aa39547eb8f35030203ac97482b309f234ac31c8f8d18060ff4ac883931f4d0e76085876301f6014405f83d91e4a0c243ed81b703de0c1475f8ed91c323a7c27f818101d64ba41598d2b0c723ab460183fd2b223ac41c9c4d7270d0dd67f382d51d890cbe16a8e9e86530afc15d8ed8847b17dc2fc81d884133d742fb85f92b6a3dba0ebc1d71af106c629f877a833f17d42fb84092b9a125473e41958eb254920afc219021504f62f985f700ae304a091c5651bb5030e0e485630e7e02aa05fc5f50b3a17dc05f839d073e030c09195cd021214d2091c1090811030e0d481b12aa6524c0c440bf8be6030c05f82090246349c18485f30fb60c5c18c8c07015236ba091c5f3018602fc2fa8da50faa1f342ce87b7027a0d3463f82090376067c0ca812306ee349c68383290f0e21d44359421065e334c11b93e08247030c2f980bf0bee367c0cf811519ea17d46d287d50f9a16743db813d04121b5436985f92b7e291c63f8b9f0246301c0f481e31d6e3a8c2bd83231d7e349c6d795e10fea0fa411e815e824706ec0db87db07520c7cad3812303fe0de418192fb09bd067e2f980c3017e17d46d287d50f9a16743db819f027b04ec09e8b9f06ee341a0cfc0bf0be6030c69380bf0be6030c3ea87cd0b3a1edc1a68209033e071458d419f870617cc2fc8d8918fe17a4194887b033e030458d43298be61f6c56c8daf05120dd4603423d8be616a205fc59d03620ca405f85a5017e0e4c0618b63169e0a245c140bf88460e4c10480bf09a218aa05fc0c30b3a1f7c0dd85f30bea08f41ce83cd173a2e0c05f86eb0a8a2ddc2b183a904e22de40f7831305d2219c47e88db079e118ca16432984120ca4268862b0bea030c194859d08ce119427884c12ba2578433144f1835206c499793b5291e0622232c3290b3a190a211c59d0846183432185f5018618340d8859d084616e43708467035213c4997846503125744260d5c10981119e233859f18fa078c602446798f2078c60044658b3a1f543e685f50bf24d9caae85f70bea102423395cd08c9119e06185f70bea1024ae6846689e31b842fa80c30c1a06c42ce84230b7217dc0d485f90da206241729367276a560c278846789820b7c24a84671f751b8621184d10c560822368c7d50f9a03ec028955d1c5d190e0d481b1293e3fd40c4460d88461344104860d0c5701e43ef87cd0be617e422a84c328463d12306c4230b3a06c42d2d40f0b4a16c601e958100f516962ce810904121f7c3e6853b22e61054387457d803e01ea268c3090412030c3ed84d10afa167c6908319062e36640548c008afb0c243ed85f51a4a0c6418b8da901523012268c309036e06a4a36442387260824061859d047a0e741e680bf1746108c18c8b8288470e4c061820916c6))) (q (q (ReplayFast.packedGroup 6 0x4e2269c7090cae1b1c33b84df054e04e411693e50d65066e12b825920aa01cc33286f3071e0d840cd87ff0cf6134c0fd8551054e40c2269c6650daa096412b861f2b26134a0cdc25704b241540cd825704b2187c114903705aa415a3c0c65d0dbd187e10f825904ae01840019401209641241f883a98c3e2f8a0cdc25704b24154022807304ce199436387830f020ea40cd86de8f070114363825904ae1e0c36f478184ae096482a80730cca1bcc387880704ae0964827821f008a01cc00194ef079603a43778c0a8db31b641c782690cee1e022fbc5f724cd1e0e32e84d3a0ae134c8244665808a520c33247818d5a1df62cb81bc8ef700f43bb877989d21092332c0450d8e487402286c704b2095c3bc825704b241543b48664833718c482b819b206119961428ee889a700ec1f5825904ae103c332904b0eb61454269828c8ef30744824419b85be2f847fd4045849e095c03993df03363c748e287791cc247043bd86f326b642fcb5791c3008a552438589b707da1174584828f1a21011637f8e61238200ec32a821f07e23bf44888889016a543c022835e8ef7095c127819b0ef239848e0807327be13144db877b2a923ba41f695fb23851dee1fd8ee88ef3095c0cd80732cb61da23b5c07900051da603c95f486930d841a447678cae56340d04703aade1aacb3440138c5a18dc31c801316411b8e8ac845d22ad094632695b883430684128825b200d01ce37a86e300e61c0c04d8e61056e1d86a40813302560222381c6e300e61d84128825b200e385438147618dc601cc752900d04a61c0c892473d826604ac0cf472d87fe1bb238cc44112191bae32695a501c91b8e37586e300e51bae38c86f5049e095ca7586eb23951c9616f90568e33095c12c86f5033653a400b95432092415414282768e2f0b947c14703a9d21bde04784668deb01e4ab746e3846655ba35fc3fd0dd9191e38286ae8af3195cac6428587fa1992039c073290659a435f85792ade01cc32394e90d8e024c1238285018e269c35786e322c515e603994830d7e01cc12c96692ade191ca7486c70126091c14280c7134e1abc2bc90548ddf4134825845d209d1ba616b91648dc71d8c37645798ec61992039c0730dd21afc8928253201a15e473091552cd209dc382870b22b61b8c1f691568af31ba435f956f22c608d4030857880e755bc37786e90d7e55bc8b1823500e615e6b3486bf0dd23a94ab78647064215e48af46e98dea1ba435f824f033639848e0966904ee1c1438589b70dc60fb48e146f58dd255bc377c6ab198d1bae127819b1cc2470413b83fd239109de54f828f04ee2b52374d56f2cd2093c35f823500c2472c78186470642093c8e485798ec6269a1a4c57906911b8660786ac8d7f094412b86bf1d3655bc66386e10d5208d403083218d52200c9c083210dcf082410646e1aade331c12d825104ae1afc80386470722031c370870b0d5644ac7309127153e0fb489486e3807a57ec33880b48dc3191c1c88edd04a2095c35f912f0ec644b2368c08901691afeab78cc7050a55bc66386c7048e53a404994eb04b6191c1c88257018e3b74357901d0eba407a357c3610d36195c38486a5847a137a323c64704ae094412d912329d6402a332cc8b0cc9198e2d9819e8cb703ac0164647a28e093c12c91bd29d640da058c3610162190e274934a8c0f0c3c67345f3a8e2167a2f4c607197a12a4a7285f3062617a2315cb2915ba159459c462985a60b5c8c5460d8fae16620b4c25901ae00cc0b48033165d025604a809106e9181e5ff8cbd061633c2300d14f0422467a2fcd185259e0b248f6427d95aa2bcc13e8aa28bef0b7c86a45f5854e0aca2f9caeb092e33ba2f4ccff15e516e62548c248b530e2c08781a88b4b4b8ca0695cc8b43199c16f82c723e9167ea718c7318d6158c637459b8296051e0a3802c8a9f1dd43a282b28a1b3b7c1f98ee2865b0cb424984a9181505ae2a7949881670114094812d01121434059816b00bd15fe93c96a28af70e3408d819e829b009c0a693390b3515d619288050e96202c11687788a8b21b45ec452f847e052ca2893268a1b0d8404480450b0a02ca285c801287114062f883870aca045440b942e89e3073c26bc11d026901a60348065033d0a363268669271a0a3434544d3a946543a268c4d109a643f428d90e289a7140c28290ea89a33d5488244c18cee04e4384857909be1d3c0d444ab8126067a005c00b0c8d125600586ae88ff002c303446780161a92232c00b2d3d118e0058ae0885b002c23f442580162ea2211c00b16a5102600584aa8777002c1dd43e9801610921ecc00b085903d600580f4879b002cb45414180160502044c00b01110e86005968c873f002c85d439d80164fea1c9c00b2d910dd6005933e865f002c72e432980164bda172c00b0c510a9e00594608503002ca7a426f801615d211ec00b28c5017e005805e8413002c9d241d5801624d20dec00b0a1506ee005933a836f002c86640e78016039a0d4c00b0fc9067e00581bc80a30144609419783963ca409a415f8016191c1f2413d80c208b4a0e410b86da353a05fd4f71b1a2c7c24b8dae801f15846ef400b83aa06dc005800f02623a0a007c0bf001608f40db85f9054e10240cf8e931cb60b9427f95fb045639cc72f80590cde042c29b8e6f001e) (ReplayFast.packedGroup 6 0x1d4aa2825f039a004c1f5838f00021b743d587b10f6a06a431193df264e5abc0d281b30ce60de42328141003919ce99381ad071e58fc210866583223aea311c38f07a6099c1ba86230cca0de4231c1cb08c519961f5825f039a08fc19884e90b7e03e400e854d1721188e133825f039a42fc3bd8a308c3f097c0e68267047e1de230ed17b04b2424c83783f521051856b5c8259232245ac1f8917489930c940008229298613041f580c704e209b429c81a5066204c436e87b10f6a18642648f211dc514e652a826c89a71b1c26f44c180f258f224ac4950ec61d7c84c91988967345c80c8253225912565398259208a1d6c8234467912a42ca21fc7b5070110860d4834b054e1d5a1e9c33701263e6a1dcc7ab0f6206a20b5cce3061e3472000d495000101ae035816a8763023c069426984d20ec493a875f24dd0ec63ae876324e10e6e1cd924b07ee48fa1cdc3ef07fa49521c4c6df0f12137a146c5970ee50a1605280a3152d09a690292030eb647fa12dc42d08461b7a128c7570845086e0f78205054e0bec21684de808f011c2ef41a189d2067a0a4c0210b7d0446b48826c80e706b40d2818a80030004039965b000201ccb61965081cb0394147828b17da2fc42b18bea81cb21fc0a4828915f50206172884b0bb9011631490a880271f643e58773018d001e9ef84c6800301140d086c70002195c4fd80010102096c022800722e6403a003c007008a020412d9015000206843638073071e0d8400986f309a609c452a94c3035a57ec357901107da0ea2009c3610772530c77495fb07da4042003c0450002195c0d086c700e60e3c1b080070de61c243558699050a130426f93a904ce092c153874f08ce50aa003c0450ece0006022808104b6407400083eb2a8a1afc807400180260114040825b203a0684363807304be0004aa2900f0c9a001ca6190050cc23ba433586ff2cfa1a3c485931b2b4240449ac95bd0986086c36f4007808a020412d901d00025514807864d000e404477486ff0a723bf44858911263e222480f80e508b600241db85150dd90396022808104b6004c00080071dd2407c37f901d2a8a403c32690110a723bf448888e5098617ec37685150eb615da003c00100260114040825b203a01cc0018b910452402c1c8963d0e1a407c989875d1a390006022808104b640740098415201e103c80890190002193422d901f0a2a1d6c146890b12224c7c4448009076d0006022808104b64074009840f202219a420a900f0c9a0e6c80c81a101d2404c80f85150eb60a344858911263e22241d883b7087e111c003800100123fdc80d83d3084214f429f883d202e1c4430e4013808a020412d901d202a1cb4022808104b64054039801329de1254022808104b60684363807301ca403c00983ab0835004e03983610ed60444a6195bd00263ba2088c073008a0684040825b0ed6000c80a82690452402c1c8963d0e1e201c5798d1909460442040c04503421b1c128865713f60e24022825100e60204a61915b2bf645cc8ab83ed22a90e261288073010201140d086c707123ba4999967d035a191c1d44389808a094432b81a10d8e01cc04086db050b195c1b086f326661c24b3e8699035a1a92128c25107d60114aa2915504a2011435f916284a30114040910f22c619ac5a08073298640340d086c7050a09441c444959dd21bcc387880708a90a168b1825f050a103c8ab95a1112a213c98d8889121610548aa915f0c9a00d49c6855f076d0a168b1866b22b61c0437580e522a9020602281a100e60e3c1b0826901020fac14284d30773195c36386d8850b01148b1808107d601141428389aa8a4552040c0810cae0e243858614871302041168003008a40348ad80d700e653bc0d080e90dc62a9c149c28915ed020602281a10d8e01cc04091550cba564c072c65d0db619ec36f4081808a458c0d0807304d2099c80686c7006a03948ad8495077202048ab866904a2120c04b958505262c1c0528453152e45842e894a722ba2c2a128c03507563ba437f825101d2432a040c0350c9a0eacaab96af22b2432c22d8081076a220499083890c46094437f8ee8877301148b1849503424034072915b006a103c8ab866907720a4e14980a304a10ee68b1840f22ae19a48af803507560ee405290cb08a603a4ac2916109761b748b285d30b9e145454c43b987722a943b18229228d1256144828b15e601140d0807304ce0e3c111914708ce3e6c1b0849481cb193438080d7089e0394441880d117e12cc22d861f1dfa455c00180792d5d187e22d820f000603a437143a9875214e6144828b15e5066e689828f161501160229483033510e60e5888e84af481416f90c8833701cc33286f3008a1b1c12c825706c2066cb3e93332986408411f81ad042214e432b87090e161abc11e84df0ce619d442584390dde2a9c1478be68a73095c12c819b204208440398665266606b4a6180450d8e59f4379825f20aa193c29c870d047a187c1f584c307d60d8438b86d50aa2512410d95c520911c5e3c086df20924d64ae2461f8cd61bfc347890b26365684825840f2b7a19f438b453984ae096482a819b204208443328073008a1b1cb3e823f0dfe097c33d904f0b1e1b7c826865d0e3241220cdc0730cca0114363838f06c2066c32b867709be1b7c29c81bb0e9e)) (q (ReplayFast.packedGroup 6 0x9dc4d38f490162021c1b580571dca19c42cc81630ada078c66f436b830a00f40b8870d016e3e0c9ff84392a8e17fa190c58f0641010624380410ffe0d841cf800d00021b543d586d32892525415b861d018e0dac30a82768c3b165c3b8436b80c61ffc1b581a883db09dc4d3856d02c5010630e804103da121c1cf800d04ee269c2b68163039e51fc7c195452b7a185230ec041090e0034190c325046a01841904041808207b42c7865f292608bc1b0839f001a09dc4d3856d02c6073c09a958f0dbe1b142ca41ed8e560e7c006800103da12cc31d824729d20f4c047827708d6031c30f861d264656d4b57888f026608d230fc00d073e121c13b870d2a8a06a430a8b2308fe01ac6668133033d11ae192825c83db163c32f822f001a269cac786cb08d607b22ffc6df09861b1424145b98bfe461215bce97056d0c8611a95a90fba0c822c7c22f04b91256220907a856f09641278253056d096674d82591c39091e3678246890f0034b34446b8eba47441299092831b0634127825920510e7e00686f486d711fc1f3874d0aa10ce630f824f04b2409a123c339048d078e2dc84a91e9e123c2d1836b15ed058e45c828f2d01015e3e3848680a3002c1f3401d80ae0142009c209073d003600981e3003a4d6c0b1800d0de6052403d803d2802000c36c41638026007400081e326b6058c3ff81cd0f5607520b1c01303c61bcc376801d27c20324001800126de11ac24a837b0b1e01dc2df81630fa251c407284b28b1f200ca278392892b004c00e81e326b63e0c9d4446b803a078c9f080c929010736379825f039a0e3c145c6d30ffe1b543d582898d9a06a201cc03905120a2c57f432f871e09b499380650ecd09d6032820a8293007c0a441e9a2a644cc165909e83c7004c48f415f80aa00b200ec001003a1eac3d886c7002657d413a8013000200743d887ab07a657d436a81e904be0734363838f0de606a43668779064e057c5ef867b090a1ed41988377016e0cbca618271019a078c01c8c350a860ea4375941b0ce5078e05b81e3051e59ec24a887e865f02dc00087b50f561ec41a6832f0412073c2a880390df60394b1781e284eb3e6c00f877283c72f945a680a50b7611aa00ec00107a61b1c009838f06f60e04198823f06721b7436f86ef0cbe0074144828b160a2bd40f181cb04ea200c9f2832f0b1e207c59a8b2d290204c41e5c449182d09d6581831b0e6246648a98219064e4484133857a82bf075440f401d802600041e9838106f608fc36e8f830d8e1b7c32f86f30dde0cc412f81cd071e072c13a8807186a1c3c1d484bd02be0074080826e84eb00041c083d306f60cc400986dd039600e413a87c910061c34978877b1f061b1c36f865f064e2f7c10594c30796520c3114275802600041e9838106f608fc19c86dd0e9e00e43f6833103961bcc12f81cd071e0d3438784850f024f941978275017a06cc0668585026a0c24a4081890b3a353c5508be50146251a3c0c4850dba1bcc000837b06720e3c0d4873907a60e0401c81cb0e9e1b1c36f863106621e042bd875504ce03949e283092d362a845f881c715c51e0636e86f3071e06a40e58f8304be073419783270eae09d408e80cd08111dee2bd811b04ce0c1a3bcc6f304be07341c788030b2e06a23b9c25f039a0e3c37986d50e5a59f2056c0c101591dae001841a8ecf0824105474f97e60a3c559472d83520824366820a8db318541d4461fa87e449a0c6d01104a644a2009c013031a4f840d293df000201e436c867b0ffe1ed430f47198a3a134238bc4d10a42313236cc013031a4d6c0fb81fb27c201940d9825f039a0004a52840907011afe36185138f26137a0c6c25f039a004c0c687ff0daa1b1c379838f00021eac0d486cd0f6a0f4c289967d262228c40fd94a506ea065c1bc45138002063400987ff0f6a1b541e9867b0de6097c0e6838f066208fc03c8f6900ea13a42df86bf046a07ec133855106ea144a35fc2290266530c30fc6190985052600a81488c0f1bec3a884de833b0674056418da92a0632233c6071a8d0cde3a0830f15c5063612f81cd000201e41c0837b066208fc19b806f00ea161430f94c308ce57540c6871888cf01e412f820f00261bcc03a806f00020dec11f81cd0702161430f94c3046a57cc38b941b03960cdc0c4831f0b7e0cc41c7959b1f0618540cd8d690e32201c36c853d0d7e13b476f851708cd1c6622a84c31dc51c5e03a95d48ccf2fbc27683fd0b43199c2d0954f2325185630a871704b219b6336905907ee4192336c3fd0cd91c5e38b916707ee45b238bc3fd07de45e2280c521212904ee09d85008c43071c31087bf21891c4619c837a8ddf1974ac746ed900e12fc38746e3a0821d6c82246d9804e045c89b80f903520e843ab4513874203e2260c5210a3e4a62112c5170a32144c94f41eda37e094c820401389820004a49865f071e07b441180190db2089400994ab264e06b40d286e3268a0622112c6d90982197c11281108dd711fc1f246e386f20e043d885f52c7d1b66260865f2b191b363a9874f09bd068612f81cd071e08fc19b81a08d7f46cc44a92b08d5f04842cc44c9a6c61322352c6cd03511326251964289831304264825c8ce719cc12c8bf68ce745248a883f12295188e81f825922991306264823503f207dc0fd84c107d6) (q (ReplayFast.packedGroup 6 0x12c20a0c1cb02810a3e242828e86df0d8cb5f4045808a0dba260c519098113962e784e48bc354cc2f045ad8b5a578a2a3c3610a8d0fd639383f48a5f032429744578002115a23bc41108ed17a636a86d306c2137a104c1ef041110160e59364878b1fcc202435986b20f12029c00100a515e662b8bc9052a2b0a286d20f24421104914439f8a1a15e45d542d985b20b6c86842258a1e0e7a0e9c5e9044a074a2f4d299253a147c872439f8a2a0e7a13fc5370a76174427b4013802654ba13ec27d04fe0a5465c457d802e15f22e2c2951a1d13ee56f87ed1a990c06181830109f50c8614792b7210a1124946428f851e0c82283c5070e324a5a2dcc52909e516ce10f922c8b1734ec1b98b8485cf179c2f1858b0a6d05ae0b5830b05cd0a96152819e8b5703cc0cf4123824637922cdc8030ee90dfe1bf920b07de485a2bfc02702963802123c11d28e21f7412345798b8217146f3455fad5a168214ec29d21224b2c22792988aa31fa439887648a83313438b93d509a114362fd94fb0a19003e2b3856d001d0396072853a8a1b0f7c2da85b7174912563058e4686430c849c1849489ab314418c8c72897331cc6288313187512d61b38bd489671b543ff85510a121bea146c6a92b621ffc36a86d30519123ea4a823481631ffc0f7820503b602c2230c607035101061c687ff00810dbe1b7965f18c5114676f83ef09d9110e2cf85f30fa2181a18dc31b062e31821fac33505610fce38f8c62842f085c300433986720fcc637856b19510fce2b3856918e50f361d18b170e8e15421d4c7f50fde32c21b7c36706ca2dca1aec35d06de32a42af8c9886df0dbc2ad8c9c86bb32541ae8c908623395c6308311188104be2d9812e86ff0fe41f9920684130814104436f8ad20d762b18c8c867331a464a856d19210cb6680835d17090c86946938320c50bce3be93d2835f06bc30642b789e6044a152c121095d031668f8d3319da350c0628cca85270acca58428f88a2110c226905a84ef094c6d28d950b562e7a129c9cd0549093e2bf824f19aa49ec1fa929a849f49241f9854083c7354c0f18d5a848f0f34a6b84de84030fe49a141ed8ea21a0a0f1c5631aad07362cb85a882ff0e2c0cf412f8b360dfa073c4e9005a039c09a41118d9e06a2072c4b90a6d02c60ff8040808b0d8c1b783711711010636986d50a120a22006c1ef040a083458c86e680030004006891e8027011431482d521ed00360068001008208b432b8013022101060008cc6802700342bc8001801a1c14384865706c200040f6817f00261aac3538699016201049f0935b035a06cc066964f039a086c18187d12b7502c638282f3064e04bc10081cd02820e02020c00d0e1207b41c7870506c2195c00986990d8e137c15380010d4e1aac0bf9493186a00e4b4791370df603945ef950280731b34a154013800205fca4981ed01620034384870b00820ea412393df27c21354acf81a50072004cafb861a808307b4006824f001a08cc006870b03da0d8434d86570d8e137c02094ef0e120e3c38283a1054e1aa40bf949301623aecb15822d0d6a04b49e2808f0ab2078c7768623051e16e20f1cbf502fe524c058800d0e1616e42f4950282ff07b400687050e12195c1b0800103c61aac34c825327c24d6c0d680cd2c9e07340bf825983661182129c00d0e1207b41c7870506c2195c0f186990d8e137c1d082a70d561a9c61a932f0b42000c75d80e483c707b41c7800d0e0a1c2432b83610002078c12393e126b606cc06686772792593c10d82930969078e0f6800d03c6093e116935a83c700348b9800d06c207b434d86570d8e137c0208e8d001a1c240f6838f0e0a0e84153870b03c5091e36382470f561c42123c38f0e12195c3bc832927a5078e190811303c6066a020c38f0e0a1c2438586572b3e0344a5f8041124507b6058800d0cae1c0c13b81ed2926205415b800129260034058870b065a0f4c36396a506e907b6058800d03da3a5c7468259049e094c70a41ed801a55bc354870301621c2438586571d1a091c19c84b32c5607b219cc8a929d1091e0068e8d0e0609dc058870b048e0cb625984d507f20ce2123c00d2ade1a6c38182770e0a1c24385865706c2000436394e92cae091c26f801f0df60f9c74681e38a1a16820bfc16306f502c6006870501625944ab740b1801a1c141b0800102fe42fc44685ff026602c20bfc00103c605fc05b41e3801a08cc00686ab0d521c2c00081851dca07b4a75870501623a34338845503c50bce0d982f304e10a4e35088030d2e1dbc0de85a906f500e601c832d0952123c1494615807a01ea301c0932c3d02c601e80b08bff383c03a84e8851f32f414782aa8b1f15340d4451383960e02125c0930495121e3cb87930c89058e35f816305e20d2a1cfc22522090dae046848286430e8429b41e3ad32473a0dbc6570dc106363ec87cb0ee905c6301885482c70e2c0d481b70a2502d63ee81b50aad010635f86fa8027063419c83ed09a90036009800d2add004e0008041007a05c4243839f001a39840c281630ffe1eaca4a80b7016a05e40bf80870ca215ec0cf8013025608d20b1c04100020e7c00681631cc2061401e8171016e02d47c1817902fe021c2bd86510ec233320b1c001001a0e7c24380410642031c01e95db030a05c411794930cbe) (ReplayFast.packedGroup 6 0xd5e1ab8c4e83db1be40f641df83be196a0eec1dd09a50bce5fe82f288430e2c21041cd9006073210dc1df043518961b083cc815f318c0578cae8933095c5f082b886a318948528ac9093232220aec35116f9056e374815d02b63fe21b8c2710a7206b49cf435786c60d5c1b88d048dd343249008159206d182e62995ff190116be2d78b6c8b07028456140238f4a008c30f44af80a609b4b344137826e182a252cac9194e0a6c62e41939002172c0c942d9895e1dec47842d1825601dc368413785a204dc2518aca85a32b242528ca6859f07dc97642cd872a160c993425784ae0b3416786e921410b3e16882cf215d095e12b82d922a60b7484f47df80ee01c401645df8f92177a16dc2db17260b4416a915a8ebf337c3af8ce085b72e4c16d914c8ebf1d7c3b192d48fb73e8c15c42cd85a60b3416a90de8f0f1e1c469458f8a56163a3ebd0db22c20b7c93947d585620e34178842c8f9b140c190460d80c25002281cd2f0c1909deb57932904ed0e6e1cd8cf7248d0e9e28183a722de192c8b6433585e20cd40d447c587160aba239c063081e11ca3dfc40f09951ee62648fdc8f2f14c43cb84f689934f7c26496af0c5a594a3d3c5150a2e43d422490028f2f2bc429d426b872a09aa306c79725f212942508b0e8b4f2d5c0508ab08b1f0e842c74545900a18720afc61102bd0f7e54a85a70a890a5e1ef860d16220a5c57947a5a7be561420147a1819e08321efcaa317c60a6c5fd4277a8224cdc7ee425384a60f7c13b460d85320a5468d44c9a7be5abc2a3948504d50a3e30684c9051d1e7e12a879d835a06940c3448b832214da23ec395264d0cfe0489588860f191418342ef85de0bc419f847d033d0a3e1478b270916590a319c0cb0c65120603284808b27164c0f647979a5e4bfc6ac409d8f960272215c7c908551bd62b5855d1be907b61ee81ec8ca7335c37a45a782aa13f428a8449257d05de8f58449206905be0bb816f033d163e2b885890b1e038a2c8c51509fa3f4a282d4cd17c21c9ca79433f833e0cfc2c84503874e194c32792a0870b008476a40e387424e8205cc0e301720e1428d8504870b02e4281929c84ef094c1c2827686831f241a040e39276038c94f84fd25b50f7e13b85a70b822ed21cfc39f07bd0d063e887d908c1048e0918bf4858b14dc0c882c285831e5c16082c506810b068fa82c123251e5e93891dd0592457a2efc7d10fb21f7423044af8d8a12ba0bfc17f0565048e00781228a0b141494942a58d8a11c415245ab91e2177c0d14321864216ac8c582dd21510c6e18d883a8f271e4c18c830b19f1066e0cd8c688f2b33746a6479399ca0c3c69c478b959202845b647818f022c7a3c3c78705ae0afc85c4787a1be0af48f0446788ce0c2c18c8cfc85c70004171478598460c4c61047838d9a24f2255c08f0955127e24d849f15910a1614293848f03027c5d14285850a25120ecc1d907ce007c06788f126451dd60008c428deb11c40cf44b58eea12d45e04345a6460d1406783e68bbb008c2ee45018dea2d3c04f8aa486d7021c1b542458a024002088c245022230323bdc091033d1dd61b8836317e51dce5af80a115751d9ea7995b328b5125e63f8c77092e2afa3b2c2c505ba42da3a7c7b50a7509f613e874e83e707cc918475d874213ba3a7cb3d15451c7e37985e080cf019c0ec4719a41e3d048a747178cba2052188c31123a90d6655f8c7b16c631f463c8c47037e0d6211ecd03047a4e4a388c711014a028c54c47119732027c58a43e1ad5e0f82375c4bf0db91b9e37591d689bb1374373406b80d6120a381c3e7124656da028c67500a10f8697683e11e5e19f418246f5814a028c54842078cee081a377c40309850cee28a851721a1054619d81508dc71b8c82342db85b647f2375d22f0592453226ec4dd22be0b448c9425784ae451a373d14f23fe0b6c91d45918a820ad21a2c59308f5051e1a28347047e051a2c5c5910a6900a6014858a8dc3160462c4225844a074a365d25b07f24c122fbc2030d0516ae16d8ce8864317dc8ad428f894a33ca0d1c28f0642068c3654385870a2eaa199c2ef0666067a2a2d24d0a2a13fc92242c3858615120d1c45323f505f60d581a282e705f40b9819e8a8303bc2d5451fabea4cccab745078fa23d82268c54109a2147c28346d98e961dc236bcbef043e086442646238422469a228c4510b4117b691185ed0c46111c81e46cfa14e460c165913a8d93000410f84b682ff03cc077817f05611a96352843c8d7f000435f464d8c9a461235fc21d1e811a9636486a48c1b1afc30646cba0ba112c94046bfa6c62c7424b8d8a8d6b035c33046b1844608748c4469780a6108a339c64f2a7d16ce2d9914c8c9b3d04945464581d6380a2b7c56f243918a61c6874b0859188e91190388b332b6c2cc921307de486a2ccc3f707fa481a144cb41043e08448d1415f885a1b5a090c38d0511026609085990132057a14fc29f29dd17962f295cd0a6d187e9ef93930805186e31b862f0d61148694d91010a424b7a306cb1b1b1212646d6460b990204dc63f4607ab0a008cab545038a064b62300c62d181d17fe207936c856f13e415b444580022c321dbc64d1f860eda0d1c1a3030d05a622281688b53200c2d4402b834a00aa2f7cc35165509561b085ee80ff095403f44b186c2))))) (q (q (q (ReplayFast.packedGroup 6 0x14c4bc83ad05460a842f584072d120f243428b4b16d2047405a947126da535c5af941b0fa22d6c18980750b320a0ca5284b316b20e04183802485430a8c150812716ce006c5b6870316de30d45b083ad04f62d942b589791136233c16283c916d2047405a8ebb2a56535c266859d0a461cbc34b8b72858b2284413889b122a22644588a9304f62d94060812716ce006c5b6870316de30d45b0849308d211b420f87bd0f861f045b58b5f038a0a5406c8b4b08960b141c883cf0f462dca162ca93038a227c49488a110fa049c5b3801b16da1c0c5b78c3516c215ac1cb966f069a064c5b942a3824e2d9c00d8b6d0e062dbc61a8b61075a2a4c13d8b650182124c2b583c72d5e100444c88b108d2107420f8b6b16be1bdc0d6832b271e3e0a150c12716ce006c5b6870306b62dba13dc12716ce006c5b68703000a2dba049c1f729e2024c9e2412795262d7c093829b16dd049e5498b5f038a014c1508607024e2dcc37c8b7105460c2418f8b5b008a0e043a0953510f224942a88685058a1f24403827b16d90b1618f870f045e57a409882c484f709ec6a78b69287a5422151c6f9024e2d7c1c08b710efe2dca093ca9316be0a0c5ac838f0c0e150c1518b6d0542014c4bc812704f62d845b4811d07b612ca151cb71064a0a32150c48506b61bd213dc5630541049e5b686f50ada0a8200dc5fb0dea2a4c0e385fb054215a42ad856716e22da45b0827b023a006c1e38b6501820a8c5b9831718661b940938b6e854723243a4805312f21ff42d68393035206445ad838b16be2d741b7837905463c5a150cb5f1526071c1508b730692240443e870316de2dcc37c834f16e11be630385f78d5211aa150c2a10bed0f3e184828d16e20c645af42a18e062dbc5af83cf120221f447c88651526071c029897905062d6437c8b710da61b5418c8ad9069a14242ef86cd16d22d6ca6082e9054207bc1b84509871e1ffc0d482e50a1207ecb3e470395260a6c5af46f98d520f3237bc053050609c45ac449389262a4a37acb6d16c6128c54946eb806a2e9ca2c41f58cde07d236bc72f2786245a232c1a905e21192078d39d274203c409a46cf8d561aa4007870b06b5048e0009464801f048c5fa800f0de913de01992fc88074ca420184bb172112061d0846109ed08367ee848104191936533864c8d6308a4a61469d8032008403d46978e0e12ca332cc211b0230e232cc05d01a5039617880e48c0f00042fb4605ad1e3e6a1eec3dd0df117de5cd8b4a8beb02dc3fc84ca80471b1c1b084c31f06008c31987028047130c2fa80232d4917d6261849d8906008c303449b8936127463244e19ff61c9480644a789c20f02250c3691719127663884a118dd126e253849b093a329a253cc7f094e32022f3d67718bd17762dd815083eb098402c81f48b6f153433e87210ead13ae275802c8b5f161409a456f9de21772128c2790c0209422afc47f07cd150619f865889cf31fc61e8b632c72314a18bc3170b6e16d45b943179956170c5b6430d862e0c3461c44b597221e92181c2ff060619fca0f410389d2040c09a4093871a15ec2a08092886f2fbc111821f03d10df6a91837c87ab192c1ea4151993e16bc63f4093812605421eac75b0e6d0f2e3b3821f043244721d1c0030abd0e7e000859e83e32bbc0f88ae486931fb430741f183e22ac2183d36d0cc905ee0008c2e803b01e400e411f816e05ec36840e5871a06a4072811f060d0bd60fb94c285db191416842e78c0209e4b48875707710b463e285f4804b09c40668024829732546468c57192e0f546484029800230aa00ec01d00521a9cafa4029803a00a41d18b170e8e17a4afa4029803a00a4b0394250db900a636e814b003a103c13d807700e204cc09886eb090a4dbca2983230612200c25d81d50d9e00a413ac4b505a100a69bc936f236200a4112921f1e3209d2014d37926de00a41bd843704e900a625880290511052e00e81310dd612149b7832306121b3c36e8f8326f212ec9d4814b069a0dec21b827505a300042228bc117aa1a745e742758d8211120a5d36f0589051e34b84d081034f8413a826c803b00742b7814a804b051c29c401d80a6009400e83610ffe1c3c34c8041064d00961b08077010201c40978f8306f60c9c0a586570e121c14012414b803a1daa040c133064e0e34168801d026201dc0388c35026612c4193838d26de0d847c1937902960bb4173802d056a1bdc04042e78c0a191415b85e700520e7c3eb414ba6de0b0a040c14b06910096ac78162803b57d400e86d50da61c2c3838361081e0c9c02086cd0bee55ba00ec1310e1612fc1848361010214ec193936f026601c403b840f0d9e4db4320817305da0adc358801d004905ce1c082c281031c2c383870d097612fc1f5936f064e0e3408d82e7030a0e041bd8173067e103c9b683cb01020bc417a86d7003a16821e5c4f90a6e1744ae6844509da2fbc36483ca85cf0c9c25f936f026601c403b86cf0962179c2f182e70a6e139c2bd83952add1b3e099809b049a0b421ddc753077510de36280e9086e56243cc857e8d6314ec8d88225073e465c000960a87970f2c36746a38f42120a350c6a10f0516ce35885b2833b06743514767a32a08448da46a1843600e20e6c6a103991be62ef87ba8cb753b412b45ef81d21d9a269c1cf0bdd) (ReplayFast.packedGroup 6 0x5dc46f91e8856f00e48fc80bf0e0247bc1288007206a57a48f29495228a05d48ed82b126a620fc46582870dfe00048dd88ff23d6237c26291e927be0fc459c4007807247e405f870123de094414d82870dfe000415b80b70dba50240038c22856f28c405b8ef10db902fe1289495228a00e48fc821f0c9e000405f91e5007610cc4238889056e47bc06b83fb206a1b241da844d088247dc8f58e110d8a55441eb42b7807247e4a4a91450c9e087c05f91e5000210cc420880d15d247a4423888902ea103c13d885511be1ee48f59483206a34f48fa40bfabd2094401c91f9292a45148f780d7206a527c0ba91db23ea09740298049016e1d8c33894f9017d0ac6a4a9145000200e48fc821f08662104406840f23ea47a43b1938c84a352548a2803923f2087c0008a9d007247e4000822923ea09748ed8763159900e61168003007209448fa4039856e45cc8f28139056200040ed9495228a3d040bb865703ce1b1401c42b7a92a0b048a242b1800252548a29173056247941f591f5056e0b0610e817382e6476a15bd495228a3cc425b85170166431a158c22d00c21852151cf31016509fe3c2817a84eb40d48fb8e1123d509a628b91f484a347a41fb83ef23f2082e8b991e483cf57240b9c131218e47d40b9914503ce0004001817523d247e432b917323ca0fbc28b84b70422467409c83232c8105d63278131218e000410f817483cf04c4863820f046647e4000864f02eb05d4a2e93d082e7000400e841723f210348f48669008601e409881e7218e451401b821f0ce605ca0cec0010e0231c20bac21f000205d48ce8229000647a433491f502e60fdc5e141758cd605d48f79567030f0ffc8fa41758cd605cc0f7821f0c9e00040ba868f0dfe131455e94c32c5105d6af491e507fa47d20b9c3eb003a559caf491ee82db11842af414b8ffe57d209fc001167504be31b86c70101049e3c38765120a4342049cc0d0c06062203ec4cb0e16189436984c306c201f43ee872b0002167c1ee85f280fb132c26186f106c21b4c385862508c20484176807d292600042cf82c080fb048417687b70b9e14dc240801910460b0a035c1b300d5008e049838f0cba01f400e80230cbe18c436e84cb098a073c40086fd01a218640bf934502620b0a079c58318f1035626d8a1e8127008cb34407d804659a41c7812701aa03cc32b825d00fa008c0e786dd098a20042a1850b0dfa034430c812f01260942097c1cf07b213c2093c0f30046132a07cc03f026903ce03c80d5804657d2053c4f9273a02e204cc7d91646120a03ec0232bea008c3fc802300f2132a011c6570cbe0084011803f0daa1c34316807d014e026431880d502ea05b41bd838b00be18d42c2837501ca032ca20956e81cb04a40a040d584ba137424c800106ba17fc19c40a7807e097425f84bd2b7a02649ff818309ba0ae4000830728c9026638a8381057101f601181090cae197c0108023007e097436a87070cba18c403e87db008a09a415c817b0c8a14bc2df407d8daa0e02011c6570cbe008412e86d50e1a197424280d50a7600040118acd190632c412b834d2c6232a43f681c72a0a328c2e8819d024d008e06a80210daa1c3432b802310a20e0402282688047195c32f80210002197406a853709f2008c0c8843717de199c2d084ed0ec612dc53940238cae008432f825d0daa1c3438386310c5a008c42a936d081e03cc12b40238042197406a86350c62008c13f8019004e190a011c65700423d2432f80010cba035429b853b0daa1c343838635090a049c2f180a700fa16240d480f900c20bec13d82fd01ca02dc383807900ea04d41c08023034a0262072c30301ca1bba07cc81f046a2f54a868bce81ab195c32f80210daa1c34383865d0c6218b424280d504ae000412e848501e61bb42078307056e052a079c0f30236144c09a40f3ac6e0acc15883f50d3a0cc42108ccd09920c1a06ac25d0c5a03540798001025e2fbc33385a109da31cc3b1833a81e70974376807100f2082c5ef881f04e90396038807902360c0c204817281ab046c09a81cb016e0e04022800106be0a8a010c131026603cc32f82c301e6195c32f865d0e1a1b5400e8485069a008427c853b030a00045f7866709da1b2455e8c75182e035414288510ba259b4637402181e6195c32f865d0e0e1c3436a801d01ca08a401080f8825f199c63440f980ea178433382e2804303cc32b865f0cba1b5400e86350c5e006401380212b06045c1c0812f0c8203e4a53813f0002199c2d084ed0f4e319209fc6570cbe197400e80f30cce066a079c6570cbe1974383870d0daa007407282290c6218b40c38be10566064417682b1004e0084079811307160c94099817f027e0fd4198935b0842034c23a8306827f560c09f804500020a8e5618c790036028427041878cae197c32e87070e1a1b5400e831f01cb18c42d881310266039416282a30d3a0acc15a838d05e20fa419a8187008a0a22162c13100020e8c59d40e582620394000800308a22f0a072c131054600040018307056e2f2407282ec82ff0bbc0bf42a38c6218b41c28ec685431bf49949585264d09ee2079410816b1c2c90e40258c2e186440384c480372a4c3818b6f00362dc45af82950bee2d2a00dcb63152609ec5b2812716ce006c5b6870316de30d45b084930ad6)) (q (ReplayFast.packedGroup 6 0x5094afa4069892e01a45648489158101a624684a319110146098810102860e2c0e5836100d2007c072805110161d2c09e95a92cd101461c5814306ea01440e5810100d2021c9858361003e03940b9939704ba26b42bf94b10e4605920b9c1cb0716050c080806900a2022c047846280d30d841374051830601a4028410f828614141a14069820e04040a1838b03960d84405857b00d20e5431983b1027a4e04a79405183060424083810102860e2c0e58361021e18cc140843909d205cc2b7834719f64c1c57e87d32702014424e417383060e2c1598505031a18e43188723012e05ca087c3610286060c087838b0bde05dc1598505031a18e4318872302e706f40b9410f9006043c2a78346821f043c9c0417782860d842b783470b0e4e0424384c482e70644159833d0e46547ca6e416586c2014c2d4966882ab0a9c0bf414f8d8a074209fc387070630e2097c00326d9048e0d9803d0da103c6251873a81ab0e3c36986d506c21c1c284834117221c349ef94c3096a100c30f81fb029e08f41bb85e90f6a1c841be406581aa0d6c01193791f0607742ce80f1024600046348c7518e65194397811d027e2f0c1b08c5105c64f842a3806503ee12e40b2801b294a1022091c35b01aa008c36f80f10e0e0b8c4038629006611ac09740f186b6184c06a93791f06506c38388070046055412d817301e207749f080c90a8e06b4019802303ba1c1c403836102461d54a5284f101da09ba078c0292ade15ac0bd83250e9203c20aac38f02a905ce01181dd0e0e00cc40381230e3a3aec26480290ad605ea091c00128ca1b6412e8325010255ba06ac35b0e0e201c01983610daa1b4c3d485d50b961ed41de854501aa05cc0bb8461024505de1c7842f0b2200a20b9c707100e05cc2f4872107420e940aa417396f61b4c36a870706c218e410484ef06e211840aac42f00520eb43ba40d5900e0d6c3da836100661b543698545281202dc2ea83bd0b961ea425e8707050a0554104819b01aa2dec1b882e282ab0a14adf870706c217a40aa8ad307161a5c1d094650556035425041559c52412482683a102aa00046474033807208cc01940858a62205429a4037a82253bc10640338e160d6c01c8231010a00e434d86a90d5600dc38587090e0a195c1b08173016a06ec019875700ce18fc153885f08aa000422185f8806700dc1b0865700721a6c05a81bb02e6021435486ab0e161c2438283410df61b1c0bb885f08aa1a1409c8547000200cc3c891cf2356098413f4177806e0d8432b80390d3602d40dd83410d8e1c142598173010a1aa4355870b0b6e13248b995fb26460e640d281770a6202e4014417786c21564a6e41738cae00e435580370e0a1c241b0869b0d8a137c1d081730e1602d436f846102ea139477b80b702ee1b3c00080b9053a31e20bbc6570d8a1b7c01c80850f6a335c323865a82eb076448795be82e71b1440a83c128361b7c00b85350b9e10f2042c17306c21c1401c869b00821aac01b870b0cae02d436f937903761ae436286c70eaa0d14033835b0eaa1aa4355820f08aa05d417d80010b3e4aa495a91cf235602140fa4175845a4f120b9c31f007300e40b9817502ee00e434c870b0e121c1432b8361082e01c403b8c350d42046cab7863f0d8a1b1c36182cd08120954064892b088a32fc0d281030b5505d601c870b02e905de01c86990e161c141b0804102eb05d400086a706c2105c208813900e2147cab784450622096407294ef176215020bac03902e7105c00e4105816a1edc36f40b58d860e2201cc70b0cae02d436f803700721ea4382836105e619d43c487d10f1a45cc38483610d3a15f42d882470d4a068c0008797014e31e205ac0370e161c24382865706c218dc31f86c50d8e10b4b53874b0e92081c09783450afa196428f40398e12195c1b081bb065217643594037871e55bc3858709034e4cac395838f0d561aa4019c00105c605ec2b68bd6800f02d48fc803923de061c0039495228a00cc81a80370546431a003c007233a02d48fc866b292a451410a803923de02fe00086732acd02d610580b5000e4674a4a9145017e04140fe888b1092115a082c03923de0fe48fa40bf807247bc2268441089e09d205ad0c7016a13e49e6826923c902d605a803923de001c8ce9495228a3cc4000821122e647945df8441089e47ac81a84772bf6000c23c808d020a0d8420240b5a92a451401c91ef23d20004003919d0422082c1f684b6807302d4a4a9145000e4674af491e508ae20fc98d88cb00720844000803d2baa46ec13095a111fe47a424891ea816b52548a28007233a57a48f28457107e4c6c01c8211007a079caea82352376000c13095a123d100e605f91f50072001c8ce9495228a115c0bb8841101a02d48fc959102e502d636280b4817f57a48f24039800e4674a4a91450422000479895e903ce47948ed84571e822efc420880d23ea564428783ef0a2e13f48fc91f723d2431c8f9870b08e61efc308858e800f0adc01c91f9017e1c048f78251000e40d4af491e5292a45140ba91db056201849a98841101a0a6c37f821f0002132c14382c123d21a04aab83e702ee1c747a086871a510b061f8938d052e1d640fb816a850f00e48fc80bf292a4514128800702ea1c048f795e923ca476c15886ff05360a1c4308cbb07e2) (q (ReplayFast.packedGroup 6 0x444c33491b107ee000428c875b02b22cd400e83b705322af20acc20f23621d6c10f821904464434098909b0a32192c00191130cd20fdcaf491170e021a2c48888e50aee4e1c2b982cb0bfa446429e910b0b720f2a008c45302b2004208fc51b001103ce000860a80d7016401e811f016e5364035809ba812130a03fc71101e6006a02cc07f00f2551402c407f871e55ba02cc05901360684aa9824c80b33a5c0dd8187040a08640ca8e9b04c20164485931b2b423abc0da800280b3081402c8187043201fa0cac059030e081410c842f08ae2104406807f836a08140c3866b085e0e3419381950e55016603f81bb030e081410c868503de08d477f8e251d42000c130805880ff06ec0c382050d0a07bc1c78309046a55ba02cc07f00b23cfa0ddd36f036b0e3c0da807905c506d64a18186835f01bc03a802c834f00ccb344187834e00cc0c341a7834e06bca498ece835f3fc40d3957d05923cb20d3cff1034e3b3c16f8e88834f06d40d38290833f074c26082250a3a4b720cec00116762f0a0c2c66907ee1a420bfc03304b900e6355803880d71f64035416d8cea07620b4c63f0fa9019e33a806682b717249d840f197962f4c39f8a9d17a62f3c5e280f11791055e026852d27e905461f59544829f140400d8aaf153904f60ad86e92086055c86740ff80661c3a06ec5550aa619f41f240bf8cba342a046c0010af1012e01e832500f5004601883b5111620a4375801101fd002602580dd21d6023400480bf21ee053c2fa813d2005053e06e90eb02a2441a09ec6dd0996502414240dd8096037480180091cc1037600495e921ee04f487a9107292a42bc32780dd02d104f6046814e81bb52548579107041e085430690b2811b002404680dd2a8a43aa06ec0dd292a42bc025910722060ff40008f4081bb012c8839495043e42ba046d54521d60eac09e90f104ca018c1b0808d2006113c87b870d01b90236a4a8e8f011a441401e811f030a04ac12b413da92a42bc875804b220e1bfc01dc03b0c9e000410f8fc928ba2ba206ece8f08a6112488290f51d3a1b14237858d02d902fe05f804b033a441a05fc3fb0096441a004c1af041e067c485931f0096441c0bf90eb081a43c4334841521ee0faca4a90af01ba02fc801800908ba04f20d7c19f12262124485931f0096441c0bf90eb081a43c420a90f707d652548578001043e3f2454e8009091a11120cfc04b220e05fc875840d21e219a420a90f707d65254ab390ae82ff01e4a4a90af0096441c1d5801d21a20884881825d0ec62b5a0a8c3fd220504e613e871f052d012e0258e8d215d012e8b990eb009643dc09c844f0882400c09ed4d921e904e60008151027245cc875804b21ee000c87894ef07da04f4b5a8f4082a304e48b990eb0caa00ec0f0804b21ee3a3cafd90f107da054487a844108ba0ed4440931f26423edc8e990b3216a04f433b82670d7e278c868822b02660b0c1e9819e82a3012c87b917321d657ec87883ed0272054410e821121a242cc33b801d00662fe20a8c0011e82113c78e9002827345cc875804b21ee083c11690b308ae20fc98f931b027257ec87883ed00b219bc7db95c321ea03a485a4139806608b4a6196688097012c8b990ea809704e4119870b0832440c02590f108ee13c4265404b827208c4857822d2166115c41f931f0e160fbc02541398e16106400190f1052e0fbc881404b8832132c262845b07a242cc09c961b0095041615d8006811b113422390f7011a43d2054cf8326f21b7c0ee86c50f724f7c351407d80f201f436a9448810b08d41048ccc80fb014c04285d50f521ed403c86d50ffe00cc03e870e810b021405481310e9d02a63ff803300f202a4029870f0a86130c36a86d3020a18e40f68797015200cc3ff815100f2014c38785430986021418f832506c21e34170817f025604cc03a806f054a1aba0bfc7ff0e1e130c24286d50da60d843ee842f02fe11bc1ee8001035e167c27380bb092905fe36a86d30ffe0b941bc8683020902a61148085806602a438380850f561e3c0bf82350162196a0bfc6d5010a517c38d4085a92a02a438380790daa1ffc019823503de082410285e907420212054c6d30daa02a40198b2081530d842cb80a882a305440bf80b70bb6554c32887e10ffe00ccaf4870e82a3014c05b85db2b061b5436987ff06c201e473081510e361d3c29982e10901054608480b68177006c0a885dd017504161b081048347215410d92ec816702cc0d0c17f030f0e3cb34417f806605fc098820503de524c11a417f80664ed477082130f9e08141c687dd071e1dc47a48aab03e105dea4f801c811b023459f416589be021e0ff878280ef0c1c2794051900e4fda017c1cb0716050c0288087005e109409a8e0f00be1dbcafa83610d4e16a437886f30afa034a017c08700a2045c0d981cb005e04ac09c89ad031a05dc1bb807704e60a4c3a2816480ef0144095818d039600bc043813903660d840bf801700ee01d40c381cd048255ba0c3c61b04e209220bfc051025626b40bb818d010e06cc0e5836109d2068412181cd2cd105de09586bd290653ca043c25d02860c940439453069657d4b0388030ee21d1c3a2942500420772043c32506c2021c31f86310c3a200cafa4087864a072c028802f05661a740438173882a0072043c32500a6) (ReplayFast.packedGroup 6 0x4d408b8361005a001401e808b217e4f84773403d800a00942e684cf03960054081813506c2007ca048595030e50241ad86dc803f009400281cb002a040c09a811b0356005c03a803d28fa007c027835b2be9013e30884c526664f8489b81d4803f01d4ab74005800a1fe200ac361002a007c08c816f0c8500960e58619004a1f2c027805901b6018c08c805f090605140d440db8396009402780590c321f2c3e3940906c203e40818135032e046c08b93af007a036c01684830116551c31c829282070d84083812902b101660e583610366017406585ae809f072c098804f035a048c0c4404f8256072c02c81450352013a067c36100ea01bc0ac404f82565b140e586190f96009424181ed00ea000a018c1cb2836010c0f585d729f2214408180250f9604ac0f6804f00de033c0188482809f072ca0d85d703d614d402194f9004a040c09581ed2a560d4ca8e804f06c2056423880d10b4a18ac2d041ed86c211d4031815883d704241df40f58b9a175c1b081cb023a13c4080810701ea017431980dd0ae218e43a696aa82070d840e585d729f2214408484d70c4e1f2c09a803d0232040c29d8415004a129c1b540f9823a072c07c815883d304742a9802b09050576624836902b9079e02993272cd1048609082d083c707a40f18009058e001a0f1c2c90d2506fe00d81c1037e2aea02cc0590e79025602c809483b30164255412380b2048a0e8c0590d2d073602c8464837b01642af415580b205520a3c059028d06ee02c82e68363016414541a980b20b62071c05901c5057e02c815e82df01640b741a180b21d720cac0590965054e02c83b8827f0164230413b80b21df2096c05904b5002e02c800a824b016423f411f80b210b2085c059084503d602c83d881e7016407a408980b20222074c0590741038602c888e81bf01641ba40d980b20ca2064c059054d017e02c805e817b01640d440bb80b21cb204dc51d023d0156191874b0b360152041c03f0e290156afa95f12cd100de14a8ace806b03cc01a84450452037c0008abf18a6071401b808300aa320a041c77500a609b422281872d8d01560008abf18a6071401a8309006e32141b38c650eea530c63b805304da599c63f86c70dbe008c1ad403780b2000463287752986014c13680e904e206b405e8c7700aa00dc61e83610ffe19ec02d84c30fa21b1c36a9409271e11843bc801b18fa31ec09d8c8280ab015401a405b84da0b9452a40558466111201bc445063e00d607984450eea01e40198037006a19ec06a809a806b1dd4222806f06c200dc0728153292a03cc019823503de44f403c8001137626f455f8c5318ca04fc61e81c500aa0144af2835309e2121463b8c7918f617c4060855d0e860f24a17811511b22374092889f116e016c434883501b2100423482eb0106038401a95d728b10156000844500f2319455f877500de0d8401b80e5292a03cc019913d00ea31fc254805502fe042a02ac001088a01e463294950eea03cc019913d2a8a4f7c26484c32d8e10d47be4037888a1dd4a4a80f3006644f403a8079000200dc0688395067e032426184552d8e015c33d8055125602ec21a922a819301643ba803701a20cfc2228075072a52540798033046a099c06481ad03f61bcc1b0800101ee04b42f484b3271e0ab41ac412d8eea111401b80f30066525411a81fb00f2034419595450002314c6328c8500360db41c0839a806f11143ba949501e600cc11a81fb27c200dc02884d3025a061e363815b80461b7a096c77501e652542228033227a01e4aa28001051a319421a8598806f03cc222803300f21dd401b867b01cf035426140378eea111407993e102fe01d4aea9495006644f411a86f301ce2964222877503f601e4aa2807500de0d8401b811d0aae4dfcade82a1265210c42754037888a1dd40fd820f00022e4401b824f2d0611540f1864c81cf03cc2228033292a1dd489e817f02b601e4aa2820f000212140738b910b32078c38c40e78eea0d8422280f327c205fca4a8033227a01d403c806f00020474073812d0215039e02c84ab01cd056e000843482b301640e586628217314c6418c652baa10d463f8c852c2202441a68159003503de0e7855881bf01e422240d380664fda048c5bd021501de403815a8033006415483008063016402184152b2653f42be839d0c5e10f466b858a802300440c380312b922cd2018c187299e00c40988bef00b200c41078187026200440d094cf236219740218b010376037c099800306c20c1c16e82890e524b8c0c880f700ee573435d9637066614a4a06805f012218cc06940df84222c0428c820f000606548c780df0e2614fc26c88c710a60f0c0d841bb85be447a0dac0590da1068610790e903d6501a008c187026200c41d580110a4204e628a8517001100461078187026200c4008936f280d0046008803d0756061c018820f00064ed400e91b1032a0fbc09c401180b2061c1d581a1041e04ac099803100060004ae991b1032a19841f78011079600742be81b5235a06ec36086c50ca656220ddc5c5160d06d622786b5160d068632495c7074d06563119178806300c40c3d5d3103d04e634e813880630164ae9821f043200c43b0900482b3072c2584031aba6086410f8223221a04c484d80312242087c10c820f04464434098909b0006)))) (q (q (ReplayFast.packedGroup 6 0x672012c039000200945e98bd500022a740e28051006e01c2028c4f9002657d425f8005006a02dc0a7941b033a0eb4021c56b20c100de131890110fa0d3a012c025006e00e427c80132bea00040218071097e001401a941b033a006c1d6856b06da0e049234043804a0c7401b80390ad25a4a01cc001011e010c01c808d00261214afa800100a22f4c5ea806900ee006a034c00117aa04bc04e8bca80a3010c01c8001004a00dc14a8051025e2b12028c00101161cfc00995f5000212fc002819d003606fc34485651771010e00080390752004c24295f5062201a40218051004a00dc14a8ac5015201c425f8005033a006c0df86890aca2502054c1c915690146021803900d200041888bd317aa2f2c08a805100360276002808b818601c2028c013090a57d40008091123601c443c84bf097a235c0ce854b178d010e00083110072023400984852bea014400d804317aa01de048891b00e221ec25e807710e600d45e384591799010e00995f5000200dc14a8043123601c443d84bd00ee21cc01a8ac108b22b1a034c001177a0a5455b40518212072c19384d6808717ec009956f127e0044a61840a8073004c242800118c2318c5e08abb0fd200e40028c5d038e010c0ce83f3085223e44328051062230e40348c59127e1064008406999820864174405180022aec0028c5d038e004c242808f00061cc49b686e08087000455d800518ba071c5e08013090a1a241e28315078e30e49b68c59011e330201cc0011576318c0468013090a57d400d81bf0072317425e8077006a315462d80a101821db422c403980261214000801b18c606fc63087e915762f04afa8039033a1a241e283c7011e585c66087392c4d00e600084bb006a02b462a4037800200dc6314025800221fc14a8c60803315a436b4013abea55bc0458f830086004cafa956f000200640ce93d300a2127c01a4019802657d4ab7836100a600040128041003200e405f8051265201a200cc01d00310096afa809d0e12009204ed5f5002655bc0288001053e01a200cd5f5004a201c3e480132ade0d84000803500d2127c14f94bf27be067411f80190fbd009601295f48087010cafa4013abea55bc04595f50066014cab7814926de3e0c01a95f500025094047809d1dc60c84009837b1daa0cc49ad409d86c204c405980e50b6640fc3af85a68127008c0544089a5da07fc0d1407b8a6203a43cb4073a0720ff4822406b800a02da025c00d016d00561b28c56801b01ac0399495002a095c3da806b002a012c1b0807b0112024c3ff828d006608d4030809d001a031c0d8409d813a063a049c06b2cd1022603d804b2aa6022203dc06b00e759a40258015051a031c3ff804b01fe0054a0480790252130c02c80ce80d701ec0e5806b06c2050c9cb8377047e01cc0c592f10b0901ee03d8053039601ac02583610a724c9c0fc81ad036605040c48075036901ee0e5806b0d8e28c403d93950c06037c0c440738f1e2cca035c06b00e6022e3ff80d280e701ac03993290f6a0054a04828f05b6554c30082792926197c3cf40738ba6381c9ef84ce80d7012c03c940901ce4e4200ad409026202d40398377002a022c04994bf00d61ecc3d6828f00a60734771406b80d604c4044804a8127022c00a804b28121ac4263408b802a59a2044cf29039606240d680ce802b01cc1bb806b0262012c3ff807d0f6a1b54369801500a6054a00ac3610fb2177c0e581990312024c0d081ad27c200a400a84d080e701ac098879d02fa033c025406b80d604c404580890f6201cc9d781e7084a28c2045c06b016a04c4a0487b50ed217d43e6408980d604c404480730f6e1e3c51881e68113022c03580b5026250241bb87ab02f2014c05e81cd011200742fa85031dc5022632e804901120bdc08e81ba80d702d4045813100960d84a0487ff0daa1b4c03e958302ee01ac04e87ab00a604fc090839f0b410276025807d293e560c3ff842b00e602749ee84f505ca04440a393e1005101ae025807d02ee1b543ff805301fe01ac09640b5845e012a04dc033036d022e192804b8116012c1b0956f019a0392047c31b00aa0c345e0830b1779022e04595f527c255ba045c04b0116050c06f408b8d8e012c12580de80f7023c7cd404b80960ddc1b095f52ade014c0a587ab0362054c29c832f0cfe1812038cac9052a2f3a025c1cb26de57d4ab780530296095c161815501921e7403985e900961ea41dd832680bf08940e9819f013643fa02ec0f90701013e06e83e28097010c3858427009e012c12e404f809e010c385801d04b9013eaf480438066138a01ec155058500c63839690805f201433c402da7be59a2012c05301fd007e1f3847901c1005627c81cb06c2506c021807100f21904072956e800b001461a87f8800b0014098802528120d847c186dd26f2134c1ad88070e0e0084a4a86df025a02d40ee801502860d2c0b18307005e1d5a00ac37b02d20b0a002c015039600140d9813506c201742c28095004a060c2e680f50bae573c0c080312812007c1ab83df0069007e002805d039606cc09a810700f600940c18361081201641d881ad29e6043ca2b8cfb0f8e1c9cb15802302c900560128005036601741b084090bae00a2002c025002a040c0e5800501ea17342eb80f30062044c0144005804a005400f81cb0206) (ReplayFast.packedGroup 6 0x31c42ae8036802f01546538c5f0022014c1b080f70a86005c0138caf08fa246c11b823f10ea539c625409d80aa0014653406780f231c202acc5f00ce015418c8cac80ab019c02a830b187d019e033809d2d66006a04ec00d2d7632ba033c09d00ce326c2b0801318e102769a4809d2bdd019e2fd966900ce353c0468367001a32ba04ed349001a0232049c02f0f6d0206018809f1901010637380412c69001e0f1800705aa0202048c01100a650d4032406980d20042047c51109fe4b1a034c131012211ac084800d01220404083800506c201e40378129020605043198069011e0d8431983e106c218cc1df84c3049d023e03c806f06c204a40a082e280d304a407d809301ba13341718069006e00a42b58567168d01a665e879308ce01a42b3808f0506544447c88d10f2a1cd42da85248127003cada803702d632f43c9846700d20a0c04781c7018a1cd42da92b125be0fc42934091801a00cc36e408f8ff613ea046c36506c6006a044c63d0111022e0008bd6811318b42c9408782720912040c2bf05ae4272003c009000e0af40f140778e6601ce0188acd014a2a6a038c66d2d7101a60348319196901a6659830f1991015e02b966880830104373406580ca0004b548c7318ea2af40028c6f292e314426a86210186572c6348c6b18da141ca1e406580025aa463a801b06e60e0405b828520ad016e63a8c6f0122314202bc01100ae0c9422f405780ca016c02b4065802201a41b3822900c9019e242849b2ad20d42032c06500220004a618351164a019a034c06500022aec0e38c5f095a004418f8c39066e15b4033c0791dd1016e008831f0002016c0328309001a004c00d81bf1dd2126c2b6860f11f22404492887d177630e462f868702c1019600084a480b71fd43f88c5e80af0004057405180265512024c0010035010e34a82588077010c62440318142028c00d401980f20064a4a8031004a44f401d86d52cd100eea4a801900f200c401282350f6a1ebc063821b0571009632b802480631ebc3d4818d072500be01780310f6a0974006803b050a02dc371903718e62e541b48d1c80771da4017817f0062003405b803b050a00043718c7280771b4c017817f0daa00e459080490c7200dc1b0817f03a200ea024c0370f521b4c1b0817f0daa1ebc2a4813f00770004008807d06b900be01987690f5e1ea406c8657004a00cc02487b50f5e1ea406c8657004a00ec5768033005e140a01dc03b22e61ebc3d480d90cae0094018818d0cf2038c0f9819a80771ebc3d480d90cae009434280310b3a17542e785db007614ac01b818d0cf200cc0b6817508f6115491392170a7e35bc5c78d710766357201dc5cf22e61ebc3d480d90cae00943da86790a6e573409340318f5e1ea41f5803b0062195c028403187d61ebc3d480570baa5024a0d805b004600dc2cc803100ca04940858599006e0facaa385f50a9a01cc0f9807e80b70fac02b85d52836016a02bc3eb00ae551402dc03727e608041ff921280af00ec1f5836106aa1b5438386d30216177c1cf8036807709741f5803b0e16012601784ca807706341f5803b28361ebc3d480d90cae0d84085813b0e9200dc362806706fd00ee1f595450b9e17543d783eb006e063433c803309960fac0b6837e805f09742ea941b0f6a064c017803304f213bc0f98af8806f079401b959300761da401b803b0bea410401d920f03ca1b6c01a86c526a900ee90781e500924e9c8a781db006e1bfc019870d0e0e48e4008803b2432103c340827b2d5e07440448092809300dc024914f233e085c0088235082600cc034920e809307947b44037806e52548a7403783c2004401b920f00ee01c410780010e3100de009922900ae0d6c22a80570de200dc91480d7208219c4024405783ca51240008039026e48a201bc081241e016c91c922903ca00040298701159603fc02b8abb100e1ffc56480bf006e2b3c00d80870b3a0ebc9a4958f2d6e2ae2043d237282a168c5634081806a01de1d592290a1a113ca6c904080e348a4100805b80b645cc907405b8066016c8cf8011041e08c48a7806988ae20fc98d9669233e097ca6195a12bf6486202dc22d0021014606c8024809f11d4027403d807a095a021c15d0659010616a8104807330d43b44037ad622aea012c0330d590086019825d006e1bcca12880306c2008436c8325004900de40183610c6e18b430e401986c218b431b8086802701e4008d5f500261c2c00c95f52ade0d8402986d30daa004402082030d9a016a008c0192bea052c02986d5006a1b4c009804b006e55bc1b0800106220c9c01c84bf097610ec0018149082a091c2f687a90f6a02ec008837105da03c201cc03700320c9c00083112bea014c01a804b001a55bc1b08039032a4ea45c880012986004402140398296014c369804b0002003400d80392986016c00887510cfa010eb0e814f207500e667582090f561e3c3d4861f027a10ec38b85ec806f006400995f506c21c2c1e6402590060204363861c803357d400c8803002655bc1b0805326f23e0c01181dd09be18a40404019802657d4000803909f20094630801918ba12fc0028035016e506c0ce83ad0ee6010a00cc001004a318463180391576071c13188f9124a15a43978bc10026121404783372c7600642c08c390e721a2462c811b0472)) (q (ReplayFast.packedGroup 6 0x17242f281a9003a0262007c009000b001400740198002002440080170c32567400c811b026a1a740334017839e0002007c08302690036001861902be4caa000c0130016000c006801b0a06132c04d80b7006a0004010800f002e1e2cb3080728037002412e87fd0022003400180090d0a195c34f850309965a449a680b7006a0004013800f0cf2006c3c580311662070c2dd87f71581007e1b081ae803b0d8434a400f8006420c00e9015001e023484383fd0d92003c28a9088803b3a34843800f003a0ff4841401d80523a3400783ab003a1dac010401d9d1a003c1d583eb16aa093a007c01d1ffe422400782df2029007600e8036801f57b482e400b8dba000e00f8023097600acaa2800d06c200240bf86d30daa12f438686f10006091c01680bd025a054c17287890f1a002c03d82530076003c936402d802200ac36986d506c21b343e8801f0e1a008c25d870b00120354a4a80848057008c3788003005a120c06581ad003e12ec25e870b06c200240f480590056010c3bb9545008e097401a800f141d00b6362815b003f00cc01180030de2217c38787ff017e106c00f402980f20082011c01100f2008401183eb000600ccaa2824e80470fac001870b2bd2008c261806b00e200140018035000200242cc8773072210fc1cd402387d6008a00fc003004200cc12740038026000c004801f27b600fc9b78256803f002400f83e10de200a49768755005a02c40204029a82200a2016c009003e0f8401982f5007a000c1b0802d266e21540b88729005e137c36285c7035a515c15a402f801205c499b83610cbe00ac0d78257012a171a00fc00306c200a4340806d28225abc7ee87b90de20344363819502b6171ca5f80970de20d840ca815b01fe00cc52c95e50012047400f8b4925d610f2001c01100f2000c01980292822011452c937e803f016407c400380061c3420795471632007a001c0030e1a1c1c0248153005d01263a8836103a2056c363800900661d5420787b9091d00a60198028808b15341b0800900da5abc378815300560172020c70d005f047c0ad40219dd200440008021001a01f4025801b18d200240bf84d5006a0a1401785c120850086171802100c900de004949305b50076098801d008a013c02095ed230a010401b82d5259d0106020917302621d7a020c151009257dc03081312bda076c028822d04ba010402692d280a304c48b98054809304c4af6917300a201248c4405182620184af681db00b6014c02b804100a2023a02dd17304ba2b5c389805b05aa015c9134053826245cc12e8ad700c2076c029805babda57dc8c3917304ba0104026c069009a077c075871500f25b1404a808103ad014e325813100020b5402b805309ee02cc81f40538c9621144208909101a0f540c286090f36485c37f823b081a09da027c045003a45ccaf6804e80a30134086404f826209743af823515ad012696a82d52459011600e868d003a45cc00485b2803b004400e82270012482c8b482d5252100760088053008a08c40248271034a06cc066823322d2482c16990e1007e007415d91e28093069c022c01100530024247402389861c349d8401d81d6077c0ec826a802b13144b4400b814e02e4076805e8013024cae48011064a0024008831f00d2007400582e30002008c01a8009000a127c045817b00660c2433286670e82122c39d8028801700240068f830016024c00e80230de600cc044935b04e21b1c195815b049e0242005d3df0d8e0024006815b00220054049801d0012002ca77403d8d8e18ecb5285c6802b07eca6140098022008c019803d0da61b541928131164212140048001004600f4008807d00fe0c9402880330612006c64a8c69002a315c5618b250fea3244af28c8701822092004c023007a004403e8051016e0c940048001003603f40224009809e002407e8048809f01dc399878119050116a0d80871ff900f6011809d00a200ccaf4803d2bca3e0c02283810612000401a8063050a2af463a8c672a7a314201ec011045e014404e809f2bd2008c02283810e0e1c3424280330612000400d805b026204cc037812b058600f4027839a813f0c7c008409d80a2008c0498045070200cc04886cb248649941fe926081275514028c05100390226114801080af01a40ab40238046015a031d5bd073500b631c81ff0111008e01189690db9008e011958d00c605cc0164063ab1a079c36e880128f500b601684c4803f018c0de400b83964ca4362930d0016007a046d5f50cae08b4ac684ae8103077c99c86af0a560532033c0690371013e0c8804e80ab097456b40178022005c18f9669004e32b400b8011059e326c02a856500cd0156008801703ee014c13881b305fe01546538c5f15960714a5487d10e7252aca5c8027195a0c640558caf2812577c049402780aa329c0088575002f004400b8325004e01546538c5f195a1fd4a04801b0382005c184808d1776150c040887b1926172c41886b71941020602a8ca72766009e00b8caf00aa329c0088005064a2b2c00d85e7195a0e043988081016e415a00bcc3f18be0c2cb348acb013a006c00b8c93004e027c0178055194e027456596690036005c64980272766027e07d801b18be32bc2f385c3123621ec418808102cd009e04e801b00aa329cb3480171926004427880791936) (q (ReplayFast.packedGroup 2 0x2400080392a3e0094001848f0021000e0008039000a002c15986390e4618c41578003039e4ea4662801f00ea08fc23e93df0f960054006400b81d603bc00493b9000100160098001039e003c17c800100120014ace800a801f002400b8a7d0236551400180012656131400480190c324bb4182800f10a2) (ReplayFast.packedGroup 0 0xc004949500020ae40038069070210fc9d94003800a002c15987230c72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34080 : (runProg 6 (evenMask 217) (s34080,get4 s34080 0) p34080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h68 h72 h76 h86 h88 h90 h96 h102 h108 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3293 127),(R Z6896 u108 108),(R u1 Z3 1)⟩,⟨Z960,Z4484,Z7639,Z960⟩,⟨(R Z1840 u4 4),(R Z5278 u102 102),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2467,Z5868,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z201 1),Z3632,Z7016,(R u1 Z201 1)⟩,⟨(R u24 Z1189 24),Z4700,Z7741,(R u24 Z1189 24)⟩,⟨Z2028,(R (R Z5387 u86 86) u102 102),Z2028,Z2028⟩,⟨(R u113 Z2636 113),(R Z6151 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3764,(R Z7164 u108 108),(R u76 Z486 76)⟩,⟨Z1389,(R (R Z4856 u72 72) u96 96),Z1389,Z1389⟩,⟨Z2140,(R Z5656 u96 96),Z2140,Z2140⟩,⟨(R u24 Z2878 24),Z6304,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z715,Z4144,Z7269,Z715⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5138 u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2313,Z5788,Z2313,Z2313⟩,⟨(R u63 Z3127 63),Z6556,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3392,Z6921,(R u65 Z25 65)⟩,⟨Z985,(R Z4548 u96 96),(R Z7662 u108 108),Z985⟩,⟨Z1874,(R Z5314 u86 86),Z1874,Z1874⟩,⟨(R u49 Z2510 49),Z6051,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z262,Z3660,Z7042,Z262⟩,⟨Z1235,(R (R Z4773 u72 72) u96 96),(R Z7767 u122 122),Z1235⟩,⟨Z2044,(R Z5409 u86 86),Z2044,Z2044⟩,⟨Z2684,Z6186,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z551 79),Z3854,(R Z7187 u122 122),(R u79 Z551 79)⟩,⟨Z1429,(R Z4876 u72 72),Z1429,Z1429⟩,⟨Z2156,(R (R Z5718 u96 96) u102 102),Z2156,Z2156⟩,⟨(R u113 Z2952 113),Z6416,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z742 79),Z4228,Z7340,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5162 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2350,(R Z5805 u102 102),Z2350,Z2350⟩,⟨Z3200,Z6591,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3489,(R Z6977 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1064,(R Z4600 u102 102),Z7689,Z1064⟩,⟨Z1925,(R Z5350 u86 86),Z1925,Z1925⟩,⟨(R u113 Z2535 113),(R Z6082 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3691,Z7101,(R u15 Z309 15)⟩,⟨(R u26 Z1293 26),(R (R Z4791 u72 72) u86 86),(R Z7808 u108 108),(R u26 Z1293 26)⟩,⟨(R Z2077 u102 102),(R Z5458 u96 96),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6214 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z646 79),Z3882,(R Z7222 u108 108),(R u79 Z646 79)⟩,⟨Z1493,(R Z4895 u72 72),Z1493,Z1493⟩,⟨Z2192,(R Z5741 u96 96),Z2192,Z2192⟩,⟨(R u63 Z3025 63),Z6460,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4284 u86 86),Z7434,(R u15 Z761 15)⟩,⟨(R Z1761 u102 102),(R (R Z5197 u86 86) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2366,Z5824,Z2366,Z2366⟩,⟨(R u63 Z3238 63),Z6640,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,(R Z6996 u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1130 24),Z4648,(R Z7713 u108 108),(R u24 Z1130 24)⟩,⟨Z1981,(R (R Z5371 u86 86) u96 96),Z1981,Z1981⟩,⟨(R u113 Z2577 113),Z6112,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3726,Z7130,(R u1 Z423 1)⟩,⟨(R u26 Z1311 26),(R Z4809 u72 72),(R Z7850 u122 122),(R u26 Z1311 26)⟩,⟨Z2112,Z5506,Z2112,Z2112⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z6246,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨Z693,(R (R Z4016 u72 72) u102 102),Z7244,Z693⟩,⟨Z1510,(R Z5078 u86 86),Z1510,Z1510⟩,⟨Z2247,Z5764,Z2247,Z2247⟩,⟨Z3088,Z6500,Z3088,Z3088⟩⟩,⟨⟨Z864,Z4352,(R Z7587 u122 122),Z864⟩,⟨Z1812,Z5245,Z1812,Z1812⟩,⟨Z2397,Z5843,Z2397,Z2397⟩,⟨(R u127 Z3261 127),(R Z6680 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z6904,(R u1 Z7 1)⟩,⟨Z966,Z4500,Z7644,Z966⟩,⟨Z1845,Z5286,Z1845,Z1845⟩,⟨Z2476,Z5914,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z225 65),Z3639,(R Z7021 u122 122),(R u65 Z225 65)⟩,⟨(R u24 Z1193 24),Z4716,(R Z7747 u122 122),(R u24 Z1193 24)⟩,⟨Z2032,(R Z5393 u86 86),Z2032,Z2032⟩,⟨Z2667,Z6158,Z2667,Z2667⟩⟩,⟨⟨(R u76 Z498 76),Z3774,Z7173,(R u76 Z498 76)⟩,⟨Z1394,(R Z4860 u72 72),Z1394,Z1394⟩,⟨Z2144,Z5683,Z2144,Z2144⟩,⟨(R u118 Z2896 118),Z6320,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z719,Z4160,Z7275,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5147 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2327,(R Z5792 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R Z6566 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,Z6937,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4564,(R Z7668 u108 108),(R u68 Z1004 68)⟩,⟨Z1894,(R Z5319 u86 86),Z1894,Z1894⟩,⟨(R u49 Z2521 49),Z6058,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨Z270,Z3668,Z7046,Z270⟩,⟨Z1273,(R Z4778 u72 72),(R Z7777 u108 108),Z1273⟩,⟨Z2048,(R Z5413 u86 86),Z2048,Z2048⟩,⟨Z2691,Z6194,Z2691,Z2691⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z3862,Z7193,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1447,(R Z4880 u72 72),Z1447,Z1447⟩,⟨Z2167,(R (R Z5723 u96 96) u102 102),Z2167,Z2167⟩,⟨(R u113 Z2958 113),(R Z6432 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4254 u86 86),Z7374,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5173,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2354,(R Z5809 u102 102),Z2354,Z2354⟩,⟨(R u118 Z3211 118),Z6604,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,Z6982,(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),(R Z4608 u102 102),Z7693,(R Z1072 u86 86)⟩,⟨Z1931,(R Z5356 u86 86),Z1931,Z1931⟩,⟨Z2541,Z6087,Z2541,Z2541⟩⟩,⟨⟨(R u79 Z340 79),Z3701,Z7107,(R u79 Z340 79)⟩,⟨(R u26 Z1297 26),(R (R Z4795 u72 72) u86 86),(R Z7822 u122 122),(R u26 Z1297 26)⟩,⟨(R Z2081 u72 72),(R Z5462 u96 96),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u113 Z2738 113),Z6219,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z657 79),(R Z3938 u102 102),Z7228,(R u79 Z657 79)⟩,⟨Z1497,(R Z4901 u72 72),Z1497,Z1497⟩,⟨Z2212,(R Z5749 u96 96),Z2212,Z2212⟩,⟨(R u127 Z3050 127),(R Z6474 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4298 u86 86),(R Z7439 u108 108),(R u15 Z768 15)⟩,⟨Z1770,(R Z5201 u86 86),Z1770,Z1770⟩,⟨Z2375,Z5828,Z2375,Z2375⟩,⟨(R u127 Z3249 127),(R Z6656 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,Z7001,(R u65 Z128 65)⟩,⟨Z1168,Z4660,Z7719,Z1168⟩,⟨Z1999,(R Z5375 u86 86),Z1999,Z1999⟩,⟨(R u49 Z2597 49),Z6128,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3735,Z7134,(R u65 Z437 65)⟩,⟨Z1366,(R (R Z4827 u72 72) u96 96),Z1366,Z1366⟩,⟨Z2121,(R Z5605 u96 96),Z2121,Z2121⟩,⟨(R u63 Z2820 63),Z6260,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z697,(R Z4030 u72 72),Z7250,Z697⟩,⟨Z1514,(R Z5082 u86 86),Z1514,Z1514⟩,⟨Z2254,Z5772,Z2254,Z2254⟩,⟨Z3095,Z6524,Z3095,Z3095⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4428 u96 96),(R Z7604 u122 122),(R (R Z912 u86 86) u90 90)⟩,⟨Z1817,(R Z5261 u96 96),Z1817,Z1817⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z6691,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3322,Z6908,(R u1 Z12 1)⟩,⟨(R u24 Z971 24),(R (R Z4520 u96 96) u102 102),Z7648,(R u24 Z971 24)⟩,⟨(R u68 Z1854 68),Z5294,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2494,Z6031,Z2494,Z2494⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R Z7027 u108 108),(R u65 Z233 65)⟩,⟨(R u24 Z1197 24),(R Z4751 u72 72),(R Z7753 u122 122),(R u24 Z1197 24)⟩,⟨Z2036,(R Z5399 u86 86),Z2036,Z2036⟩,⟨Z2671,(R Z6167 u122 122),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z525 15),Z3799,Z7178,(R u15 Z525 15)⟩,⟨Z1399,(R Z4865 u72 72),Z1399,Z1399⟩,⟨Z2148,(R Z5709 u96 96),Z2148,Z2148⟩,⟨Z2912,(R Z6348 u122 122),Z2912,Z2912⟩⟩,⟨⟨Z723,Z4176,(R Z7284 u108 108),Z723⟩,⟨(R u24 Z1617 24),Z5152,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2339,(R Z5796 u102 102),Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6572,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,Z6960,(R u1 Z40 1)⟩,⟨(R u68 Z1012 68),Z4574,(R Z7673 u108 108),(R u68 Z1012 68)⟩,⟨Z1912,(R Z5323 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2527 113),Z6065,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3680,Z7065,(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1283 u90 90),(R Z4782 u72 72),(R (R Z7790 u108 108) u122 122),(R Z1283 u90 90)⟩,⟨Z2052,(R Z5417 u86 86),Z2052,Z2052⟩,⟨Z2696,Z6200,Z2696,Z2696⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z3868,(R Z7201 u122 122),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1478,(R Z4886 u72 72),Z1478,Z1478⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5729 u96 96),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u26 Z2978 26),(R Z6446 u122 122),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4269 u86 86) u96 96),(R Z7389 u108 108),(R u79 Z750 79)⟩,⟨Z1733,Z5178,Z1733,Z1733⟩,⟨Z2358,(R Z5813 u102 102),Z2358,Z2358⟩,⟨(R u118 Z3218 118),Z6614,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z6986,Z88⟩,⟨(R u24 Z1078 24),Z4624,Z7699,(R u24 Z1078 24)⟩,⟨Z1939,(R (R Z5363 u86 86) u96 96),Z1939,Z1939⟩,⟨(R u49 Z2549 49),(R Z6098 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3710,(R Z7117 u122 122),(R u79 Z346 79)⟩,⟨(R u26 Z1301 26),(R Z4800 u72 72),Z7827,(R u26 Z1301 26)⟩,⟨Z2087,Z5470,Z2087,Z2087⟩,⟨(R u113 Z2745 113),Z6223,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z669,(R (R Z3988 u72 72) u86 86),Z7235,Z669⟩,⟨Z1502,Z5066,Z1502,Z1502⟩,⟨(R Z2236 u108 108),(R Z5754 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),Z6483,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4312 u86 86),(R Z7480 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1788,(R Z5205 u86 86),Z1788,Z1788⟩,⟨Z2381,Z5833,Z2381,Z2381⟩,⟨(R u127 Z3253 127),Z6664,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3596,Z7006,(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1180 u88 88),Z4676,(R (R Z7726 u108 108) u122 122),(R Z1180 u88 88)⟩,⟨Z2007,(R Z5379 u86 86),Z2007,Z2007⟩,⟨(R u113 Z2621 113),Z6135,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3745,(R Z7144 u122 122),(R u65 Z447 65)⟩,⟨Z1371,(R (R Z4838 u72 72) u96 96),Z1371,Z1371⟩,⟨Z2131,Z5613,Z2131,Z2131⟩,⟨(R u127 Z2840 127),(R Z6276 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z705,(R Z4040 u72 72),Z7257,Z705⟩,⟨(R u26 Z1518 26),(R Z5086 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2264 u12 12),Z5776,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6539,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z922,Z4444,Z7619,Z922⟩,⟨Z1821,(R Z5266 u96 96),Z1821,Z1821⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5856,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6706 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R Z6912 u108 108),(R u65 Z21 65)⟩,⟨(R u24 Z977 24),(R Z4536 u96 96),(R Z7655 u108 108),(R u24 Z977 24)⟩,⟨(R u68 Z1863 68),Z5299,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2503 u108 108),Z6036,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z244,Z3652,(R Z7035 u122 122),Z244⟩,⟨(R u24 Z1201 24),(R Z4761 u72 72),(R Z7759 u108 108),(R u24 Z1201 24)⟩,⟨Z2040,(R Z5404 u86 86),Z2040,Z2040⟩,⟨Z2679,Z6172,Z2679,Z2679⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3829,Z7182,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1407 26),(R (R Z4871 u72 72) u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2152,(R Z5713 u96 96),Z2152,Z2152⟩,⟨(R u49 Z2927 49),Z6410,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4192 u86 86),(R Z7291 u122 122),(R u15 Z730 15)⟩,⟨Z1659,(R Z5158 u102 102),Z1659,Z1659⟩,⟨Z2345,(R Z5800 u102 102),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z6583 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z6972,(R u1 Z44 1)⟩,⟨Z1025,Z4588,(R Z7679 u108 108),Z1025⟩,⟨(R Z1919 u102 102),(R (R Z5341 u86 86) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2531 113),Z6072,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3686,Z7096,(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1289 26),(R (R Z4787 u72 72) u86 86),(R Z7803 u108 108),(R u26 Z1289 26)⟩,⟨Z2061,(R Z5454 u96 96),Z2061,Z2061⟩,⟨Z2700,Z6208,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z621 15),Z3878,Z7218,(R u15 Z621 15)⟩,⟨Z1482,(R Z4891 u72 72),Z1482,Z1482⟩,⟨(R Z2187 u122 122),(R Z5736 u96 96),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3018,Z6454,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z754 79),(R Z4276 u86 86),(R Z7396 u122 122),(R u79 Z754 79)⟩,⟨Z1737,Z5188,Z1737,Z1737⟩,⟨Z2362,Z5819,Z2362,Z2362⟩,⟨(R u63 Z3232 63),(R Z6627 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z6992,(R u1 Z104 1)⟩,⟨(R u24 Z1088 24),Z4634,Z7706,(R u24 Z1088 24)⟩,⟨(R Z1950 u54 54),(R (R Z5367 u86 86) u96 96),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2570 113),Z6103,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3721,(R Z7123 u108 108),(R Z375 u4 4)⟩,⟨(R u26 Z1305 26),(R Z4805 u72 72),(R (R Z7836 u108 108) u122 122),(R u26 Z1305 26)⟩,⟨Z2107,Z5496,Z2107,Z2107⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z6232 u122 122),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨Z689,(R Z4004 u72 72),Z7240,Z689⟩,⟨(R u26 Z1506 26),(R Z5073 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2241,(R Z5758 u102 102),Z2241,Z2241⟩,⟨Z3071,(R Z6492 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4336 u102 102),(R Z7573 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1798,Z5212,Z1798,Z1798⟩,⟨Z2390,Z5838,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z6675 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3616,(R Z7011 u108 108),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1185 24),Z4688,Z7734,(R u24 Z1185 24)⟩,⟨Z2016,(R (R Z5383 u86 86) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2632 113),Z6144,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z455,Z3760,(R Z7158 u108 108),Z455⟩,⟨Z1381,(R (R Z4852 u72 72) u96 96),Z1381,Z1381⟩,⟨Z2136,Z5636,Z2136,Z2136⟩,⟨(R u127 Z2849 127),(R Z6290 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z711,(R Z4126 u86 86),Z7262,Z711⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5118 u102 102),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2295,Z5781,Z2295,Z2295⟩,⟨(R Z3122 u108 108),Z6548,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z949,Z4460,(R Z7631 u122 122),Z949⟩,⟨Z1829,Z5273,Z1829,Z1829⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5860,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),Z6889,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3295 127),(R Z6900 u122 122),(R u1 Z4 1)⟩,⟨Z961,Z4488,Z7640,Z961⟩,⟨(R Z1842 u4 4),(R Z5279 u102 102),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2471,Z5871,Z2471,Z2471⟩⟩,⟨⟨(R u1 Z212 1),Z3633,(R Z7017 u108 108),(R u1 Z212 1)⟩,⟨(R u24 Z1190 24),Z4704,Z7742,(R u24 Z1190 24)⟩,⟨Z2029,(R (R Z5388 u86 86) u102 102),Z2029,Z2029⟩,⟨Z2645,(R Z6152 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u76 Z489 76),Z3765,(R (R Z7166 u108 108) u122 122),(R u76 Z489 76)⟩,⟨Z1390,(R (R Z4857 u72 72) u96 96),Z1390,Z1390⟩,⟨Z2141,(R Z5661 u96 96),Z2141,Z2141⟩,⟨(R Z2880 u54 54),Z6306,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z716,(R Z4148 u96 96),(R Z7271 u122 122),Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5139 u96 96) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2318,(R Z5789 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z6558,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3395,Z6929,(R u65 Z26 65)⟩,⟨(R u24 Z988 24),(R Z4552 u96 96),Z7663,(R u24 Z988 24)⟩,⟨Z1885,(R (R Z5316 u86 86) u96 96),Z1885,Z1885⟩,⟨(R u49 Z2514 49),Z6052,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z263,Z3661,Z7043,Z263⟩,⟨(R u26 Z1236 26),(R Z4774 u72 72),Z7769,(R u26 Z1236 26)⟩,⟨Z2045,(R Z5410 u86 86),Z2045,Z2045⟩,⟨Z2686,Z6188,Z2686,Z2686⟩⟩,⟨⟨(R u79 Z555 79),Z3858,Z7190,(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),(R Z4877 u72 72),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2157,(R (R Z5719 u96 96) u102 102),Z2157,Z2157⟩,⟨(R u113 Z2953 113),Z6424,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z743 79),Z4232,Z7350,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5163 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2351,(R Z5806 u102 102),Z2351,Z2351⟩,⟨(R Z3201 u54 54),Z6592,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3491,Z6978,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1069,(R Z4602 u102 102),Z7690,Z1069⟩,⟨Z1926,(R (R Z5352 u86 86) u96 96),Z1926,Z1926⟩,⟨(R u113 Z2536 113),(R Z6083 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3692,(R Z7102 u108 108),(R u15 Z315 15)⟩,⟨(R u26 Z1294 26),(R (R Z4792 u72 72) u86 86),(R (R Z7811 u108 108) u122 122),(R u26 Z1294 26)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5459 u96 96),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6215 u108 108),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z647 79),Z3883,Z7224,(R u79 Z647 79)⟩,⟨Z1494,(R Z4897 u72 72),Z1494,Z1494⟩,⟨Z2193,(R Z5742 u96 96),Z2193,Z2193⟩,⟨(R u63 Z3037 63),Z6464,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4288 u86 86),Z7435,(R u15 Z762 15)⟩,⟨Z1762,(R Z5198 u86 86),Z1762,Z1762⟩,⟨Z2367,Z5825,Z2367,Z2367⟩,⟨(R u63 Z3241 63),Z6644,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3572,Z6997,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1133 24),Z4652,Z7714,(R u24 Z1133 24)⟩,⟨Z1983,(R (R Z5372 u86 86) u96 96),Z1983,Z1983⟩,⟨Z2594,Z6118,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z424 1),Z3729,Z7131,(R u1 Z424 1)⟩,⟨(R u26 Z1314 26),(R Z4810 u72 72),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2113,(R Z5598 u96 96),Z2113,Z2113⟩,⟨Z2806,Z6248,Z2806,Z2806⟩⟩,⟨⟨Z694,(R Z4020 u72 72),Z7245,Z694⟩,⟨(R u26 Z1511 26),(R (R Z5079 u86 86) u102 102),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2248,Z5766,Z2248,Z2248⟩,⟨Z3091,Z6504,Z3091,Z3091⟩⟩,⟨⟨(R u26 Z875 26),Z4354,Z7590,(R u26 Z875 26)⟩,⟨Z1813,(R Z5258 u96 96),Z1813,Z1813⟩,⟨(R Z2398 u102 102),Z5845,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3262 127),(R (R Z6686 u108 108) u122 122),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z6905,(R u1 Z8 1)⟩,⟨Z967,Z4504,Z7645,Z967⟩,⟨Z1847,Z5288,Z1847,Z1847⟩,⟨Z2477,Z5915,Z2477,Z2477⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R Z7022 u108 108),(R u65 Z226 65)⟩,⟨(R u24 Z1194 24),Z4720,(R Z7749 u108 108),(R u24 Z1194 24)⟩,⟨Z2033,(R Z5394 u86 86),Z2033,Z2033⟩,⟨Z2668,Z6159,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z500 76),Z3793,Z7175,(R u76 Z500 76)⟩,⟨(R u26 Z1395 26),(R Z4861 u72 72),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2145,Z5688,Z2145,Z2145⟩,⟨(R u118 Z2897 118),(R Z6331 u108 108),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z720,Z4164,(R Z7277 u122 122),Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5148 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2328,(R Z5793 u102 102),Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z6567 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z6939,(R u65 Z32 65)⟩,⟨Z1005,Z4565,Z7669,Z1005⟩,⟨Z1896,(R Z5320 u86 86),Z1896,Z1896⟩,⟨(R u49 Z2524 49),Z6059,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z271,Z3671,(R Z7048 u108 108),Z271⟩,⟨Z1274,(R Z4779 u72 72),Z7779,Z1274⟩,⟨Z2049,(R Z5414 u86 86),Z2049,Z2049⟩,⟨Z2692,Z6195,Z2692,Z2692⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z3863,Z7195,(R u76 (R u68 Z599 68) 76)⟩,⟨Z1468,(R Z4881 u72 72),Z1468,Z1468⟩,⟨Z2169,(R Z5726 u96 96),Z2169,Z2169⟩,⟨(R Z2961 u122 122),Z6436,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4256 u86 86),(R Z7378 u108 108),(R u79 Z747 79)⟩,⟨Z1712,Z5174,Z1712,Z1712⟩,⟨Z2355,(R Z5810 u102 102),Z2355,Z2355⟩,⟨(R u118 Z3212 118),Z6608,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,Z6983,(R u65 Z69 65)⟩,⟨(R Z1074 u86 86),(R Z4612 u102 102),Z7694,(R Z1074 u86 86)⟩,⟨Z1933,(R Z5360 u86 86),Z1933,Z1933⟩,⟨(R u49 Z2543 49),Z6088,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3703,Z7111,(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),(R (R Z4796 u72 72) u86 86),(R Z7823 u108 108),(R u26 Z1298 26)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5463 u96 96),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u113 Z2739 113),Z6220,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z3980 u72 72),Z7229,(R u79 Z658 79)⟩,⟨Z1499,(R Z5057 u86 86),Z1499,Z1499⟩,⟨Z2214,(R Z5750 u96 96),Z2214,Z2214⟩,⟨(R u127 Z3051 127),(R Z6476 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4300 u86 86),Z7441,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1771,(R Z5202 u86 86),Z1771,Z1771⟩,⟨Z2377,Z5829,Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z6659,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7002,(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),Z4664,(R Z7722 u122 122),(R Z1176 u88 88)⟩,⟨Z2001,(R Z5376 u86 86),Z2001,Z2001⟩,⟨(R u49 Z2598 49),Z6130,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3738,(R Z7136 u122 122),(R u65 Z440 65)⟩,⟨Z1367,(R Z4828 u72 72),Z1367,Z1367⟩,⟨Z2122,(R Z5606 u96 96),Z2122,Z2122⟩,⟨(R u63 Z2826 63),Z6264,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z702,(R Z4032 u72 72),(R Z7252 u108 108),Z702⟩,⟨Z1515,(R Z5083 u86 86),Z1515,Z1515⟩,⟨Z2256,Z5773,Z2256,Z2256⟩,⟨Z3096,(R Z6532 u122 122),Z3096,Z3096⟩⟩,⟨⟨(R Z914 u90 90),Z4432,(R Z7611 u122 122),(R Z914 u90 90)⟩,⟨Z1818,(R Z5262 u96 96),Z1818,Z1818⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5853,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),Z6692,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,Z6909,(R u1 Z18 1)⟩,⟨Z972,(R Z4524 u96 96),Z7649,Z972⟩,⟨Z1856,Z5296,Z1856,Z1856⟩,⟨Z2495,Z6032,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z237 65),Z3647,(R Z7028 u108 108),(R u65 Z237 65)⟩,⟨(R u24 Z1198 24),(R (R Z4752 u72 72) u86 86),(R Z7754 u108 108),(R u24 Z1198 24)⟩,⟨Z2037,(R Z5400 u86 86),Z2037,Z2037⟩,⟨Z2672,(R Z6168 u122 122),Z2672,Z2672⟩⟩,⟨⟨(R u15 Z530 15),Z3800,Z7179,(R u15 Z530 15)⟩,⟨Z1401,(R (R Z4868 u72 72) u102 102),Z1401,Z1401⟩,⟨Z2149,(R Z5710 u96 96),Z2149,Z2149⟩,⟨(R u49 Z2920 49),Z6402,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z726 15),Z4180,(R (R Z7286 u108 108) u122 122),(R u15 Z726 15)⟩,⟨(R u24 Z1623 24),Z5153,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2342,(R Z5797 u102 102),Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z6576,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,Z6967,(R u1 Z41 1)⟩,⟨(R u68 Z1016 68),Z4576,Z7674,(R u68 Z1016 68)⟩,⟨Z1913,(R Z5324 u86 86),Z1913,Z1913⟩,⟨(R u113 Z2528 113),Z6067,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3682,(R Z7067 u122 122),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1285 u90 90),(R Z4783 u72 72),Z7797,(R Z1285 u90 90)⟩,⟨Z2053,(R Z5432 u96 96),Z2053,Z2053⟩,⟨Z2697,Z6202,Z2697,Z2697⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z3873,Z7215,(R u76 (R u68 Z608 68) 76)⟩,⟨Z1479,(R Z4887 u72 72),Z1479,Z1479⟩,⟨(R Z2184 u108 108),(R Z5731 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u26 Z2981 26),(R Z6447 u122 122),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4270 u86 86) u96 96),(R (R Z7391 u108 108) u122 122),(R u79 Z751 79)⟩,⟨Z1734,Z5179,Z1734,Z1734⟩,⟨Z2359,(R Z5816 u102 102),Z2359,Z2359⟩,⟨Z3219,Z6616,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3519,(R Z6987 u108 108),(R u1 Z101 1)⟩,⟨(R u24 Z1079 24),Z4628,(R Z7700 u108 108),(R u24 Z1079 24)⟩,⟨Z1942,(R (R (R Z5364 u86 86) u96 96) u102 102),Z1942,Z1942⟩,⟨(R u49 Z2550 49),(R Z6099 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3716,Z7118,(R Z349 u72 72)⟩,⟨(R u26 Z1302 26),(R (R Z4802 u72 72) u96 96),(R Z7829 u122 122),(R u26 Z1302 26)⟩,⟨Z2096,(R Z5477 u102 102),Z2096,Z2096⟩,⟨(R u118 Z2781 118),Z6224,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z671,(R Z3990 u72 72),(R Z7237 u122 122),Z671⟩,⟨Z1503,Z5068,Z1503,Z1503⟩,⟨(R Z2237 u108 108),(R Z5755 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),Z6484,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4326 u96 96),(R (R Z7482 u108 108) u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1789,(R Z5206 u86 86),Z1789,Z1789⟩,⟨Z2384,Z5834,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R Z6670 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3613,(R Z7008 u122 122),(R u68 Z177 68)⟩,⟨Z1181,Z4678,(R Z7729 u122 122),Z1181⟩,⟨Z2009,(R Z5380 u86 86),Z2009,Z2009⟩,⟨(R u113 Z2622 113),Z6136,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3756,Z7146,(R u65 Z449 65)⟩,⟨Z1375,(R (R Z4849 u72 72) u96 96),Z1375,Z1375⟩,⟨Z2133,Z5615,Z2133,Z2133⟩,⟨(R u127 Z2841 127),Z6280,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z707,(R Z4044 u72 72),Z7258,Z707⟩,⟨(R u26 Z1519 26),(R Z5087 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2266 u12 12),Z5777,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3119 u122 122),Z6540,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z925,Z4448,(R Z7622 u122 122),Z925⟩,⟨Z1823,(R Z5267 u96 96),Z1823,Z1823⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5857,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6707 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,Z6913,(R u65 Z22 65)⟩,⟨Z979,(R Z4538 u96 96),Z7657,Z979⟩,⟨(R Z1865 u108 108),Z5301,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2504,Z6040,Z2504,Z2504⟩⟩,⟨⟨Z247,Z3653,Z7037,Z247⟩,⟨(R u24 Z1202 24),(R Z4766 u72 72),(R Z7760 u108 108),(R u24 Z1202 24)⟩,⟨Z2041,(R Z5405 u86 86),Z2041,Z2041⟩,⟨Z2680,Z6174,Z2680,Z2680⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3830,(R Z7183 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1409 26),(R (R Z4872 u72 72) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2153,(R Z5714 u96 96),Z2153,Z2153⟩,⟨(R u49 Z2930 49),Z6412,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4212 u96 96),Z7329,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2347,(R Z5801 u102 102),Z2347,Z2347⟩,⟨Z3177,(R Z6584 u108 108),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,Z6973,(R u1 Z45 1)⟩,⟨Z1046,(R Z4592 u102 102),(R (R Z7681 u108 108) u122 122),Z1046⟩,⟨(R Z1920 u102 102),(R Z5342 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2532 113),Z6076,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3688,Z7097,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u26 Z1290 26),(R (R (R Z4788 u72 72) u86 86) u96 96),Z7804,(R u26 Z1290 26)⟩,⟨Z2062,(R (R Z5455 u96 96) u102 102),Z2062,Z2062⟩,⟨(R u49 Z2712 49),Z6210,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z622 15),Z3879,Z7219,(R u15 Z622 15)⟩,⟨Z1490,(R Z4892 u72 72),Z1490,Z1490⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5737 u96 96),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3019 63),Z6455,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4277 u86 86) u102 102),(R Z7422 u122 122),(R u79 Z755 79)⟩,⟨Z1753,(R Z5193 u86 86),Z1753,Z1753⟩,⟨Z2363,Z5820,Z2363,Z2363⟩,⟨(R u63 Z3233 63),(R Z6628 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3538,Z6993,(R Z113 u4 4)⟩,⟨(R u24 Z1090 24),Z4636,(R Z7707 u108 108),(R u24 Z1090 24)⟩,⟨Z1977,(R (R Z5368 u86 86) u96 96),Z1977,Z1977⟩,⟨(R u113 Z2571 113),Z6104,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z406,Z3722,Z7124,Z406⟩,⟨(R u26 Z1306 26),(R Z4806 u72 72),(R Z7839 u122 122),(R u26 Z1306 26)⟩,⟨Z2108,Z5502,Z2108,Z2108⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z6236,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨Z690,(R (R Z4006 u72 72) u96 96),Z7241,Z690⟩,⟨(R u26 Z1507 26),(R Z5075 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2243,(R Z5759 u102 102),Z2243,Z2243⟩,⟨Z3085,Z6495,Z3085,Z3085⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4340,(R Z7577 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,Z5219,Z1799,Z1799⟩,⟨Z2393,Z5839,Z2393,Z2393⟩,⟨(R u127 Z3258 127),(R Z6676 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3618,Z7012,(R (R u68 Z190 68) u72 72)⟩,⟨(R u24 Z1186 24),Z4692,(R Z7736 u108 108),(R u24 Z1186 24)⟩,⟨Z2024,(R (R Z5384 u86 86) u102 102),Z2024,Z2024⟩,⟨(R u113 Z2633 113),Z6147,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z459,Z3761,Z7159,Z459⟩,⟨Z1382,(R (R Z4853 u72 72) u96 96),Z1382,Z1382⟩,⟨Z2137,Z5645,Z2137,Z2137⟩,⟨(R u127 Z2850 127),(R Z6292 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z712,(R Z4128 u86 86),(R Z7264 u122 122),Z712⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5128,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2300,Z5783,Z2300,Z2300⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6551 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z950,(R Z4472 u96 96),Z7634,Z950⟩,⟨Z1830,Z5274,Z1830,Z1830⟩,⟨Z2454,Z5861,Z2454,Z2454⟩,⟨(R u63 Z3274 63),Z6890,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3296 127),Z6901,(R u1 Z5 1)⟩,⟨Z964,Z4492,(R Z7642 u122 122),Z964⟩,⟨(R Z1843 u4 4),(R Z5280 u102 102),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2472,Z5879,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z213 1),Z3635,Z7018,(R u1 Z213 1)⟩,⟨(R u24 Z1191 24),Z4708,(R Z7743 u108 108),(R u24 Z1191 24)⟩,⟨Z2030,(R (R Z5389 u86 86) u102 102),Z2030,Z2030⟩,⟨Z2647,Z6155,Z2647,Z2647⟩⟩,⟨⟨Z492,Z3767,(R Z7169 u122 122),Z492⟩,⟨Z1392,(R (R Z4858 u72 72) u96 96),Z1392,Z1392⟩,⟨Z2142,(R Z5662 u96 96),Z2142,Z2142⟩,⟨(R u118 Z2886 118),Z6311,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z717,Z4152,(R Z7273 u108 108),Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5141 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2319,(R Z5790 u102 102),Z2319,Z2319⟩,⟨(R u63 Z3136 63),Z6559,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3397,Z6935,(R u65 Z27 65)⟩,⟨Z998,(R Z4556 u102 102),(R Z7666 u122 122),Z998⟩,⟨Z1892,(R Z5317 u86 86),Z1892,Z1892⟩,⟨(R u49 Z2515 49),Z6054,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z267,Z3663,Z7044,Z267⟩,⟨(R u26 Z1242 26),(R (R Z4775 u72 72) u102 102),Z7770,(R u26 Z1242 26)⟩,⟨Z2046,(R Z5411 u86 86),Z2046,Z2046⟩,⟨Z2687,Z6190,Z2687,Z2687⟩⟩,⟨⟨(R u79 Z556 79),Z3860,Z7191,(R u79 Z556 79)⟩,⟨(R u76 Z1440 76),(R Z4878 u72 72),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2159,(R (R Z5720 u96 96) u102 102),Z2159,Z2159⟩,⟨(R u113 Z2955 113),Z6428,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z744 79),Z4240,Z7359,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5164 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2352,(R Z5807 u102 102),Z2352,Z2352⟩,⟨(R Z3202 u54 54),(R Z6599 u122 122),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z6979,(R u65 Z66 65)⟩,⟨(R Z1070 u86 86),(R Z4604 u102 102),Z7691,(R Z1070 u86 86)⟩,⟨Z1928,(R Z5353 u86 86),Z1928,Z1928⟩,⟨(R u113 Z2537 113),(R Z6084 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3697,Z7104,(R u15 Z318 15)⟩,⟨(R u26 Z1295 26),(R (R Z4793 u72 72) u86 86),(R Z7814 u122 122),(R u26 Z1295 26)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5460 u96 96),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6216 u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z648 79),Z3885,(R Z7226 u122 122),(R u79 Z648 79)⟩,⟨Z1495,(R Z4898 u72 72),Z1495,Z1495⟩,⟨Z2197,(R Z5747 u96 96),Z2197,Z2197⟩,⟨(R u127 Z3045 127),Z6468,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4292 u86 86),Z7436,(R u15 Z766 15)⟩,⟨(R Z1763 u102 102),(R (R Z5199 u86 86) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2368,Z5826,Z2368,Z2368⟩,⟨(R u63 Z3247 63),(R Z6652 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z6998,(R u65 Z126 65)⟩,⟨Z1155,Z4656,Z7715,Z1155⟩,⟨Z1989,(R (R Z5373 u86 86) u102 102),Z1989,Z1989⟩,⟨(R u49 Z2595 49),Z6120,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3730,(R Z7132 u108 108),(R u1 Z426 1)⟩,⟨Z1343,(R Z4811 u72 72),Z1343,Z1343⟩,⟨Z2115,(R Z5601 u96 96),Z2115,Z2115⟩,⟨(R u63 Z2814 63),Z6250,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z695,(R Z4024 u72 72),(R Z7247 u122 122),Z695⟩,⟨(R u26 Z1512 26),(R Z5080 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2250,Z5768,Z2250,Z2250⟩,⟨Z3093,(R Z6514 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z887,Z4360,(R Z7596 u122 122),Z887⟩,⟨Z1814,(R (R Z5259 u96 96) u102 102),Z1814,Z1814⟩,⟨(R Z2399 u102 102),Z5848,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3263 127),(R (R Z6687 u108 108) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,Z6906,(R u1 Z9 1)⟩,⟨Z969,Z4512,Z7646,Z969⟩,⟨(R u68 Z1848 68),Z5292,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2478,(R Z5935 u108 108),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),Z3642,Z7023,(R u65 Z227 65)⟩,⟨(R u24 Z1195 24),Z4724,Z7750,(R u24 Z1195 24)⟩,⟨Z2034,(R Z5397 u86 86),Z2034,Z2034⟩,⟨Z2669,Z6160,Z2669,Z2669⟩⟩,⟨⟨(R Z510 u90 90),Z3794,Z7176,(R Z510 u90 90)⟩,⟨(R u26 Z1396 26),(R Z4863 u72 72),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2146,Z5694,Z2146,Z2146⟩,⟨(R u118 Z2899 118),Z6335,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z721,Z4168,Z7279,Z721⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5150,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2329,(R Z5794 u102 102),Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z6568 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R Z6941 u108 108),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4568,Z7670,(R u68 Z1006 68)⟩,⟨Z1897,(R Z5321 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2525 113),Z6063,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z272,Z3672,Z7050,Z272⟩,⟨Z1280,(R Z4780 u72 72),(R Z7782 u108 108),Z1280⟩,⟨Z2050,(R Z5415 u86 86),Z2050,Z2050⟩,⟨Z2694,Z6196,Z2694,Z2694⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z3864,(R Z7197 u108 108),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1470,(R Z4882 u72 72),Z1470,Z1470⟩,⟨Z2171,(R Z5727 u96 96),Z2171,Z2171⟩,⟨Z2971,Z6438,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z748 79),(R Z4264 u86 86),Z7380,(R u79 Z748 79)⟩,⟨Z1723,Z5176,Z1723,Z1723⟩,⟨Z2356,(R Z5811 u102 102),Z2356,Z2356⟩,⟨Z3213,(R Z6611 u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z6984,(R u65 Z70 65)⟩,⟨Z1075,(R Z4616 u102 102),(R Z7696 u122 122),Z1075⟩,⟨Z1935,(R Z5361 u86 86),Z1935,Z1935⟩,⟨(R u49 Z2544 49),Z6091,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3704,(R Z7113 u108 108),(R u79 Z343 79)⟩,⟨(R u26 Z1299 26),(R (R Z4797 u72 72) u86 86),(R Z7824 u108 108),(R u26 Z1299 26)⟩,⟨Z2083,(R Z5464 u102 102),Z2083,Z2083⟩,⟨(R u113 Z2743 113),Z6221,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z659 79),(R Z3984 u72 72),Z7231,(R u79 Z659 79)⟩,⟨Z1500,(R Z5062 u96 96),Z1500,Z1500⟩,⟨Z2229,(R Z5752 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6480,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4306 u86 86),(R Z7443 u122 122),(R u79 Z788 79)⟩,⟨Z1783,(R Z5203 u86 86),Z1783,Z1783⟩,⟨Z2378,Z5831,Z2378,Z2378⟩,⟨(R u127 Z3251 127),Z6660,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7003,(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),Z4668,(R Z7723 u108 108),(R Z1177 u88 88)⟩,⟨Z2002,(R Z5377 u86 86),Z2002,Z2002⟩,⟨(R u49 Z2606 49),Z6131,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3739,Z7137,(R u65 Z441 65)⟩,⟨Z1369,(R Z4835 u72 72),Z1369,Z1369⟩,⟨Z2125,(R Z5607 u96 96),Z2125,Z2125⟩,⟨(R u127 Z2834 127),Z6268,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z703,(R Z4034 u72 72),Z7254,Z703⟩,⟨Z1516,(R Z5084 u86 86),Z1516,Z1516⟩,⟨Z2259,Z5774,Z2259,Z2259⟩,⟨Z3097,Z6535,Z3097,Z3097⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4436 u102 102),(R Z7613 u108 108),(R (R Z915 u86 86) u90 90)⟩,⟨Z1819,(R Z5264 u96 96),Z1819,Z1819⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5854,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6699 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,Z6910,(R u65 Z19 65)⟩,⟨Z974,(R Z4528 u96 96),(R Z7651 u122 122),Z974⟩,⟨(R u68 Z1857 68),Z5297,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2501 u108 108),Z6034,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u65 Z238 65),Z3649,(R (R Z7030 u108 108) u122 122),(R u65 Z238 65)⟩,⟨(R u24 Z1199 24),(R (R Z4757 u72 72) u96 96),Z7755,(R u24 Z1199 24)⟩,⟨Z2038,(R Z5401 u86 86),Z2038,Z2038⟩,⟨Z2673,Z6169,Z2673,Z2673⟩⟩,⟨⟨(R u15 Z531 15),Z3823,Z7180,(R u15 Z531 15)⟩,⟨Z1403,(R (R Z4869 u72 72) u102 102),Z1403,Z1403⟩,⟨Z2150,(R Z5711 u96 96),Z2150,Z2150⟩,⟨(R u49 Z2921 49),Z6404,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z727 15),Z4184,Z7287,(R u15 Z727 15)⟩,⟨(R u24 Z1624 24),Z5155,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2343,(R Z5798 u102 102),Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z6579,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R Z6970 u122 122),(R u1 Z42 1)⟩,⟨(R Z1018 u88 88),Z4580,(R Z7677 u122 122),(R Z1018 u88 88)⟩,⟨Z1917,(R Z5325 u86 86),Z1917,Z1917⟩,⟨(R u113 Z2529 113),Z6068,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3683,(R Z7081 u122 122),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R (R Z4784 u72 72) u86 86),(R Z7798 u108 108),(R Z1286 u90 90)⟩,⟨Z2055,Z5441,Z2055,Z2055⟩,⟨Z2698,Z6203,Z2698,Z2698⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3874,Z7216,(R (R u76 Z614 76) u108 108)⟩,⟨Z1480,(R Z4889 u72 72),Z1480,Z1480⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5732 u96 96),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u26 Z2984 26),(R Z6448 u122 122),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4272 u86 86) u96 96),Z7392,(R u79 Z752 79)⟩,⟨Z1735,Z5183,Z1735,Z1735⟩,⟨Z2360,Z5817,Z2360,Z2360⟩,⟨(R u118 Z3223 118),Z6619,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,Z6989,(R u1 Z102 1)⟩,⟨Z1082,Z4630,Z7702,Z1082⟩,⟨(R Z1945 u54 54),(R (R Z5365 u86 86) u96 96),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2551 49),(R Z6100 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u24 Z367 24),Z3718,Z7121,(R u24 Z367 24)⟩,⟨(R u26 Z1303 26),(R Z4803 u72 72),(R Z7831 u122 122),(R u26 Z1303 26)⟩,⟨Z2104,Z5483,Z2104,Z2104⟩,⟨(R u118 Z2790 118),(R Z6230 u122 122),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z676,(R Z3992 u72 72),Z7238,Z676⟩,⟨Z1504,Z5069,Z1504,Z1504⟩,⟨(R Z2238 u108 108),(R Z5756 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6490 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4328 u96 96),Z7567,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1796,(R Z5207 u86 86),Z1796,Z1796⟩,⟨Z2386,Z5835,Z2386,Z2386⟩,⟨(R u127 Z3255 127),(R Z6671 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3614,Z7009,(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1183 24),Z4680,(R Z7731 u122 122),(R u24 Z1183 24)⟩,⟨Z2010,(R Z5381 u86 86),Z2010,Z2010⟩,⟨(R u113 Z2623 113),Z6139,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3758,(R Z7151 u122 122),(R u65 Z450 65)⟩,⟨Z1376,(R (R (R Z4850 u72 72) u96 96) u102 102),Z1376,Z1376⟩,⟨Z2134,(R Z5621 u102 102),Z2134,Z2134⟩,⟨(R u127 Z2846 127),Z6283,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z709,(R Z4048 u72 72),(R Z7260 u108 108),Z709⟩,⟨Z1520,(R Z5091 u96 96),Z1520,Z1520⟩,⟨(R Z2267 u12 12),Z5779,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6544,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z940,Z4452,(R (R Z7626 u108 108) u122 122),Z940⟩,⟨Z1824,Z5270,Z1824,Z1824⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5858,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6708 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z6914,(R u65 Z23 65)⟩,⟨(R u24 Z981 24),(R Z4540 u96 96),(R Z7659 u122 122),(R u24 Z981 24)⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨(R Z2505 u108 108),Z6042,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z249,Z3654,Z7040,Z249⟩,⟨(R u24 Z1204 24),(R (R Z4768 u72 72) u86 86),(R (R Z7762 u108 108) u122 122),(R u24 Z1204 24)⟩,⟨Z2042,(R Z5406 u86 86),Z2042,Z2042⟩,⟨Z2681,Z6182,Z2681,Z2681⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3837,Z7184,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1412,(R (R Z4873 u72 72) u102 102),Z1412,Z1412⟩,⟨Z2154,(R Z5715 u96 96),Z2154,Z2154⟩,⟨(R u49 Z2932 49),Z6414,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z732 15),Z4216,(R Z7331 u122 122),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2348,(R Z5802 u102 102),Z2348,Z2348⟩,⟨Z3196,Z6587,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,Z6974,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1048,(R Z4596 u102 102),(R Z7686 u122 122),Z1048⟩,⟨(R Z1922 u102 102),(R (R Z5343 u86 86) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2533 113),Z6079,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z300,Z3689,Z7098,Z300⟩,⟨(R u26 Z1291 26),(R (R Z4789 u72 72) u86 86),Z7805,(R u26 Z1291 26)⟩,⟨Z2064,(R Z5456 u96 96),Z2064,Z2064⟩,⟨(R u49 Z2717 49),Z6211,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3880,Z7220,(R u15 Z634 15)⟩,⟨Z1491,(R Z4893 u72 72),Z1491,Z1491⟩,⟨Z2189,(R Z5738 u96 96),Z2189,Z2189⟩,⟨(R u63 Z3023 63),Z6456,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4279 u86 86) u102 102),Z7423,(R u79 Z757 79)⟩,⟨(R Z1759 u102 102),(R Z5195 u86 86),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2364,Z5821,Z2364,Z2364⟩,⟨(R u63 Z3234 63),Z6632,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3547,Z6994,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z4640,Z7708,Z1093⟩,⟨Z1978,(R (R Z5369 u86 86) u96 96),Z1978,Z1978⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6106,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3724,Z7125,(R u1 Z414 1)⟩,⟨(R u26 Z1307 26),(R Z4807 u72 72),(R (R Z7845 u108 108) u122 122),(R u26 Z1307 26)⟩,⟨Z2109,Z5503,Z2109,Z2109⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z6242,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨Z691,(R (R Z4008 u72 72) u96 96),Z7242,Z691⟩,⟨Z1508,(R Z5076 u86 86),Z1508,Z1508⟩,⟨Z2244,Z5762,Z2244,Z2244⟩,⟨Z3086,Z6496,Z3086,Z3086⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4344,(R Z7583 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5220,Z1808,Z1808⟩,⟨(R Z2395 u102 102),Z5840,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3259 127),(R Z6678 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z194,Z3619,Z7013,Z194⟩,⟨(R u24 Z1187 24),Z4694,Z7737,(R u24 Z1187 24)⟩,⟨Z2025,(R (R Z5385 u86 86) u102 102),Z2025,Z2025⟩,⟨(R u113 Z2634 113),Z6148,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u26 Z478 26),Z3762,(R Z7162 u122 122),(R u26 Z478 26)⟩,⟨Z1387,(R (R Z4854 u72 72) u96 96),Z1387,Z1387⟩,⟨Z2138,Z5648,Z2138,Z2138⟩,⟨(R u127 Z2852 127),Z6298,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z713,Z4132,Z7266,Z713⟩,⟨(R (R Z1549 u90 90) u96 96),Z5131,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2303,Z5784,Z2303,Z2303⟩,⟨Z3124,(R Z6552 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z951,Z4476,Z7636,Z951⟩,⟨Z1832,Z5275,Z1832,Z1832⟩,⟨Z2465,Z5863,Z2465,Z2465⟩,⟨(R u127 Z3291 127),Z6891,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3298 127),Z6902,(R u1 Z6 1)⟩,⟨Z965,Z4496,Z7643,Z965⟩,⟨(R Z1844 u4 4),(R Z5281 u102 102),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2475,Z5890,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z221 65),Z3637,Z7019,(R u65 Z221 65)⟩,⟨(R u24 Z1192 24),Z4712,Z7744,(R u24 Z1192 24)⟩,⟨Z2031,(R Z5390 u86 86),Z2031,Z2031⟩,⟨Z2664,Z6156,Z2664,Z2664⟩⟩,⟨⟨(R u76 Z496 76),Z3773,(R Z7171 u122 122),(R u76 Z496 76)⟩,⟨Z1393,(R (R Z4859 u72 72) u102 102),Z1393,Z1393⟩,⟨Z2143,(R Z5676 u102 102),Z2143,Z2143⟩,⟨(R u118 Z2888 118),Z6312,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z718,(R Z4156 u102 102),Z7274,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5146 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2326,(R Z5791 u102 102),Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z6560,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,Z6936,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4560,Z7667,(R u68 Z999 68)⟩,⟨Z1893,(R (R Z5318 u86 86) u102 102),Z1893,Z1893⟩,⟨(R u49 Z2518 49),Z6056,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z269,Z3665,Z7045,Z269⟩,⟨Z1261,(R Z4776 u72 72),Z7773,Z1261⟩,⟨Z2047,(R Z5412 u86 86),Z2047,Z2047⟩,⟨Z2690,Z6192,Z2690,Z2690⟩⟩,⟨⟨(R u79 Z557 79),Z3861,Z7192,(R u79 Z557 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z4879 u72 72),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2162,(R (R Z5721 u96 96) u102 102),Z2162,Z2162⟩,⟨(R u113 Z2956 113),(R Z6430 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z745 79),Z4244,Z7367,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5170,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2353,(R Z5808 u102 102),Z2353,Z2353⟩,⟨(R Z3203 u54 54),(R Z6600 u122 122),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R Z6981 u122 122),(R u65 Z67 65)⟩,⟨(R Z1071 u86 86),(R Z4606 u102 102),(R Z7692 u108 108),(R Z1071 u86 86)⟩,⟨Z1929,(R (R Z5354 u86 86) u102 102),Z1929,Z1929⟩,⟨(R u113 Z2540 113),Z6086,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3699,(R Z7106 u122 122),(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),(R (R Z4794 u72 72) u86 86),Z7819,(R u26 Z1296 26)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5461 u96 96),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6218,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z656 79),(R Z3930 u96 96),Z7227,(R u79 Z656 79)⟩,⟨Z1496,(R Z4899 u72 72),Z1496,Z1496⟩,⟨Z2198,(R Z5748 u96 96),Z2198,Z2198⟩,⟨(R u127 Z3049 127),Z6472,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4296 u86 86),Z7437,(R u15 Z767 15)⟩,⟨Z1765,(R Z5200 u86 86),Z1765,Z1765⟩,⟨Z2369,Z5827,Z2369,Z2369⟩,⟨(R u127 Z3248 127),(R Z6655 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z7000 u122 122),(R u65 Z127 65)⟩,⟨Z1167,Z4658,(R Z7717 u122 122),Z1167⟩,⟨Z1990,(R Z5374 u86 86),Z1990,Z1990⟩,⟨(R u49 Z2596 49),Z6124,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3733,Z7133,(R u65 Z434 65)⟩,⟨Z1364,(R Z4812 u72 72),Z1364,Z1364⟩,⟨Z2116,(R Z5604 u96 96),Z2116,Z2116⟩,⟨(R u63 Z2815 63),Z6256,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z696,(R Z4028 u72 72),Z7248,Z696⟩,⟨(R u26 Z1513 26),(R Z5081 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2253,Z5770,Z2253,Z2253⟩,⟨Z3094,Z6520,Z3094,Z3094⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4364,Z7601,(R (R Z911 u86 86) u90 90)⟩,⟨Z1815,(R Z5260 u96 96),Z1815,Z1815⟩,⟨(R Z2400 u102 102),Z5849,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3264,(R (R Z6688 u108 108) u122 122),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3321,Z6907,(R u1 Z10 1)⟩,⟨Z970,(R Z4516 u96 96),(R Z7647 u108 108),Z970⟩,⟨(R u68 Z1851 68),Z5293,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2479,Z6030,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R Z7026 u122 122),(R u65 Z232 65)⟩,⟨(R u24 Z1196 24),Z4732,Z7751,(R u24 Z1196 24)⟩,⟨Z2035,(R Z5398 u86 86),Z2035,Z2035⟩,⟨Z2670,(R Z6166 u122 122),Z2670,Z2670⟩⟩,⟨⟨Z512,Z3797,Z7177,Z512⟩,⟨(R u26 Z1398 26),(R Z4864 u72 72),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2147,(R (R Z5708 u96 96) u102 102),Z2147,Z2147⟩,⟨(R Z2910 u88 88),Z6336,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z722,Z4172,Z7280,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5151,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2330,(R Z5795 u102 102),Z2330,Z2330⟩,⟨(R u127 Z3154 127),Z6571,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z35,Z3455,(R Z6945 u122 122),Z35⟩,⟨(R u68 Z1010 68),Z4572,(R Z7672 u122 122),(R u68 Z1010 68)⟩,⟨Z1911,(R Z5322 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2526 113),Z6064,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z273,Z3675,(R Z7052 u122 122),Z273⟩,⟨(R Z1282 u90 90),(R Z4781 u72 72),(R Z7788 u108 108),(R Z1282 u90 90)⟩,⟨Z2051,(R Z5416 u86 86),Z2051,Z2051⟩,⟨Z2695,Z6198,Z2695,Z2695⟩⟩,⟨⟨(R u76 Z603 76),Z3866,Z7199,(R u76 Z603 76)⟩,⟨Z1471,(R Z4883 u72 72),Z1471,Z1471⟩,⟨Z2180,(R Z5728 u96 96),Z2180,Z2180⟩,⟨Z2977,Z6440,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z749 79),(R Z4268 u86 86),Z7385,(R u79 Z749 79)⟩,⟨Z1729,Z5177,Z1729,Z1729⟩,⟨Z2357,(R Z5812 u102 102),Z2357,Z2357⟩,⟨(R u118 Z3217 118),(R Z6612 u108 108),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,Z6985,(R u65 Z71 65)⟩,⟨(R u24 Z1077 24),(R Z4620 u102 102),Z7697,(R u24 Z1077 24)⟩,⟨Z1937,(R Z5362 u86 86),Z1937,Z1937⟩,⟨(R u49 Z2545 49),Z6092,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3708,Z7114,(R u79 Z344 79)⟩,⟨(R u26 Z1300 26),(R (R Z4798 u72 72) u86 86),(R (R Z7826 u108 108) u122 122),(R u26 Z1300 26)⟩,⟨Z2084,Z5468,Z2084,Z2084⟩,⟨(R u113 Z2744 113),Z6222,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z3986 u72 72) u86 86),(R Z7233 u108 108),(R u79 Z660 79)⟩,⟨(R u26 Z1501 26),(R Z5064 u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2235,(R Z5753 u102 102),Z2235,Z2235⟩,⟨(R u127 Z3057 127),Z6482,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4308 u86 86),(R Z7469 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1786,(R Z5204 u86 86),Z1786,Z1786⟩,⟨Z2380,Z5832,Z2380,Z2380⟩,⟨(R u127 Z3252 127),Z6663,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3595,(R Z7004 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨(R Z1179 u88 88),Z4672,(R Z7724 u108 108),(R Z1179 u88 88)⟩,⟨Z2004,(R Z5378 u86 86),Z2004,Z2004⟩,⟨(R u49 Z2610 49),Z6132,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3741,Z7141,(R u65 Z446 65)⟩,⟨Z1370,(R Z4836 u72 72),Z1370,Z1370⟩,⟨Z2130,Z5609,Z2130,Z2130⟩,⟨(R u127 Z2837 127),Z6272,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z704,(R Z4036 u72 72),(R Z7256 u122 122),Z704⟩,⟨(R u26 Z1517 26),(R Z5085 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2263,Z5775,Z2263,Z2263⟩,⟨Z3106,Z6536,Z3106,Z3106⟩⟩,⟨⟨Z917,Z4440,(R Z7617 u122 122),Z917⟩,⟨Z1820,(R Z5265 u96 96),Z1820,Z1820⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5855,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R Z6700 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3345,Z6911,(R u65 Z20 65)⟩,⟨(R u24 Z975 24),(R Z4532 u96 96),Z7653,(R u24 Z975 24)⟩,⟨(R u68 Z1860 68),Z5298,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2502 u108 108),Z6035,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R Z7033 u122 122),(R u65 Z239 65)⟩,⟨(R u24 Z1200 24),(R Z4758 u72 72),(R Z7758 u122 122),(R u24 Z1200 24)⟩,⟨Z2039,(R Z5402 u86 86),Z2039,Z2039⟩,⟨Z2678,Z6170,Z2678,Z2678⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3828,Z7181,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1405 26),(R (R Z4870 u72 72) u102 102),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2151,(R Z5712 u96 96),Z2151,Z2151⟩,⟨(R u49 Z2926 49),Z6406,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z728 15),Z4188,(R Z7289 u122 122),(R u15 Z728 15)⟩,⟨Z1629,(R Z5157 u102 102),Z1629,Z1629⟩,⟨Z2344,(R Z5799 u102 102),Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z6580,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z6971,(R u1 Z43 1)⟩,⟨Z1023,Z4584,(R Z7678 u108 108),Z1023⟩,⟨(R Z1918 u102 102),(R Z5326 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2530 113),Z6071,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3684,Z7095,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1287,(R (R Z4786 u72 72) u86 86),Z7799,Z1287⟩,⟨Z2056,(R Z5443 u96 96),Z2056,Z2056⟩,⟨Z2699,Z6204,Z2699,Z2699⟩⟩,⟨⟨Z618,Z3875,Z7217,Z618⟩,⟨Z1481,(R Z4890 u72 72),Z1481,Z1481⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5735 u96 96),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z2986,Z6452,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z753 79),(R Z4274 u86 86),(R Z7394 u122 122),(R u79 Z753 79)⟩,⟨Z1736,Z5186,Z1736,Z1736⟩,⟨Z2361,Z5818,Z2361,Z2361⟩,⟨(R Z3226 u122 122),Z6620,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,(R Z6991 u122 122),(R u1 Z103 1)⟩,⟨(R u24 Z1087 24),Z4632,(R Z7704 u122 122),(R u24 Z1087 24)⟩,⟨(R Z1948 u54 54),(R (R Z5366 u86 86) u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6102,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u24 Z369 24),Z3719,Z7122,(R u24 Z369 24)⟩,⟨(R u26 Z1304 26),(R (R Z4804 u72 72) u102 102),(R Z7833 u108 108),(R u26 Z1304 26)⟩,⟨Z2105,Z5489,Z2105,Z2105⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6231 u122 122),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z688,(R Z4000 u72 72),Z7239,Z688⟩,⟨(R u26 Z1505 26),Z5071,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2240 u108 108),(R Z5757 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,(R Z6491 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4332,Z7571,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1797,(R Z5211 u96 96),Z1797,Z1797⟩,⟨Z2387,Z5836,Z2387,Z2387⟩,⟨(R u127 Z3256 127),(R Z6672 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3615,Z7010,(R u76 (R u68 Z182 68) 76)⟩,⟨(R u24 Z1184 24),Z4684,Z7733,(R u24 Z1184 24)⟩,⟨Z2015,(R (R Z5382 u86 86) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2624 113),Z6140,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3759,(R Z7157 u122 122),(R u65 Z452 65)⟩,⟨Z1377,(R (R Z4851 u72 72) u96 96),Z1377,Z1377⟩,⟨Z2135,Z5628,Z2135,Z2135⟩,⟨(R u127 Z2847 127),Z6284,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z710,Z4124,Z7261,Z710⟩,⟨Z1536,(R Z5093 u102 102),Z1536,Z1536⟩,⟨(R Z2268 u12 12),Z5780,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6547,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z948,Z4456,(R Z7629 u122 122),Z948⟩,⟨Z1826,Z5271,Z1826,Z1826⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5859,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z6884,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,(R Z6916 u122 122),(R u65 Z24 65)⟩,⟨(R u24 Z983 24),(R Z4544 u96 96),Z7660,(R u24 Z983 24)⟩,⟨Z1873,Z5309,Z1873,Z1873⟩,⟨(R u49 Z2509 49),Z6043,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z261,Z3656,Z7041,Z261⟩,⟨(R u24 Z1205 24),(R Z4769 u72 72),(R Z7765 u122 122),(R u24 Z1205 24)⟩,⟨Z2043,(R Z5408 u86 86),Z2043,Z2043⟩,⟨Z2682,Z6184,Z2682,Z2682⟩⟩,⟨⟨(R u79 Z550 79),Z3847,Z7185,(R u79 Z550 79)⟩,⟨(R u76 Z1428 76),(R (R Z4874 u72 72) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2155,(R Z5716 u96 96),Z2155,Z2155⟩,⟨Z2935,Z6415,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z741 15),(R Z4220 u102 102),(R Z7338 u108 108),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5161 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2349,(R Z5803 u102 102),Z2349,Z2349⟩,⟨(R Z3198 u54 54),Z6588,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3488,Z6975,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1063,(R Z4598 u102 102),Z7688,Z1063⟩,⟨Z1923,(R Z5349 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3690,Z7100,(R u15 Z308 15)⟩,⟨(R u26 Z1292 26),(R (R (R Z4790 u72 72) u86 86) u102 102),(R Z7807 u122 122),(R u26 Z1292 26)⟩,⟨Z2073,(R Z5457 u96 96),Z2073,Z2073⟩,⟨(R u49 Z2719 49),Z6212,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3881,Z7221,(R u79 Z645 79)⟩,⟨Z1492,(R Z4894 u72 72),Z1492,Z1492⟩,⟨Z2191,(R Z5740 u96 96),Z2191,Z2191⟩,⟨(R u63 Z3024 63),Z6458,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4280 u86 86) u102 102),(R Z7429 u108 108),(R u15 Z760 15)⟩,⟨(R Z1760 u102 102),(R Z5196 u86 86),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2365,Z5823,Z2365,Z2365⟩,⟨(R u63 Z3237 63),(R Z6636 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3553,Z6995,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,Z4644,(R Z7711 u122 122),Z1129⟩,⟨Z1980,(R (R Z5370 u86 86) u96 96),Z1980,Z1980⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6108,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3725,(R Z7127 u122 122),(R u1 Z415 1)⟩,⟨(R u26 Z1308 26),(R Z4808 u72 72),(R (R Z7847 u108 108) u122 122),(R u26 Z1308 26)⟩,⟨Z2110,Z5504,Z2110,Z2110⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z6244,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨Z692,(R Z4012 u72 72),(R Z7243 u108 108),Z692⟩,⟨Z1509,(R (R Z5077 u86 86) u96 96),Z1509,Z1509⟩,⟨Z2245,Z5763,Z2245,Z2245⟩,⟨Z3087,Z6497,Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4348,Z7585,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,(R Z5236 u96 96),Z1809,Z1809⟩,⟨(R Z2396 u102 102),Z5841,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3260 127),(R Z6679 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3620,(R Z7015 u122 122),(R u1 Z200 1)⟩,⟨(R u24 Z1188 24),Z4696,Z7738,(R u24 Z1188 24)⟩,⟨Z2027,(R (R Z5386 u86 86) u102 102),Z2027,Z2027⟩,⟨(R u113 Z2635 113),(R Z6150 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3763,(R Z7163 u108 108),(R Z481 u12 12)⟩,⟨Z1388,(R (R Z4855 u72 72) u96 96),Z1388,Z1388⟩,⟨Z2139,(R Z5653 u96 96),Z2139,Z2139⟩,⟨Z2859,Z6302,Z2859,Z2859⟩⟩,⟨⟨Z714,Z4140,(R Z7267 u108 108),Z714⟩,⟨(R (R Z1550 u86 86) u96 96),Z5136,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2304,Z5785,Z2304,Z2304⟩,⟨(R u63 Z3125 63),Z6555,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z952,(R Z4480 u102 102),(R Z7638 u108 108),Z952⟩,⟨Z1835,(R Z5277 u102 102),Z1835,Z1835⟩,⟨Z2466,Z5864,Z2466,Z2466⟩,⟨(R u127 Z3292 127),Z6894,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34080 ok34080)
