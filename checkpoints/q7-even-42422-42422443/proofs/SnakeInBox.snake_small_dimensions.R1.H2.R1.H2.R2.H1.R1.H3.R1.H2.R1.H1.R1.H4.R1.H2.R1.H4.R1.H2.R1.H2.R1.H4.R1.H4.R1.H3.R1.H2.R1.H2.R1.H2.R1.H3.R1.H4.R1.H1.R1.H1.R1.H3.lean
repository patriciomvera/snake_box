import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s26622 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136352529055779) (lf 90117) (lf 90117)) (node (lf 10920940896786378440712) (lf 1117024657037197336) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 134704738771141) (lf 891789698409218060) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 9002893894868871446548) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559941) (lf 138551552344104) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653868811560468630) (lf 864791188308672552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861148) (lf 1826872) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056863) (lf 115462009143366) (lf 1056863) (lf 1056863))) (node (node (lf 10182981046451145187332) (lf 1117012562409111587) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1597507) (lf 8043618185729653817398) (lf 1597507) (lf 1597507)) (node (lf 7584161895) (lf 1004413780866187334) (lf 7584161895) (lf 7584161895)) (node (lf 3522841) (lf 8560280149878373056580) (lf 3522841) (lf 3522841))) (node (node (lf 8117414157133615939724) (lf 85764591550488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906414733) (lf 9298140911126400680014) (lf 15906414733) (lf 15906414733)) (node (lf 1657386792662171752) (lf 990866690986672136) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 1135014318145765392) (lf 1409392645) (lf 1409392645)) (node (lf 1941693) (lf 8855256896282189807644) (lf 1941693) (lf 1941693)) (node (lf 12618104422856248573974) (lf 9932890132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812360920) (lf 120957419880486) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3154255887) (lf 981891933365026870) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124557991190806554) (lf 954868679756480552) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778319) (lf 15570821224) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 14765719644) (lf 2056415) (lf 2056415))) (node (node (lf 14429642899) (lf 954842291477086224) (lf 14429642899) (lf 14429642899)) (node (lf 6912860231) (lf 9298140897932261146678) (lf 6912860231) (lf 6912860231)) (node (lf 1925227) (lf 122610043732050) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 1098999269853921372) (lf 3244331) (lf 3244331))) (node (node (lf 1564833) (lf 105557411561496) (lf 1564833) (lf 1564833)) (node (lf 16107815056) (lf 981902372954128470) (lf 16107815056) (lf 16107815056)) (node (lf 7986896947) (lf 1044953869933412360) (lf 7986896947) (lf 7986896947)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 138551552344088) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 927827291588378652) (lf 1466419) (lf 1466419)) (node (lf 16644776148) (lf 990873288056496148) (lf 16644776148) (lf 16644776148)) (node (lf 16846315739) (lf 14496972850) (lf 16846315739) (lf 16846315739))) (node (node (lf 9346855575561) (lf 954870336271843392) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548475) (lf 1080981565829988392) (lf 1548475) (lf 1548475)) (node (lf 1892547) (lf 122608834625592) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 990899676335603768) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107144219) (lf 837748699420753936) (lf 6107144219) (lf 6107144219)) (node (lf 180326886850628) (lf 8855392020763685584954) (lf 180326886850628) (lf 180326886850628)) (node (lf 1639378441600868458) (lf 1099008066416705644) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3350935)) (node (node (lf 2214797329) (lf 837769590141796376) (lf 2214797329) (lf 2214797329)) (node (lf 120410953375891) (lf 1004384089891045384) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 129751768203276) (lf 68727597867093) (lf 68727597867093)) (lf 3482023))) (node (node (node (lf 9664798854) (lf 107214866432040) (lf 9664798854) (lf 9664798854)) (node (lf 1548437) (lf 1134992876326617116) (lf 1548437) (lf 1548437)) (node (lf 9224371956933029675162) (lf 1004423674323501094) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 111063291478076) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161191059) (lf 1117005970372755534) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 7896071250339426730030) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1099000917242314812) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 972892980850081852) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069845) (lf 7822284257551779889168) (lf 51129237069845) (lf 51129237069845)) (node (lf 129207314800843) (lf 9150539929242110165056) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 9127264264) (lf 7449960495) (lf 7449960495)) (lf 3539273)) (node (node (lf 88859811120682653817520134) (lf 105559559241752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135043605) (lf 1062954524547579912) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 120956211920916) (lf 8121147495) (lf 8121147495)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 878297594512916496) (lf 286739) (lf 286739)) (node (lf 10994736874783047434250) (lf 819740897712603164) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330671253) (lf 945832893937762316) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515496) (lf 8117477200926966628372) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1206980094170578948) (lf 927848737299611694) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772715033) (lf 100062001020968) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353243) (lf 14966882372) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 129755660517446) (lf 974959) (lf 974959))) (node (node (lf 14295474325) (lf 136352529055840) (lf 14295474325) (lf 14295474325)) (node (lf 680003) (lf 7600923349557583544374) (lf 680003) (lf 680003)) (node (lf 8121032805) (lf 1004423676470984774) (lf 8121032805) (lf 8121032805)) (node (lf 3490077) (lf 990910678565617734) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 864776894657298456) (lf 270351) (lf 270351)) (node (lf 43435743043599) (lf 963886874932985940) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107241) (lf 972880882732335112) (lf 132507192107241) (lf 132507192107241)) (lf 3440987))) (node (node (node (lf 1006706695) (lf 13086556184) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 837755299040804892) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 846758098034458644) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315186392) (lf 11408965674) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5301985295) (lf 1135014320695902262) (lf 5301985295) (lf 5301985295)) (node (lf 138001260044443) (lf 1080969471201902632) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585337444088922204) (lf 16376127604) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023615) (lf 127558113624156) (lf 2023615) (lf 2023615))) (node (node (lf 13745439023113) (lf 1080943082922508304) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768159698950) (lf 9298239977124063477814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 1062972121699680338) (lf 16040960235) (lf 16040960235)) (lf 3162419)) (node (node (lf 1564827) (lf 119852807553048) (lf 1564827) (lf 1564827)) (node (lf 63228026200147) (lf 1117012562409160794) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 9003001974662858768392) (lf 16846332147) (lf 16846332147)) (lf 3260771))) (node (node (node (lf 22541129293831) (lf 878304192388087836) (lf 22541129293831) (lf 22541129293831)) (node (lf 12550856883) (lf 8855392004271011168284) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 1062930883168428052) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 134152364916786) (lf 16846119099) (lf 16846119099))) (node (node (lf 1224996691971784712) (lf 981891934036115520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16980091067) (lf 1135026961187029032) (lf 16980091067) (lf 16980091067)) (node (lf 133056612319426) (lf 129757338239032) (lf 133056612319426) (lf 133056612319426)) (node (lf 17249018097) (lf 118760543928376) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361555) (lf 1080943082922639376) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 1116994970223116346) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 8117197971152999383048) (lf 16980484331) (lf 16980484331)) (lf 3473729)) (node (node (lf 6509830161) (lf 100062001020952) (lf 6509830161) (lf 6509830161)) (node (lf 8929206032956583854226) (lf 14966390792) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936103172250681428) (lf 7748515293456293724172) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3228021))) (node (node (node (lf 2885787659) (lf 113262784528424) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 819750793317302312) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 11409285162) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 127555966140476) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161436819) (lf 116561319559252) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 9298023799943902789678) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 1004413780731969604) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 1098997068951617596) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569869) (lf 8855301925681393827856) (lf 51131384569869) (lf 51131384569869)) (node (lf 1941707) (lf 981890278326222912) (lf 1941707) (lf 1941707)) (node (lf 16175194343) (lf 111059801817096) (lf 16175194343) (lf 16175194343)) (lf 3293515)) (node (node (lf 127005338427527) (lf 113256140750872) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311307530437) (lf 666609717040283660) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896951) (lf 8117369114535909539860) (lf 7986896951) (lf 7986896951)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 878307490117713936) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 85768349745180) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406036) (lf 990868890211549196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528070710125199416) (lf 1062968269248233492) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1155211) (lf 1080971124630487086) (lf 1155211) (lf 1155211)) (node (lf 66524816023593) (lf 864793387331960872) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832803997) (lf 14966931530) (lf 14832803997) (lf 14832803997)) (node (lf 115457138689183988937637950) (lf 127556905664586) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910023) (lf 1135043458626453624) (lf 1677910023) (lf 1677910023)) (node (lf 1728707) (lf 8855301946572114755638) (lf 1728707) (lf 1728707)) (node (lf 7584161833) (lf 945866978798223434) (lf 7584161833) (lf 7584161833)) (node (lf 3522847) (lf 8560280150977884684358) (lf 3522847) (lf 3522847))) (node (node (lf 778267) (lf 981870486713761816) (lf 778267) (lf 778267)) (node (lf 16040714443) (lf 9150566961834990714964) (lf 16040714443) (lf 16040714443)) (node (lf 17248952553) (lf 8560172030501967134728) (lf 17248952553) (lf 17248952553)) (lf 3244381))) (node (node (node (lf 9597689991) (lf 107215269134360) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 7822284264148849655836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 891794096455729172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 14496907306) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 963877535123947578) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150619963546) (lf 113256140750888) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585337444088922144) (lf 1004406082942500914) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067569) (lf 134155988795496) (lf 8658067569) (lf 8658067569))) (node (node (lf 31337759285257) (lf 6420169578360718196752) (lf 31337759285257) (lf 31337759285257)) (node (lf 963883583311200390) (lf 7896071256936496496698) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 127558315868264) (lf 16846250187) (lf 16846250187)) (lf 3326259)) (node (node (lf 1564815) (lf 138546786926616) (lf 1564815) (lf 1564815)) (node (lf 102158438020456222141603906) (lf 1117024657037197408) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 9395699724) (lf 16846315731) (lf 16846315731)) (lf 3178861))) (node (node (node (lf 13745036271621) (lf 963877533110681628) (lf 13745036271621) (lf 13745036271621)) (node (lf 16308986035) (lf 963856088607408156) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139091) (lf 1004400584578973734) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084829) (lf 13556596792) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10805715081) (lf 1080969471201902627) (lf 10805715081) (lf 10805715081)) (node (lf 16980123837) (lf 1117024657037197352) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 1004411581171810364) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 1098987168514752568) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 7822203192758487072784) (lf 12550627475) (lf 12550627475)) (node (lf 12175256455500754599946) (lf 7822347334334842257472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517101) (lf 7305577260705321746440) (lf 16980517101) (lf 16980517101)) (lf 3178821)) (node (node (lf 12953329809) (lf 864793387331960856) (lf 12953329809) (lf 12953329809)) (node (lf 64327672045651) (lf 1004406080123928584) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114419) (lf 97866467393556) (lf 16712114419) (lf 16712114419)) (lf 3252619))) (node (node (node (lf 9597722763) (lf 6442999848) (lf 9597722763) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 954858784151683112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398294557) (lf 1004418177033715754) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 111063828348996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 46730922074131) (lf 1117009268907638868) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581121) (lf 954858784957300782) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 122610043617348) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 9002902928456405270596) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 954842292282884112) (lf 86322065875085) (lf 86322065875085)) (node (lf 14832722061) (lf 1116998268757999680) (lf 14832722061) (lf 14832722061)) (node (lf 16040943791) (lf 127552476479496) (lf 16040943791) (lf 16040943791)) (lf 3457359)) (node (node (lf 126455515504774) (lf 1080980466318344216) (lf 126455515504774) (lf 126455515504774)) (node (lf 134705007206611) (lf 12818939916) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 7748479269057321205780) (lf 16712130791) (lf 16712130791)) (lf 13086515224)))) (node (node (node (node (lf 106662426919046) (lf 981891930814890000) (lf 106662426919046) (lf 106662426919046)) (node (lf 1548459) (lf 7084333436405832597532) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 1062972117002059788) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 11140530214) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286285) (lf 878307492667850806) (lf 1286285) (lf 1286285)) (node (lf 33539064487979) (lf 1080966172666970152) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 1827032) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 120960372670546) (lf 2105567) (lf 2105567))) (node (node (lf 5838659603) (lf 819734300642705424) (lf 5838659603) (lf 5838659603)) (node (lf 11953940565910645915652) (lf 9150512902146787754038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136355549880550) (lf 1044946171204460618) (lf 136355549880550) (lf 136355549880550)) (node (lf 3309863) (lf 1098997070428012626) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 1134992876326060056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1974479) (lf 1135023662652194900) (lf 1974479) (lf 1974479)) (node (lf 8255348851) (lf 9002902895471056437256) (lf 8255348851) (lf 8255348851)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 119859854393368) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 8855301932278463594524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354006221012) (lf 945837291984273428) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599027) (lf 11945836594) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 1116999922454822970) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860061) (lf 1117009263874179112) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 1062972119552196658) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 909830483788398648) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450345598984) (lf 702640713149677584) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7047012421) (lf 9150449853951027707962) (lf 7047012421) (lf 7047012421)) (node (lf 1941613) (lf 1044956066809110620) (lf 1941613) (lf 1941613)) (lf 3359035)) (node (node (lf 2214830105) (lf 95663954444312) (lf 2214830105) (lf 2214830105)) (node (lf 120410953392339) (lf 14967046207) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 115458116829196) (lf 2007157) (lf 2007157)) (lf 3342701))) (node (node (node (lf 2751602697) (lf 1116999920441557020) (lf 2751602697) (lf 2751602697)) (node (lf 16443220147) (lf 9150566931048665137180) (lf 16443220147) (lf 16443220147)) (node (lf 120410684874907) (lf 1004411579695415334) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 15570108472) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 1135014321366990912) (lf 3422724115) (lf 3422724115)) (node (lf 1548445) (lf 7084369475098456277038) (lf 1548445) (lf 1548445)) (node (lf 1892455) (lf 118759873044540) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 7453376421863937851452) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 9150404794865009737744) (lf 14698373275) (lf 14698373275)) (node (lf 14698537163) (lf 9298086860234290741312) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 91268592222216) (lf 7584211051) (lf 7584211051)) (lf 3342661)) (node (node (lf 417827) (lf 927847081589604376) (lf 417827) (lf 417827)) (node (lf 64327135158293) (lf 1004418174752014344) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114389) (lf 108861583835156) (lf 16712114389) (lf 16712114389)) (lf 3539321))) (node (node (node (lf 13624500363) (lf 131954482479144) (lf 13624500363) (lf 13624500363)) (node (lf 855784546461073558) (lf 1080959575597105192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057693) (lf 1062972119015325738) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872510601273245884) (lf 127556503011396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 83418980732527781374738436) (lf 1080981571400237142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115624304800) (lf 1080959575597514798) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577781927) (lf 1062957271447494724) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 990910678431400004) (lf 3326229) (lf 3326229))) (node (node (lf 121506572181645) (lf 9298140877041540218896) (lf 121506572181645) (lf 121506572181645)) (node (lf 1941725) (lf 9298276011418640646208) (lf 1941725) (lf 1941725)) (node (lf 1974385) (lf 882780298319167496) (lf 1974385) (lf 1974385)) (lf 3277139)) (node (node (lf 57728185999399) (lf 1135026961187029016) (lf 57728185999399) (lf 57728185999399)) (node (lf 134704470319253) (lf 122604942196748) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 7748515297854340235284) (lf 16577880247) (lf 16577880247)) (lf 107215269134371))))) (node (node (node (node (node (lf 155653) (lf 107212047581200) (lf 155653) (lf 155653)) (node (lf 1333122668064743432) (lf 1135039055815114776) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 119311307415701) (lf 1004411577950584844) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528440393785) (lf 7748524305053594992660) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9887580933094851559428) (lf 878301994572759086) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953558569) (lf 927841584031383592) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853205) (lf 12819333180) (lf 14832853205) (lf 14832853205)) (node (lf 1007735) (lf 14497136710) (lf 1007735) (lf 1007735))) (node (node (lf 10537312403) (lf 1117012567442522202) (lf 10537312403) (lf 10537312403)) (node (lf 565315) (lf 8855274924974350483510) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 1004418178912763974) (lf 8121032807) (lf 8121032807)) (node (lf 3391773) (lf 9003002007648207601732) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 783712100156669976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1062970471896088716) (lf 1080977167783559246) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657395039200723052) (lf 1044909887320424456) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 107212852920344) (lf 4630618117) (lf 4630618117)) (node (lf 1941645) (lf 9150404801462079504412) (lf 1941645) (lf 1941645)) (node (lf 119311441748167) (lf 14966489108) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284712) (lf 127554489745446) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5301739535) (lf 107214598307894) (lf 5301739535) (lf 5301739535)) (node (lf 102816351084699) (lf 963875879145439272) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 15839256684) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 15571026024) (lf 2056383) (lf 2056383))) (node (node (lf 12282159239) (lf 963849490866044944) (lf 12282159239) (lf 12282159239)) (node (lf 5302181895) (lf 1080963973644025910) (lf 5302181895) (lf 5302181895)) (node (lf 7315742795) (lf 990907373118521426) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 1062977069904658536) (lf 3309867) (lf 3309867))) (node (node (lf 1826977) (lf 113254932480024) (lf 1826977) (lf 1826977)) (node (lf 1728595) (lf 9298140915524447191126) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 1062968268442927112) (lf 8255332403) (lf 8255332403)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 107212853018652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289668611578869858322) (lf 9298086840443081441308) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 990873288258060308) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 120958225186866) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035172900632860393480) (lf 963877535526600768) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12685107357) (lf 119853210615848) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 122609640030264) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 1044942872669356088) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959644171) (lf 864770297587630096) (lf 3959644171) (lf 3959644171)) (node (lf 180324605132808) (lf 9150539925943575281722) (lf 180324605132808) (lf 180324605132808)) (node (lf 1639378441399517284) (lf 76974940848136) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3375425)) (node (node (lf 4362346521) (lf 864791188308672536) (lf 4362346521) (lf 4362346521)) (node (lf 8929206034056162730178) (lf 1004393985495842824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306045013) (lf 134149814779916) (lf 66528306045013) (lf 66528306045013)) (lf 3506545))) (node (node (node (lf 1122438) (lf 105557411561507) (lf 1122438) (lf 1122438)) (node (lf 2007229) (lf 9150666010240467468316) (lf 2007229) (lf 2007229)) (node (lf 9224371956933029609626) (lf 1062972118746890278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 115461338054716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161207443) (lf 1135020368882270286) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 864786792409727022) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 891820484734795844) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 8117513251714218213436) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 7896071233846752313360) (lf 33537050976269) (lf 33537050976269)) (node (lf 8634058124478159274122) (lf 9298113881832055013440) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 103363220307976) (lf 7449927727) (lf 7449927727)) (lf 3162443)) (node (node (lf 88859811120685952352403462) (lf 1080969471201902616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544200348022960848916) (lf 1062924286098661384) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147479) (lf 127553281785876) (lf 8121147479) (lf 8121147479)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301992559493136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 837755296490520604) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134704470204565) (lf 1004418175020449804) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515448) (lf 972892978165727252) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1206980094371930116) (lf 963877534318641198) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524279136297) (lf 1080963973643681832) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 13289119814) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 134153707094086) (lf 974943) (lf 974943))) (node (node (lf 116558702747794) (lf 138551552344160) (lf 116558702747794) (lf 116558702747794)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 7047258153) (lf 1062958370959122502) (lf 7047258153) (lf 7047258153)) (node (lf 3522845) (lf 1044953874094161990) (lf 3522845) (lf 3522845))) (node (node (lf 778273) (lf 927827290380009496) (lf 778273) (lf 778273)) (node (lf 12322920488879339945998) (lf 8855401042256591503444) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 7748515291257270468616) (lf 16175194349) (lf 16175194349)) (lf 3473755))) (node (node (node (lf 2617319431) (lf 107214061027352) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 8855274910680699322396) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 846758100181942292) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180968664) (lf 103365502009386) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 9731956875) (lf 878307492936286266) (lf 9731956875) (lf 9731956875)) (node (lf 7010609527555859234970) (lf 1116998268757737512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348640) (lf 16375513183) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1958111) (lf 129757136912476) (lf 1958111) (lf 1958111))) (node (node (lf 31337759301653) (lf 1116971880478343184) (lf 31337759301653) (lf 31337759301653)) (node (lf 118211393151111) (lf 9298276005921082507318) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 1099000918718709842) (lf 16846266603) (lf 16846266603)) (lf 3227955)) (node (node (lf 1826971) (lf 6442778648) (lf 1826971) (lf 1826971)) (node (lf 63228026216531) (lf 1135026961187078234) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 8707908112678497615880) (lf 16443662547) (lf 16443662547)) (lf 3309923))) (node (node (node (lf 1140924423) (lf 878307490923020316) (lf 1140924423) (lf 1140924423)) (node (lf 12282388627) (lf 9150539909450900865052) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 1062972117538930708) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 12616958008) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224996691971768328) (lf 105559559241763) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 139100906021021) (lf 131948912312360) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315726437) (lf 134155384815672) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 990900775847247928) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537361547) (lf 1116971880478474256) (lf 10537361547) (lf 10537361547)) (node (lf 58829979639883) (lf 1135009369001033786) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 81372987424776) (lf 16980484331) (lf 16980484331)) (lf 3506497)) (node (node (lf 6510092321) (lf 1080963973643681816) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056095482002) (lf 1004400582565707784) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 91269397528596) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3277173))) (node (node (node (lf 5033271307) (lf 117660831105064) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 837765192095219752) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 882798991828877354) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 129754989428796) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7748434236364146507923) (lf 1080980466318344227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 927837187193028654) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 945863680263340100) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 7748524331441874059332) (lf 3457297) (lf 3457297))) (node (node (lf 85837127537679366701088780) (lf 9150449830861283524624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663117) (lf 8855419045659984740416) (lf 1663117) (lf 1663117)) (node (lf 16175194319) (lf 115457848393736) (lf 16175194319) (lf 16175194319)) (lf 3342667)) (node (node (lf 127005875298439) (lf 1117005965339246616) (lf 127005875298439) (lf 127005875298439)) (node (lf 134704738771155) (lf 1004384090159480844) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986798647) (lf 882786895388934164) (lf 7986798647) (lf 7986798647)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 927848735286345744) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 1080949679992406044) (lf 12550758539) (lf 12550758539)) (node (lf 9002984002601856041108) (lf 1044912086343999500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775554793) (lf 1098997066267262996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537279629) (lf 1116999921649516590) (lf 10537279629) (lf 10537279629)) (node (lf 66524816023577) (lf 954865381221548072) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053717661) (lf 14094426194) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105595) (lf 129755928952906) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 702640708586242064) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 118760812568650) (lf 8121032745) (lf 8121032745)) (node (lf 3162407) (lf 9003002008747719229510) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 85768349646872) (lf 188431) (lf 188431)) (node (lf 13893197967) (lf 9298140914424935563348) (lf 13893197967) (lf 13893197967)) (node (lf 1153054011731837160) (lf 9002893888271801679880) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3277149))) (node (node (node (lf 10134560903) (lf 113262784528408) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 7896071240443822080028) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061472918) (lf 1004411578487455764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 120957688315946) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 981891933633462330) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 1117005965339246632) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1004410480989077554) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 134156257230956) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330320810210796666888) (lf 6862891436130552741904) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1035941177349128326) (lf 8043645209526441345082) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 129756868477023) (lf 16846250155) (lf 16846250155)) (lf 3359031)) (node (node (lf 1826959) (lf 819750793317302296) (lf 1826959) (lf 1826959)) (node (lf 102157552558725185994768402) (lf 1135039055815114848) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 103363488743436) (lf 16846315699) (lf 16846315699)) (lf 3244397))) (node (node (node (lf 2751537157) (lf 981891931620196380) (lf 2751537157) (lf 2751537157)) (node (lf 133602945163411) (lf 9298122869240100470812) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 122606687027238) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 14093533240) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 720655664502898824) (lf 1080969471201927232) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953559197) (lf 1135039055815114792) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 909830485197799484) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 127557845188664) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 783705506442493968) (lf 14698111123) (lf 14698111123)) (node (lf 12175328513094792527882) (lf 927847082797678656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974509) (lf 7748299118475156291592) (lf 1974509) (lf 1974509)) (lf 3227973)) (node (node (lf 105563922071696) (lf 954865381221548056) (lf 105563922071696) (lf 105563922071696)) (node (lf 51132995624981) (lf 882780300131205128) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549875) (lf 9932570644) (lf 16980549875) (lf 16980549875)) (lf 3424633))) (node (node (node (lf 11476770955) (lf 13087014952) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 963865983540641832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 122610043404330) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 115461874925636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15944596496389) (lf 1135023667417153620) (lf 15944596496389) (lf 15944596496389)) (node (lf 96718788228421268288241696) (lf 8855392014166615818286) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 990899676537126980) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 972892981386952772) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230805) (lf 8855391997673941401616) (lf 121506572230805) (lf 121506572230805)) (node (lf 1810629) (lf 1135012667535917120) (lf 1810629) (lf 1810629)) (node (lf 16040911055) (lf 129751499767816) (lf 16040911055) (lf 16040911055)) (lf 3490127)) (node (node (lf 126456052375686) (lf 1117009263874179096) (lf 126456052375686) (lf 126456052375686)) (node (lf 121510330785941) (lf 9396019212) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 972880883537641492) (lf 16712130775) (lf 16712130775)) (lf 107212852977692)))) (node (node (node (node (lf 872488965) (lf 107212048171024) (lf 872488965) (lf 872488965)) (node (lf 1400973) (lf 9150368772665060474908) (lf 1400973) (lf 1400973)) (node (lf 65426781003847) (lf 1099000914021089292) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283609) (lf 103365233573926) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1171471) (lf 927848737836482614) (lf 1171471) (lf 1171471)) (node (lf 94902964506261946789871642) (lf 1116994970222805032) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 14765514844) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 127557442535506) (lf 2105535) (lf 2105535))) (node (node (lf 5838659591) (lf 837748699420622864) (lf 5838659591) (lf 5838659591)) (node (lf 14228693186) (lf 8855392018564662329398) (lf 14228693186) (lf 14228693186)) (node (lf 16108036326) (lf 1062960569982378058) (lf 16108036326) (lf 16108036326)) (node (lf 3326247) (lf 9003002015344788996178) (lf 3326247) (lf 3326247))) (node (node (lf 1319067) (lf 95660598951960) (lf 1319067) (lf 1319067)) (node (lf 1695889) (lf 9150666041026793046100) (lf 1695889) (lf 1695889)) (node (lf 7852679251) (lf 972888579313844232) (lf 7852679251) (lf 7852679251)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 13087014936) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 9150449837458353291292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564376788) (lf 1004418175557320724) (lf 14564376788) (lf 14564376788)) (node (lf 16980599019) (lf 103366038880306) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 1135014320964337722) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311901) (lf 1135023662652096552) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 1099000916571226162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 945859281344233528) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330428900450345582600) (lf 9297861653864642740240) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4765294601) (lf 9298023806540972556346) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930667) (lf 1062970465587028060) (lf 68727060930667) (lf 68727060930667)) (lf 3391803)) (node (node (lf 2214830097) (lf 1080959575597105176) (lf 2214830097) (lf 2214830097)) (node (lf 133605092925651) (lf 630578720997998600) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867123) (lf 14496661516) (lf 68727597867123) (lf 68727597867123)) (lf 3285391))) (node (node (node (lf 2751668233) (lf 1135014318951071772) (lf 2751668233) (lf 2751668233)) (node (lf 1466517) (lf 9298140883638609985564) (lf 1466517) (lf 1466517)) (node (lf 138003407790235) (lf 1004413778718703654) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329235005) (lf 15838576696) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570207763) (lf 981897981551394894) (lf 5570207763) (lf 5570207763)) (node (lf 2072765) (lf 7822239238048180518958) (lf 2072765) (lf 2072765)) (node (lf 7449944167) (lf 990895278490615868) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 972886383780216892) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 7084387473004291375120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15772278987) (lf 8043735284817523802176) (lf 15772278987) (lf 15772278987)) (node (lf 7584211047) (lf 7748380183268449107976) (lf 7584211047) (lf 7584211047)) (lf 3162439)) (node (node (lf 1368103) (lf 954868679756480536) (lf 1368103) (lf 1368103)) (node (lf 64327672045637) (lf 122610043125768) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 111060607123476) (lf 16980549845) (lf 16980549845)) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 136347495235619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220161190) (lf 1116988373152940072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718556701) (lf 1099000916034355242) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 129755526299716) (lf 1056891) (lf 1056891))) (node (node (lf 10182981046451145187346) (lf 1117010368419266646) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 140750441922748) (lf 1116988373153349678) (lf 140750441922748) (lf 140750441922748)) (node (lf 15503777959) (lf 1062972120760156228) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 1044953873959944260) (lf 3375385) (lf 3375385))) (node (node (lf 6936696433977169445004) (lf 1134986279256850448) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1810573) (lf 954876377143345230) (lf 1810573) (lf 1810573)) (node (lf 62129856946281) (lf 891787497708126216) (lf 62129856946281) (lf 62129856946281)) (lf 3293523)) (node (node (lf 57727112241161) (lf 131948912312344) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510599237829) (lf 1004406080392364044) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 972885281584218132) (lf 16577781975) (lf 16577781975)) (lf 117660831105059))))) (node (node (node (node (node (lf 286725) (lf 878287698908119056) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 1135043453861691416) (lf 1400875) (lf 1400875)) (node (lf 134704738771093) (lf 909804096918732812) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528440295481) (lf 8117459186528457113620) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1206973497100812292) (lf 878304193596047406) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737953558553) (lf 954863182198259752) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766869) (lf 13154902084) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007727) (lf 120959567364166) (lf 1007727) (lf 1007727))) (node (node (lf 117108525670547) (lf 1135026965952036954) (lf 117108525670547) (lf 117108525670547)) (node (lf 581699) (lf 9150422830154240180278) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 122610043633734) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440925) (lf 9003056050843736145988) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615890572) (lf 819740897712504856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1695823) (lf 1117005965339394126) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 1062924286098341896) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 2684641304) (lf 4630683653) (lf 4630683653)) (node (lf 129754989936780) (lf 9297978754052024352796) (lf 129754989936780) (lf 129754989936780)) (node (lf 135804250415315) (lf 1004400583371014164) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284696) (lf 129753513033766) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5301723147) (lf 1080971125167358006) (lf 5301723147) (lf 5301723147)) (node (lf 138001260109995) (lf 981890277923356712) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 15838576735) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 15839461484) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 981863889643962384) (lf 14429642887) (lf 14429642887)) (node (lf 6912925767) (lf 1116992771199860790) (lf 6912925767) (lf 6912925767)) (node (lf 7315742763) (lf 1004423677276291154) (lf 7315742763) (lf 7315742763)) (lf 3326251)) (node (node (lf 1269911) (lf 116553870016536) (lf 1269911) (lf 1269911)) (node (lf 50033618231379) (lf 1080981565830070358) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 1098997065461956616) (lf 7718199347) (lf 7718199347)) (lf 3162467))) (node (node (node (lf 1122313) (lf 878297595318222876) (lf 1122313) (lf 1122313)) (node (lf 11289920813158002606098) (lf 8043735265026314502172) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 1004423673115541524) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 127555295051826) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224988445433233416) (lf 981890277923356707) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16980091067) (lf 1080983764853276712) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 14497079352) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 1062957271447273528) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107127819) (lf 954842291477217296) (lf 6107127819) (lf 6107127819)) (node (lf 180326886850568) (lf 9298113878533520130106) (lf 180326886850568) (lf 180326886850568)) (node (lf 1639378441600868452) (lf 7231754255613330292744) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3408193)) (node (node (lf 6509830169) (lf 927841584031383576) (lf 6509830169) (lf 6509830169)) (node (lf 8043744303020015894674) (lf 12818907144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582389332) (lf 7748479264659274694668) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3539313))) (node (node (node (lf 1179785) (lf 105557613084712) (lf 1179785) (lf 1179785)) (node (lf 2007189) (lf 9298239962830412316700) (lf 2007189) (lf 2007189)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 14497054780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013756563) (lf 963886881576763476) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 8855301942174068244526) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 1004411581708681284) (lf 7986798663) (lf 7986798663)) (node (lf 3260685) (lf 990910677894529084) (lf 3260685) (lf 3260685))) (node (node (lf 51129237020685) (lf 8043645186436697161744) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663173) (lf 963875879816708160) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 107761266884616) (lf 7449731119) (lf 7449731119)) (lf 3244363)) (node (node (lf 100617059360903) (lf 1116998268757737496) (lf 100617059360903) (lf 100617059360903)) (node (lf 12544308438262509879316) (lf 1098983321566609416) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147447) (lf 129752305074196) (lf 8121147447) (lf 8121147447)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 864770297587589136) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 864776894657396764) (lf 12550791339) (lf 12550791339)) (node (lf 9003002018649834406084) (lf 118756651819020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466164280) (lf 8117513229723985657876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731940491) (lf 981891932828155950) (lf 9731940491) (lf 9731940491)) (node (lf 66524279136281) (lf 1116992771199516712) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 13557555274) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 14497169482) (lf 909407) (lf 909407))) (node (node (lf 1237015) (lf 1117024662070427760) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 8043645207327418089526) (lf 1630403) (lf 1630403)) (node (lf 8121098345) (lf 1062972120894373958) (lf 8121098345) (lf 8121098345)) (node (lf 3359007) (lf 1062968272603676742) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 954848888546885656) (lf 221207) (lf 221207)) (node (lf 12322920488879339913230) (lf 981901273442500692) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 972885280778911752) (lf 16175194345) (lf 16175194345)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 107214597963800) (lf 4764803079) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 9150422815860589019164) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061571270) (lf 882786897200971796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 107763548586026) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 927848738104918074) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029098) (lf 1135012667535654952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 16376389748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 134155183489116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31337759301641) (lf 1134986279256260624) (lf 31337759301641) (lf 31337759301641)) (node (lf 127007486173319) (lf 7600923351756606799930) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943819) (lf 120960775348316) (lf 16040943819) (lf 16040943819)) (lf 3277107)) (node (node (lf 1237135) (lf 131948911853592) (lf 1237135) (lf 1237135)) (node (lf 50033618214931) (lf 9298239996915272777818) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 9003056017858387312648) (lf 16577880275) (lf 16577880275)) (lf 3342691))) (node (node (node (lf 22541666164743) (lf 927848736091652124) (lf 22541666164743) (lf 22541666164743)) (node (lf 16308953267) (lf 9298113862040845713436) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 1099000914557960212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 13153894456) (lf 2072701) (lf 2072701))) (node (node (lf 9731956873) (lf 105559559266368) (lf 9731956873) (lf 9731956873)) (node (lf 1581245) (lf 136347495694376) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 882808887433527356) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 1044943972181000248) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550643867) (lf 1134986279256391696) (lf 12550643867) (lf 12550643867)) (node (lf 50033081278475) (lf 9298239979323086733370) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941739) (lf 666607515399782408) (lf 1941739) (lf 1941739)) (lf 3522881)) (node (node (lf 10805813393) (lf 1116992771199516696) (lf 10805813393) (lf 10805813393)) (node (lf 1744981) (lf 122604673761288) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 93468420816916) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3309941))) (node (node (node (lf 5033287691) (lf 119859854393384) (lf 5033287691) (lf 5033287691)) (node (lf 65424767508519) (lf 864786790262095912) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555816989) (lf 1004410480452206634) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 134153036005436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 1080980466318344259) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 9298086850338686091310) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 1004418178778546244) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 972886384317087812) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 9298023783451228373008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906463941) (lf 9298140903429819285568) (lf 15906463941) (lf 15906463941)) (node (lf 16175194287) (lf 14496628744) (lf 16175194287) (lf 16175194287)) (lf 3359055)) (node (node (lf 100067236438150) (lf 1135020364117164056) (lf 100067236438150) (lf 100067236438150)) (node (lf 119311307530389) (lf 747674510333100044) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 7305757411287486660628) (lf 7986667575) (lf 7986667575)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 954870333050617872) (lf 1597579) (lf 1597579)) (node (lf 15772115115) (lf 1116978477548240924) (lf 15772115115) (lf 15772115115)) (node (lf 9003002017000365523092) (lf 1044957718492545036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554777) (lf 9003001981259928535060) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537279629) (lf 1135014320159031342) (lf 10537279629) (lf 10537279629)) (node (lf 66524279021593) (lf 981886979388424232) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 14966997074) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 134153975529546) (lf 2105591) (lf 2105591))) (node (node (lf 5838675991) (lf 79167521751056) (lf 5838675991) (lf 5838675991)) (node (lf 6778691653) (lf 9298023804341949300790) (lf 6778691653) (lf 6778691653)) (node (lf 136905372803303) (lf 122610043666506) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 9003056051943247773766) (lf 3227943) (lf 3227943))) (node (node (lf 778263) (lf 1080949679992307736) (lf 778263) (lf 778263)) (node (lf 16040714439) (lf 1080980466318442580) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 972886380290555912) (lf 1990771) (lf 1990771)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 116561319460888) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 8043645193033766928412) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 909808494965243924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 134151828045866) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892706443) (lf 107214866743354) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026781) (lf 116554675683368) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 1004411580500721714) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 882808885621522488) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330428900450345598996) (lf 7084252365015470014480) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1035945575395639430) (lf 864793389479493690) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 129757339123820) (lf 15772246187) (lf 15772246187)) (lf 3424567)) (node (node (lf 8191210140627507527822) (lf 864786790262095896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438002440724053245970) (lf 1135043453861691488) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 107761535320076) (lf 16309182643) (lf 16309182643)) (lf 3260781))) (node (node (node (lf 22541666230281) (lf 107212853477404) (lf 22541666230281) (lf 22541666230281)) (node (lf 1089973376620322962) (lf 981870487116922908) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139035) (lf 882796792805621798) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558109) (lf 1769528) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1204243) (lf 1080971125838446656) (lf 1204243) (lf 1204243)) (node (lf 16980123837) (lf 1135043453861691432) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 1004413780195098684) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 972885284268572732) (lf 3260675) (lf 3260675))) (node (node (lf 12550627467) (lf 9297942718657935556624) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519691862294538) (lf 8855365002464456196160) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2072813) (lf 8117233999950018412552) (lf 2072813) (lf 2072813)) (lf 3260741)) (node (node (lf 319523) (lf 1080966172666970136) (lf 319523) (lf 319523)) (node (lf 64327135158341) (lf 1004410478170505224) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662549) (lf 103364025614356) (lf 16443662549) (lf 16443662549)) (lf 3449251))) (node (node (node (lf 11476787339) (lf 131948911853603) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 981880382318559272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 1004423674591936554) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513899808129212) (lf 14497120324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 46731190542357) (lf 981902379597906006) (lf 46731190542357) (lf 46731190542357)) (node (lf 11806492703664705601568) (lf 9150539919346505515054) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 1004423676336767044) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 8117513256112264724548) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 9298113855443775946768) (lf 88521223348365) (lf 88521223348365)) (node (lf 1941701) (lf 9150666030031676768320) (lf 1941701) (lf 1941701)) (node (lf 16040911023) (lf 134149546344456) (lf 16040911023) (lf 16040911023)) (lf 3162451)) (node (node (lf 1035927981531652230) (lf 1135023662652096536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 134704470319301) (lf 14966423564) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 8117414150532183326740) (lf 16712130743) (lf 16712130743)) (lf 107214061027363)))) (node (node (node (node (lf 1409359877) (lf 1080971122617221136) (lf 1409359877) (lf 1409359877)) (node (lf 1941675) (lf 7084369465202851627036) (lf 1941675) (lf 1941675)) (node (lf 47834326425623) (lf 1004393986301149204) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 107763280150566) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1140973579) (lf 954870335600754742) (lf 1140973579) (lf 1140973579)) (node (lf 94905178124558541550665754) (lf 1135009369000722472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 14764728412) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 129756465823826) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 864770297587499024) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 16644907238) (lf 1062972121162809418) (lf 16644907238) (lf 16644907238)) (node (lf 3424553) (lf 1044956074325377116) (lf 3424553) (lf 3424553))) (node (node (lf 1319063) (lf 100059182333976) (lf 1319063) (lf 1319063)) (node (lf 16174932113) (lf 9298239993616737894484) (lf 16174932113) (lf 16174932113)) (node (lf 7852679219) (lf 8117513223126915891208) (lf 7852679219) (lf 7852679219)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 131954482479128) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136354006221012) (lf 118757188689940) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599003) (lf 107764085456946) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600842263877932630150) (lf 927848738507571264) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953559227) (lf 981902372551442472) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 122608163455032) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 891820483057057848) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269787) (lf 783705503087001616) (lf 1269787) (lf 1269787)) (node (lf 7047012361) (lf 927843784262795322) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930661) (lf 1062972122370768988) (lf 68727060930661) (lf 68727060930661)) (lf 3506491)) (node (node (lf 4362346525) (lf 1116988373152940056) (lf 4362346525) (lf 4362346525)) (node (lf 118211795902611) (lf 1004379691844468744) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329415253) (lf 120955675049996) (lf 68727329415253) (lf 68727329415253)) (lf 3441009))) (node (node (node (lf 9664798854) (lf 107214061027368) (lf 9664798854) (lf 9664798854)) (node (lf 2007219) (lf 1080949679992864796) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029675210) (lf 1004418176765280294) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 16375513144) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570453523) (lf 113262784675918) (lf 5570453523) (lf 5570453523)) (node (lf 16980091037) (lf 7084387489496965791790) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 1004423675799896124) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 972888582803505212) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 9297996761853464100880) (lf 1286173) (lf 1286173)) (node (lf 13893197963) (lf 954868680561950784) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 93467615510536) (lf 7584211023) (lf 7584211023)) (lf 3424585)) (node (node (lf 30239724216359) (lf 963875879145439256) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995510293) (lf 990866691188293640) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863572) (lf 115458653700116) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3375485))) (node (node (node (lf 1155085) (lf 136347495456808) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161174) (lf 1135002771930857512) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839492374438441861204) (lf 12819251250) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056887) (lf 134153572876356) (lf 1056887) (lf 1056887))) (node (node (lf 10182981044251920580612) (lf 1135024766928781398) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1153027620231151776) (lf 1135002771931267118) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 1099000917779185732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 1062968272469459012) (lf 3424537) (lf 3424537))) (node (node (lf 8117288054694580748428) (lf 9150666003643397701648) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1941645) (lf 963883576398102606) (lf 1941645) (lf 1941645)) (node (lf 70926084186217) (lf 945830694041878536) (lf 70926084186217) (lf 70926084186217)) (lf 3342675)) (node (node (lf 57728185999369) (lf 136347495694360) (lf 57728185999369) (lf 57728185999369)) (node (lf 134705007239381) (lf 882782499154460684) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577781943) (lf 8117450179329202356244) (lf 16577781943) (lf 16577781943)) (lf 119859854393379))))) (node (node (node (node (node (lf 155659) (lf 107212047712272) (lf 155659) (lf 155659)) (node (lf 32438747488267) (lf 783712100156768284) (lf 32438747488267) (lf 32438747488267)) (node (lf 134705007206597) (lf 1004413776973873164) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 8560181044298291658772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1206980094371930122) (lf 878307492130979886) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 66524816023607) (lf 963870381587218472) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 13154115652) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007711) (lf 127556637229126) (lf 1007711) (lf 1007711))) (node (node (lf 14295408787) (lf 131954482479200) (lf 14295408787) (lf 14295408787)) (node (lf 614467) (lf 9297996782744185028662) (lf 614467) (lf 614467)) (node (lf 62129454227497) (lf 990900776048754758) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473693) (lf 8117513257211776352326) (lf 3473693) (lf 3473693))) (node (node (lf 270359) (lf 837755296490422296) (lf 270359) (lf 270359)) (node (lf 61028197556295) (lf 1135020364117311566) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200706664) (lf 1098953083654176776) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3391835))) (node (node (node (lf 1105927) (lf 4496621592) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 122605479067668) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531563521933528) (lf 134151559610406) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5301723143) (lf 1116999922186387510) (lf 5301723143) (lf 5301723143)) (node (lf 138001260109979) (lf 105559559241768) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 15839518828) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 16376332404) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 79171279847440) (lf 14429905047) (lf 14429905047)) (node (lf 56630687883271) (lf 9150666024534118629430) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 1062964968028889170) (lf 7181262891) (lf 7181262891)) (lf 3359023)) (node (node (lf 1269903) (lf 117653515862040) (lf 1269903) (lf 1269903)) (node (lf 47834460741651) (lf 1080983764853325914) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577896691) (lf 8560280116893024223240) (lf 16577896691) (lf 16577896691)) (lf 3228003))) (node (node (node (lf 13745036271623) (lf 878301993364799516) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289920815357025861650) (lf 954848889352650780) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072694859) (lf 1044916484390510612) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 129754318340146) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971784716) (lf 981890277923381312) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12685107357) (lf 1117012562409111592) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 14967046200) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 1098986069003108408) (lf 17249050817) (lf 17249050817))) (node (node (lf 6107389979) (lf 79171279978512) (lf 6107389979) (lf 6107389979)) (node (lf 180326886834184) (lf 1080966172667281466) (lf 180326886834184) (lf 180326886834184)) (node (lf 16175177963) (lf 972854494452875272) (lf 16175177963) (lf 16175177963)) (lf 3440961)) (node (node (lf 4362346513) (lf 954863182198259736) (lf 4362346513) (lf 4362346513)) (node (lf 8929188018558074372242) (lf 9127583752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250681444) (lf 972880883000770572) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3178869))) (node (node (node (lf 1006739467) (lf 107215269134376) (lf 1006739467) (lf 1006739467)) (node (lf 134153036513428) (lf 9298275991627431346204) (lf 134153036513428) (lf 134153036513428)) (node (lf 1810525) (lf 12819185706) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 120958896275516) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161240211) (lf 981901280086278228) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 9150449847353957941294) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 909834883244310596) (lf 7986798631) (lf 7986798631)) (node (lf 3293453) (lf 1062968271932588092) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569877) (lf 864770299735310352) (lf 51131384569877) (lf 51131384569877)) (node (lf 1810635) (lf 9298122889031309770816) (lf 1810635) (lf 1810635)) (node (lf 16175194347) (lf 108860778528776) (lf 16175194347) (lf 16175194347)) (lf 3260747)) (node (node (lf 127005875364007) (lf 1135012667535654936) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510599237843) (lf 1099000913752653832) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986896983) (lf 134150351650836) (lf 7986896983) (lf 7986896983)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 864770297789153296) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 954848888546983964) (lf 11745452171) (lf 11745452171)) (node (lf 8117540287063797563540) (lf 122610043158540) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710259417144) (lf 9002956945263654748180) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537246859) (lf 107214061436974) (lf 10537246859) (lf 10537246859)) (node (lf 35737953443865) (lf 1135007169977434152) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353237) (lf 13556768842) (lf 16980353237) (lf 16980353237)) (node (lf 909375) (lf 120959835799626) (lf 909375) (lf 909375))) (node (node (lf 1677910035) (lf 1135043453861691459) (lf 1677910035) (lf 1677910035)) (node (lf 1663171) (lf 864791190456238134) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1099000917913403462) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 1098997069622706246) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 963856087935844376) (lf 221199) (lf 221199)) (node (lf 13893198023) (lf 8855419056655101018196) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 8117450172732132589576) (lf 16175177961) (lf 16175177961)) (lf 3178845))) (node (node (node (lf 4765048839) (lf 107214866432024) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 7600923335263932383260) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8191327264458147414166) (lf 1004410478975811604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615731) (lf 111062083518506) (lf 8389615731) (lf 8389615731))) (node (node (lf 11745239183) (lf 954870335869190202) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150620029082) (lf 981897974504865832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 122607492333618) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 129757942218856) (lf 8658067577) (lf 8658067577))) (node (node (lf 31338296188949) (lf 702640709391581200) (lf 31338296188949) (lf 31338296188949)) (node (lf 1035945575865442498) (lf 7822284280641524072506) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 122610312216668) (lf 16040943787) (lf 16040943787)) (lf 3309875)) (node (node (lf 1826967) (lf 136347495235608) (lf 1826967) (lf 1826967)) (node (lf 63228026183699) (lf 9298276025712291807322) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 81373255860236) (lf 16577880243) (lf 16577880243)) (lf 3424613))) (node (node (node (lf 1677795335) (lf 954870333855924252) (lf 1677795335) (lf 1677795335)) (node (lf 12550824083) (lf 8043744272225569259548) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 12819152934) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 13288128568) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 9731940489) (lf 107215269396544) (lf 9731940489) (lf 9731940489)) (node (lf 12953559197) (lf 138546787385384) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 1004410481660166204) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 1062958370958917688) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 7084333429808762830864) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519692063694914) (lf 9298276008120105762874) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 7231790284410349322248) (lf 16980517101) (lf 16980517101)) (lf 3547567)) (node (node (lf 12953329821) (lf 1135007169977434136) (lf 12953329821) (lf 12953329821)) (node (lf 51132995625029) (lf 860290892048072712) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250566740) (lf 8117333085738890510356) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3342709))) (node (node (node (lf 5033517067) (lf 6442778659) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258023) (lf 927837185984806952) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 1004413778987139114) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 108864805060676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15944596496403) (lf 1080980471888609364) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564847) (lf 7896161322331974303790) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 118760409915460) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 8117459212916736180292) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 927820694518611984) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624713357) (lf 1080969471202164800) (lf 13624713357) (lf 13624713357)) (node (lf 16040943823) (lf 120955406614536) (lf 16040943823) (lf 16040943823)) (lf 3440975)) (node (node (lf 126456052433063) (lf 116554675683352) (lf 126456052433063) (lf 126456052433063)) (node (lf 121510330785989) (lf 1004393985764278284) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130803) (lf 7453331363877431509012) (lf 16712130803) (lf 16712130803)) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 963877532305375248) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422538) (lf 1134992876326158364) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9003002018649834291348) (lf 1062926485121916940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775456473) (lf 97867675353126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187981) (lf 878304194132918326) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 102261024309288) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 1769663) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 14497235026) (lf 2105583) (lf 2105583))) (node (node (lf 3691175955) (lf 783705503086870544) (lf 3691175955) (lf 3691175955)) (node (lf 5704818693) (lf 927841585239539766) (lf 5704818693) (lf 5704818693)) (node (lf 136355549880550) (lf 990902975072010314) (lf 136355549880550) (lf 136355549880550)) (node (lf 3260711) (lf 990910679370924114) (lf 3260711) (lf 3260711))) (node (node (lf 778255) (lf 1116978477548142616) (lf 778255) (lf 778255)) (node (lf 8781650092016033906830) (lf 1117009263874277460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986913395) (lf 8117459179931387346952) (lf 7986913395) (lf 7986913395)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 117660831105048) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 864776896805077020) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136903762043093) (lf 1004413777510744084) (lf 136903762043093) (lf 136903762043093)) (node (lf 8255135803) (lf 909820588183715882) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 1080971125435793466) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311931) (lf 1080980466318344232) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 122610043469874) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 891816085010481208) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428896601853558792) (lf 8043483056850111528976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8486466157489704943750) (lf 8855301948771138011194) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 134155385634932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522871)) (node (node (lf 1318945) (lf 954858784151683096) (lf 1318945) (lf 1318945)) (node (lf 102158438020455122562727954) (lf 9298276037806919712880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 111060070252556) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309933))) (node (node (node (lf 1677860873) (lf 1080971123422527516) (lf 1677860873) (lf 1677860873)) (node (lf 1548467) (lf 8855419025868775440412) (lf 1548467) (lf 1548467)) (node (lf 138003407855819) (lf 1004410480183771174) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 14764703800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1812111379) (lf 1116999922857476160) (lf 1812111379) (lf 1812111379)) (node (lf 139101174472861) (lf 6863008546213539004462) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604257418583777348) (lf 945859282216828988) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3285391) (lf 8117450201319434911804) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 6863008529720864587792) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 9150512907644345892928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 8559955857719852957704) (lf 1957999) (lf 1957999)) (lf 3293509)) (node (node (lf 352291) (lf 1135009369000722456) (lf 352291) (lf 352291)) (node (lf 46734814781461) (lf 1004411577682149384) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582645) (lf 107762072190996) (lf 16980582645) (lf 16980582645)) (lf 3506553))) (node (node (node (lf 11476885643) (lf 131948912074792) (lf 11476885643) (lf 11476885643)) (node (lf 135801968418983) (lf 95663954444328) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 1062942977796333610) (lf 53332555767837) (lf 53332555767837)) (node (lf 9335178535360133824700) (lf 120959433146436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46730922074117) (lf 117660831187030) (lf 46730922074117) (lf 46730922074117)) (node (lf 11806492703664705568800) (lf 981880382721572910) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 1044942872669577284) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 9002956971651933814852) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682645) (lf 981863890047156240) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613965) (lf 9298239982621621616704) (lf 1613965) (lf 1613965)) (node (lf 16040714415) (lf 846751500763332616) (lf 16040714415) (lf 16040714415)) (lf 3227987)) (node (node (lf 31338833174537) (lf 119853210615832) (lf 31338833174537) (lf 31338833174537)) (node (lf 117112149942421) (lf 1004400582834143244) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 7305793440084505690132) (lf 16577880279) (lf 16577880279)) (lf 107214597963811)))) (node (node (node (node (lf 4630585349) (lf 1116999919636250640) (lf 4630585349) (lf 4630585349)) (node (lf 1548429) (lf 8043600157037493141532) (lf 1548429) (lf 1548429)) (node (lf 12618104422856248672278) (lf 12819005460) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185305) (lf 14496874534) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1140973575) (lf 963877534855512118) (lf 1140973575) (lf 1140973575)) (node (lf 94905178124558541550600218) (lf 927847081589604392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 14967079004) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 134154512400466) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 927820693310210064) (lf 12282159251) (lf 12282159251)) (node (lf 5839118407) (lf 981884780768084022) (lf 5839118407) (lf 5839118407)) (node (lf 16644964585) (lf 1099000918181838922) (lf 16644964585) (lf 16644964585)) (node (lf 3162411) (lf 1062970472834891868) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 102258474024984) (lf 1319055) (lf 1319055)) (node (lf 1974417) (lf 9298276022413756923988) (lf 1974417) (lf 1974417)) (node (lf 7986896979) (lf 990910674404868104) (lf 7986896979) (lf 7986896979)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 136352529055768) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 8043708243428550230044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644776150) (lf 122610043224084) (lf 16644776150) (lf 16644776150)) (node (lf 16980598971) (lf 115460666966066) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 954868679756480547) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 117654187327528) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 122608700391480) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 118760409694264) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 819734300642836496) (lf 3959660571) (lf 3959660571)) (node (lf 7046995977) (lf 954865382027067450) (lf 7046995977) (lf 7046995977)) (node (lf 1639371844329750628) (lf 1099000919389798492) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3522875)) (node (node (lf 6509830173) (lf 1135002771930857496) (lf 6509830173) (lf 6509830173)) (node (lf 120410819158163) (lf 666607518017028104) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867109) (lf 127552744914956) (lf 68727597867109) (lf 68727597867109)) (lf 3457393))) (node (node (node (lf 9664798854) (lf 107214597963816) (lf 9664798854) (lf 9664798854)) (node (lf 16443138197) (lf 1116978477548699676) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 122610043371558) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 107764756545596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10403094675) (lf 1080977173353726030) (lf 10403094675) (lf 10403094675)) (node (lf 16980091037) (lf 7822284274044454305838) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 1062972120223285308) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 8117477222917199183932) (lf 3350935) (lf 3350935))) (node (node (lf 33537051025429) (lf 7600923328666862616592) (lf 33537051025429) (lf 33537051025429)) (node (lf 14698504331) (lf 8855392024062220468288) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 97865662087176) (lf 7584210991) (lf 7584210991)) (lf 3457353)) (node (node (lf 88859811084653856798556166) (lf 981890277923356696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045589) (lf 1004423672310235144) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 14496727060) (lf 2023543) (lf 2023543)) (lf 3391869))) (node (node (node (lf 15944059559947) (lf 136352529055784) (lf 15944059559947) (lf 15944059559947)) (node (lf 1107989974220062870) (lf 837769590141796392) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12839366271999406669852) (lf 1564728) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056879) (lf 111063962566726) (lf 1056879) (lf 1056879))) (node (node (lf 10182981046450943836164) (lf 119859854442586) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140750441922720) (lf 7084387493895012302902) (lf 140750441922720) (lf 140750441922720)) (node (lf 1908841) (lf 909835982755938374) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 1098997069488488516) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615939732) (lf 9298275985030361579536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14832672909) (lf 981897974907617358) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242088) (lf 118756383064072) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424597)) (node (node (lf 1333122667058085896) (lf 138546787385368) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 121510599237781) (lf 1004410478438940684) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577650871) (lf 8560172037099036901396) (lf 16577650871) (lf 16577650871)) (lf 13087014947))))))
set_option maxRecDepth 524288 in
private def p26622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa7214fc2e3053d113624e844c883f127c20f4421893e10821c6c4a107190d46183835086ab0c1c1aa434f860e0d3a1dbc309076d404e24d84ac8953126c25444ab893612aa7fac1cb1fe93f961758fe49f7b0bac7de4fc986223f22808c1c9095d3e063608f809f53149c7d44f8f8b6a3e3a7b3c3031ecd3dfe1718f7e9ea70bbc7a9471b85d61c6a11cc2ef047108fe177823e872f129c1cb445d894611721b1c30f06c509ee176827a84ff0bb413f428185da0a021e1c31107850ab617582ac85570bac15543cb86220f2a1e2c31107890cd61868334886b129421a4433894a10ca218c4a5086109e6176827884fb0bb413e4333861a0cca197c30d065d0cc6186833087930c441e4442d894a10b2217c4a5085d0bee17482fa85f30ba417c446589461192230c4a308c1117e251845e88c7128c2314337861a0cda7e1c3111f853d8e2528f629ed70bb47b5500f826a40363cd86fd8faa1bf202ec237016e02bc02e46f78f2a1bdc07e471d8faa1c7239ac7d50e69402e72d86591cb9400680085caa01315b42c95007841a0aaa802c0551ac1400e02a8d62a0031d5c3e64fff9f461f327fec0391ff207c27fdc4f909e2188a19bc04109f60cda7fcc0b7016600627fbc4c1002207c27fac49b0d8212b2779cde11cce058c6de4e0b8d8211dc07a8fdb1f163fba6fdce0b07b20f546fd4e0b9c160f847794ff3851e0a0c4c243c786220f1a7f8c2ef015e3d4a7f7c1bd056a3fb609f816c9deb0f6477a4feb837e3fa63d1816d0e171d3c3854fe783963f4231bc1470c6e0e942264fe58c7e0ab2258c49b09613f8e278851c9fc315a42b384c89fbf18247eec79b0fa71f543e94fdb893606fc23b84ac9fb33f647ed89a1050e26727edc293051a2a027ecc29505160a444e14f1b9e3620a414988669e370a5414888309e0713c428c4a8d9c2a3c0c1eb8f1a878f16d41e349cd951a27327ebc3110616104a7e7cfcf10b13f560a5808f02f5154636285510ce13f4e73e8de707ae3a7a1e3c0e9078d21fe43f88d7051e20fa7e8c49b0d8212b47c182f49f9f235c15a88b89f9b0c3c29a84c89f97130400881f2855f0bac1574b13806a0172392c52500d212ec10487ad0e821c92546cb13051e0a145464b1395560a2458949cd939a26bc14189e49f9303841e44fc7894a10f27e2c03503e53f0e25184a507853f0627c84f50d592d0e10682ac848b07641224a4b94962d0c15a8b609f7f0c4407083c69f7b18fc1574f798d8a3de27ddc311078d3ee64348833051e22f236fc27f0246018a2d0c30d09de0cca273c4f103dd08ce050823284df139c2d0826f0976078436f87ac85630bac1584fb785d618fc1584fb5829a060211ec2ef04793ece17481cf05f13c2e11c85718aea15c42644efb83ae01a41054eed9e163bec19e8eec9e170cfc19d8f0a9f633d2c3704faf8d3a1a4c3144fad8d62198a7a3c3070a4e3d1c7d44fab80463e9a7d4c1d700de082a7d3c4d306313e9626985250606075c034802304161c7c18c47578f2a1d5a7d1c7950ded3e8614a85ca9aff0c0c0b28f671afe1d6437cc7410df136a66ce8da907aa363a7cfc4bd097e192a798c2410e4f03b4133472189f63cc238ac6c70ce91bae0e486bd0936157c17380a1052e1e5c3ce87eb0f821c3439387e90dd61efc7ce8233018e03242c18585040a1384015806900361494265820b0e461c843ca87d10db21e9c38a800b0976078408b85e903321a4409e862d05613e762af82e7014208c27cdc6c705f93e6635a82f2895f126c35e84ae9f2f074417e4f4989a23d227cac7290de13e4e31c86c30d593e4603782088e531f6c3944f8f81d20f2a139c2e504e53e061708f8084a70064799825304f93e363f587269f171e64381c7e10e0518e631d863909910bfe17486cb05fd3e2617482fe9f0f05042274f858abe16127c1c74b0f3f1e843cf4f8183960bda7bfc637028e0a727bec2eb0c8e3de62b386ac830b02bc0e880d28307060c0cd81849d7f12ec7bc85429aff0f8406c80fe8c573afc6bf46278c561a5431347818f021fac37d4ebf867e3afa7bdc6570a853de63d887db0f493dde32b83df0b993dd6291853e9ee7149429f4f7186723afa7b7c5431edb1d4c3d9c7d10f653da632c85cc8e3f3da438f46d78dae1f2c2e64f6b8bfe049c13e47638ec63da63ed87509ecf135401283e106313d961ec80db01fd3d8e2ff812708613d860df8199095a1c343f587969ebf0c242cd80db076d1bd63dd86f49ebb1d8c3ed86e08c33184c30c86ac9eb705940454f59822a178c09c8f578c1e3d5637f87a10fad3d4e2b6823c9ea3145c7a7c6170c3e1ab22a2c03d03e515062a284b30a811c6e32382ac84770bbc11d4679894e15dc1cb46778cee1a4c33c46df8dbe1c6a7a6c7c70eb71f6c3b146d18da21d6a7a5c7db0e3d3d2632c85428ef31b5c3bc472d8dae1cb27a3c3531e8b1b6c3914f438a863d063b187db0f611da63588584846f0bbc11b46db8db61da279fc40306351c4e3ed871286370c2c18d4f3d8e563cee3e887209e73032c79bc79d1e6b1f0437541218242049400c4f338246047c00c42fd85d20bf2798c04103e53cbe39c87eb0fb90bd617082f49e5b06740d281809e571a6434b830d061e0e5a794c4cd0c0e1712793c19f034e06026cac339067e3652792c1cb05e5) (q (ReplayFast.packedGroup 6 0x10d288dc46b1331406e318901aa233071409c51178bc6182a073c11320f5038e07380e3036944562888344a22707447c45111801a018a83dc6b9038a41ea887c1d10d9a3e2285fc2d1217d44366b9833b1d11442e16882faa2130bac0a681b4a20f015c860510588ea3f9a879c49121e60062881c29f0e771cec3a2504583964112859c6b1039211d485951019e6e031a7dbc14d1f6d43fe05b81e5047941de0e49077019143f61dc8430a1f7126c08a8f99096143e61df840ea10715dc84150f780ae04e287ac6310cc91dc63b8879ca1e70524082817ca1e3049c2195017a026405c33150ef8796105280dc6b3203543b67fc823ca1d70c44187845ea10702ec11e476fa1061dba383c0c90e0e05b2874c70b02dd439e3858662a1cb083c11d50e385c61ce436e829d021a090413e50e189f6010419a508f857e423a86fc20d204b02ec81250dd8dd21d6286dc6d90e4543663518674a1af191c10a82b0a1ab405c80950d38dfa1d1c17b50d189ee0cd285dc1bf01ea42ec7ed440b88160c6a867c159055d43363c1879aa1971e1c3cc50c980aa0322863c2f502de4316384874aa12b028c063508fa12a083417e819b033e423a831c69f20c5430e3668f969f6f08347db410f8222043c12286d58e5a1b52846c13f2119052e0a4814b0031423615c908ca183044c09c50bf83a23e6a85ec14f030140862888059204142ee806813aa1731a5434e8674a16f150c85ac6e90f7142ce8499010a16317dc35650af8aca0e2a2d7c5af0d5942b60e786cd05f908c62b28230a1571d2c3cf84b0a153053484850a780460222852c0990449428e01b805ea14314cc10b509f841a418c0d38fb6a13b0aec35a82f4a1371e6c3ae83448ac70ae42b150998aee418a84bc6b32025425610686930d2e0ac40d39062a1271e743dd8f350f2e3e34050855f1f0a08cc0fd80c8a1230834847d0630d3e0ac2846c633053d422e17a866521131ebc3a2475f8ebe1e72843c1ad1ea542163d590838f061082840c0570191161e04d818f0b0d41fe3748710a0a7053c829507da06a160a83dc4b1201a04e280cc6bd20324042830c6bf20c141e602b80cb20ef3cdc258507585e640cc09c50739e6609fa838c0a9071941be3248464811b023400c506d863e17b4835c11d0841158e319813f05c611e435981bf09361e5c3cc87390e061ebc14f829d02da05bc332866310fe01a4292859d01b214fc3d88f4b0e521e9410482450bd6158c3d450698142419e17a9049018d41960579063841a08ea830d04d2072160a385c70b0fcd417e1ac845ea0bb13c40f8505b829e118a82cc55d0715415e0a0847320ab18c4227505386b2118a820c1bf2081410e821838aa0a305643248462a09f03d40b64587853e081411d45818b0e19fc2c0504d837a412e35f82f4a0931bb43a55047815e08ea822c6c105e9410e1a48382a083404481fcf8b02dd40f63dd8584a077157418f838ca0731d343e250378d9e1d4281ad029096140ce37f874aa0630504318902f874a1132816c55d0b0940ae80990298f3e1f0a7bbcf770191409e2b6823aa04b15dc11d502389de1472810c0c91eee1612383cf350e0d407e3bc8754a03b18c4226501ba026406633290178f5e1e62803d0111fb33cdc0644fa78eae1c3a7ccc6dd0f2d3e460e78f889f0f00c401981b49ef71b643874f399e7240427bcc1990d213dde37787c49ec318c43c64f5b814603227a3c6b31e4b11e48094f1b87aa375a785c1150fdd35fe3dd8582968715b411c473f8e7e1e8a4e6cd7309a6359243fc66309a21992375c2eb0dd51c960eb872484a70bb412947ef89363d8236fc2ed0dbd09be0ea826e8fdb0bbc78544ad8d7212b23f5c0211eb51fa62688f768fc313447bd47df85d6401a31bc49d0c6d18ee31d8f788fb701bc7a347d59e3621fa119c2e704651f461778b428f973f644e647c185c23e623dfc3031f4d1e860128d7e8f2b149c7c8478d893a3e1a121c1d904850bde17082f684630b9c118420b83ae082a104c1d704110d5e183835684eb0b9413a41e183aa07820efc1d503bd078e0ea81e2845b0b9c1164353860e0d4a138c2e504e108be173822e848f0764123474f85c23c92179c2e105e50c661818318876b0c241da4329860a0ca21d8c30907610ece18483b2889f1274227438b89420e2a225c49d08951c363a7870c8e9b1d3c3a6473f8e9e1cfa39bc74f0e6d1c063a787008ddf1d3c37741998f420662384c7a10e111dce3d087728e831e843c646ed8f421bb237fc7a10dfd002e3a0800a8dd31d0437447318e821cc236cc7950db11b9e3ca86e68ef71e543bd47bb8f821efa3b8c7c10ee11d7e3e0875e89af1f5426b477f8faa1dfa3c1c7d50f051d763ea875c8f5f1f843ef47878fc21e1a39dc7e10e751ea63f587a88dbb1fac36e47858fd61e123b6c7eb0ed91ce63f587388e671fac39947ad8f761f2a3c9c7bb0f251e463e887908ecb1f443b246e38fa21b8a3d2c7db0f491b3e3ed86ce8eeb1f6c3ba46918fde1a423d5c7ed0d211ea63f4869089af1ebc26b44bb8f5212ea3d3c7a709751e963d284ba8e231eb425d470f8f5612ea0ccc70f03311c3638881988dbb1c340cc400b8dba002a36cc6d900151b5636a800a8da71b4c00546cf8d9e002a80ac38f06c50a8617182a085370b8c14d429d85c6) (ReplayFast.packedGroup 6 0x3e0c7fa4b9799e234dc8cc8d20920313744808373185e0ce4698490189ba34c461991f517820dcc19f8c2e89bb34c48f884dd188a30dc4808c2f172e30cc5dcd1f5067e2f025cbc339185d24066268d31187e13342818c3b0b360f445cb8c3309be24025cbc4a5094e0cbc26c890180120dd42918c4a8a070fa418d44dda3e22f7c5cb92010a0647bc8dd8d310d321a9c310849909462ee469b8d21088a240490984dc8a072f7c8f88b97240246ec698920b23f234dc2668d210b360f3469885030012484e29183751a6947e669b86a10d32128c69083d1088a0dd433791f91a69482e30084a5080610e2900cd1523df100c0534b97a3e2482c5cb5085814641da800c4a5240100262228307230a1d9c36d87790e1e00241db4d09894a129c27084df0ca3315c19b8ce489bb0f44222859b099a0c1c8c287670db61eb43bc870f0b8a0ec41db84db09ba137c3288655023242125cbccf10d4e47c434c862117be34c469b8d090c0e331a5c8c4a5094e317c19b8d04896f008c26784a3096e138426f91d520020f6c206831917222e5c3aa846b23dd40060118c15079a40028eac4a5094e319419b8d0e9a13342469b518f894a128c8ea4d098046133c25183db06321d543d68d09081a2e445cb846b0b9d34261ed84cf094a128c070918f07952f7e9098d31242e33d45ef8cf50672342490dc03700c54866252843ea42f100c6975215894a129c27084df18c20cdc6844bdf867e2f7a909c0a71a5d48460538cf0a41b40a42c151f184ca308a698d20d23e234c4907c4a50bb210fa3d5c6090fa61eaa527c16701fd27e62cd89f91ec928fe2228a3f063e293a369c6d30eca4702906cd3124171a6425286a723d13f767ee860ea003400418c520987da3052903c115038a1acc8079012a40b0a547ac52038b964806300843ea3ff1d8c3df51fd8a461ddc3bc87650eaa0d5400087bea3f700ac36751f98cae2e4a8fbc3f523ad47d625284a723a11b5e36b8754a3e7036407e51bb87ee305220ec4a3094e106e03c853506c50e2601291bb1ecd0e1e20e841b07120e1c7bc51f19a62029e252843a814b029405386cea3df1eb42e25089a11219828f6c4a50946474a8f5c4a50946129c1978331097a00341b14fff81fa27e67ff85cc932326448f589f708f227e28f5c46d08e627fa8f4c623087d46ee8dd8758846302a411851e781a60e828f2c2650cdd478e8ed9012a3c3153c2c951dfa07a0bda8eec6bd2022476e8148584a3b31b8c369503da07a1d228eac0e10795305625284a323a92ef65de8c14a3af16ac7e151d581c20f128e9c3111f1d474601b8330977b1294253833918060cfc19880371779199e3598666948b29342358a44a39f19240ac82b0a39b0aec15c89d0a1171ad4318908aa337148c88dc4d32335168e2d18633048d12b624d84750b8212b47ee860a9f7b0b147de49919322446c4c951cb8d9218a28e4c4b9076d46c607f86f58dea1b92397d1b10ef61cba8e3c63d08b947160358084a38711042f9843aa38301ac1a9c52306a53da67b481630f9a3e8c7b24efb8a4a3bea8dfc33d1e1946f63be91bb8df203f28dcc5ff22393d0e03585231e860d4a8dbc21302aa0aaa8dac6bb05e646ac30551b3a13a1b743a150c7837a431a8d8c0dd0b4a0eda8b4d1690d2146be0038246a35b14942a151ab8e9a1f628d4c2470e621c428d3c0ff0dea1d5418c51a581c2042a8d1c4c30bb9468622283b69f2b036401280fd1f2a09128cfc6cf0de1465e8cb87b70a8546768ce82572342096c8cf915d190a307c6498c831ed2465c3e651a19946088c5f8519fa33a1354642519d84ba32a28cdc3191eda14fa8ccc3d50631465e3ab8f669ed30f642cd8f68a32b0f542e551938c0e172a8c8c0cf00c9463e2ca85caa31b0f5c18c518b8a4a1f828c2c06b088a0d52645c3391915459e1f58628a29701ac1a94c4fa30a3284627914b22ce322c19e8bc4a3131edc3739170a30f1c8c3739154a30b313c17682ef09cd460e2d58fbaa303130c10b517f87fa11028bec6010b9545ee067805ea2f3045488b91779eaa04d28bac59d22e71eb42e5517180d202128b7c2eb05de45b629a8079042d45ae2938352a2d312840548198a2cf0bb417784fb008207d28b2c423006e0cd28b1c06f0a4e0d528b0c06b0111171e3d685c6a2bf16ac2ee515d85d60bb48adc0e90b6a09528accb75051a2c427d0c59d01b24564122872f0e523e8c3e38fa101f94566144828b22af03f47ff85ca96770a645838a9d05062cea8aac06901113efe2118fbea2a7169406e83b4a2a3100418d514f8b3a172a8a6c5ab1f91452e17682ef006a07b28a4c55f0b05451e17186330f51419e35f81c720cd16be2d985aea28b18cc33250e580323fe487250af815242ba8a1c6950d4a164a8a0c095039a060289fc1590c92118280bc6b3202d44f605580ad0031412682482f6a27704fc319829ca2731acc2359012a12b072484a5137839212c289ac1d105fd44ce23c816e9d0f3a1c19d8e78a26311e455d512f83a20b3417c512d80b6360a895c1c5096209d439bc7370f4544a67998019049609f2893c47308e22e6281fc1bf028211b481f901281cf0a340734275851a044c2f28274a24b0fc423251238a1a2b2a890c50d15a9447e287902c9ee300d40314ec99da63dc4764511d824e))) (q (q (ReplayFast.packedGroup 6 0x46828f2c1cb0115475e80784b0a3ab0c7c21051c9839646828d4c1ad01a51d3e7fa8f830e9d468636090ab0e9d464e1bd866e9fbb123c337408b9fba12c2043c5e50c1d00060458001010d463e01b85a0a31b0534157514d8fa61ef289dc0af046d44ce3ce87bb0afd449e5548ad1052626b288ec19b034e034a88bc1cd02f531d61ca8c74a20f008c8cd50fb82ce285a878c1cd01a512de06c865086130c2425b49f987b227e2854c1c521f541e60e0907884a7131c129509d899a464a5fac3d317e941a6012918c895b1abc2564f6989a23da280dc46b2035414e0df9132a06307048835019838e41a2630c1bf18c1316e0e48c5a97df11b45f74bb587a62ed2800c02306313f4623691269f7f0b1c8544fb783923f427d5c4712061318e2ff8c629f1f0ae489d4f4787da3efa79cc2c91f6d34fe0de909c9a7b06fc7a34d358916414a697c3031f551e560eb87948e9f1b043a74d2581da171268fc3f9229908260348525041134262ff90f099f713ac27686ac99eb11e480c42738bca09ca039c20d239d01c603980710475338680987710719337602d828922313246352869f0b6e3f82640c03f066131ee0d2819d02f931d6279833298e7073405681b498e313840ef4c6d838604d2631d11d024e0fac2194c6188da404a41bc8370991317e0de81c70386244a62ec7910eed15be2b784c898b70284880901098b3028c2ae838c98a71b0c3104c518bb2189a622c55d23b92fbe0a08bb8977b06fc0b64bb9837e05ba5d6c0a3014a1b840424b9f850e0a144fe4a3f8d72445a20ecd1f083a31ea328c59d0489102632881a3035613fc5d68b9f23ee2ee46078d21081203b41b9817d09fe10246978165094a128c2538365147e34525dcc377173d2ed606d91a0973f2eb45cf8650975f1dd41da4bad976a13fc2e280ed175a2ef4004865119da2ebc5dc4a45948a291a5dac401014d00263288c4509fe0024204837717dd00263288009188910f622291c9230900266288c5d087a317c5da8c5308020fec6328c61099a166c1bb8bef06ca0dd462d8c630a460022629c0a718bd314662f86510a06311619c8c5697730cf45ea4bad8672194221ecb9109fe2eb41e68bb9087a33c25dcc3cd07c210f469b4bad97720f3407686510d5606bc0d586a723ae31745d6833d17b12ee65c883cd07ae48425d7c3a30d5606bc0d586a7175b00d412e827d01d63f2c87281ec887b1a6425286a70c4610f25c8c3cd063519465d684cf0ca20c6c5d684cd23aa133c5c88650975b31145d784ff0b8a2ee40988bac9773314c62c830b18da475462883cd09fe17145dc8c45175e007407e8fa30f9a172c3038bac98db31646298b9188022e4262ccc45175e0cfc3284c53894a10ec5c84651894a129c3284bbd87d6475a5dcc0db01b2314c5dc85b51779314e25284a301aa036c1e58bb8988b47d46224c51894a128c2cd859d17723e3c5de4c459ee23162611c3d90b952ef625284a717792fd60b3865b13f12ef665a833718a12ed65da84df09c22e425dcc4a5094e317419b8d02976b1a6425286a709fe47a4252843f0bb210ea5d7c4a5094e2f5c19b8bc2975b12942538cc1066e314a480cd3108122fac4808377185d243e61d91d3184917162e2837b121d2e7e19c8cf0921f10245fa470783923ce22e2c6a10d32171461191e5184617144878706972f350469f865d19c1243e132890f1a8234fc32e8b96921f243c32b865b1921243e69e865904c23372383cc230d3234c435384a304ca188c64f8cad1902181c5da8baf08d211b45cf810914cd137626e8a648b8b10241be8bbd06ea2ffa25bc0dd0b4a46a2204c40906d234c425b840912020d9461744b7975a10241b383651a62132c20e8d35096e31d4636830318e6482463883cf1f561d543d687070b361712383c41d04ca31ea2e2c6570b8912de1b28d310e0e12dc2ca918f19f6311225bc7071a6a0d9469884cb0d421a6435382650cde18844878bb9096e48525dccd251a5d243e29281d70996342467a8cfd0cae243c75f470786ca32246988365241233ec38384cb177234941328d2b0b4a096c65d47078e0e34c2692c023060614940eb87a70f4a3afc371875122aa11ec7d54cfb8a4a075c2659001060633ec90a8d2507aa166c7d38faaa00314940eb84cb19da34248f38cf49a6b0d948008d34a3cf0c2432b8f6d8b363afa69ac41d188a31cc6788d2f19f70c0c1ed918b1eda3eaa622c2651a6d2ee61328d3e975b34c42048c4b23d6343419c8d3523de33ea480cbb9067230ca26ecbad08da2eca204c4dd08120dcc0118c88881313744808409188a34d48ddc3ff014d32461308cde988b0de426e4c15863243740444b9784c23382204c90108120994656470789c2137c13291d4881313744808409192234c42658c150e0e0dcc2dc8d310996311464447078a4601ac25187590ea61ba48dd440989ba24041ff84090a463452204cc910d4e16e434c84dd12020ffc31084090d5614e42c98d31182a119c03e81b30346129c6448707008a479a383c06b0b72132c5cb87510eb21d4c3ad86e90f6632548e08355238a02247a48449014606ec38351f18eb647028ddc7b30112150c0ae864d092d4666270802b03f6077a60ac3f31829311634c84a50d4e2e5c21d8620972f0c641e68fc7172d2f7e0e586c105ee) (ReplayFast.packedGroup 6 0x3e6a7bdc02f1ef54bf600f919aa5f70fb48d243f387e6469297ccfd307b20f8473952e38b3617328c9d2e30b1a464a97bc5d70a39464e971837d0d3e1a5c8c9851ea5c70df485f869f0d2e1a94971837b06ee19d43378e870bae096427991e708824bd613d92f38f963952978ce831ada0cf475152efa37210fa743ce871ae2359c19c8d649d0f3a1c19e833f1cdd174e2e98fe0a5db2a9c50882b5152d478e35e91e2a5d7175c62952e99ada39d419d8e82a5cf0a1c4e251938bae464a972d2e3088103a62da80e8a16f149403490b701094b8e34f86971fbb176c7ee52e19c9a393c19d8d60a21b443473d52c5884610ea941d2c525054b7e35e91daa53f06fc94f503d8d7e40f482647718ee242ba96ec28d1611416e220905b087d4a0e9489282a3571aec8d582f6a53348bc28691da973f14342c24b25973e2c9414989c8a4e349c494c52db9c1a0f546fe4bbd828211b45de52d99d463a0c19c8e74a53b1afc17b5271a53a0a4c9384b01828204fc58052d78d7e160a78dcf1b1bb940a677690290b014b560e18132a15742ac7c052d39caa3a8c3038ea6a0fb1af483e52d183964b3e36084b11f064112966c6970d4a4b2e2eb8622a593175c31252c7a072412a962d291038606f44c94a29a58a0adc15d8a28a58b2d2c15a8a60877b11041de843e858f08340a682c705614b0e16d820d04a23f92960c631028211cc226473f9a7a1cfc8464b25973e2c9294cd299107d4afe95f82b7057628b295fca67056a2d3a95ec5c108ea405a95dc435118546ae8d5860ca153050485441e1805e078295cc1090305413e08492609ef311ec8274f258d5e3c924adc49f0bc63de2499c933126a0ae44ad529b8d764a6a499c2b7057624ca95bc1c3037224d295ac2c105614ace2358a34a563072c258471585aa1c52957c7af0cbd1c562aa8714a55b0b542aa848f0e293cde79b9012a50b1a7c9428fe081d303a41e44ec79b0e0cec76352ab859a0bea954c69f0d4a0b0493fc24924fe0aba912c02f24494a9e0e4808aa3cb1aec8f252a58656010a787c33b1e1d4a8e24183cb08254a8616c810302f54a7e09f8bb8a53b49c4143882ca5371abc5b9529991ae0a1445350d588f2435294bc2c1049246da3afc75f068948860e29220a52b1aec1794b35946e2cd415c8b7284e3044c13852938d721aec5b7515993960a1c4f14b27964e4562948c1cb037e07144c44f099df2367c19d8f08a51f073404980d2a51b13cc19751a9833a46a2945c0ad0246010a944cb7714720ae459b43bb8d4a10d41dd83110add4a1e51e846d16d93c767848f1d067a367a942c2db0ba61542308d2550c214a0e4f081b9146d3c462868da71e033c4419d8f00807700ec199528184923ef493fc1a504f949f69298414a4eb0a3493a527b88da05043f75279890644fa93bc311227e2412920c4792482414a93ac6af037203d42e0926a853706fc09f922f0e7e0a6a1ddc3bb086946361618251231949ce2e98672a4e320c41468898a4db0c7c93684b0a4df13ac28d524b88ee03d40e08057095649643cc818d249549b63b89070a43b06e417987470e961bf4384921ca4d7044c2f29176a19f0944867526984fa09ec09181f087770eec219526783360bf2385c47b0e150f8e19d83e2895b07142565265829a0b0c931c249055d49862488182a4bf1a7c34b848f0ce5487690e81348dff1bfc3eb850d0c1d497612b86708adf15cc2b7525b84a20aba92cc47701ea12ac806d00d0265495e0a68fbc810f14340434431886210b40928332a4ab0c44186842ca4a70c442da84c8a4a3093413e4087850e021a807c6970d4a1744311467d838a03d48078fda87770eec2204611824210ca306c6110cfa1832927c5c10cc52ee65dc84aa9fd306fc23b8fe8a49b069421a4cdd82263372923c1c50226491a925c70317791dbe054811d0edd1c2e331870b02d9435686a9144a4930a4c8d0476f863e17b43b7505b87d210d2246c48d20b547668ec8088a2ef45dc3054fe99fd212aa923d00f095542b61248f6a859f0b3c856466783721abc23c90d50ccd491602a80e69fd73fac8095243838a07044a352419f16404a5dccf8b177148fe34b86a50c451dbe3b7838ca47b0e9420f4b2785260a1459347818f0204e291dc47905761d3a91cc1c5245148ce08a9232a46f09247de5235822609ca895c6b9225548ce18f92318bc61082917c6bd096148b608981349ddb1af42544d939dda364a915c5e5051a183a914c6bd226612c2327c64f0f51489e22083b9087d48962748328a44705640a883c8a4431ae47aac1391eaa182a90fc12704fd43d635c9043839212c479bcf3701851dce3cf8773095212c42338189208543a60de8f0d85761f023c3c7870e893bf614291a0830f050487490f48277368c77e833b1e1904de09d8187026d48760c6816ca42f110421f83e70869485613d87caa0eb1aec83a521384ae09f27cac3e104d616747ca5211852a278a905c9ad15520a145455075838641d27abc0330869022e35c808a9b5b12243374d99808207c26cac5e51eae40c258ec11502262c726c9cda11b2a3632214cd991b5a0ce46c94335807e10a419a52098bca044c7bc4281806a00cc14052018d7247e60e284b0a3df437469751e7872a01041994fb1804208247d891708ebf1d7c25851a18386)) (q (ReplayFast.packedGroup 6 0x27cc6c6c6cb05f5351e6a3910b13e9351e4f789a50c0244bc49093cf131a11e4032844100b2144c6cf8da106e6147c2c7836706f636342bc8da31b36441c6a353d18d9a0bea92dc64324b54f3e0e782d305f14f362eb8626a797157c8edc6bd23b64d629e4c45107854f1e07491b8a78b0b648a0537981ba4de2908c29124214f0e500828f16e94f061478a04a77f162c5d653bd8bea09f29ddc24b04f14ee67f08592a76f070c0e389268edf15943b7454b8a9619c2991d3231b5e059c6d953b583ae01a436746f58dea03f27bdc1d51ef54ece25284a727414ec62cd83b6a75f1b342c953ad8b1602ec27d53ab88f206fc80b53a9a6b23e0c94e53a788de18da9d2c05702654e8e12c8f6aa74313bc197539f8b560fd42ee539582ae4e529cec61d088130ae66d8ccd07ba30aa9cdc26304ba0aba9ccc1d105f14e5e0ac8649055d439e23d90e71ef14e560a98018a72727dc6cac28d1b2941be0ac906ea723122422e538f8c82191426445f789da17dc264538d87ee0c6a9c4c76306ad45961ed8d2c99ff108c67f477b8ef61f32293cc09271230045dd84bf22c90d5e250849d00de149c1ab5165a2ca30329bdd38526f64e1a9c5c00f02154e0e250849d27054e266048be918023d1c6065387893a126c9c34c5d893a127c2cd83b088fb127424f859b07a211f462e83b088fb127424d865707a211f280fc49d093e0f542cd901f0f7d4e1e32b847ca03f407c1d8538589421274291834ea70701ac1a8447f82ca4dfc62e847ea703059423f537f893a127c06d83b2a6fb0d449bdc75b0f1d4de62d28244a66b125499a50cd8d8e0bea1aac52306a9108691790cd08414dde23c82bb1f6d4dd617685f50d5948160e0805524094dce35f8f0e89f7010427d53718a2a13229b7c5f30c4527e60b289f889f713ec199536d897a1472059c00d016607cc7a94a43863e290a2d6c5b10b5a1ab29b5c5f70d5a16c421a403b8b4213bc01d80411ea54da627881f29e5f1abc319908d1e5e198a9b3c5a90b4e1ab29b2c63108de197a9b1c1031ff1331e15d8bbc998b331c66281b4a6c31afc855535f8be217bc264535d85ee064c3a386fd21ed434e0e3828521a640c22a5c54b09913e463658f90a093071c824535ba38a3d748e05049a0920322918c115246140d681a8f84a1ef070487b5033a0664a729acc6bd226d4d5e35b91370f361e743e987bb0c124d563448584a1870a4c7c042d785ae430a219c5f308653c3e2af80a120413b466b68ea3067e39d26d2ceff1e1e3692763cec71da14d4e19d8e7ca6a3396c32b8e5ca69f438411e857725194d3600c8ff9006a08f296bc1c725ad4d2e187830b07054d260e382f4973f1adc5cf5347897e145a9a2c55f0f514d0e2ae92d6a68312fc01d533f882e103c2ea83caa42b485473b8ead07c2378299ec3dd1ce545368a68584a67739dc19f8d6ea6732ae42868ab6991732146458ca0a66f39dc74c83d71bc14cd616f85550ced4a860cf81a701264a8489e53338d3e1a4c2c942d185a24cc62ed932f891e19da94cc6b725314cb604c8182a657175c994c2db0ced4c9e35d90ab839642aa7f7c0ed1fdd102628a86388203102469840fb8202000c07d532589de146a505c2b714154c8e0b281691ba94bde147828313914b7e5178b2d05722d62966ca0d155a0ae45484b35856e2992514ca2916694ade35e86b316ed4a6e5b9847316d14a4e5d38bb308e629727b4c5110b010fce0108f6882ab084c0aa417982f20fca92ec6b9253549460e092b6a46b1adc949510b8d8e442a90fc5f924a146361469234a19f192486750718aca41c26ccc6432319123631e848c975b17fc90f458b89f636621c3c4a1070d019e0338bac821f044c087428185b613ac96690bf0b161a7c34b86a525be155433885db063649740318281006e1f2c76444eb8d3e1a5c275858925ee19c2990ce592642393296fc2db0d3e1a5c2aa92ff0ce13d5e01b8f56a3cf4b7c91744f589ea479a2c4c58924dd4c8619c8e4ea63f0a3c14889f29f4f149c7d3500d838a403298ec00f00c54be600880628403080438e8746a5874b0c2b852eb87aa3a5a914c51124513f4e3c8875282ab055495a408382ca03fc00380829e374be478d8fd2a42b48546f383db1bad48561ef83dd1cf9464e7548e85067239da2c5c6a5232648542c6858b25d64b948d4931d04fe4bca98ec56923ce4bc2972c2d12185162e90a858d0b164b34972531b85b61542906c29113f92a560a0813f15293bb635e920d1dd94c6605780d2a62f0714418531589ea07ba989c20d25694c46587828913c14c3e588828913c5497e6e682991ba140ae35e902b0b05485693782db217e464c34f86970d4a4b3492f92150ce249742ed831b235209f43e5862b8c563b4a92fd26f259a0b6c92f50af94da42bc54f530d94fe0ad4504530b84923f92899c6bd2266404a980cd611cb207ec70c4e378a46149471b527386e63a1a92ec69f0d2e097492e5215a42a49bc1ba8e870a521a7c34b830d09e60de493984c8a4bf11042ed925ea5af4b5c8255215a4de4b3485f93010d4a4c2c12b9214a61749bc1ba93099cb2393419f8d60a60f016c09c4f15867e0cec78a53058a2614445cd53038a2614445005301a4de0dd427a91e71d0d4bfe2ed85d708814b5e81c92d6a2d701bc8b54f9b85a2) (ReplayFast.packedGroup 6 0x5e1d3801711ae1abc41a8093110e0b9c1878311093606fc23c90130f2e1e7c348914711390e9e04988870abe159446a83991179005e31b88cf0d66005c1d388c91aa6230c049888705ce49ec08a88308c6f024c44380a101522044257c39b11790e9e00b8d531186233c23c86b30126221c173830d061e0c44837848311561174875813f0d3e069c1cb88bd01523c2c4184017919e0c3c18888c1002e41bc45582b906220c3c83788ab027e20c407a8fe8802f23044678479037e0574326801706160c3418888c9092e0e9c46191b9113220c4085811301ea38146fe833b24b10e9e23c81bf0d663eac8659012812718dc1d38093225e236475d88ab0c66212c09f8fcb26ca2354358884f117a157425087f9044e0c0446781bf08f212bc7f587970f321ce48a387030f5e3e3c2ef92790bd20364010889900ce438a75dc3a7012618dc8978fcb11b2212c188830f20de232410682c1012e233c11281bf1d753f2e1d380930c6e44bc46c884b015e0acc15c88ab20ca083411b869f055a09247e54f099b3a3c2442d4637874e42fc2aa80931096233c0df83a7015e0c2c186830f06224c6445580970706119c6c58489091e1e5c46488c10f0a18dc461828123723f2c11e531985024192049c3a70126073497c93189ddb119c77688cea6cb0e7c1d3526b8502411a92ac30b061e025424a8382a46f070486451c781461574810517ba79e211a8bcc30d0622044c08a9145914642568dc88f69f7b1a442f285e3102f202c8dc8816900b201440a88189f333e6448486bd12193e6635b86b9120d354e21b8d529e6f0c2c1888109081d0e9e1d3884f27da0e82784cf0912153c8636592aa9e2f211c8dc88509e27066c34982fc9e1311b44824f079ed201647bb4ef9861e0c448e34eef8aba41f22b1c5631a7936766ce847308f223fa6cec85508d6214a6aac20d0449354e2f99254906b0c3418885e50bc622648dc88c2823b4dd42f98899118604747cc84aa874f0e9c408884f117a028c185830f119e07246ce8553070601f404c884b1aa623643598479106a3cda6a9c30f062235542368d529aab07246aa84aa9d73042420a4da9902a23222e0c48b0922232446085c126c936764088835119e20440e4884f117a362c3ce8f351eb5362e23384aa9aab1e7479a90949aa7471c46448f3a532235a1d3c811106a23ca08cc119074e107a479c81111aa213c45e80a3119e23c60e480c911cf3cd43ce935891cb0ae48a248af91920c3c188863d2721213e2bb884e913b22ac318906f1191213e186830f01760e5a41ac83100aa219a0c0c181106a213c44e801106160c3421d80631e11227644e884f061a0c4445785f324aa10d40d28f2d11ca187447388ef861a0c2c74348e9861a0c3c2b5839691cf00448a0805e91cb0044185830d0622239c4728f130676018c6d448e7861639da472c011061a0c441ea8f07067645ec6ce48af909e131c18583110bba110478b8ef907aa3c8244ec54f01324d2a427c81506160c3c44e88ff08de213c485489d902a0c2c187847508d22414427c54f01320e0a41ac181002e042c1cf882300220c2c402805f00ae20d44278d8f07ae3552427c3d3079e353a41ac30b0622354c6ce83dd1b1520560a790ea8cf30cf47774181909e0604474425f8d3e0e5a0c0c0990302053c473814d06160c3c1c1855511e611ac4578fb311820adc7f341b7817619e20c0c09921d6239c7968183030206dc0e781cd106a230440a88e911ca22bc12f88f308d62f7c149828511e24f9444e425f91d220d491b8fbd0c7e227412f82850ce61b149d488ee91cb060447481b721d6239c185830f11ca3ae447983831d7714e480d4eb991ca060447481cf118220d487588e7266a0c3c18885d711e20a4c3a78ebb088a3ae2472c18111d2073c46086c1030620d40db80ed061a0c4415b88f3266a16e42eb88f1052649ac8bc889d237223929dcc4bf0a2a4ee27fdc5f504f63fec9344737838a3c9439b918ca7db0b349e853ada75a08ea9f5c2950522279a533ca67052a26629f4c39909f54f9e2b18a0ca7c7123c20a44578d5a115c9f153e584924ef29f1c5ad07914f8635e850d0ebd4f7e289875ea7bb0e6c8c753db94da41c454f452b84c60892294c5290a561ab288cc113051a44629ebc54d09914a265558a9b056e2b525a6c2d903052cd65248b5f172a48ec5ce4a2ba5122cd451582bb16992cd615a8b34a547067c34b823aa35f130c9eb516b8b3a091a4f9d2a3082d276e4f989da9e8b0a648d7820a8f2b45ac7a28794866f162c39090251ed60cda3c0c1150f0248c29ecc0af047941ae1a485ed20d6107c18e8447072e155c3d4509ba13648ba88ad22f0f361d7488a51878a2240d635e90349df7461c77d53d784221fb29eac25d1ed54f4e0f984e7007208ea93cc13f057205ba0c3c473030d430614290c0a1630f6c8005053894a42c2392c4bf0a3917ae1dc92788bd31ce423c8633027e423415c9147228a21fc82985e90bd61c928abc59b01b6455a1dfc153077e117a9aace291c720a647254189858201ca065cb271401031606281890195441e35b87470e921f4c3dd9103a6aa183a863c2e502261c322dfc5bf0a7a197a833c1a5055d413635a814108e6431a6cfc0a320cd366e80990cb089d351e15a904d027e440a4f9c2cd1a8e)))) (q (q (q (ReplayFast.packedGroup 6 0x18c439785a2870f4eac80b81c510450c26359830d061e0c44875845d034a1a74316843504fa4eac42888471046216408a85e3051a07148bb40158d660c341878311002a37bc6f68c291be237d423c8d9d104643ac22e81c5027a06940d3869d0c5a1a7c21a839710a20e1c42640158d6616e424d830b061a0c3c18888ab1e1238346fe8e091c0a005414b84e31046214c0e2863120261e5c3cc87af0612197a271c30d1c0a0c3c704830b1bfa0c4470686b30b72126c0df90130f361e5c3cc87d30f5e0c2432f86830c62240c19c860886133104329852309a609746f481d90612138c27287a8802b0c2c7848dfd0d6616e400a84c5115e20bc42488b3038a050415d8c6101261e6410b87030f5e373c0b58fa5113122be7848015098a0adc04982171b9e0a6412e8de891570c3c188906f21d611740cd8693115e0adc45548af90920aec455c2fd002d18de2d28636816302c41cb489d8d6a412244cc65f110f18cc31888b290cf0b841738093111d212e35f8584906b15742af883191ba213c44748118aba44ca402c491091e216a3fcc1bd028205b23e7c6310d6a198a39dc73b1f1d1e360d586ac8ee71b1c3ea471189aa16749bc87310f9e4652363c5f504f518de06e8299048e3cf47d44635829a0aaa2f6c3d71d2d170e97c83e48b831b843ad91848b7b1b2c7cb44d78d6649ea257d0930dd512ae3599240889321ac18f8868888f092413d82790d3a419a1f2c30b061a4ba21d3c84f11250e2e18783110d261b1c22e8904869b1a74349862486971b0c96441e189d20782190cdfb1dfe384c1eb8f1885971a74338426fa37223ea136c8a9237223f2119c46708f211ac40241f5a25e005a061c2e505ce220a00bc01711b222bc0498887046622f40548565119e07d442581bf0936030c173830d0622050423684ab0f2e1db483886dd063e0434461839f086a23542f988f284670e6c06141f5802e2364061855524a9045e165814d2281030e467801711b207d477c88c9022e01f404980c311aa221c4088c5b08da026442541f5822e01f406188d51022024c443846718b6233a08bc8cf018623544088093110e07d42338c5b002e236408b84891191045e4088093018623540e488870abe119c81581172022005c8ee84cb1e861e5c7c6823309c23e74292878511b21fe418084951d7e212c31a878c83eb20440e48093110e030c46a855f2696047629c907c822f20440e480c311aa1af404988870abe0284233901123ba33843ce8f35067a0322061c093110e2044050801711b20b9c3fc8301061a0c442bc86c5074e07d4460826d08ce1254244884b1192233c0dd8141093a09bc1cc88bd1b161e6c3cb879d0f3e1db436e8f35071a0e2c086832106460c7c1a6834b118612948dc84351132177c34e86a5023a045c46b86b90d2218d422380c30102002c3dc87110a8214242e1831509ad030e185831101860cec6e4426f86f609b60fa88c1002e23642a783a70126221c40880a105ce0c341888ef92696232403e88cf073212740e48469117a026442584ab02822ee43cb82b30eda1b7485c838d021a0c7c95d41f5802e23642a78811091e3be49a588c900fa233c0e48099109605042368bb9056606062ed8676802f005c42585ed091607d425781f50b8202fc46485ed03020f9413684d10cb214e446786b30936005c42588350126221c17387f906020c2c18683110aca02a413788d50a76124446085bd05b212a43b987970d221db42ef838d071640ec27288c30f4e10d43718831021a00040e286dd08923712137c39f03eb23242f683e5119e1acc40881c920261e6c3cb87a30dfa07d41f288cf0d6620440e490130f3a3cd43cb87391f1a024c44380a1030209b426886590936005c41a82e7060223542af853b18b6424c7ce80c90f5208cc00d802b04de3dfc77d45ed830222741f2c8cf002e212c233846b1b5109b60c08539119e1acc04988870bda233c35983e510220724809879b0dfa1e8c3cb863703eb1db446788110392024c44380a10d66126c00b884b106a0b9c00884c1061a0c441d3848b0f5223241cc88bd071649b446191b903ea2264418805f2062431c02b826d0892356a31bc8cf07ca204404988871156230446a90b310cd0f9645588c1030214e446786b30936005c42588350126221c173830b061a0c442e0839f11aa157c31b848b11920e6c45e84a90ee61e6c3cb87e50d221dfc3b68fad0bbe40ec82c82b3118610d4418810d034a071436e9117089203b41f248ab802e212c2488181113b14e446786b30126221c2f6d34b00fa170440880a10392440480945c1802e02544254181919e1acc00b884b106a170440a88c908d606046a9865e8303060446085c1002e212c18583110b723ae20c0c3cd119e005c42585c1102a2324235889d11aa1acc41a84a90f321ebc33282b3030117061d3889d11aa233c359849b002e212c41a8093110e0b9c186831108ce122c24888c911823aec2e0865f11ae16e4776879b0f2e1bf43c287a90bda230c8dc88991062337443345ed8d92024c2f693a7113222ac1248ffa9ddb119c46786b3113a235480981c9073e204275dc467119e1acc6a9c7e50f3e12a244ec89d0126221c2af8eec913b233c98b88cf002e212c40a88c908d6024c443855f2055005e00b88ce906b0c3c18886331139) (ReplayFast.packedGroup 6 0x26c9cc88131e564aaa08dc2f10126224c17380c101520284470839b103d03060df90130f46126c18683110fde431c08a826f114d011e23c86b3037e404c3cc87030602331c5de8093002e0acc15c80471002224c45c9399103e12bc9f6890c808f11e435981bf20261e643818bbd05720acc6638017012618c43cd86fd0236011c0608113051a04d2060c1bf20260c043fb8883112e12bc9e888a4808f1acc23c8141037e404c3cc8703198e024c5de8631002e0acc08d816b01021e5c3c28f6100d60ae422687af0f361e0c37e8301061a0c4413491b927da050c08a923107560eb4099804701821fbc173868f0fea22448ee902b0db216fc26f85230e1d050e18087fb116223e425788568237046c9cc93d11039046e35990130f3e126c186831127322024173855f1f7900ae0af802908f21acc0df90130f321c0c3cb8785002a0f3441f8143107218c40a08f6100561134401811b198e2ef400b82b32731046e41f811b057607d208dc6b3037e4904010806b0235050e185830f062241bc241882f082a0ae409f80ed02d900ae23c86b3037e404c3cc87030f2e1e1431881411ec21134015808100fe046c6638bbd0126005c4158143057220ba0a1c7f106020b0425793d11079046e3f884790d6606fc80987990f5e057418080db02c603f41c3866510fe1bc437985bb0a461dd43d286cf0f660ed42f0811b064e10847ba402b88f21acc81f82bb0126005c41592ab18b61b3441e4029802a0c2c18880290286208a014c01506160c44014814310b100a601486fd0f364802014c15f002a00a41868311237210fc2e1402980520a348bd927080530714359830b062200ac20a846720261e6c3e9802922321244423402b81da042409a8113108d00a60e286b309360c0418583110e6a00a406b8145022617948c6922b04ea04d430581d901b213340fd84e1005603b400e8f65082a1bc423387130e521e948098c7103be1e5c2b09146828b0c2c188884702870424248841481af167c2dd860a80531cd40e2830b061a0c4401481350226211c0848df90676380a014c1c50d66126c1e6830106160c44076801d082a119c80987970f4600a406b80ff0de21ca40a18259028e05140ef87f7009e1b3a0efc5e5231a45ac305414386020c3c188906f090e21243f98847028647ec13a40298f0a119c00e83cd061e0c4480e825920de121c4248851108e451c307918d218e09d411584db01b200a40fd81df01fe3e8c38c425986160c3418888a124560cf419f8eea82bf09644028841038a244435c825908ce404c3cd87d30e6a1bf400a83cd06160c34188815f01da03bc7eb843f083246e4454828d231a4464915850905e6167419e833f0b9a3bac5d787c682bf071435c846720261e6c37e815f026a0a5444042599082057c48881c5002a0c2c1868311081a105407692010f361bf409a828d25de22a20afc30d06220454089826c802b16e400a88411222057c900879b0fa60bcc14993cf002d057e00a8911108216e442d82590d72071424d830d0622057c0498017112a0b9c1db87d705e60a3445491b911fa04549008797071649ec04d80a1015220844718f2b22250e2e1738905071643ac889813d1042028436e43b78f3e4802179c6b9061a0c44179415f8d72071418683110526057c179c60b147e1794136415f8fae1f643cf874d18c20bcc93b82b5117500562dc86b30e5e096400a809302be0edc41188510526182c3eb879f25610ede1878311057648ec23c8387052618b4318845d1071057e187831110b20aec23c83870c5a18c422e8902802b005439782590d6616e41878311109a1174784815f002e4a447fa879b0f321e8c3e987af0e9a0edc42c890305761f3a1dbc3b710462144149860a876f0aec78687cf052620e20afc311061e11741e686b30b72126c1db82b325561a54366815f107e20e4411882b107a18c463082b905ce157c3cb87a90bc61794445882c82bf1b341598311061e117418586b30936071480987970f321ebc42282b902c6057c4298903112624343188c5b0cbe207c29c80970705214e0e290130f361f4c366869510a628fc306860b0bca222c455c50d1149222e1868311237249fc4584857861a0c4444191b91115214e34a828d0256214c442927f1105214e34a82e70fde026c0548f2b115a49fc44d484590b22114429885710a20b9c3189344909b16e43168693109a43ac78483871156208c15d88afa556005a455c5b90c5a0e1c15986930d66126c0e290130f361e5c3cc87d30f5e197c29c88ab05760bec00b486b861a0c4443591b910bd22ae34f862d10b2211417388510c161ea430482930abe13fc00b93af10ad214618683110bc6179478b484d8d3e18b434e86b309360c341878311027a06940d38435072e22ac23c882310b22114428884d038a0b9c08a85e30c5d22ae186869d0622069421a819b0d2618b42dc83871132005c7fa82bb0f36208c42c88510fa60a4c51f489985660bf2333c2ab1e260ab2317c56522d10ede185830f06220e1c31686330c6218bc22e88b31206214c41c82bd0cce03bc76b8edf1dc647f41db472f802a124407684e4802b096400a85a38212139604c8b4c89c723d48dc88a086134abc3cc425987fa170a00ac5b9079a0c442e18405002a0acc12c83091e1238346f480dd070e)) (q (ReplayFast.packedGroup 6 0x10ec2ec86230d264c4a0a2c4c10a3502c600581450bea051c94080b0828f026c186830f0142028c0b788888163051404d80b1028e23a442e80a910d1051e0a2809b061a0c3c0a3816b1012057c0b7d2a9072d05ae1cd888f02bf02a446e40b1912a208405480b111c5051e0a2815f028e224405488df01634aa4058415f801617d404d830d061e20241198fe701520acc409825f24fd051e0a2885d0152157c188830f20de002c9f28249034a1b1c0ed839b11b611ac7fa8fe70f2e0acc7c682ab040a08ba0a2c883014202a4405839b1135050e2fa827e827b44d40054135802e0af46c6800a82533fdc43082490ee5046e1d2841f031a407208bc2e70c5d035e2f280d681cf1a7433940d7851a12b2043c6b70a1a3652036c2930057070c94e400b801611042e140159b1e365c19c8da68017002c2478015002e0b542aa8180802b0054043881f107e002c094890305c200ac06b89090d82045c47080a3226e039c4498f3900da216208bc01512121b0441f8087103e070442788930962039e00a8087103e2424360800b0056035c31f82b3107e07044008301095e24342ed8550805700544848087002a045c01580e6822f0054043881f01462424073c2e105e2005441f800b0252240c18683110d82472493891b9023623ec854885881af0bc400a800b02363f3a060c28127b1021e00a8909001642fc00b86c125621e8c3a687d51f0101b60a0846d0181005600a800b028a021c06b80e7073e48043cd87d3061a0c448dc86b90616045c089828d00da03b42f2860b0b724f8a08bc0571015039e0058015061a0c440a291b9010e035c073839f0732202c35c830b061e226c247854f0706028c03e904281af00541868311028a46e4043839f1006035c41688290223144c14592a6810f05140058087002e04441d08f9b061a0c3c0ce819f07760e5a088c13d010f04441868311028a46e400a82f124e20c3418891b90d720c2c958879b0fa6045c2dc841501da04d44168087107904d60e5830d062246e435c91d7021a044c21a88ab0bbe479208bc60b0c1a1794455406d838a475a00ac15f00160c34188806d11ee46e4451883b051a005408b8f99120e046c42a86ff107606e418683112372228c089800b061604d407685db27c5045e08b81b90386215416b8016822f0e7446e828d022604a447f849d10ce050c399827503b63fc444780a90dba05040a38855116a124c08b41438e86050c45a816b023621520b5d2e5002e0ad494a41438c7e176c98d401590760c3418891b911460a34089812911fe206c0e080150df640c200ac81b002a127443387330dba050c13981470482495c45a40b1861a0c3c058415f8832051600585db00160c2c188848f087e10320a1c85510ce206c0a080150db904f600590bf002d04a62428ef88237124c18583110bb63ae2088c48f0015035e26384c509820c3418885e30bca20dc8dc882c814b11e47f340478aca49b2014c5111f09002e00589090052215402389070212242c357830b0622124479b84150b722424036883b22f20c34188839f103610fc0e0805723723d5414688a2808f15e4023406d861a0c442f185e52289011e005802910aa0424483883512162424357886706160c34188850d09223cdc40a8415087e23fc2dc91b9093a18c43d585e5114500ae40f88e101420e9a014c00b1216002c41d8909008e206c015888f073623740548565005100ae023881b0d5e06e48bc87ff06020c341878311109e024c46e82bb052600ac25087470e961d0c37e87090e8231b407780f3073e241c41a8029031e0294370806d11fe41bc241845d116a43ac34e9147034a10d42f188f680db11cc7b091c502dd011e8bc8015005220d4483839911ba1594447809305760a4c02b907480570a4c87440298d5e06e48bc8867061a0c3c188802911fe120c875845d027a069434e862d086a256c47b40298d5e06e48bc8867061a0c4424e86310282066490486911146178c84a401581460284418400b8056057c01480150016011c049801708f21acc0df90130f2e1ce40ae849b060201b448187fd111a0b9c06b80ed01e6044444388b305723e3c846813f070e1674103810f059a1b749cc80a11031044615e811111421cdc120826682230af4124826681af11e435981bf20261e6c37e830d0622035c09a92070226138a06bc29510d9030e15c8fec80db11e435981bf20261e64381830b061e0c44241841521d61174076813d03361a4c44c816c808f11e435981bf20261e64381830b061e0c4491d8293120641bc24188b91fde1052005c4790d6606fc80987a30e9a002c69f801680170b341788093008e03b407980ef08f218c435981bf20261e5c3c28141089a3d843cd878309360f34180811b0286044406180d70136064c03680a10146027c3fa88831112002c39b906b0efa454a088c2f1012611e435981bf20261e5c39c93ed04ce09041248f8f116e2184849888481af06fc23c86b320261e8c24d90c701e603bc3cd87d3079a0c0406187f70fde0454088812b0252035c1da877d21ea01ac005414385e2024c0a193991011050e07784790d6606fc80987970e721e6c3e987a309360c3418882e702861fbc863810d022a04ac06b83b50efa1cc49bc8f8f028a3e5c34a8693086a222c44f4145861a0c4440b41438152) (ReplayFast.packedGroup 6 0x307426a826b0ca210344198bea8ca3167425284a30ea21d5439487ad0ca2172c06a86010e4a0f2a41ccc890ffa119c4178415105220c441c833b178120e605891ed1072036419d8bca907320ec41c87fd079a1bc43a880fd1ece04c45f3483b8ffa0f345e58cbb02620e2241cc7290ffa0f3441b88358b3a20d425b483786762f9a41ac4d51ece0e243aa828d22e520ce10f8266906320c4012801f178120c6617801d17a920be4168c9890533264414882d8c3a20ae90c8c9890534ecc6728cc10ffa0f342338d0f09aa20a420a8c3323da3d9c65a87510eaa03642ce87290f5a0e2425b828d0b9520a626a8c9927661ff41e683ed1a0620a418c87550f5a0984971865b19a120a69d98023003e300c8c88bd68a33154c28c4823873e0192401c1b3035e068c0d5880290432f6c19d8cf0903f13c428d481d86ee303a40dc4a5094e290c52947fb88ce1fec5cb481986762f0a40bc4a50946129c557831f157920561aa80072761204e1bb8c1a901712942518cb923a634a2404c93b126e11ac49c48078a1a144450a4805899e009418c480397b630fc0988cc490030cfc69847ffa3a6330a3fec0a719311fee32b865b19bd1fde68a84451a411fd62db84c88fe71fb4312430da39a261c15b898884e709cc93f827d0d260c323f8c55526551fbe25182810bae1b0c31e866f0d5a15262a4862e8fdb174426447eb8b3a134432c85250b9a1f1c7a587291e891f8609891568faf036c1eb83b48daf13541ed86570dae1efa3eac5f30c49031e0e480c68f9f1d2c3cf93588f57056432482c124c51e3605c80188efb17f42fc821509911dce0a081bf1b351cce0e49006808713c4277804300311cc65a98ae3161e1dbc5b2472f94322874517876f14651bfe91f85928dcb18c423587a90f2e425a36cc4c90c76145a36ac1c100ae3ddc5cf46cd85be060a005c00b27ad1b2e00593b88d23002c876468f801646ba2a5c00b0a951996005938e8bef002c2fb465f80164e52323c00b2699052e005814a8c73002c950440980161022317c00b26bd183600593628bc3002c83945df80164dc22e9c00b0ba5176e00592848adf002c2b745c3801632422dfc00b21c916ee005913c8b63002c894459f801643ca2b8c00b0ae10236005808c8b0f002c7fe456180163f822a8c00b0fd914260058f9289fb002c31c44e380163cca090c00b0241006600580188993002c26444e18b6211441e544df8fd6195c37286e90f5a1ee42e684b90fc1136e36a8650898f06a43c6439d837e0e72255c1bf09550a5e35a8296898b157c42541118bca0442260c2c9213d12b615d904c890f07148c3448583964ea2224c1c726e5108636092b0883316c49e4440d89aa42c21f2c1cb276d0eee0e3929c876f047c9dd43ad8d824ada162c2c526150e9e0058ff88107008404143a5837e3faa1cec6b321a90e360dc9258821f0764087438b83723de2129c5f904a50e1e0dc8f24864b11ac82a43118abe04f2187c14f09164502186c19d05f90c2e0e790bc8603143c2c242f3839640aa16bc51103860a3c09e42c38522143c09e4297856e4d2213ac1b91f1e11e439e879f212d09ce34e8695057a499c157426f80164b0a136c4f11f89097e21190e084b3009426a8fa0846710dc219422b8c2a186c35642078be213f20fac00b0c86191c9b841df88e211ec23b8baa831b4c8c7794181837e06f40dd896682d7049c2ff92171a11051e0988d6c827b1afc8ef4011867a3af2005c00b06160044186806325c104a636090aa81630cec5e640939af60ce46c1401786760cfc766400b80220c2c260830d00c605ac00580b1002e20a4141882d0bea170c1868311237210ec2ec86c90c4613fc2bc83cd1076131426084c7106e004403187f106160c3c2c7910d012601640298803073a20cc18f8e7f233639ba049c30b061a4434049801703964b3c3608301061e1d7c6b489cd1aea0c9429186591ed904361cb83a081270c2c18683111ad63a0419d8e72802f002c00b86cb0162444c4018093002e3fdc00586cb2226004403080b1105620a402c800b0d9602c47c48d59033a07740a1882c816302c4094800b028e0632058c10d0af204a4058800b098217d409e801703860a3c439851b10c2057c0c08880821b04a409e8017021a0a3c439410d838a0c34188810d237209a497c81290162005c14786c110f221ac430839d022a11247dc8047256221743cd8797015e15b43c187390eda475494786830d12210c1c682b50b0d043609481df002e0a1408641df827a04a20c6d135002d060615b92ce82df470c0afc6c3259504a60af8129002e0a3c02b88068253004402f83e5001604a430f92aa82bf004402f830b09820c340af816b8a363a1a0afc00b0d9222bc0af8ff70022017c005830d06220a14147885f1ace46e40a18449035a23a20afc01100be213c04982f1050a0a3c7dc886b100e0c7c02b830d1acd04d627480db1ef504a6008805f11dd02c6058815e821b0e7c45240b1816204d4147800b04924f940d2810d0bea4a0418882e105e20c3c8378297025221b444086b510e649ec42182c30fbd05161708141236502c609a828f050a02c44278145014621a20a2c14502bf04d40a3c285051e217a0a2c135050a0a3c0588807073e0c3418891b90016092436385f527ca06940a28f7107ca))) (q (q (ReplayFast.packedGroup 6 0x33c20d9c4a503c20cfc0d941e18012327c1fe833f17b506ce21d8bda835706e43c041a380120dec64f4187a76605864108d04825f0fec18d412b80120de464f410180120dcc64f40f98012327c1fe840719e102c62679068801302c469280f9016234c43fe83cd120204bc080812b23da058469b8803196e03642ce909d0f8e1ca4122826b1ee200220b0c0b10d4e1a640808623243104063fe920f025e02c4698810103f2240407c87fd079a12942538803030e33c40b0880504d61d4438981e123a234120c3c0b10d4e06bc08081db04fe47dc05886990d4e18a448080f9025e119c0d181ab09460ddc1b2817d181e1fdc0b28a59051a287a097c0b112021ff423384a5094604bc0c38417267e035413181b2830f12940c3843e836702c43fe83cd1a6204bc65f88050eb21be40128a4f1979061e05887fd0d321a9c2ec8622825f02c43fe8699094a1a9c09780fd836606bc0d181ab198903e607e80b10ffa1a6425286a7030e03e45ea8bdb025f10048f440f9816203e40808d31030e34942e281fb02ca119c0d581a300fa05f41578cbf03f21ff41e680fb0de21c4c8fa825d19ca04bc65942af894a129c8fa9151131e262c18f8d0483f703e40fd9151103907ee0c38c8881f302c42e28d25030e34c43fe83cd08ce03e465f841519fa47b4659859d04ce42743e68fa301f6059410f8bfe81f302c435386990c4634c43fe83cd094603e40fd82fd055e204c26686070b9e11cc23c8ba8855f0bf40fd80f910261ff405885c51a620f342668607213a03ec2e7859b0b3a1bc432d86570e520abc1c0880a85fb119c0d580b11a4a068c03e817d0d321a8425183750cde26420fdd1f50162171469284670d421a640d181ab199633041bb8bf902fa05941ba866f1992195c40d40f9816217143e68fa3080a0bf407c837717f103e63fe83cd094a128c0b2802101f207ec06d87ff195d10163e68fa3016217143fe83cd094a128c1bb8c1b02ca008407c81fb01b632ec8e98d2a85fb1f347d187c70e521ff405885c5079a03ec0b2816706ee0abe05885c51a621aac0d981af0d4e2fec12b827d17ee12dc1358009006a086411d81ec830f02c40c380250b89061e0588d250ffa0c4c2338699094a1a9c0c38623087e105a0fdc7fd079a47ca0c3c0b10b8a34c426787fd079a0c643ac86f901f6059c12e91f304c632c20b0c7fd08ce103c8f68cb6825f09ac0f040fd8162171405887fd0d321a9c076812f02c203f48b3862281fb03b4097816123da068c0d7801d016234c43fe83cd036612940d5843f196e331406c80fd067e3e8c67887cd23ee34dc2ce909c82c302c43fe812b100233b42008d20825f03b40588d310ffa0e8c095810103f604bc22281610bb202c469884a5087e47ac19e8d0482c302c43fe880119d210043fb412f894626a2095c0b10ffa119c34c84a50d4e188c21f8410816332643fe80b107d210040958d2b06ea34a432b846719321ff405883e90256100c2728c3b2766340c20086a10d3219bc1bb881b02ca302a095c12b025e058464c87fd0162100434c86a108ce14e433784032766129425184a7088a2e045d1831f1a1e30cc2cd8bb50ef61fa20b0cc990ffa02c420086990d42119c09785390cde04ac20193b309ca0ddc1b28c07186e34040b2881a825f02c41ba812b19321ff4058840318964ecc68684010d321a84233866f09ca206c0b281671832087c66f412b825e195c32d859b016204ac0b08187088a2ed43bb876522c60dd464c87fd016210043fd821918f1061e68e822119a905861b280b0825f32643fe80b1080610041e68c4d025e036c60d8165004203fc37886f3022e1b8c8aa841c825f0ddc058412b99321ff4058840306ea312a08bc75b0eea10f2058c7fd022e042464c8405016233f465f84670d4206bc34c81a303561a9c251812f04b6098413f8c5719660bf43398ccf055e09ac32d8a29164211b451240b1825605840588c9908ce06bc34c84a5034606ac35384a300ca10fc7b8827f1f121fc49e2899105120a3c50e8b0d08e62c520b0cc99022e04ac252843f016220a43fe84670d5606cc0d786a70946129c09787f100ca0424130827f132216f440b823d02c20a14397847315590586547846b151104ae64c87fd022e10144148837022e04ac097c4f10ffa32641f684050d561a840d981af0d4e096c13e85b709ce1324108823a825720a440c80b10ffa326408b83ed105204ac32d84d50ffa0f3412d833b17b22f2c971826b0f8e1ca49bc412b822e20a4130833b17a102c608b8829016232643fe8405199613541f68cc30b360f34252843f0c02172c3e68757081a019404b8bf8822f1ff4233882f082a47b464488390ca2009408b8ccb195e16743d086d717f20df466441178ca200940d786a723da09f413687fd079a045c65d8c6504d604ac3df8d410442099a095c0d9094a128c3a88729048a165498e83ca822f00940d786a723da09f41368c990ffa0f3425284a309aa3d9c3aa87ad1066045c06a83cb097e165436b85cb1972180428c41178ffa0f347b387550f5a1d6437c84d5004a1aac0d984a50932128c253838901fe04ac097816502c2059c21f86010b96173c11e85990b2e195432b84ab030e2bdc08b8b7e90673d9c3a8872901b220d2328c1af0d4e47b413e826d0ffa0f346138c4d184a) (ReplayFast.packedGroup 6 0x4b44556485b9b4646fc7914859867e35ca42bce691ac60cfc72f44e189c2104a42ac30d1331214e362867090a3133c2658e7a909f0a54146893e909b17f413e484ba1060e821c4c3e10711212635c8fdf226d1fee17e87fa908f14dc2644845952e18cc56748438d6e183a420c6b90d5e2eca2cfc0ab0b3d137626e847908d6295a41fc6a50d2e189241ac69d106920f67628d8506763b3a1dec3bd01d520ee36291e0907311e49594837938627744da876f13b120d629b85fc90633dac870482f862e3eea37fc6c90dfd06c60d081b101a520b601e81ec905707340be48298bfa03e2410c03903e51aae00686aa903b17d40af48199032245240dc56d05de1b2431780f890330a1449f4817850a2a3a40ac1ab03e5204e1ee84569017115c1f08a8c8bf7414c2fd84c8900711046c9477b961e1dec5b8480180ae27823ffc46908ea2db23fec1c512391fee18b8414880f101c6d140e381c63eea3fbc7f71bfe355c19d8e068fef1fdc19f83391aa11fde6a7833d1bed17f62fe85f909911fa62ec831a8a6314c407c47d7a01a47e23d3c5b30c951e861bc81828f033dac21f477b851a27823b8c4fd0dcd10ae6bb8eb506763ada01fc03f08551be65d6843e8deb413c18d46f38dce1a740af46f1860a0c1c76c460d834e067c306817a880f04c4708427783b6313c0fd8277080e1322373c5d70db31b0c33846ad83e6052c27180d48d57003c323417f833e05fa353c69d0d26188a350c7ed247d1a6631791ca8cdf093c00c46558cae1974736465189fa19ba31dc55d207918a633284a28c3301ec00c45e7a26a443c28f445d8cca117229fc53f22b5032e5939159019517165ab82851631145e0a1827f09da145a2dec0d90b3116be72b81651b6116b67a69184886317cc21841359c9e386472d81d509d2397409a8e568b533a8432b8ea68ad73a0c70f84e90ad5169e7a9926f047916668b893b50dc1165e06d8163004246c400044df88b6128e29883628107020c03243cb85d607d407c41359ca212ec729408386ca0dd41b9837700c600d4013918f06360f3405f839f0a3e0f2c2008f3f07d218040418e851d323aac6de8e8f1c423ab46f083050269020e0418de71d3e3a546e1811781b6059401081170de203fa041c0831d1237047128e931bca3a7418281d500d6036c010919f0945020e26886570b9e1f1c3e6875b0eea3e8c37380831b6e36bc6dc859b1769020e0418ddb1bba148c8c243cb80c600d4007839f24de1a4428d84d9097e12f418d851f06ee02fc1b2837506e600341e685d90796085c11282611b763a946ef8ea11d4e134426f43cb8a3e17648c78033046600d400783cd20a20f2c2b5cea51d2e3a3470f8ea11d4e075425d453fa0a2474a25dc4d10a460c1c222859b0f4e12ec3b28779102914a601086f5238904d62cd84d100d60084291813486bf0d7c22f451982a20062030c50906ca0e6c1cb80b900c114262b5926e885710ac86844f59b120cec76d44db8ee234f2255d2011f06430a253c1c500b64452252c6b9039201649ef427384920af413940a788f6029a01ec03d00720352251c02102ca3d9224cc4f5275a162a0b8c17101a9115e22b84991c1e0f6c6fc4499879e0f447004457a5b6385221ec63305724eaa20fc5dd083a169c2d4858d0b2203e220ed3470bb9002600486d8845700241154407801214a2202c00908ad0ff60048f4e870300249b54317801216b217ec00926cd0abe004937484db00246394245801233ea0fdc0090b5d0786004910881c7002407141b580123e1a0d7c0090c7506ae0048fc083470024284418780121862095c0091ef904060048f5081f3002435640d5801206d2053c6af249d001e31786248007001c00180848013035464c84a50876040469884a7094a029c8e88339099e03e44808025193201140048c9f079a0ff41f388051a1e340c3a887590eaa166c06d87750df21eb484e83890fae3d940d585ca81f3061c64c40d59932002464f8187105a035409580f903460d9c68e41a3993220b4656810101aa068c64c8187105a129409580f9035e34bc3aa87ad09a6078425c920283c3040406a81a31932061c41684a7025603e40d78d2f0ea61ecc3ac86e90046134c0048c9f0a7e3d242bc83a106ce02fc66a9171043231ba0d7c009193e0d9c60340f9834606bc29180f917d62fe460d810110663d9c5fb875304ae1ecc7a48bfa81f304048f780f8835f068c0808c191896350407c90dd1ecd03e6080806b0046002464f84a7010a02fc1d083790af2466c65340d59932029c0c3882d0346129c25291d102020c5c06a8d0f07c230ca06accad079a040418180a7035e129435384a3094e0f841ea8c2717d630ec07c91ed1f860f140ec827d09860354009826d06c6307461b802f04d601ac26d41b38756179c20f4101820232220c3c0092376327a0b0c4bf0a3503f64ed89f5056e274a07cc4a50946243a053c0f9014e05845e68009193e1a6425286a701fa10fc1fd8623197e4ecc19d8cc082c3029c1e680f90012327c34c86a7179232641fd83e707fe20c44158623276632b40b08601191213543f08c9482c330cc19d8c2e814f029c7e38c98814f03e43538699014e189207cc0f91a6220b40c393b3063605820c3c0f91a62002464f83fd080e061a07cc1b301f206cc252831b0876)) (q (ReplayFast.packedGroup 6 0x189a01ac8ef0bda486c03080271caa3a8c3e5806306e600cc01a831b0dbe387c13c86950d3a07e412d825704923f745a686f191463992371d12724224f0a2f6c8ef0bd91a8670b8e1d1b96096471344bd897a146a310caa324662a7a2f6c02710464c74310851f0c0239543508dbb1d4a39d40318f710066146c2198143097e1b8c2ec82650b2e3eec2f646e39cea3a9c37185971f764baa371cea71cea134c1e689f31a5e096c3aa91751c811a869ee80648c43486c96c45ed8bda377a2ded3c116f116de52e851114210aa610b82eb055203e203bc14d00ed16d61e692151e3610ec24b84271201167e01b8c748aeb1a743498620854f0a9c8b644698bca044c910430f9d62378c7348eaf1b7e0fcc74d43059f763c6a153d397083509465348285133508ce91f85750fd907864d18a83050a2a7a0ebc479131903f615b8a9680bb267c15b89b0808f16cc91182aa804f019405f931d222222ac4118f21044208740318f71004e00dc0198143008e17442ec826504ba0c6c02e859701fa187430986111f760de499b8e7507ba377a07ec5d90b2e17442eb85390f420de4005818d2326081c2ab869f055a23f44408a1080bb36c47278e291ba6393471c8023060a16f2023c3751ee222ac0318033028600dc10e8065263a16ec1108f210c02208c07e825b008e1a840e681e100ba165c0eb851b24de17c42aa8379061e4f1447b8f9f0c3e131a0ebc59703ae15541bc830f110e464c23a84691591075e2cf855506f223ec8c9405d817e31fc72e8e4d054e03341ed81731cad011e07e825b01da3dc445580630066050c01b821d00ba01941108f21017e180429c8823008a0f34119810904a213fc28d84d9054e011c2aa9283110e0eb4258879b0f3a1bf43dd8581155226b458e92d4808f14e42aa928307360da41bc81d7008e473c47c8889106e1cc414488391622204458441d79cda36cc7158e3b1cbe398473386f109aa10340eb859d1f4d011e0238a28854f36c47148e5d1c9a38e403484d50046453c04286e30f91094631386a7247e0fb4103854d001618bc2db40fd9ee222ac0318033028608741108f2100ca02fc98e882304ce0a9c07e851b097e09548e780e91e3609442cbc885114e2c2c14489da84a336c46e98e4b0b2e394a07ec2a70442099c7b888ab00c600cc0a180371e42019491f8207264203f478d915d22b616d491180cc81fb22142aa800b0b3e094407e42a78442099c7b888ab00c600cc0a18037043a019498e88230466230c481851b24de12fc12a82eb07fa0a9c0664903a47e081c2a6837924f9240622980cc91ff2a8455d82bb141d172e8a785cb0b3638fa47ed2830b3e28a483e8a2a91f703f447d81f91cf20f6c75848fb9c3a0f6c71340fd81fa229c1448b0a91f30a0c14792f7139627144c8881091ef3a9c73a83db1d4123d65138a4d056e28c2479c1a102f522ae45588efa25e0192403c80714c6144c50948e9a2b6099a471c571047923866da80211bad22ae41188ab0a3e10fc0318f71006e2eb43e583752641237e87f85be91bb14442868aaa91ab11e450148ab9046147c1ba88ab0f96486c76448ab8a9a17f436fcf710dbd079e0f384c8913f394c6d88e511cae045c6e947e18bfa1782154c2a901990f1e1e683c687971b241e5477387b21f820dec46d0ee505160de814484b30f8412c48418d7e2352321c8ab18fd16ce321889e86bf1adc420406180c2020a0abc15706bd03962d980e491b706e48734145893a051246cc3d922ad0bce2ae82f291af1adc88f48d58a2240b2467c2b91e5d232614a896a9187104c133915b239e474a460c3ff0d4122f6551831f153d22ce271827c90cf219c459481387a6204c77b48bb8526283245ccab915420a4c4d248b785220a3c4de48b585220a3c4f5486790ce0a3c14a8b7091672a9c5668293135522c62fe827e915f3b04765833b1b011dee592877a915b0b6c3734047808e226e147830d113522ae62781f71789221644289a49153471485a8f748fe71454364862f0fe5229e1478283138d229651d828b143906d6888931d00c610fc0da8f57244e056a31cc639251d167e70d81f91cd1011e96f859f0e5e0ae435981bf15ba011c59848a3914a228a143ca9114fe0a1c54d48899112279a44dc28f1136275a40bc8171361229696682bb056a2a72451ca1714162832450c24f0555227e12882ac8f831ad484487c0908f158442348538812214a03bc077042d202e546880b1dea115a270c4e1082d226e15a885486131acc1849012913309047c740d1849a1582066c0d1019a03522fdc5fb01f11b2e36486ca873b0ae41ce46758d8a19d244bc56d2629225621f844107da46e2449c42b0cb23b1a448c28f0251223e8c48f728bff10fc2ff905a8d434c7408545698ace15a435041ab83b607bc62781aa8cbf197c22f488d9be63b947708dc71dba045e1e98116911744c4507407b834a01ec27143c7878e0c82072c2a701ca0952232c64908c9222655682891629167e5ac8b1516ce1dbc574426d84da167a443c9ab154e0a14544488595420a14542488388ee220623a8a1688cb118c23283e71f7521e650a8a09050e2832439c46914b521b60b5843e8fc300743f0486b852a0a3c51d4869865e10dc18d4867a41a2782430c6c90d96450c2c9862310bf159c3f6485d959e) (ReplayFast.packedGroup 6 0x185c28a858d0bee068c04c87e880a7049402947e9800a16342c780bd0c2e0f2c7258d610e23228c02d830c8cdf015c4d045f79e4200122e3cd751abe09646a54541979e2f9432c8be089c3224c763854109a2171c3da44d9886e1fec87740058aa600149f687cb175a10fc05e44c79ade3a1419d8e768977015c4c8442b9b7e0cfc6a14005a612163c002930886c7250c8e48946800b15e41b180051caa11041e682190cdd0d8e10f8005800a395421f84410b1a16441128399085601e48b7853506c613842fb92270bd613bc10b9087086910ae72a8441079a15e438f405381724a92002ce55088210fc2bc836b06f60014048812101324db41e68579043614742fb84c709de20f42158435115e0fb432e871121f637aa002c3cd1c9a396c7288e570436466c28e8711000a014c26c826507da361c25d8d7c8e3f39346b08e5b25fa3942389c943125e0aec4a647118e261c42337ce4d1cb636c43378e288e2338dc88d40119d8600446bc46f18046446a337c0230a4a446a2b3c8630acd01ee0d6807a8c5728541468a088c5307ec17e82668bfb1c7c7d4456790ca4f9c54841bb8376249a290c1c9037e244a270c53500f218a42fd415582aa19bc15640bd817a13849f48d9289c302f48a191cb0a4213845d6827f1b260e646404521817a18aa270d3ed0f9509460f093db20e2094226fc08f0bc1116e02e89a0878f22e498f89db052a2d821c9c393051e23221c9c91d052224aa190c8b513b100f601e8295061909ee2b688de827709ac38840bd84f61b2c05e81db189e16342fe852f0c26056c12e882324d102f672a827b102602f436586c90fe63c842b383770fd20d3431282af115a00d418d837306ca205c10c8215209e228c7748ee50cae3b9a05ece551026325c13d839f0d961b243f98f210986159c34783c7069a189415788ad0be600d422d85970276205c1b5822505b209840e98321105e038c009800f072602f209dc21907324e8409d84e10cb2369222dc27b0d92395440983c70c4a0d3445687f30ace0abc79086cb0af2137c40b836b044a09841b3845a89bf0f342908219042a137c4518d891daa3b9c00f911a878f1b243f985671e42325c36585b90c2617642eb852f030e0f2c31683c7006a221c2cb86b308ea12a43cc87af0cc60acc85288a28c5f35940fb8e1c8bfb1b241a68625055e18bc41481ee89eb0e642d043c78bea1b1c12e862484f71c949b693ed1caa1f2c7f185610bfa1f844098bad0fea0edc13f827b252e067412d825d1faa164406683c706364cbc37844e189ea3b521e3c3c709c222e2411c56d21fe208a020c0410bc120a6108815a904716c400985be8d2315b434844df821223a4209430d861a21544f382b513ad00f695f84de806f003c01e4035911200d401b464b8a66192a27bc4fb09ed205e34e85ef108d204e72a8d6d03ee387a0a3ce55028e377a27bcbad065e320427b827e902315dc408403f84f600fc13c4811817608fa405c91512960a4c4a1415b89e24f4a01ec00d02b600f23fac2570bfa09ea297c52f0fd91cc693484e68e27007c0128d4c8a5f14bc29981868b9f1b9c34e834a8b93004c1e444b58b9e12d42e446ab88d644e43998797031e1e1480e4647807a417230cc47312ed10be02d8d60885b3d8c390842d085e13e42a24615948e2d7415a8b3e8bdb4a7417b9235176117460ef847510e5137e26f8b3905722de22dbd123159914c629888f516c60ae459745b596ee11ac5b5453191ea0aec15a8b448a5b0b6c26344dfa57e28ea013d191004d131e2aa933088b7176420b44598d4a20d222bc289165506d6405845707be204a072c1b501c911566eb83cf1bb90c3e73a8ddf07ba3a82185c6c30c450b4e296853085530b4c1854255890643e20eac8e1004a008c6d741b58a2623745ba40e591ba2aa2066c2ed1051018e0a58618806b0a3c14189ce804f009c9e782e9006a019489a91132732074434a82bd0369018622a8aac806f205c4444027a63a444403285ed006a009c4118037243601848a880631ee21a9c91f80330d56081c0a18503025e0c6c3e4843708062d3439883650736039410c818d061e099c39785b704aa3fcc96880cd05d6228a072c2250a6e095c31787f4806f444403285ed006a009c41180e500c600cc01b861d0c3e12f430b926f0d56146c0ea82a90449075616d82c104ae09840ea8ca9190a0a8e60f8c7d03c70f8441941d581f203347cf845b03a900de032931d0b763dc42f680630066050c01b9111006a009c64580cd0736191c0f1822504aa0a9c1c182a304ce05cc46042a38bb2174430a843b1eae114c1e442558546460412a41e3804e17b43e48063006e03947b880330286322c03280cd263a444401a82c105b2098c130815b0b6a165c241838308b21052017c02f09d21c4c0f144558e7e2a420f3c21103cd075622a838281cb019405f91110bda00d401388231cb631fc6d88e4d09a6008c18180631ee200dc01981431c32393c0ea84e9019a0e6c990861d0c3e185c9378e5d098e039426f8e391ca21674291907f23891f2616d86f28f4317d42d846478c8e403c47145ed806a009c2f6921b00c63dc401987a10bfe1f2a3d0d1510e63140c097831b079a0d9409a45ed8bda1f2c21f8f71175917b6411851f24364c8201ac5ed2436018401a86df8fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x83c12981e684ff137c796827e8d2b2a440948a9687cb0f9417b42cb8d2a0b2a479c1a911e50b7e16f8099266a099449d4a0b8da20ca246ec39f1fc60194002482d905a06da457cfd3063120d641a88dd115d27ce8aa90b5235927760a0902e93ab23ec1dd422d83b608b24e8c65b205127363a883189387064c83b49c18f3a064c79a80c893530a3c17b498f804e35b24adc115260d1aee0e080570d760a4c4a6d35d2091250619e8c58927f0ba417687ca84171494105473b959e2a5c508873b1a7d131696384c48d23131481c90448b8f171c348441f8c3a107a49dc495030501860308a0c926f21b41c148598a222eda136d1a9223a073413690f08db3216473d408b8d12022a2bacc530aea152436c44138a62399a208c41106e6104a499c37b0ced24467c789d481c7109c07149018cb6195475941fb9d56196475640bd83f602f407c48b79202375a00dc01b0042352a265c4d109963ac2445c8b714291f262aa87c8854731fc1518ca88b6f039444585b6921f4c1499c490da78e3daa485c4fb1d0d2426482877a920f46f47af490588ee159a47cc61d0a3d17de2fb843491bf237c6b9471b8e3623e2481c69b21b124066f1833f1a9523f62689196905b438411f881125190616174911d030a20b247dc50d220d23e62d984c89117144c288888a91ef02348d445b7825216da327c55f207915ee2bd864e8ffb0f943fe48e987ca23a40e0896691eb11cc23c8ac2837706e40dd48ef9cce3ab47558e430fd638ca474c3e50ffa2782471c6b3096123864b2896708d625b241cc839250d237e6ae8d631aea1fac6af47fd83921ff246ec3db079e3a7a11cd027104208e2464cc5f1311230e97389d890ab126c24f84a116f9171e42a85c7159d23062fa88aa8b63397c6ea83dd1ccd07ae0f585b087e30fc40754519855646dc28c42a1827e0a82441c8831cd922be74c83d51d5921a697b931080c7060c793810300c5171645785c480531af401445e98d6617a2257c6bd095d1b9624e86e48fdf13bc43445d189121fba237ca450ba211ba45cc5590ab61e9245bcac708da2b3245ac7ad096901ee03d88b09033206472f48af85264b72456c2fb25460be2315c62b130104160828018915701ec13e48a5959a2a2414689aa8a43071429045f9897e17e493443a7874e224e2b8823a8d4b43fc0f286a50bc118de7298e4b1c52394431b8e3891172ec40948b748bef1a542fb45519e064d1c2a84889916e2b9a3edce330fb63a3a40bc721036e205a442c1e90b7d220e7248e9f1c6a18dc74a48819c6239947468e410c6e3a5a11bc20f046d21e674593531ae910ae2158db48e3f10fc913871e83e300dc0f84331a69e02dc05d833090e74cec75443f187e2457a42ac8830d2108de1d38236908f2b545668479142920f635c860a906b39cc73e83d11ced09be13784c087a74cdc1e9933c90672b3c5568ad5095626c2414c0d52715208e047801890330f5473146cda04a13ec2a89341046d124e24986cc902f162c0f6931500720e5a266c2ab034a13323c6ca0508f2265a1afc35f0d661af45db4177816a1e32073c69501cd05ce2af855d14dd03560bb817301a9202e5118b2b05722c123f9c9e5140a0aec4cb47e989fa19ca38fd24d08bd1a868908ad28d23222c55a464b96ba291c15d8b9881fb2b3c07e8aa6808f473c07480468c5f143c7c2446f94c211bc52a410d86d204322fdc1c9212517de34e86a50d5217ea2f8c291132d0c8645a8b57052a0c82214c4291e2a3bc419e8f048acf159c43c446582b24e5c12784648b8f11ec5084595a0ae2da22b3c8a505220a0c511454180b2364227ac2bb1fcd13861308676899b46dc15581a70085024e23b8bde802f181c26687728023004400b809287270e4c4054381884a101201dc1311add001601d8005052f154c43041a380ae07247ec91f8824b0494147828915fd04964e882831381048e4a68943056e250205ec2a50c9501762f888168077001401d814305da1b242fa86c7049a177c2b082d3055e14cc091807b012216c201dc005073e00ec1748643192e187402e82b318fe221c19982e9178a4b44337405d8c860ba41cf8c7f0666163c35182eb05d21b9c01a854100ae268402e8c82807700142c6858f017a00ec2fb86170796138412b82d9056614540d180350c3a0a5c1308124852f0e7c2bc888706661acc89b92d10acd049631786a103ee171a01dc5f7000a163428a858f017a185c0d184e1006a04941e583fd0c3a1b2411282050a66177c314803b22da085c0068296866720644a14297873e0e641c1833308ce44341c0888703c21acc25487970f463e343a6823114d624f414b8a6c87031fa432c8d7503ee389a01dd0831ea600ec34881ad0702041c21d44e1800a14542c6858f017a0ff43328617034618742bc84e105b2095c72d8e4d1ac2397471c801f0b3a1b5c72b849706ce0f9c38f44e1824a001428a858d0b1e02f41fe86650c2e068c1e5861d0d9218042bc82250a66177c2ca86290fe6040c3488217001a13d4270883c8e3f393472e8e5307aa1c7a3f9c0bd0732106c1c183ff092d049610f85f7000a04942c780bd0c2e0e7c28a858d00fa068c1e5861d01320dec01a87f30ff739b473587f58cae399a3f9ca29061a24cc35990788fd3386c0fb8d62824b087c002858f017a) (q (ReplayFast.packedGroup 6 0x1bf439c86710502175c260926b05b62cbc102821d0dce0b2c04b862d1542009c1508cdd2352090413e8b0a8ce3191c314913515be02bc3398a3116ba2d8c23c86708ce7009c947467193b6191c314913515be2d445b1839f16be2d740e2922f0f321c0c2ae80bf02ba025c33885390ce62cbc298929f0e7e3ec4061467385823552338c9db038a0e7c5af92291541191e8978601073e2d7c286839f078e147c2208ed28c8708149354629a25e2d821bfc555265101be037837e820301bc080430b80de0c2a20fc06f083d09b6037826c81c701bc07140bd80de02f20f8c06f03e11746037882881ab01bc06a438180de0e0226cc06f09b1171603786288b1f01bc323403780de00da297c06f0a5d0b4e03782d28a5301bc40a44f980de1ab226fc06f0ba100260378008845701bc115440580de10121fec06f07f90c5e037831685fb01bc17e424580de09120d7c06f035d061e037818681f301bc07c441d8c3a0fac20e446f971e2e745af84ad1491077e2378fd103be2e4c23c8b8c891f09041f9c5b90e4d0db623c81bf1a7a3e2c93c435583824202186c359036d0bbe0e190c0846f04c46ea41eb89f207aa0dcc1b92459022e94c850d0115004e009823685db10dc48642eb886e17cc87e42e9850a1f020fcc359072d03a61f380e883ef009c0fc930103fa07dc71141f99ab235c40fc93008547036c2944299838240cc87b426b841a0aac0d387d084870dec26f42299ae63abc7598e9d002e37920d8c13102ca03ea0d4c30700d61b4a0d0c5c5118627aa0bdc365072d02260c09251119101be63f893f011232a4037869b0d5218043128f3f183e009c097850306362f1464d8c93079a00740988773101613442228ca306da3232044c06f22a2325a037c06f190a009c19f8bc480df01bc1518ca118ce0bbc175916d191a320c6428c4f02f619cc5f8802300d606840ae80890dc21ba4394875b0f72096c10e8c7d18fe328c135852306aa3d249bc84431952347c64941a182f631fc013864304b6288a0bdc17b004e31fc60f8bc50262320c35182eb0d360ba41868555120619c4247939d192d05ee04c88f280df0a8c17581a103520ba403781b11906328c111817b0aaa289c45141b180de0a8c12d8673189e0bac17682ef05d232846418c7d194606c414c858f18fe09ac56b895715fe2c0c11481c71e0e29fa037c2a300de099412d8c8319521c6c63e406f8546307c6418c7f00de31f48ae919d04ba324c1f98ca880df081429c8c83190a134c627829904d603641218a1d044a1cac64d8f3b06e201bc64642a384c2095c6428263054506c601381b08e6313c4398482d8846460a410c205044920661cf89ac8417134c50e406f853201bc105480b81b6241a3fac0210fe91fee1c1839908351fd600e80251a891fae2698a1e8e3719642688525235a1ec47a587290b3a3d12180c6b706011c4606c859d1ffd055616081548d33163c34c46e589a63dd2333c1c3135111c623889dc8cab02ec41645b788ea16da0a8c151114106ee3fe88e882eb06fc0dd417182ea19cc0b844d989b2105a2f4c49b0bd112be0e484ae8bdb3e042f64381870220ba31bc2f1113518ae35986e488cb433c232444b8c6211ac225461982b2192495a42a98916026415445b7838a425a27ecb7708f228e226ec5b71cb1040627e8100899b134c447445786ce06da041c39901050dfe2d580e286df06b413e8820824304842fb42ad89ba4a4a145c4790c3107ee3fd890103f505e67338e43053238ca085d0e11d0d01c612d80710436088c1b58091147d037e45d8a1480e3096c013826500e2086c111821f00fa037c9e78f212216199c456810b02f20ab41b78295051626144e5891913920dfc4d9436f86de26f44958a01132e27f41bfc47918b50dbe14489591016400a156c62b114a11e41b782ad15a2252c62d8a7a86df266c4d68c5b12290ab6146884f14d2316c545417982f226c4547828d15a905e60bc8457140905e614a828b139d042e7258e5d1cb64d5432c89d7153a25745838b4b248a2d3a06fc22304ca087c10d807104b6026406f837b2651037e0138179006a392c6b08e5d1c52396c71c87eb079a042c06f88a10e2105e6013807d02f2146438d82ad001e133435387cb201621820bcc36f06fe0dc40bc88830caa18dc2cb83ff11011956521865910310dbe32a83cd234a20d41b78883148619643fa4655804e237c47786550e2239aa521ce9d07aa0f4473d837f1d5521866b18e4b1cd239b40fe860715a22aac4a586bf2032367c53d90251565170e364862480e3026412d821b04460994521886106d61b24013805d0c4a4bec79f85c3000a056c51f80711ff5290e10f825b0436088c01393d10122290c19b8fe322860ddc45987cb0021290e0138377000928fe22c88b28ce70dec64d807d06ee467413286a30d3609843398c7f0436313c17582ed195231f46338c8304d60a6432d8b06944f009c3214a25804e0012511cc4f05d60bb41748c7d190609ac9868a80943f008c60a4a1d82ce0f7401291a692770e7c4d08aa9154e2a7c0e28eee8bf309342fc47d1a0c61f4245ac59b1845214e2eb88528403016c0e186bf0a2208044d446419ece22d43aa44df86f208921e2c51f072b3f8c002430b89de03847a38423078a19049d083950201094e2fa830a83cf) (ReplayFast.packedGroup 6 0x30340048c11093e126c18d8bfd07ba20143a8877526fe30242118b88801300241b98bfc801301ac01683d7181230342d580cf1826107c30e86690cda10e412284250011033e016833f06722eec600859f08461064115843880d70dcc5fe802506ce30141bc8195182d00b6016806b019e05c41b98c1082e300b4067817117d2191c60b806b19560f7c9bd8365180905c6067802d02e230243238c1700d632ac1b9847d182105c603583f7063601aa067c37700d700b4655806b019e05c417a8bfd19e60f7c0388c2c85eb05c4067806b005a32ac1ed864300e230420b8c06b05ea05c400f83510c8e32ac1e8833b0eb61dd462e836b0836346c1ab821b18ed0f4617a8171003e32ac26a89cc85eb01ac016864719562ff467c83d119e505c6035802d0c8e32ac17a8bfd19f233cc0b883d1a6f60dac673417185ea2f4c0358cf3005a2ff40678cab07be0f446778c2d02e233aa17ac0cf00d632ac20682f507b60f54321916517ba348c0b8c05f25f600cc018817085eb1034067806b05ea12040388c428903191c0358d3b004a065427442f58c8e32ac240802505ea1ab2240c0cf081a009c0388bbe881b32ac067806b005a191c60b8c1117760f6c23e938706a21e3c01286d116262fb42068526819f1204067802d004e2eea067c0cf178d12060358c871956120429a83db193914d600f8cab06a2065417a84e986d6345a17ac4d505e912063238ca4883732ac26a83190eaa1e4c0ca93871a46345c68386e51a590d4665584d5005a191c60b8c1105eb22bc9c34195a3fe4e12035c02d06f62fca016ccab06a21344016806b0046407c18c864b0eaa1e4c9c381951a220d9c691419599560d44016806b0046134418c87550f264e1c32581951a2e035606a8d2c832b32ac1a8802d00d613443258367191d03563728367032901ae03580d505ea0d942818d1285eb0354035802d06a232ac17a8d1118ba1ddc3c8938706e6345a17ac36501ab01ac655835119ce03540358ce7005a0d4465582f519e64e1c3c787930da21ed48c58c6b08360d64213c4a1093621541dc8b7a883701e429a849d0936106c80a839b19c625dc2068c5513ee2c4c02b8bd285eb01ac17a40d599d611f4354406b805a32ac1a88c87094247043b38793270e1de462e806b06e6140c691406b86e612848e087670f264e1c696402d99560f34016806b01aa459418d8cf281ab01ac1a880d519550bd61b38ce681ab03541b98cee81ab134425083e1187a0d9c6898f430cb2098466c406b9722321c03582f519560d442688023203e0f8421380d51841109e25083671e863442206c4a1093e489206ac2f5079a10ec21392fb01c203540bb84a1093a126c2458b7e85eb00b464e406b972200b4655835100fa191c0358cf30046407c6918cf307061b940cacd070676009c5ee406b99560d4432c802d079a128424e819103160654340849b088201ac4f48b7f0916290407a816d0e0a1c0c37e87450266015c4b7913505ea2d4a035ccab06a200b45c883670d1a12740c581970d02126c1cd839900d6122c1c0c977174e4084561406b879a11047908659190e008c80f83e100d630d497d8d1080d7008c25081910316065424d806b23824d6c3b586e9214e05b438287030dfa1d1469f89e1100204ca016c3cd19560f6c1e883df070200b418d8cea87030f6c1e6831b19dd00b61a88cab08ce01f4016831b0c8e338c3728382805b195c250849d09360c6c61686a309021e3c368875b005a4704673402d81c200b40138bd2805b00b4250849f067a0ca467b84e918aa207c2c6859107010d46323840d19f22e441a8469b80d6128424e937d0d350d46323840d19f20d9468d806b0c8e103467c8cab094212741a887670ef21e4c62e8d27271a312434d83731a7510363238d331956135432386d31a16103469384230dca346c32583cd08751b96211838f10a910363238cab09aa0f543258c5d1a361de41b38755081a34ea369c64706761ab60138be28d530d9c67946a382d20984666469b893a126c9c0464ba7061d8c800464786fa32ac10e8bf318d20dd4643864707b60de464e464789aa191c1b48c8e8c8f4e24800464387b60f8462145cfa3823d0437244df8a3649bc28f8f9f07f90a86034806b1c5d0a6e248848b121a10ea137c0270c7104461cf930f073e0a3c14189ca80cb26dc032811115be0a3c53841119e420442032c02b12a226dc02b80651ac104e602b81c10f361e7437e8f350272075e0c98354822329c457a8af100562544252831d02222b6c289805903921ae44db8441052a3d646848aee8057075c57882a1073e075c13789b7051e2bcc260802a83af09bc15081d705b60a04935821d0536229c98f881d21fe0e6c26f85cf0b420bb421d429b8182009c1cd84fb073e0c6c40f801083af02bc013928f04de0a8414d889113ea26340eb84f48537191c178839f172a27bc325904b0e921eec14782011082076c8418b7a84df0a845388ab5015e009c947826f141e26941cf8ab705e2025c8d4924923922ae42cb93bd0482092454982750536190c55d426f941e0bc447f82b504de2a4a339c9f10ce322445ca46478396070c4f7462d8f762102314c02725d1075e0eb89f489831d2c3cf842085430e6c4ed86470c5244d456f80af0ce628c45ae81c5073e2d7c917879b0f2e))) (q (q (ReplayFast.packedGroup 6 0xd5e1ab810906350d5e1bb837316990d469e787ca869f21a4443433b822a48f217ec40907f90bd610e90468067009c6b84031806200cc2e842e988ae0e82136cafd098a2dca0dac33b1bb106be4cf828514fd061e04a826c82570e7c9374041801a010202ec0bd04cd00b61bd837705d20df4364839f0132024436582f50b1a017430e802d0c26061c17e81af0256191430885d91e420f0c0ef826300e24cdc2988e6480bb0dac0da85c306fa086c02e41b586f60bd42c6809906ee0ba40138005073e0df436583fd0cca07d4364865127da086c038821f02b6099c176824b23a613640da81df08250bd61be86ff06fa1b2c364885f0b2506ae31186a70bea06aa174c39909f60ddc1cf90a300090a8692e860e853f0fc4133428b90120a2c4bc846d12f5049e093843e846b454430e88dc84571ae402a8295138641ea0ccc3990945000e001857a832f000c86341958006451a0c8c00321c5062e00181988293000c36e40d580061c32067c0030f51021611a84f880d70f4c22a9336805b0bf4264400989de10c49d040038012000c1be8003194a01ac1b58c21191e00940ca837b07ba3272004cc8706ee000e24e849b000612845bf868d0316065c340839b07320e02001c2f5001200b42dc8687094206440c581970d02126c001846706ce0de42418489010a41bc067814916f62e6406a8b3f07360e640b18971172a198c3f287dd0fc61bb439c87bb053e081481280651f0a0cfc064414980d63084067808505ea0024016816307ae098c66b40cf810a000c24183670292002417a80230936291c17480cf07ae3442042c00309120d9c0a4802d0942127c24d83a3010a2944520839906ae10741a84085805a000c244848306f20d9c233800905ea008c2dc868d0d0e1a0424d8085084e2e641cc8b9501aa058c33187e30f7608ac0ca864b099e15fa115c02d04c6334a06ac06b00120bd40118c35032a3122042c00308a2114c01685ab0912120c0a4806b09360214131939b0bba37546c68a28810b128424d80f513d200240b1800308a200b42d58489090600b413185dd0ade08ac66c4003800615e40a4806b05ea0024250849d093e126c1cc8a410aa60f3c04280d51a5e1bc43a884b90eea0ec461c81651a45035604284a109360524001839914820f6c03582f5062600b42dc86870322062c3408c2b05b62e1c385847b07ae348a042c2f50626000c250839909360524520855307060f6c03584271856021416d8b86810b128424d814914820bd423d80d480070e4405f814900d6002417a80230626128424d839b14822e0c4f483db010a0f3c2698003170e42dc85f8b530542109c16d8c2a8543128424d814914821a1c89f8d471679000e250849b029229041ed885500d6002417a8023062600b42dc8687093a0644340849f11b6109c5bd8d2f227e103c3a88759167a10dc3ba86e9170a000c8b888cf0766059461c40858942126c0a4839b14820f6c4f480bf00d6002417a8023005a16e434381910d020da410e855505422e1c04288db0dc2109c3ad9383069d0e461d0835907220524346818b032e1a0424d82cd07be0f6c49c8a5d204228421efc06b05ea0c4c0048cd31baa30ac34d8cda87b701ac004816302d2310a1e7c06b079e00221c8c39106b20e821e7cc4902ca34ea1c8c14905ea0c4c01685b90d0e1a0424d838320a214e42aa8a2907220f3c5d98b6f0cc21f9c3a68d3e879f1a34830802d0b721a34343868109362dcc3308d7f0fc50e46346849b1272297496b8a368293002417a802302ba05241b480cf191d05260ae82f5005a127424f849b02920d9c245849509222e845c682e907ae0d5c20f835180120bd401180cf1a3234441a88cfe86af002417a8023019e344a174c06b00120bd401180cf18690526174839b073201ac17a8313093a1a0424d8c7b07060e3c1ac8357174e25dc0a484331a122ea458f850d2725052624e82e909360d641cc8ba706ae0e3c1c8806b18f600b42dc868d0d161a041e7814907b62ea4286914d0c110f6e2f9861b086e101421a43cf893a0ba41cd849b12ee01ac340817d039e27dc5b486bb21a62ea41768b1e85d30ba424e849b09422dfc0a7885500d60bd4189802d0b721a2c0c58367030605f415989e9039e2d4c1e783b9081e10dc5c2829323690f3e24d84a1093a2dfc03582e906ce060c42a82f5005a2dec1ed8c43079e30e461e83c1105a30c416e8351083e311a1edc49b09422dec24e8b7f00d6060c42a82f5005a0f741eb8d231a5a0f0441682dd1a0e107c1a88d3885d3127424d84a116fe053c42a806b05ea0c4c01685b90d0e062c2468b8709160e0c0c1817d0a720acc4f481cf27462d4c1748b1687a34f645754357893a127c24d885506b22e821a8c33905eb0024643836505e90d3e24e849b1a2e30d423f8d1085eb00b420582f522a230f217ac02d06e62e448a88d130d3634b20c3c591030e05c6122851c819f4e0c7ae916080d709940164009805a00241328be8801300b4250849d00120f340358bfd004a033c60b8369180a30341f58c0926fe1ddc3bc87650eaa0d3c2598318819f01ac5fe802500120f3401687bf0ea21dd49bf8c0907d63032035c009079a00b41fa8c0926fe1ddc3b28365180a4e141ba8c16801300b46068009273a304a004c00918020c6c19c8bfc8013) (ReplayFast.packedGroup 6 0x2f204ac09515520b3404a93991551041669e87990f5e1c0c3cb878508f20aec35a81c3198e18c480d903f20ae02b6079887f1151025604a8a13159602b40f78ad2815b04542968ab6812b0b7c56981cd022a2adc04a849103ca0acc15b8fb5153102ae0e681a7015602b4082817c83cb4b44565411595960bc440c86c10252482c1378a131c163f6c54c879b0f2e42b43c187851582206408a86c105e2382c19d867d15322b143d5920a834312fc36182db0ee20de43f4405f801a07942f040318062017a065c39f03421dec77780ca81cf039c1bc82ca87630a340dc43918c4226821c7cd3f0f0e415a1c6c38d03261cca1c0c19307190cee238868306750a1e143869486c305dc1d04357871e0e0a0d8c7cd1f4606c21a5c65713f10abe16082ae861b0a3423442ed85da3422164c6b70c5d0b1601184cc84030a3c100406f87d601ba128c6bf0ccd038e0d680e2800715f4001418583a206120dfc1c90d5504b61f0864080df06b403740e3833a038a01ec03d114503361ec880a817b2b34039c0bd142a01cc56a8847019a2a6c09681bf15a20944897894a84a318cc09f82b9208233d403e85390e7e0b3441041bf817a28540668a9b00e62b5443e887b0af2158a096c073017a0d2a066c0bd00e6211c56a8a15019a0afc43d887d017a01cc423812d14f64e644a5825127a22b42096c07315aa02f44238a15211e033627a8aaa80e70c34555812d017a0b24066807311162f7c10682c50f950336066812d037e2b444a582c9017a285443e887b14f61bac808855508ce11dc4459051227e19dc55c836b07f20632186c1bf129604b4164863f019a2b4443e887b211e29ec375901108ce1c520dfc12d061a42fc55580cd017a28540df84c10bd90c3685f87cb059f4a043be82c4825b02f450a852d157211dc54d80cd15a204b44a590110f461d348858aab056a4112096c52d15722a6c05e8a15217e26bc7058aaa819b0e7c36280bd142a26bc0968aab0a5a2ae47058a9b0c7e176c12787cb058a0854066424f8d823f6c3d1874d07c904b616a93d0817b02f4137894a817b4f3c55582df15aa02f453d812d1fce119c23a8099061a2ae205ed3cf1556072c05e8ad105be2b5443e887b0f9e412c1599289095e0264808904f08ea2ae2096c2b3251209ac7df824f016f02dc411860c817b02641678aab05be2b5405e8491061902f655c8475017a2ae48828acc817b04b456a8acd0576285405e8bde825b2b3436082e1073e252c0e48357158e404c5ef879d0f463cd41cc8ab301463d6c16f8a150282035409689ae86af153c244863d0cea0acc7f3434b942a2aac56a8acd108e13d214cc057113a064c14c433d935a14344d743398d6644da19acd3f057643141c5430d85b24ae2157c14d04921f7a128c6eb202106be41886c6824b04940d78a9084771b0c2a480f882f705ec1d041e1855e07841cf920b0f960d3c941922f0f2e1db4128831f047617cc21b815f073e482c013830c865f0f8c1c6430d8b8e0d3c941922f0f2e1db4128831d02e6479c19c833d24e60c6c6c7423b84762a1c1428aa2855f0e7c90580270f964f3401a86b10f9631442cb93cd006a0d3c23a84a90f2e1db4128831d1b260dcc78e41f383e6050a14bc34b0d86175c16d869d09da152a13fc43f1ca909ee22c88aa846b08d447c427787420d741cb417b82ee05ea018c3ff0061091621191d324a6456c197825706c2119211cc4ef066907d61e692151f9220d20f3c4af26b104d60f281e681130c341d040838ee63a6202ecf9f048900ee2c8858d06e60dd413b86cb0a0605c433283990fde18740fa84090d3a020c1cf8f3f06ca0ddc18d83cd086e2d349f6805d0566086412b88c102b608e40448135006a0d3c35992d10e5e20dc41c803b074902260448135006a0d3c47192d10f361cbc41b86fd152a3374580405d80ba089213bc58d0b2205c434e836506e61474811831b080214b405982c10e3e3e7a0b8c3fd02e107ce945811f823e23da059c3770a3e408c39281f30a3a158411284ed06364fb4997859106e60d940598f3f0e3e0172059d32f016639520f9c5530a3d004e13b936d1fc64fb400987e125e500de01b81f284ef09dc28a827b0bea170c2979027168609741b7427b84ee14542b682390a5e0d34108881a84ef1b2480485470d3108ee4d1899b134e1dbc4ce41ef857602920ccc1171ca5040e2ea8560817b021414b855306a202f40138005010a450c16c837304fd02f62a98103017a0ddc08440b383f602cc2de8832817b021405e817f8b16052e0138e86820702141a880bd043a4ccc93282d922da086c2c586f5043a086c01389371b2502f61a882df017903461cc890a817b0b640f2856d03ce09ec0a5823b023e040c125829f02fd0216042802706ae0f12059d3eb13620a4c556408581a2009c1ab800509e20b7c059858d017a07940cc820f0109066636485f509e208ec1b78277033102f62fa80bd0e6103460138357000a0b7c0ce80b3277a034405ec5f50d9213c415782770cca02f40ccc02d02130b6411240b38d9202cc0138357000a13c40f7889702b6084416c85c5099102ce0138357000a3f8c0138357000a13c408481030b0e0e040f7889726d215140ad80b30ba20264108881b0cca08740cc83828703009c1ab80050bea040c13d825b0e61)) (q (ReplayFast.packedGroup 6 0x17d41db8143008223da073c083004e4c22069c0cb27b21a3c198869709e61fb49b740cb8196162c24c81350e41032e01380831d0d02ae13182190156411a060c5d70d8642fc06580c102be1a9c07382b301a63f748e140d38a720e6c1a040c185020ff431f863d0202175c06082db0a5a034a080c281073e04ac27881008257020c013816f021710dc08540cb8a5a1b0c14085d70196039c07c863f0c7a0e7c0af881f0182034e1bf839f097a0584013837b048646a410b85c90765032e85f86c30502175c04182dd2506032c40e815f0d4e4dbc0fb82610bde06ac2948227001e0c1401540cb8566020c1cf84ff07fa058431e866b03ea00ac082855f098a08a2041c1731e7e05cc1bb80270106074489a9399223a46a406985bb04ae0ef2041c37702e6140c065837306ca02fc04181fc815704ac91f4083810605cc281837306ca0ddc013911d08be0c6c0c380ab079a45440658375017e094c13d92d10566197433b803484f70dfc41c42539b7a35bc7478de11d3204c4151408382e6140c1b9836506ee009c88e845f0636061c8d480ab22a2032c1cd839f09ee17fc30081f3103e094c13d84cb07a620e46b78de101063ab21e9c17322a2009c1bb91a9073613dc2ff839f03e6207c12986a70bea0c6c0c380ab06e60dd496882b3031a07ec93f8a6507a6285a13dc1730a060dcc1b28377019602fc0fecdd31ca636c47288e57004207f2055d12f004e0ddc1b9831b015605cc8a8837504f619dc1eb81fb14c109ee1bb837302e6140c1b283750432095c44f827b069d0f5e1bb8373031902ae055928e87a7298431b936084db14441e791e704d908a68f38b5c83fb148c2e091c482e705cc72a41858256207c9ec417383fa0e7c89787cb02e602bc36f881f0b4d05ce897802703fa0ddc0c287cb04de1b7c27f881325060d3c1cd839f02e506161cf881f030a1b7c3e5417382e602520fec1fd06ee009c1cf881f2352145a0fec6df06ee009c0fe936d1fc646a445841fd873613dc01392f081970dd41cd802707a607f41eb83d9045244bc06584f710b5032e941839b01950f6618d8027030d0f5e013822906ea0f4c0fe86270816101c7d7837306ee0d9488e846310563c7c9e6899086830e7c04a893b25a226ac55881c3268508a60fe83d306ea009c79f850322a208a20fec4ff03fa0f4c1cf80950bce207c2c083410f862eb43cf834f0d7a47e421089a0868307f41cf80950b021f0c3cf87bd0eba0e6c189893b08422ac455f831f068107f61e98027073e07f42f3881f264a147c18d852d03e609bc088834f006a3da435e87c30f3e47e469e8ff3131107f61e98375004e3abc0fe8d7287a70dd472d43cf8aba157c57643c78a1a144405e413780ae04da1e2c27d109a4ef485c91a280d301a486d8208878719bc4a141958f2e180c0ca43b3a64a10ec25e85f682e705cc8f343b193364f2c48a4387812e0e82188c625061b17d427342bd93b6274c15a898c853b13444f941b9820a3c845ae86bf12e2071c55a8449238e01945bd908303b608044f7416da6b21e7479a8354820b27c408280950ce22d7c4b98055053a05b45ce831117360af45248b95037216e4186429d82da2e741888b9b012a0af4524810512e62c6c4f8867116be09cc5a082b9027e18cc1d88b8b1ed6090414e873d0f3e0e1c5ca43b18d5e144c902416d82da0c461888f2116bd0c46339809482db442c0b68b5e857b27c49e78b5f0ce202520dcc9f1173623ac4768b950ac60e1c5a0879b04e60af437e8b1b0e6e0a3479881b885ef1794146883c82db27c408289730d762e6a09bc1c923f227043eb4105a25e27c45af81c307862e3c0828b9d172a1b0416f8a4918c21e8c3a683b105ed02b631886b50386050415d8473071e12b418880ad02d904161e18b8f0c622d7c35a864d13e2070c05f8105012a0bdc3a3874b0e8a1bf43a087af026e292423782bb08e60e3c18880ad243904de5af89f100b604dc07684e508ce2f7c5ca410587862e3c5af89f1017e0ecc524810517290f0e4f88b5f07620f0c59a89f116be070c24487f106fe2e6c1e385b9121e46aa1e1c14f09164f120c8c1910e850ece9e78b5f13e20ec61478094867707148f343358cf61a142c24311871e4b04222908a855f0dd415742cb8a220c4203ac07500f20e5a157c0271da24c94974424f8ade0432116c173247107964c485f1130105f61b58396812b02540f2817d156e2b2c23a82cb15521d3c371817d156e07945658095066a284c7c891051551023e04787a0812b0cd4509824f03ca0b2c55482b715320cec157824914f218d410280951292028412781e5135a05f455b8acb0b6e1e5c7c6822d088d0cee4d68a8b0596079455486b5012a434c4a442cb85960cd60f289ad02fa2adc19a82bb05722aa454c8273151649d479080bc866b05f455b89ad012a25249258aca849f07944d6817d156e0b3416c82c11552284c54c813f066907960f28aa915a60b7c50989ad02fa2adc04a8acb1c16093c54c82cf241507968858ad282fb26b4565852d15a6079469e879b0fa61bf419d817d017a1acc43b88750ac62a6413982bd1516179439b828d0762123c305433b83ca05f42968ad315962aa4371923a85974f3c509417d82fa3c84554417d82fa079650981cd8922168a0bec52d15a607bc56541158d76) (ReplayFast.packedGroup 6 0x283490084790f361e0c052851f073613dc09e8390814b2684900879b0fa611e43e58a810e6e1794923824107e620f2033d12f1559018600882f110660044056807304de018415d84ab1301018600880ad00e609bc92480a51301013e056802b0d7a004413782b30582019c0278061015601cc924839b1302268c91d8d3d087a15740ca40ab809e019c1598011015a02ac4d8406180c22d3c92489d681574924039406180c202945164061a49202944c3404f80ce09bc166928305820acc056802b0d7a00440418027017e087c54889a1155a0184506886500e611e41b6813f074a1fd4077839b0b322a7c027832327c1019e13782cd25060b0415980ad00561af40088083004e02ac12b821f152226845568a0d10ca218c8d484791a7a0db409f93bd074a1e8c54087f501de065c1cd8067153d02ae05580ad01ce0acc05240e784de0acc00880ad004e095c10f898123524ef477e8a0881570b3415980ad004e095c10f91a9277a013601a91c8805700441cf8094802302b41378083004e0e7c05f8011044e44bc941802b01562ddc4f18a3911a2234c27e8d3d0f361e5c39a873901ce013459b82c1041a09ac89d82410492076c1388b10809b34f43cc8703073a1cfc1b680c300fa0b143fa80ef1af2013403440e7a25e0e7c08886e30bea017c08f93bd27ca09047c78b368157040401580ad073e004489783ad04de4a0c01380ab20261d3c3cb873901cd04060158011225e09bc013839f1456419434f857726260e1c88e40e7a25e0e7c08886e3051e17d402f89951406047c9de93e504822442055c02b015a09bc1cf810100560044897839f04de0ab40c48a2b015a4684073402b802202b41378027012e447401580ab1fce2f7c31b90650d3e4c4a055c02b00220e6c056912f04de144494180af015611e409285570aba08f40af898a824b4a0c8f340aba3ce155c2ae823d02be27b2015c0270022025c8d4839b024a44bc11380ad04de02ac01589e716b214442ae833a8157025c1cd8125015a0e7c008912f075a09bc94190130f3a1eec28891e30b02155c2ae853920ca2d645178b57165a02b439f820501560892015c83908f211d451d8989145e00ac17584a7063e28ca092c0ad225e09bc300812502d605bc14a89891a7a1e743dd860111ae0e6c190416b84de44bc941808b015904f60b58f10824b44bc056826f25064fac0454011815a09bc008812502e644bc09486bd250604f4809879b0f3a1f4c3dd818700522b9a0c3c50f05421a24180413da5060e7c1cd813d01ca11e41e791e682e7049400880ad04de44bc94187cb02de05cc41c839b0f5604f401e847904d905ce13780ad00220494897816f25061af4809879d0f7605cc14a8187111105ce4da82c913c905be148828f0fe61e347f34125815a09bc092816f051e05cc4df81ef130505ce092816f0022157c1379135250602b41cd8173051e0a0c2338991035618dc82887ab06923fcc01a84db138906ae288869082df09bc89a9283002202b40b781ab027a11e40c341ab890e279a0c3c55f02e714448f1416f824a09bc89a9283002202b4041802714322ba44da8479051234f456c87990e061ebc0b78add05720e741b68633027e09d40618fad0a7a01f41c587f51f4105be2fa82c10492111c3988040824b09bc89a8011015a04940b79361027a11e423b8b6282df02b400886bd04de44d494190130f3a1eec0928bdf027a1af401489b50056016c85d412584de44d49418011015a04940b7817313ce0b2c4df4173890e4d84574416f84de44d423c8129027b26242438a18824b02b400886bd04de44d494190130f461d343ce87bb253a049401489b4824b02b400886bd04de44d494190130f461d3494e879b0dfa121c4ad8ae1086e3952080c28f11aa2652008c101033a02b41cf8011226a0eb41379283008212c43cd86fd103e050c08880e719ba2ca4588923b144104060088041004e04042c78097223904061cf80ad002244d413780270a3613bc0f98111085e039a008c39b015a0e7c1af826f0106009c89792830dc6039c080812515ca28e45aa84790aca02a4670831d0a3e0042092d23b0956298a080cb7709562eda073c39f132a280c91d89e2815b44bc0568aa701ce2784013842e81cf039c1a785f5015a27841378027012e46a49f2827d242628a412d82371ac502b60568101159e27fc09e812513fe420c0afc1db040104f60808acf015a27fc1379283051e0b2c57e410184de040450882bb01ce02b41cd8ab10c7604ae27f804082030e6c056826f0202049605682510e921eec147826f2506049416b82010596155c0ed83d0824b21040564101932634fc1cd87490c5a27a2073c0ad04de4a0c07389ab13c227f4161855d073627a2073c0ad01ce2a9c5b8850f10ce009c1cf851f2259039e13780ad10ce4a0c07383c70279039e9418867253a1a142ab855f01ce2bec8329047169208146a38a5e81cf219c47d40ad873e2dbc1379283073e09bc52e8bb313f6025414790e90e8a1ebc3a187390e961d0438487470dfa02fc0568ba700b6256c5d282ef16461eac7b58899168d034e21b91d2819700d415b812480830104065802703e6032c06993d90d1e08ca069d135004e020c06581f7008218e408080108083009c06581f70c7244d406980e7008204061cd81e08083)))) (q (q (q (ReplayFast.packedGroup 6 0x14541fe86650c2e0f2c00486c9005a154c26182d30a660e0c0ad82ed087612440e981f10542095c12140e3805a009c28a86c90aa60c5c2ef80f90476185c1fe82d3000a1994299838307ce03a40ad80e3277908ee07c80090c51004e364801281f3140c07c40138026003c18840f98d92003c3ea86c9001e18942fa834d271a0c5c2ef855306ca0dcc29b853f0432099a007c02d052d002628a83990d9216849d084fb001e17cc07c866500120c5c21183c9144a0fd4312400989f6009c0048004844307cc02d8116840f027c064402d804e00b2068c05b00b204f2016c02d01a20ddc1ca40d186ee034400241b59ce20cfc6b44149804e3582087c1d90b4a1c3a06ac50d0d6e03543e287d922050356377870106aa064c87b406988f240443cc87af0e061e5c39c87a30d660b8c4728f8f027e49e4319873f00fe198c2ce810f01aa01a40a441778bae1b0c6d64069813e01a205ac2db000f001c2eb86a7247e08ec37940078bae05dc005867709d61b0c003861701f218fc40f932504ea0dec05a90a10449001e2eb86c3036a05dc25e8006836b175c2ba417fa19202520b4d3030679017e15c805e801305a400441778aa6214a006c00d0d4905a63f7902282ab154c2c9406f833a01ba0a5c553266504362a987fa818f0fb4185409791ce031a031c289135501766a581b51bad00461ac865e8017002c13b80110df200442a9800b043a09dc24c8233204a1e042fc824b02ee093a008c0110aa6025c119401186ea01742aa801080bb002c9e7835100b900462a9800b04ea0de42a980270a3e07dc111822108564c244398857002205a42b3405d8016154c28f84dc8017154c1b48379046609dc2aa8221043a002c937861f264a146c08680b90502054402e83bf0cbe0f0421d400b843a08842a9837506f23c842a68233004e15540bf81f710ae002c3f68573040d002e110855306ea09dc013817f10ae07dc10e837d06d20de479082330aaa1a9c0a58063065a0cac00585b31146413c21d406380c6055445142078fda099412e8207065a139428c88a282ff154c119821d204a0dd40bf42778aa60aba05ac233016a09da151c365036e08ca150c5711126056c2fa836e852f154c365852f0a5502160428496852b0b7c53e40d585ce028406a403d8f960acc93f803c811b1bec37e87850f36404c5b98595146d0046008808c851700441e1428980220ec2018c011006106e600881b8849f0044127428180220d820bdc01102f509de008827684fb004417440898022022213dc01105150436008810c84eb004442541bb802206ea138c01111c109be00887fc82eb00440ba426d80221482135c0110665094e008836284a3004438941238022048a11ec011072506060088180846f0044921423380220e820e9c01103a508b600889208453004449442178022203a100c011101907f6008893c83eb004449741f38022250a0f2c01112350786008893083b700444aa41d18022253a0e7c01112a506ae008891e834300444af4197802224b20cac0111289062e0088974830f00444b04185802225a20b9c011128d05c6008891482df004448b416b8022249a0afc0111245050e0088918827b0044495412b802225fa092c0111269047e0088912823b00444be411780222472088c01112c5042e0088966820300444b540e7802225b206fc0111249034e008896481830d64561404d85c6013205fd12508c502be74f8ead022e3a52056c30d0e6102ae00284fb100502a61479004814f39ec32c8e7c814b154c8a1409786d2205a046c08d014a025c53b80a71355025e0e48096814b154c04a85390cfe1a24342855f14ee29f405282ff017a0f1c42489d11cd102960e78a07133633d40529078811b154c04a893d0abe0232053c0a10aa602542af85390daa0d5405e86ed0f921f0c56786b1229102960b18136812f154c08e8094811b154c04a8539128e1af42c187c30f3e47e448a40839d5e3ac432b8ea880e74ad4155825d0d4d01c6208831a80cf0044038406183ca21ac06f405f8c66029a00ac0151e020cfc33c404f8c3e49bc0b8404d827e062a020c41701a61052015c10b1da10046008804125fe004485f80410bae020c013839f0a3e00aa020c041002242fc0418027073e147c026802b9caa1f2c0158d92809b0104008852d0881010600880c103420a5c020402b873613da008c061008209bc008804d015a00ac1cf84ff030a2604503855f067501360158011015a019c4d8804f00be13fc026858905ea0e6c116405f80820182027c0610a7204ac026c061226a0044033826f2506013c01580ad009a228c02f903514f9017e10685b302a20e9a026c01100ce018489a8aad009e00ac05680270d2229f402685f500be047c9de81430496023409a822480cf02b423c84f5015a00440309135134234f43cc87af0e061e5c3b6879b0efe1e0c3d1847904de4a0c027802b004e0e6c04b8a9f0aba019c54082e5022641b4551807314da4f6c85780a90692135c0cb8aa5027e2a442f5906f15420e8c07a832e80e7219411380af0bd244748488a9080cf018489a801107362a7c04b80ad1a7a1e5c3b687390056009c27b8067154622f481d93db013646a40f98135243e224a033d0ad1ed622645484061809e02b4015801104de020c013839f00e60184033912f1342) (ReplayFast.packedGroup 6 0x1404a415b800a21620abc00502d10556002817a82a7001413e4089800a02220a5c00509bd049e0029324823b001413a410d800a207a081c005100d039600280e481f7001435040f9800a16d2075c00502c1038e00284bc81a3001437140cd800a4842063c005075902fe00292348173001428d40af800a08a2056c00515c902ae00289ba814b00145aa4097800a0612048c005147102160028b10810700145ba407b800a2dba03cc005166d01be0028b6a80d7001408e405d800a2be2023c00511a1010e00288d2807b00144f1403b800a2dda01bceb10cb239a200bc043004e0dd400984cb06360f3402380371e7e0ddc1f4803b1b86350c6dc80171b5d00ee0138f3f06e600f41b28375002600ec303805c80773cfc01d8de680bb006c32b805d1bb63774291859b230a3d34794405d8cae0d2c25a81b11ad500f67568d6f1bc2005c74c40378c4e4b4c01383771b763a9c18d837500260dcc01e8ea10b520fdc01b81471bbe0b7c0b28996808f0dcc18d8e571caa3cfc1bb836507d2374c6d881991ca101161c2803880873964751831b06ea004c26580271ae23ac41e6840307f60fa46f180831d523a6c098801d0e222fd472282571cd100f675086571d2e166c1e683651caa3a3479485230b5900ee1b983650a0602ba016c0050a3d0096012852d005900e60028232804b0ddc0124037828e4b4c3138a04804b00dc01c8223002600b41e6821b00ce00946f386591b9a14946eb803b003e009c6a5403b89a600f2012c223043e086c016803700720dec009803b097214947168e351c66009436b403b83f6004c1e6803b1cfa134c012803d9ede1efa01dc02700260f3426888fd1cee35940b385430f6e3e8c07d81311c9900e611180130436087c0338dd51cda38ac29283771cbe0dec0fd88fc806f009c002821b005a17542ec825d00ce00dc2a883a71126069c0d680eb07d60fd47684037800a088c10d802d0122175412e8037007222cc004845906b608ca01cc005066e4c540f6803902fa08ca01bc25d06ee024401b84e304f100de1118013043e086c0168099012200dc2ec825d079a019c1b5837b00ba1f2c7258dd31c72393406c820a806f0974033802705f20bec0cd819d033e1a4c34b836b000a004c2ea80bf0a6e132401b801900760e5c119403b800a0cb411940378bb20f34075829f07d60fd40a3899100b900b610f8037007600b401e910b04ba088c048837b1c96001c16f90b91cce22cc484403d806e00b410f821b0076088c885825d007a001c16f806706ee0dac1bd806b061e01bc11a83c5008607dc976828702f224149aa4043800a205c119402d86f60dac01b803b0446086c10f80670636001412e8013061e01ac2d8806f008e457c6c693bd008600b41c282328087197402183dd1c5a38f459d8e4c808737346e88b3b1ba500ee1b5831b0086088c00980370436087c033809906f6011411a8079007a00ea022c0050636010c11180370436087c033837b008a08ca03cc25d00ba19740ef8a4d239e059c92f8b4480bb39dc71981791d1e378401285fd0f7d0116002810500260e148128065004e157c022825d005a19745268167116d01168858005007a001c082928314964a6430a40438636088c009821f043638ac29280671baa397c26980250f7e02643a887530eb61ecc2a1864d0086399c0ef844322c60dac7304043892e0dc422191631cc100f612e8fe48077009c0a382bc806f0014111821f043600dc499810500fa0dec0fd818b00762e6404b80a1115a019201dc0370446087c499837b03f6062c4fa8b63004e02a455d40378636019c1bd9214805b05e43ed40138026009c6b9401180220efc22f815708ba02e40d280428027003c0098e7b1e7e3a92009c005008a003c189801f067e44347528eaf046a031c7598e9d09aa0f542cd83190eaa1eb48be9022801f3a946f280271ae6396c098801d001e140c8a8812f1d3a3acc75580cd088a0d94749400f800a379472d80270db23abc11a8eb3221a08e42778e7b1ae604c440f838903c6145c06d8e47048a3a72004c1eb099100169f68037001200b400987cb000a0d94007936d01663f8c10c807a801f0e6400480130f9613dc01380a525e2049c00740058732002400987cb09ee009c0028fe31d0d004e01380090026358201bc009006e147427684f1046a098c12e93d125e900de004814b014a0e6401b802704c6097413293d10076017408185d5010a01e40558365273e00f49ea92f2807b00b40c1800904fe00f444640ab810a00b42a98383000a04341538fcd04aa221203cc5d504ba098c013802d0aa610041f58383000a043403c82a71f9a11840f48153003102160168553044901760138009063602aa01dc39900120dcc00284fb22fe364a01bc5d31075004e009805b00b203440b59327022d004e05e828b025205cc35d89aa801f3a1c82d92f080133c84364800902aa15a4004c58d006e002401380130009002601b837306ca038c004800f0026154c18d83cd0ad500de01380370076001201bc03b0a2a185c17e83cb07fa199407c87a706de02b40169027021a0214016851507fa199430b82fd079603e43d3836f015a409c086823501c6002401386010aa60f341ff849103a6075401b8269221a21e402e84d10b961f1c3e687290eae12dc3df8e3c81f3)) (q (ReplayFast.packedGroup 6 0x63c04e8d9b214e3d748a540bf8a0e14f42c0408981620222046c0c70076039c57485fb26b10226066807b018e035484281c9017e0084258879d1e6a032404d8089012228bc88a857701190226066814f023a00e4245808920be097c4c740cd80f603540e480bf018e008406d8039096234d43ce869f1e6a032404d80a103f2033405640db8122286405088f081ab01ec0638021012e03540e8848700bd035603d8021012e14440dd80d50ebd02fe03d80c70042060405f809701ce34f43ce87bb0a221d7c014831d0112074205fc07b018e42140c0802109621e7479a80c9014202fc01d8b5915d20d640db80cd863a14443af40bf830201ec06384b10f3a3cd406480a1013600843cd875d210a02fc0668511068602b406ac31d0111033601083030a2201ec0238563014a02b484c8078817f01ec23c80c7030212c43ce8f350192028404d9085017e1d7c046c31d011902fe2ab91dd014a15dc056408d83f200e2041c00b090604d203dc0150042042c03d8083030202d45b986b1238e3c3c5a98ae3011a0f3405f8359090602240cc8330817f042c03d818116e61ac47878ae3238e2d4c02c8511119a232c5b4929b028218c405f844f25820d240db831d068a1d843ae86ef0f7a01240628f690ed202048e0853d0a76156c0d486db075e1c3a05fc6b1238e016428887890f161d743c18f350f760d141a38049019203147b48769032614f4697855b0ea21b4445c81b30651023600a8083004201ec288810b00b2060405a8b730d62471c5a98f0f15c6058408580b516e611ec03d86b103020574066831d036e02241a48b69011a415c3c58f35017d033608583450ec21bbc38080bf93c202ee07a807c810701ec00a8a3705be2dcc358810b13c20704010800b1e1e2b8c041808f069d020e0139004802b009c0108015012e020c06680591ac100560dd802701ca00b4005802101762dc408089e5245e1af49e58059213604dc09c8ae71b4236ac18e80ed0f9621b4220843f18c605949948014817702ec085886701aa278205dc0bf0376009c072802d004212c48f3879b0d121f4c42187cb047a02c425280bb1b420c7416c886d112a4cb205dc02d0042129418e805900724a0c072800b11e24a649ab809b0aae16e41cb810906ce4ca441c80271b4d02c6010805904410086010860101ca00b41458032810f02748ec407d8382075c9d24021954e02540108a9f03e6028c0b689a080432a9c04a808705160c7404a81f313421af489b879b0eba0d0c189907900fa068c04e809f0392426c09b80bd016a2ab44318865001603640108aa50916120c50680f51541008601081bf01b640dc058408783e61af404380bd016a2ab44d0833903461e5c0c780a10f0a29b40db808906920c945524087851607cc30080df005a4f2c53680bb0aee02240a98aa502fa268401380871b42369c540844108da11ac44a8a0d09262ab206fc601030903661ab8038802b02f401680150fee10a432b80fb025604b42a040cf94ce285a057c5e30235017e0b580af00be045c06c819b023e07bc7f38007032d02be02f816b022e036411e8bde80bf033c0b5805f01be08b48858197015e066c13680ff03ca423c139816f02860b9c2af8f2101e604f207fd10b032e017c06f86310336047c13682cd05724af46c6813c81b3017c06f819b023e11b40b540cf81b203fc0cb816b01b2017c06f8631033602bc35e908f02de157c17382bf023e31843cb80cf1b1a04f42f285e3028642b40af40d98336047c0b5817503ca066c08f852d032e030c057405f82d6017c06c819702ee066c08f8d3d0f2e3e34057826d0186079415f864902b20ac410287ab028602bc0b7855f02e2077411740c39a7a1e643d787030f2e1ce423c863305723e3c0618fad048203b42dc82cd04cd05de0cd811f03de045a06cc19b023e05d40b5800b0c7a02bc02f816f0abe05dc94c813c80bf017c0cb816b001618f40cd811f091205dc38a81170a5a0b6c0c4822d0882079423b82b51dc9017e0b5819b023e07bc08b819b023e34f43cc87af0e061e5c39c847904da089c84781e506da0e7439f80c31f1e0824391805f0042036437b405f8336047c02f8f210279066e16f8197279e0b6404c904f033608b20cec00b0315066e0cd8117220a05aa0cdc11705c202bc35882b3056e07940b581bb08ea066c0d5901317be1574179879723c6194c7c680cf09fe181409e8073040a0834118816e80e70534039419b82d611d40dd8117056e079405790df02de157c8f1851102e103fe31f92ac81e717943154069835e0e5a001c0032255014680887990e06072403480f30185000e2f282e520221e643d7879b0fa61cd437e87970d7a0a348c69119248e0bdc915859d01b2014428291990e321c5c7d187ad0e5a03fc2e682470006239203fc53b0a7a40443cc87af0e061e5c3c2876d177a2fbc31892c120ae0084077807f1f5a22d42cd87c70eb61dd43d286cf06a60ed41938c5880930124103419987720bac0d2845e800f0acc003419185aa001a0c5c02504490616289816882ff197432d8eb282b7005c76840fb81f6144c0ad417b8322412a09ac38302130d6401c408f801a023c0848211041e04d43f04179838625320b4c3c701290016002817e82cb0014151404f800a013a082c0050209058600281b8812b) (ReplayFast.packedGroup 6 0xc0f0898304563c8450d401f9f66001a00ec1c9038a017a00cc0071e4201740018afb0a1e00b401940078032001c0e74019800600040038027015226e2003c0010006001c44880aa800f002c00980010006001c032801d0032017c9b0828308ee072c9bb90110f361d7438e80590a2201fc1a391db062a15642a181ff005e1ec200ec28f26c10066000898326c200040e580030506009c02f89b300b201fc6b6809905b20c74002829b0305001e0008007090a00640008003051e07344c140198002000c0f78019051e14b44df40198002001c0018f810e8e1c7402c85110405001e00081cd03c207bc29681da800729dc0018001000e02f4255899a8007007c032800b00060b4453e4003803e019400c80bd003a281c0fe81c9012a11e40618a6b04e629a4001899a803f007c4cd40319caa00146e9401f83fa00745038477012a1af40e490130f3a3cd43cd86fd017500760e68065052a266c1e685b708ea1e6c3cb87830f0a3e4405e80d714d20aa453a80af14e64efc48640078032019400e8001000e281c4cd800b012a0b7c53e81fd220a121415982b7050a062c5358a69042a01dc109844724b60022003c01900ca07bc23b8a7d000e3f9a00cc019003b07f40e480950d7a064453e8f91140e030c53582bf1336009c83c8057026e058c6b14019800202d453e81ef039a281a008c169005a35c2007c31b001e1764016400f801e006400880270636009410e8219265e49841b9814703f606344cc400f80320434008801f06360fbc1ba818b003a00b42968257059a1b1c01a85a9001d007618d801f07de00640138d611ba600741bb83751cba374c0078e571b6238a49a885af0539007e00c8071002300b4008800b046a0064160804f04ce0a940c54011825e009c281831b06ca00e400880b502950066205801904c202ca00ccf3f024e102c41f831b020e0552002c02700323cfc743801f00ce001200fc25b00ce009c005801300320dcc2158e8700720d9c1c2803b006235c473c8e451d363a4400f81d901ba4d6c02581a88063006401383731d0e00e401d838506ce019c215825b0016004c42881b500620c1c29191c10b9e0cfc36d85011ad6043c6af403b87fe4b12018c039070a002c4288067002639c46da8f4304c209940538e5e803300ec1ff80390876098408680310486038c093850900ea006201dc00b004e043479f806701b200e41c1835b06ba006421f860108760fb411a825b00764b8443c8d651ab235ac09d8d5e8077019c013810d1e7e00e41c1835d06b600ec00cc0530242038400c403b80ce3cfc1c180270212131c01e803b039a10ea01ec23509c100ee25d827a80530004255932725a21f2c148806105760ad441982cf133d008e02c805b00bd008602d8057012a08dc0458172802b073422080d1078e00b4751400580160362000c015016a01ec01080c70112008c941883920261e6c37e8029000201bc51a8b6d118a231c002819313be0154099870702c603bc0288b330582009c6b1400580de0164478400180f6031c0119283011220e4809879d1e6a00a4000803b014a028c002803c8077000401d807b018e008c94180891072404c3cb87850122415c1a480290f3a3cd43cd86fd008e01ec021856300f20054010803d000a337404d808504924aa40344001808a023402483cd005201ec06380232506022441c90130f3a1eec79a87970f0a1e6c3ae8021015a3da42888059068e34bc000875123e2415a046c02900f6008c941802100fe008403d808d004628f40639283011220e4809879d00521eec8e3831d018e2d640db8349013a06f2024c02900f6031c0119283011220e4809879d1e6a00840248a3d16c6025c4f3409d8a220cd2024c023011201ec06392831072404c3ce8f35004200a40248a3516b6025c4ef407f80b24452024c02900f6031c0118089107200840249283202602443ce8f35019a02b2024c07b018e008c94180891072404c3cb878520ae0c1c014879d1e6a1e6c37e80150c020084024810513b622fc02a92370e0e064c099816300fe406a024c07b018e008c94180891072404c3cb878520ae0d24014879d1e6a1db40108097007a424c04e89d9009226d204ed0851282311204bc055071a0e0400240298046049403d80c72506022441c90130f2e1e1406980e720ae0d2404b879d0f76008401c802903a201260db831d01624452011c15d011201ec010802301f209c43ff93590a2201643cd879d11e21d7479a87bb013a0d1c05687eb1ed1008e0ae808900f6031c01084a90f361e743ae87831e6a1eec06a806f16da034c46288c70a2202fc0e48059238e012405691e711e244541a386890ab602740118a1f214e476437081191415035603d826f00f6031c254879d0f763cd40ae8021000202b404b8029013207440588021012e01ec88a831d02a6009c6a440ad80b20312000c07b018e12a43ce8f350f2e1e143cd875d0042000404b803b00b218c47ad80c9014a026c0c780a1013a366c22680ad069215dc1cb831d068a0d0c28585cf143e0f54184400180f6031c254879d0f761e5c3c28015004214440148f6923ce157406682170402039c00081d1034202fc370875b1172470422583a307560ea40888187210610dc21640cd8a22479c2ac855d09521e743dd83350f361d7402c88f1068e))) (q (q (ReplayFast.packedGroup 5 0x3c013812725d1000e00d831b004e3c840008007002205246ba8d4b1aca0a3c141825907c2017c4e38d5f020a1124126824b001a000c00c401b9e4200043008027004a001c00881491a8635d46a5828f0036007c007810d017235946ac84ef09aa3e5497488d91abe020c6b580e90081007e00b802b0011000e2b88002801b0034001401d8d9a000a00cc5bf000500460118006801307dc003c019004e001c05e802d02d200447518021026200146f140079e420064000801d000e00240b98115003a00640038009159e00045088d3f0e863e343a58709057621bc0b981c3012a00a45448113005e007c30c88f5158612b41c787f9028a422c04080ef013e028c0d4402f959e34fc3a58173012a211454b8d47009a081405080a300061e54558838f1022205c0848ac2805300245678001142234fc3a18f8d057605cc0e180950bea00a439d8845152e090409f8d471ed605ec10280a10146000c3ca8ab10caa0e3c06040298582007c01840098002070c04a802905260a1405e802f04a200247c1904a805f00040e180950d7e00bc8098fb70f2e0acc4518f8d003e00c45479377141100c612493e5034a0aaa017c0950016000435f85c70bb204dc968816702fe285a014c00103860254260929c8013108400040078016000400e8095000e0acc004817301fa00bc1dd87431f1a00a2017c14d21ae3664017834e8013006400380010566070c04a86bf025212c40188797029a36647c690d7033a084c00f800904d500c600e80070246000400c84ab017a0acc00581c3012a1afc09484b101961e5c7c6818b040a3e740478002805f4a5c004c009088d001e04a800100321afc003825300ae05e2003c019003a00040e68015012a070c825815d25a221740b9887110de001c0b040298316007e102820d1f3a000a00ec2df0032025400e80b5017a00a40fa93590f461d34036801e8053007405a80292216025400084850a5a024c0ca4029803202f4149801fa216000200ec019142202d42968ab501ea00c488588668033006404a805f135600744138825003e06444d88029130234f4061899f211e0afc2578002805300647c8801f8032055c00f93cf1301007e00c809500c6423c4cf89ab003a030c88589b0803326ac02f80950002006405e89d5002a00a200cc0011356017c4138825012a02d44d8937713024b44159845b03ce000c10682c702a21a7c05b823f021a01ca003c74b0dda1d1c37e81c700fa0a6409880f101ee03240628207010d000e00380230005001e00382cd003e00640138d63005e00d46a581630066350a01ac027000a35b2019cd6302ce0dec6b7402f800e) (ReplayFast.packedGroup 2 0xc016842b10ae22dc9848163000e002c86693cf0026040c01b80ce800f058c001801500c1000601382b304ae086416c82cd0002000c0168e8726120cdc01f801d03ee159c04a81690c9d000e0018007001e03ac0718235099213bc314400780061764013825d06363a1c0d787210011000e00180050c4e)) (q (ReplayFast.packedGroup 1 0x1ac02c8027004a358c6a18d61000e09946a581630205001e00193cf002900161318001804e000c0168001000a056a000c003005a005c0008025004e) (ReplayFast.packedGroup 0 0x600b40008027002235c2000c0050002000c0b483c701be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26622 : (runProg 6 (evenMask 217) (s26622,get4 s26622 0) p26622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h92 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26622 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3966,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z995 u24 24),(R Z5054 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2176,Z6067,Z2176,Z2176⟩,⟨Z3071,Z7136,Z3071,Z3071⟩⟩,⟨⟨Z258,(R Z4252 u84 84),Z258,Z258⟩,⟨Z1393,(R Z5236 u84 84),Z1393,Z1393⟩,⟨(R Z2372 u38 38),(R (R (R Z6356 u24 24) u88 88) u92 92),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3235 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4701,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1659,Z5593,Z1659,Z1659⟩,⟨(R u36 Z2653 36),Z6572,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3439,Z7763,Z3439,Z3439⟩⟩,⟨⟨Z721,(R (R Z4904 u76 76) u84 84),Z721,Z721⟩,⟨(R u102 Z1969 102),Z5831,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6825 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4048,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5124,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R Z2214 u44 44),(R (R Z6115 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3118,(R (R Z7316 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z308 15),Z4452,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1473,(R Z5261 u84 84),Z1473,Z1473⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6390 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R (R (R Z7557 u24 24) u44 44) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4744 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1771 36),Z5646,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2700,(R Z6656 u44 44),Z2700,Z2700⟩,⟨Z3521,(R Z7845 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4926 u76 76) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5853 u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u49 Z2927 49),(R Z6875 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4120 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5168 u112 112),Z1235,Z1235⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6153,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3162 127),(R (R (R Z7496 u24 24) u44 44) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z354,Z4528,Z354,Z354⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5300 u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2532 113),(R Z6460 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R Z7648 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4772 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5690,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6712,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3613⟩,⟨⟨(R u15 Z763 15),(R Z4979 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2122,Z5960,Z2122,Z2122⟩,⟨Z2977,(R (R Z6957 u24 24) u88 88),Z2977,Z2977⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z4208 u84 84),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5189 u112 112),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2344,Z6280,Z2344,Z2344⟩,⟨Z3199,(R (R Z7514 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z441 65),Z4644,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5458,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6532,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R Z7718 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z678,Z4852,Z678,Z678⟩,⟨Z1911,Z5736,Z1911,Z1911⟩,⟨(R u63 Z2821 63),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3660⟩,⟨⟨Z941,(R (R Z5008 u76 76) u112 112),Z941,Z941⟩,⟨Z2156,Z6022,Z2156,Z2156⟩,⟨(R u63 Z3023 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3992,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u22 22),(R Z5060 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2180,Z6079,Z2180,Z2180⟩,⟨(R Z3092 u44 44),Z7148,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4340,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1402,(R (R Z5243 u84 84) u112 112),Z1402,Z1402⟩,⟨(R u102 Z2382 102),(R (R Z6364 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3241 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4716 u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5600,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2661 36),Z6588,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3456,(R Z7787 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),(R Z4910 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1990,(R Z5839 u112 112),Z1990,Z1990⟩,⟨Z2886,(R Z6834 u44 44),Z2886,Z2886⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4056 u76 76) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R Z5134 u112 112),Z1141,Z1141⟩,⟨Z2224,Z6125,Z2224,Z2224⟩,⟨(R Z3122 u92 92),(R (R (R Z7399 u24 24) u88 88) u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z320 15),Z4468,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1493,(R Z5265 u84 84),Z1493,Z1493⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6398 u24 24) u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3259 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z567,(R Z4748 u76 76),Z567,Z567⟩,⟨Z1791,Z5651,Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z6668,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3553⟩,⟨⟨(R u79 Z749 79),(R (R Z4932 u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2089,(R Z5864 u112 112),Z2089,Z2089⟩,⟨(R u113 Z2943 113),Z6880,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3771⟩⟩,⟨⟨⟨Z147,Z4144,Z147,Z147⟩,⟨(R u90 Z1262 90),Z5175,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2313,Z6163,Z2313,Z2313⟩,⟨(R u127 Z3166 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4536,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u86 Z1535 86),(R Z5306 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6488 u92 92),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3295 127),(R (R Z7655 u44 44) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4781 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,(R Z5703 u112 112),Z1871,Z1871⟩,⟨(R u102 Z2787 102),Z6727,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3617⟩,⟨⟨(R u15 Z767 15),(R (R Z4987 u76 76) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2134,(R (R Z5976 u24 24) u88 88),Z2134,Z2134⟩,⟨(R Z2988 u26 26),Z6995,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4224 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R Z5209 u84 84),Z1341,Z1341⟩,⟨Z2349,(R (R Z6295 u24 24) u88 88),Z2349,Z2349⟩,⟨Z3209,(R (R Z7519 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z452 65),(R Z4660 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5463,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6540,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,(R Z7726 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z691,Z4856,Z691,Z691⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5743 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z6798 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3668⟩,⟨⟨Z962,(R (R Z5032 u76 76) u112 112),Z962,Z962⟩,⟨Z2164,Z6031,Z2164,Z2164⟩,⟨(R u63 Z3031 63),Z7103,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1053 86),(R (R Z5069 u84 84) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2185,Z6087,Z2185,Z2185⟩,⟨(R Z3097 u44 44),(R Z7165 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4360,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1412,(R Z5247 u84 84),Z1412,Z1412⟩,⟨(R u102 Z2392 102),(R (R Z6372 u24 24) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3247 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4732,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5605,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2666 36),Z6607,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3467,Z7791,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z734 15),(R Z4916 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z2006 104),Z5845,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2902 104),Z6845,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4080 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),Z5141,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,Z6135,Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4492,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1497,(R (R Z5288 u84 84) u112 112),Z1497,Z1497⟩,⟨(R (R Z2479 u40 40) u44 44),Z6408,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z579,Z4753,Z579,Z579⟩,⟨(R Z1813 u100 100),Z5657,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6680 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3561⟩,⟨⟨(R u79 Z754 79),(R (R Z4936 u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2104,(R Z5869 u112 112),Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3810⟩⟩,⟨⟨⟨Z152,Z4168,Z152,Z152⟩,⟨(R u90 Z1268 90),(R Z5179 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2327,Z6244,Z2327,Z2327⟩,⟨Z3183,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u104 Z397 104),Z4541,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1539 90),(R Z5310 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2546 49),Z6500,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7659 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),Z4806,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1893 u38 38),Z5725,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2794 86),Z6739,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3632⟩,⟨⟨(R u79 Z792 79),(R Z4991 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2142,Z5988,Z2142,Z2142⟩,⟨(R u90 Z2995 90),(R (R Z7082 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4239 u84 84) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,(R Z5215 u84 84),Z1362,Z1362⟩,⟨Z2355,Z6328,Z2355,Z2355⟩,⟨Z3225,(R (R Z7523 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨Z463,Z4668,Z463,Z463⟩,⟨Z1606,(R Z5490 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2624 113),(R Z6552 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,Z7740,Z3412,Z3412⟩⟩,⟨⟨Z702,(R Z4885 u112 112),Z702,Z702⟩,⟨(R u102 Z1959 102),(R Z5748 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2847 127),(R (R Z6803 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3684⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5039 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2168,(R (R Z6046 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u127 Z3049 127),Z7122,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3898 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4032,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5091,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2189,Z6096,Z2189,Z2189⟩,⟨Z3108,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4428,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1452,(R Z5255 u84 84),Z1452,Z1452⟩,⟨Z2401,(R (R (R Z6384 u24 24) u44 44) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4738 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1737 u38 38),Z5630,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6619,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3505,(R Z7836 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R Z4920 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5849 u112 112),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2917 49),Z6855,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4104 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),Z5145,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6147,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3151 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4508,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1510,(R Z5296 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z6444,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z7635 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4764 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1821 36),Z5661,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2753,Z6691,Z2753,Z2753⟩,Z3589⟩,⟨⟨(R u15 Z759 15),(R (R Z4962 u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2110,(R Z5934 u44 44),Z2110,Z2110⟩,⟨Z2965,(R (R Z6953 u24 24) u88 88),Z2965,Z2965⟩,Z3817⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4184,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u90 Z1321 90),Z5185,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2339,Z6260,Z2339,Z2339⟩,⟨Z3195,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),Z4552,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5432,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2594,(R Z6515 u44 44),Z2594,Z2594⟩,⟨Z3325,Z7697,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),Z4836,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1899 102),Z5731,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2808 63),(R (R Z6765 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5004 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2146,Z6008,Z2146,Z2146⟩,⟨(R u90 Z3007 90),(R (R Z7086 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4244 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1388 u92 92),(R Z5219 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2364,Z6344,Z2364,Z2364⟩,⟨Z3229,(R (R Z7528 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨Z481,Z4684,Z481,Z481⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5503 u112 112),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2635 113),Z6563,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,(R Z7759 u44 44),Z3420,Z3420⟩⟩,⟨⟨Z715,Z4897,Z715,Z715⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5752,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2859,(R Z6819 u92 92),Z2859,Z2859⟩,Z3703⟩,⟨⟨Z979,(R Z5050 u76 76),Z979,Z979⟩,⟨Z2172,(R Z6056 u92 92),Z2172,Z2172⟩,⟨(R u127 Z3057 127),Z7131,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3976 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5055 u76 76),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2177,Z6068,Z2177,Z2177⟩,⟨Z3075,Z7139,Z3075,Z3075⟩⟩,⟨⟨(R Z269 u38 38),Z4320,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1399,(R Z5239 u84 84),Z1399,Z1399⟩,⟨(R u102 Z2379 102),(R (R Z6358 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3237 63),(R (R (R Z7534 u24 24) u44 44) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4704,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5595,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2655 36),Z6580,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3452,Z7765,Z3452,Z3452⟩⟩,⟨⟨Z722,(R Z4906 u76 76),Z722,Z722⟩,⟨(R u102 Z1975 102),(R Z5832 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6826 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4052 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5125,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2217,(R (R Z6116 u24 24) u88 88),Z2217,Z2217⟩,⟨(R Z3119 u92 92),(R (R Z7317 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4456 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1490,(R Z5262 u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6394 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R (R Z7558 u24 24) u44 44) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4745 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1772 36),(R Z5647 u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2706 49),Z6659,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R Z7846 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4929 u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u49 Z2930 49),(R Z6876 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3764⟩⟩,⟨⟨⟨Z139,(R Z4124 u84 84),Z139,Z139⟩,⟨(R Z1256 u26 26),Z5171,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,Z6155,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4532,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1532 90),(R (R Z5303 u84 84) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),(R Z6472 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z7649 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4773 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5691,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6717 u24 24) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3614⟩,⟨⟨(R u15 Z764 15),(R Z4980 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2130,Z5968,Z2130,Z2130⟩,⟨Z2979,(R (R Z6958 u24 24) u88 88),Z2979,Z2979⟩,Z3831⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),(R Z4209 u84 84),(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5190,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2345,Z6288,Z2345,Z2345⟩,⟨Z3200,(R (R Z7516 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z447 65),Z4648,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5460 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),Z6535,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3375,Z7719,Z3375,Z3375⟩⟩,⟨⟨Z688,Z4853,Z688,Z688⟩,⟨Z1923,Z5737,Z1923,Z1923⟩,⟨(R u63 Z2824 63),(R (R Z6795 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3661⟩,⟨⟨Z943,(R Z5009 u76 76),Z943,Z943⟩,⟨(R Z2158 u44 44),Z6023,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4000,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1048 u22 22),(R Z5061 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2182,Z6080,Z2182,Z2182⟩,⟨(R Z3094 u44 44),(R Z7158 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4348,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1403,(R Z5244 u84 84),Z1403,Z1403⟩,⟨(R u102 Z2383 102),(R (R Z6366 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4720 u112 112),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5601,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2663 36),Z6595,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3458,(R Z7788 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z730 15),(R Z4913 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2001 u40 40),Z5840,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2888 104),Z6842,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4064 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z5135,Z1148,Z1148⟩,⟨Z2235,Z6127,Z2235,Z2235⟩,⟨(R Z3123 u92 92),(R (R Z7400 u24 24) u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z328 79),Z4472,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1494,(R Z5266 u84 84),Z1494,Z1494⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6399 u24 24) u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z568,(R Z4749 u76 76),Z568,Z568⟩,⟨Z1809,Z5652,Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z6672,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3557⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4933 u76 76) u84 84) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2095,(R Z5865 u112 112),Z2095,Z2095⟩,⟨(R u113 Z2946 113),Z6881,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4148,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u90 Z1264 90),Z5176,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2316,Z6164,Z2316,Z2316⟩,⟨Z3175,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4537 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1536,(R (R Z5307 u84 84) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2542 49),(R Z6492 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z7656 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4782 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1885,(R Z5704 u112 112),Z1885,Z1885⟩,⟨(R u86 Z2788 86),(R (R Z6734 u24 24) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3618⟩,⟨⟨(R u15 Z768 15),(R Z4988 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2135,Z5980,Z2135,Z2135⟩,⟨(R Z2989 u26 26),(R (R Z7054 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4232 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R Z5210 u84 84),Z1343,Z1343⟩,⟨Z2351,Z6311,Z2351,Z2351⟩,⟨Z3213,(R (R Z7520 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z455,Z4661,Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5484 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),Z6547,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,Z7735,Z3395,Z3395⟩⟩,⟨⟨Z693,Z4857,Z693,Z693⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5744,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2840 127),(R (R Z6800 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3670⟩,⟨⟨Z963,(R Z5034 u76 76),Z963,Z963⟩,⟨Z2165,Z6032,Z2165,Z2165⟩,⟨(R u63 Z3036 63),(R Z7108 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4020,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1057 86),(R Z5070 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2186,Z6091,Z2186,Z2186⟩,⟨Z3099,(R Z7166 u44 44),Z3099,Z3099⟩⟩,⟨⟨(R u86 Z287 86),Z4364,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1413,(R Z5251 u84 84),Z1413,Z1413⟩,⟨Z2393,(R (R Z6378 u24 24) u88 88),Z2393,Z2393⟩,⟨(R u127 Z3248 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4733 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u36 Z2667 36),(R Z6611 u44 44),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3498,Z7793,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4917 u76 76) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2007 104),Z5846,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2907 u88 88),Z6847,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4092 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),Z5142,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2240,Z6136,Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4496,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1500,(R Z5290 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6412,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4756,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1814 u100 100),Z5658,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6683 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3572⟩,⟨⟨(R u79 Z755 79),(R Z4953 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2105,(R Z5870 u112 112),Z2105,Z2105⟩,⟨(R u113 Z2956 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4172,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1277,Z5182,Z1277,Z1277⟩,⟨Z2328,(R Z6248 u92 92),Z2328,Z2328⟩,⟨Z3186,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3186,Z3186⟩⟩,⟨⟨(R Z400 u88 88),Z4543,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u86 Z1540 86),(R Z5311 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2547 49),Z6503,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R (R Z7679 u44 44) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z657 79),(R Z4809 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1894 u38 38),(R Z5728 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6742,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3635⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4995 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2143,Z5991,Z2143,Z2143⟩,⟨(R u90 Z2998 90),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4240 u84 84) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,(R Z5216 u84 84),Z1364,Z1364⟩,⟨Z2358,(R Z6332 u44 44),Z2358,Z2358⟩,⟨Z3226,(R (R Z7525 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z470,Z4672,Z470,Z470⟩,⟨Z1629,Z5491,Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z6555,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,(R Z7754 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z704,Z4886,Z704,Z704⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5749 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2849 127),(R (R Z6804 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3686⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5040 u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2169,(R (R Z6047 u24 24) u88 88),Z2169,Z2169⟩,⟨(R u127 Z3050 127),(R Z7123 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4036 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5100,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2203,Z6100,Z2203,Z2203⟩,⟨Z3109,(R (R Z7309 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z300,Z4440,Z300,Z300⟩,⟨Z1468,(R Z5256 u84 84),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6386 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4739 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5635,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6623,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3506,Z7839,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4922 u76 76) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5850,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6858 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4108 u76 76) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),Z5146,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6148,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3152 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4512,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1516,(R Z5297 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z7637 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4767,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u36 Z1822 36),Z5662,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2755,Z6695,Z2755,Z2755⟩,Z3591⟩,⟨⟨(R u15 Z760 15),(R Z4963 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2112,Z5955,Z2112,Z2112⟩,⟨Z2966,(R (R (R Z6954 u24 24) u44 44) u88 88),Z2966,Z2966⟩,Z3823⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4188,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5186,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2341,Z6264,Z2341,Z2341⟩,⟨Z3196,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z415 1),Z4632,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5436,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2595 49),Z6519,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3326,(R Z7700 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z669,Z4838,Z669,Z669⟩,⟨(R u102 Z1900 102),Z5733,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2811 63),Z6773,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3642⟩,⟨⟨Z917,(R Z5005 u76 76),Z917,Z917⟩,⟨Z2153,(R Z6012 u44 44),Z2153,Z2153⟩,⟨(R u90 Z3010 90),(R (R Z7087 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3866⟩⟩,⟨⟨⟨Z244,(R Z4245 u84 84),Z244,Z244⟩,⟨(R Z1389 u92 92),(R Z5220 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2367,Z6348,Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4688,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5504 u112 112),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2636 113),Z6564,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3432,(R Z7760 u44 44),Z3432,Z3432⟩⟩,⟨⟨Z718,(R Z4900 u112 112),Z718,Z718⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5819 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2860,(R Z6820 u92 92),Z2860,Z2860⟩,Z3704⟩,⟨⟨Z980,(R (R Z5051 u76 76) u112 112),Z980,Z980⟩,⟨Z2173,Z6060,Z2173,Z2173⟩,⟨(R u127 Z3061 127),(R Z7132 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3980,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5056 u76 76),Z1023,Z1023⟩,⟨Z2178,Z6071,Z2178,Z2178⟩,⟨Z3080,Z7141,Z3080,Z3080⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4324,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1400,(R Z5240 u84 84),Z1400,Z1400⟩,⟨Z2380,(R (R Z6362 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u63 Z3238 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z492,Z4708,Z492,Z492⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5596,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,(R Z6584 u44 44),Z2658,Z2658⟩,⟨Z3454,Z7767,Z3454,Z3454⟩⟩,⟨⟨Z723,(R Z4908 u76 76),Z723,Z723⟩,⟨Z1977,(R Z5833 u112 112),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6827 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4053 u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5126,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2218,Z6120,Z2218,Z2218⟩,⟨(R Z3120 u92 92),(R (R Z7318 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z315 15),Z4460,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1491,(R Z5263 u84 84),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6395 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R (R (R Z7559 u24 24) u44 44) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4746 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1773 36),(R Z5648 u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2707 49),Z6660,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3525⟩,⟨⟨(R u79 Z747 79),(R (R Z4930 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2084,(R Z5857 u112 112),Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z6877 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,⟨(R Z1259 u26 26),Z5173,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,Z6156,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4533,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1533 90),(R Z5304 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),(R (R Z6474 u44 44) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R Z7650 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4777 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5692,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6721,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3615⟩,⟨⟨(R u15 Z765 15),(R Z4983 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2131,(R (R Z5974 u24 24) u88 88),Z2131,Z2131⟩,⟨Z2986,Z6986,Z2986,Z2986⟩,Z3832⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u76 76) u84 84) u100 100),(R Z4211 u84 84),(R (R (R (R Z193 u66 66) u76 76) u84 84) u100 100),(R (R (R (R Z193 u66 66) u76 76) u84 84) u100 100)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5191,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨Z3201,(R (R (R Z7517 u24 24) u44 44) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z449 65),Z4652,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5461,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),Z6536,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3376,(R Z7723 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z689,Z4854,Z689,Z689⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5739 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6796 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3665⟩,⟨⟨Z960,(R Z5010 u76 76),Z960,Z960⟩,⟨(R Z2159 u44 44),Z6026,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4005,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1051 86),(R Z5062 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2183,(R Z6083 u44 44),Z2183,Z2183⟩,⟨(R Z3095 u44 44),Z7159,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u86 Z276 86),Z4352,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1404,(R Z5245 u84 84),Z1404,Z1404⟩,⟨Z2384,(R (R Z6370 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R (R (R Z7541 u24 24) u44 44) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z512,Z4724,Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5603,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2664 36),Z6596,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3460,(R Z7789 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),(R Z4914 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2002 u40 40),(R Z5843 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2891 104),(R Z6843 u44 44),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4072 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),Z5136,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2236,Z6131,Z2236,Z2236⟩,⟨Z3124,(R (R Z7401 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),Z4484,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1495,(R Z5267 u84 84),Z1495,Z1495⟩,⟨(R Z2477 u44 44),(R (R Z6400 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z573,(R Z4750 u76 76),Z573,Z573⟩,⟨Z1810,Z5655,Z1810,Z1810⟩,⟨(R u113 Z2738 113),(R Z6675 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3559⟩,⟨⟨(R u79 Z751 79),(R (R Z4934 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2096,Z5867,Z2096,Z2096⟩,⟨(R u113 Z2952 113),Z6882,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3774⟩⟩,⟨⟨⟨Z149,Z4160,Z149,Z149⟩,⟨(R u90 Z1265 90),Z5177,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,Z6168,Z2318,Z2318⟩,⟨Z3177,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u104 Z386 104),(R Z4539 u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5308 u84 84) u112 112),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2543 49),Z6495,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R Z7657 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4783 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1886,Z5706,Z1886,Z1886⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6736 u92 92),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3619⟩,⟨⟨(R u79 Z786 79),(R Z4989 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2136,(R Z5984 u92 92),Z2136,Z2136⟩,⟨(R Z2990 u26 26),(R (R Z7068 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4236 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1350,(R Z5211 u84 84),Z1350,Z1350⟩,⟨Z2352,Z6312,Z2352,Z2352⟩,⟨Z3215,(R (R Z7521 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z459,Z4663,Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5487,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),Z6548,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R Z7736 u44 44),Z3397,Z3397⟩⟩,⟨⟨Z694,Z4858,Z694,Z694⟩,⟨(R u102 Z1956 102),Z5746,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3680⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5035 u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2166,Z6039,Z2166,Z2166⟩,⟨(R u63 Z3037 63),Z7119,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4024,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1058 86),(R Z5071 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2187,Z6092,Z2187,Z2187⟩,⟨Z3100,Z7169,Z3100,Z3100⟩⟩,⟨⟨(R u102 Z288 102),Z4368,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1414,(R Z5253 u84 84),Z1414,Z1414⟩,⟨(R u102 Z2394 102),(R (R Z6380 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3249 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4734 u76 76) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u36 Z1726 36),Z5607,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2678,(R Z6612 u44 44),Z2678,Z2678⟩,⟨Z3501,Z7795,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z737 15),(R Z4918 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2009 104),(R Z5847 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,(R Z6851 u44 44),Z2912,Z2912⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4096 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨Z2241,Z6139,Z2241,Z2241⟩,⟨(R u63 Z3136 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4500 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1503,(R (R Z5294 u84 84) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6416,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z7633 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4757,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1815 u100 100),(R Z5659 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),(R Z6684 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3575⟩,⟨⟨(R u79 Z757 79),(R Z4955 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2107,(R Z5871 u112 112),Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3814⟩⟩,⟨⟨⟨Z158,(R Z4176 u112 112),Z158,Z158⟩,⟨(R Z1287 u81 81),(R Z5183 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2331,Z6255,Z2331,Z2331⟩,⟨Z3189,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92),Z3189,Z3189⟩⟩,⟨⟨Z406,Z4544,Z406,Z406⟩,⟨(R u86 Z1541 86),(R Z5312 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2549 49),Z6504,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R Z7692 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z658 79),Z4812,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1896 u38 38),Z5729,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6744,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4999 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2144,Z5992,Z2144,Z2144⟩,⟨(R u90 Z3001 90),(R (R Z7084 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4241 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1366,(R Z5217 u84 84),Z1366,Z1366⟩,⟨Z2360,Z6336,Z2360,Z2360⟩,⟨Z3227,(R (R (R Z7526 u24 24) u44 44) u88 88),Z3227,Z3227⟩⟩,⟨⟨Z472,Z4676,Z472,Z472⟩,⟨(R Z1630 u24 24),Z5492,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),Z6556,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,Z7755,Z3417,Z3417⟩⟩,⟨⟨Z708,Z4888,Z708,Z708⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5750,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2850 127),(R (R Z6805 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3697⟩,⟨⟨(R Z969 u81 81),(R Z5041 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2170,(R (R Z6048 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u127 Z3051 127),Z7124,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5116,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2204,Z6108,Z2204,Z2204⟩,⟨Z3111,(R (R Z7310 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z302 15),Z4444,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1470,(R Z5257 u84 84),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6387 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4740 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z5640,Z1765,Z1765⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6624,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3510,(R Z7843 u44 44),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4924 u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2066 104),Z5851,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2921 49),Z6870,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4112 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),Z5147,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6151 u44 44),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3153 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z349,Z4524,Z349,Z349⟩,⟨(R u90 Z1527 90),(R Z5298 u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2530 113),(R Z6452 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R Z7643 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z618,(R Z4769 u84 84),Z618,Z618⟩,⟨(R u36 Z1828 36),(R Z5683 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2764,Z6696,Z2764,Z2764⟩,Z3595⟩,⟨⟨(R u15 Z761 15),(R Z4964 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2113,Z5956,Z2113,Z2113⟩,⟨Z2971,(R (R Z6955 u24 24) u88 88),Z2971,Z2971⟩,Z3828⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R Z4196 u84 84),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5187 u112 112),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,⟨Z3197,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z426 1),(R Z4636 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1545 90),Z5443,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2596 49),Z6520,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3327,(R Z7707 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z671,Z4848,Z671,Z671⟩,⟨(R u102 Z1901 102),(R Z5734 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),(R (R Z6779 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3654⟩,⟨⟨Z922,(R Z5006 u76 76),Z922,Z922⟩,⟨Z2154,Z6015,Z2154,Z2154⟩,⟨(R Z3012 u114 114),(R (R Z7089 u24 24) u88 88),(R Z3012 u114 114),(R Z3012 u114 114)⟩,Z3873⟩⟩,⟨⟨⟨Z247,(R Z4247 u84 84),Z247,Z247⟩,⟨(R Z1390 u92 92),(R Z5221 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2369 u38 38),(R (R Z6350 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3233 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4692,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1656 u88 88),(R Z5505 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,Z6568,Z2645,Z2645⟩,⟨Z3434,(R Z7761 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z719,Z4901,Z719,Z719⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5824 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2870,(R Z6823 u92 92),Z2870,Z2870⟩,Z3706⟩,⟨⟨Z990,(R (R Z5052 u76 76) u112 112),Z990,Z990⟩,⟨Z2174,Z6063,Z2174,Z2174⟩,⟨(R u127 Z3062 127),Z7133,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3984 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1037,(R Z5058 u84 84),Z1037,Z1037⟩,⟨Z2179,Z6072,Z2179,Z2179⟩,⟨Z3086,Z7142,Z3086,Z3086⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4328,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1401,(R Z5241 u84 84),Z1401,Z1401⟩,⟨Z2381,(R (R Z6363 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u63 Z3239 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4712 u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5597,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2660,Z6587,Z2660,Z2660⟩,⟨Z3455,Z7783,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z727 15),(R Z4909 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1989,(R Z5834 u112 112),Z1989,Z1989⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6828 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R (R Z4055 u76 76) u84 84),Z88,Z88⟩,⟨Z1129,Z5131,Z1129,Z1129⟩,⟨Z2219,(R Z6124 u92 92),Z2219,Z2219⟩,⟨(R Z3121 u92 92),(R (R Z7319 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z318 15),Z4464,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1492,(R (R Z5264 u84 84) u112 112),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6396 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R (R (R Z7560 u24 24) u44 44) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4747 u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1785,Z5650,Z1785,Z1785⟩,⟨(R u49 Z2719 49),Z6667,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3536⟩,⟨⟨(R u79 Z748 79),(R (R Z4931 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2087,(R Z5863 u112 112),Z2087,Z2087⟩,⟨(R u113 Z2940 113),Z6878,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3769⟩⟩,⟨⟨⟨Z146,Z4140,Z146,Z146⟩,⟨(R Z1260 u26 26),(R Z5174 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2312,Z6159,Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4535,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u86 Z1534 86),(R Z5305 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),(R (R Z6476 u44 44) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R Z7651 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4780 u84 84) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5702 u112 112),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u102 Z2782 102),(R Z6726 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3616⟩,⟨⟨(R u15 Z766 15),(R Z4984 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2133,(R (R Z5975 u24 24) u88 88),Z2133,Z2133⟩,⟨(R Z2987 u26 26),(R Z6987 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4212 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5192,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2348,(R (R Z6294 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3203,(R (R Z7518 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z450 65),Z4656,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5462,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),Z6539,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3378,(R Z7725 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z690,(R Z4855 u112 112),Z690,Z690⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5742,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6797 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3666⟩,⟨⟨Z961,(R Z5011 u76 76),Z961,Z961⟩,⟨Z2163,Z6028,Z2163,Z2163⟩,⟨(R u63 Z3030 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1052 86),(R Z5066 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2184,(R Z6084 u44 44),Z2184,Z2184⟩,⟨(R Z3096 u44 44),Z7162,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4356 u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1411,(R Z5246 u84 84),Z1411,Z1411⟩,⟨(R u102 Z2391 102),(R (R Z6371 u24 24) u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3245 63),(R (R Z7542 u24 24) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4731,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5604 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,⟨Z3465,(R Z7790 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),(R Z4915 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2004 104),Z5844,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),Z6844,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4076 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),Z5140,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2237,Z6132,Z2237,Z2237⟩,⟨(R u63 Z3125 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4488,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1496,(R Z5287 u84 84),Z1496,Z1496⟩,⟨(R Z2478 u40 40),(R Z6404 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z577,(R Z4751 u84 84),Z577,Z577⟩,⟨(R Z1812 u100 100),Z5656,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6676 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3560⟩,⟨⟨(R u79 Z753 79),(R (R Z4935 u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2102,Z5868,Z2102,Z2102⟩,⟨(R u113 Z2953 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3778⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4164,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u90 Z1267 90),Z5178,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R (R Z6238 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3182,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u104 Z392 104),(R Z4540 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1538 90),(R (R Z5309 u84 84) u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2544 49),Z6496,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R Z7658 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),Z4802,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1892 u38 38),Z5707,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2793 102),Z6738,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3620⟩,⟨⟨(R u79 Z787 79),(R Z4990 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2141,Z5986,Z2141,Z2141⟩,⟨(R Z2991 u26 26),Z7078,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4237 u84 84) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1356,(R Z5214 u84 84),Z1356,Z1356⟩,⟨Z2354,Z6320,Z2354,Z2354⟩,⟨Z3224,(R (R Z7522 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z460,Z4664,Z460,Z460⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5488,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6551 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,Z7737,Z3399,Z3399⟩⟩,⟨⟨Z695,(R Z4879 u112 112),Z695,Z695⟩,⟨(R u102 Z1957 102),(R Z5747 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2846 127),(R (R Z6802 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3683⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z5038 u76 76) u112 112),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨(R u127 Z3045 127),Z7120,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u81 81),(R Z5072 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2188,Z6095,Z2188,Z2188⟩,⟨Z3105,(R (R Z7307 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4424,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1447,(R (R Z5254 u84 84) u112 112),Z1447,Z1447⟩,⟨(R Z2397 u112 112),(R (R (R Z6382 u24 24) u44 44) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3250 127),(R (R (R Z7552 u24 24) u44 44) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4736 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u36 Z1727 36),(R Z5628 u112 112),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6615,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3503,(R Z7833 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z739 15),(R Z4919 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2029,(R Z5848 u112 112),Z2029,Z2029⟩,⟨(R u49 Z2914 49),Z6852,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4100 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z5144 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2271,Z6140,Z2271,Z2271⟩,⟨(R u63 Z3140 63),(R Z7426 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4504,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1504,(R Z5295 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z6432 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z7634 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4763,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1817,Z5660,Z1817,Z1817⟩,⟨Z2750,(R Z6688 u44 44),Z2750,Z2750⟩,Z3579⟩,⟨⟨Z758,(R Z4959 u76 76),Z758,Z758⟩,⟨Z2108,Z5872,Z2108,Z2108⟩,⟨Z2961,(R (R Z6951 u24 24) u88 88),Z2961,Z2961⟩,Z3816⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4180,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5184,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2338,Z6256,Z2338,Z2338⟩,⟨Z3194,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z411 1),Z4548,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1542,Z5431,Z1542,Z1542⟩,⟨(R Z2567 u18 18),Z6511,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3324,Z7693,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),Z4826,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1897,Z5730,Z1897,Z1897⟩,⟨Z2806,Z6745,Z2806,Z2806⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2145,Z5996,Z2145,Z2145⟩,⟨(R u90 Z3004 90),(R (R Z7085 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4243 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1382,(R (R Z5218 u84 84) u112 112),Z1382,Z1382⟩,⟨Z2361,Z6343,Z2361,Z2361⟩,⟨Z3228,(R (R Z7527 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z474,(R Z4680 u112 112),Z474,Z474⟩,⟨(R Z1631 u24 24),(R Z5499 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),Z6559,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,Z7758,Z3418,Z3418⟩⟩,⟨⟨Z710,(R Z4894 u112 112),Z710,Z710⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5751,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6818 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3701⟩,⟨⟨Z978,(R (R Z5047 u76 76) u112 112),Z978,Z978⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨(R u127 Z3056 127),Z7128,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5122,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2212 u44 44),(R (R Z6114 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3114,(R (R (R Z7315 u24 24) u44 44) u88 88),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z305 15),Z4448,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1471,(R Z5260 u84 84),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6388 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4743 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u36 Z1770 36),(R Z5643 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6628,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3517,(R Z7844 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4925 u76 76) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5852,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2926 49),(R Z6874 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4116 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z5167,Z1181,Z1181⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6152 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3154 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,Z4525,Z353,Z353⟩,⟨(R u86 Z1528 86),(R (R Z5299 u84 84) u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2531 113),(R Z6456 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R (R Z7647 u44 44) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4771 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1834 36),(R Z5689 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6700,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3596⟩,⟨⟨(R u15 Z762 15),(R Z4965 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2116,Z5959,Z2116,Z2116⟩,⟨Z2976,(R (R Z6956 u24 24) u88 88),Z2976,Z2976⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R Z4204 u84 84),(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨(R u90 Z1324 90),(R Z5188 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,(R Z6276 u44 44),Z2343,Z2343⟩,⟨Z3198,(R (R Z7512 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z437 65),Z4640,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1546 86),Z5457,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2597 49),Z6528,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,Z7708,Z3328,Z3328⟩⟩,⟨⟨Z677,Z4851,Z677,Z677⟩,⟨(R u102 Z1906 102),Z5735,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),(R (R Z6793 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3656⟩,⟨⟨Z940,(R Z5007 u76 76),Z940,Z940⟩,⟨Z2155,Z6016,Z2155,Z2155⟩,⟨Z3018,(R (R (R Z7090 u24 24) u44 44) u88 88),Z3018,Z3018⟩,Z3874⟩⟩,⟨⟨⟨Z249,(R Z4248 u84 84),Z249,Z249⟩,⟨(R Z1392 u92 92),(R Z5235 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2370 u38 38),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3234 63),(R (R Z7531 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4696 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5587,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2647,Z6571,Z2647,Z2647⟩,⟨Z3437,(R Z7762 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z720,Z4903,Z720,Z720⟩,⟨(R u102 Z1968 102),(R Z5828 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2880 u40 40),(R (R Z6824 u44 44) u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3710⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R (R Z5053 u76 76) u112 112),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2175,Z6064,Z2175,Z2175⟩,⟨(R u127 Z3063 127),Z7134,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3958 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26622 ok26622)
