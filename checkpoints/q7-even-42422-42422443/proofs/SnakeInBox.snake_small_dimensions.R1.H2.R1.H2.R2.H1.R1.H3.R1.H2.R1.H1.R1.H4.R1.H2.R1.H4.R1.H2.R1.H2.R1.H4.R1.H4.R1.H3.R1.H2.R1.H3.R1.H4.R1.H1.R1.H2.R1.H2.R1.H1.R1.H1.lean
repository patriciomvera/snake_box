import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s26990 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885426211) (lf 90117) (lf 90117)) (node (lf 15637733513) (lf 1117010363385823276) (lf 15637733513) (lf 15637733513)) (node (lf 1777825) (lf 134148203970623) (lf 1777825) (lf 1777825)) (node (lf 3293443) (lf 14495973412) (lf 3293443) (lf 3293443))) (node (node (lf 1812045835) (lf 119859854393416) (lf 1812045835) (lf 1812045835)) (node (lf 9076653868811560468630) (lf 917582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282196222757368004680) (lf 972880882732335112) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3547567) (lf 8560136020396645777450) (lf 3547567) (lf 3547567))) (node (node (lf 83572884127876) (lf 917520) (lf 83572884127876) (lf 83572884127876)) (node (lf 614467) (lf 1135026961187029064) (lf 614467) (lf 614467)) (node (lf 68727597867093) (lf 909804095509299212) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309941) (lf 118761349333048) (lf 3309941) (lf 3309941))) (node (node (lf 88521223348365) (lf 95667980976156) (lf 88521223348365) (lf 88521223348365)) (node (lf 102158438020456222074355730) (lf 115455096930340) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250203) (lf 1044916484390191124) (lf 16846250203) (lf 16846250203)) (node (lf 107212584845336) (lf 118760544108614) (lf 107212584845336) (lf 107212584845336)))) (node (node (node (lf 1204363) (lf 878304194132918326) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1116988373153153070) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925351) (lf 9002641686692668473352) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 1098986069003108388) (lf 3178773) (lf 3178773))) (node (node (lf 24740152582155) (lf 10939662420) (lf 24740152582155) (lf 24740152582155)) (node (lf 103916399583387) (lf 1116992771199762486) (lf 103916399583387) (lf 103916399583387)) (node (lf 16846250187) (lf 945830694713180168) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 8707809052178392956970) (lf 3162443) (lf 3162443))) (node (node (lf 7896026202252887867526) (lf 7516782608) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630279) (lf 1117010363386036310) (lf 1630279) (lf 1630279)) (node (lf 8121147507) (lf 891789698207891468) (lf 8121147507) (lf 8121147507)) (node (lf 3408255) (lf 972886383780216892) (lf 3408255) (lf 3408255))) (node (node (lf 778255) (lf 864776895999770652) (lf 778255) (lf 778255)) (node (lf 64327672045589) (lf 93464864456746) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067245805) (lf 882786896999645204) (lf 139105067245805) (lf 139105067245805)) (node (lf 878301993364799516) (lf 1098997070428012626) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 4630814725) (lf 107214866546746) (lf 4630814725) (lf 4630814725)) (node (lf 11745419407) (lf 9298276001523035996206) (lf 11745419407) (lf 11745419407)) (node (lf 7315693637) (lf 882780298319003656) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 134148203970596) (lf 3178789) (lf 3178789))) (node (node (lf 18143082815497) (lf 138551552344176) (lf 18143082815497) (lf 18143082815497)) (node (lf 35738221912093) (lf 1116994970223247418) (lf 35738221912093) (lf 35738221912093)) (node (lf 138554371817700) (lf 7748299120674179547148) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359063) (lf 972886383109128242) (lf 3359063) (lf 3359063))) (node (node (lf 7969714099905612644488) (lf 83568521216024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729259970569) (lf 1098953083654496264) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528440295481) (lf 9003056020057410568204) (lf 66528440295481) (lf 66528440295481)) (node (lf 102265520603152) (lf 9003074060844199149628) (lf 102265520603152) (lf 102265520603152))) (node (node (lf 4362346513) (lf 12885426220) (lf 4362346513) (lf 4362346513)) (node (lf 1108004270018969750) (lf 891820484734795844) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 974959) (lf 8707809040083765051412) (lf 974959) (lf 974959)) (lf 107212853608476))) (node (node (node (lf 11208351879) (lf 105558351306816) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376620322978) (lf 12885491776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16040927463) (lf 8560054936911655288840) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 9003074048749571244070) (lf 3506479) (lf 3506479))) (node (node (lf 12013723795) (lf 4832198672) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 1116998268757901376) (lf 516143) (lf 516143)) (node (lf 7986913395) (lf 1098955282677268492) (lf 7986913395) (lf 7986913395)) (node (lf 3309923) (lf 1098981670956531768) (lf 3309923) (lf 3309923))) (node (node (lf 12550627467) (lf 7084387477402337886232) (lf 12550627467) (lf 12550627467)) (node (lf 13624713357) (lf 81370236092436) (lf 13624713357) (lf 13624713357)) (node (lf 1153058410315284696) (lf 765693304271880212) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 136350381572112) (lf 118760409890884) (lf 136350381572112) (lf 136350381572112))) (node (node (lf 10773348923200854310916) (lf 1116998268757737516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 137453652033690) (lf 118760812568650) (lf 137453652033690) (lf 137453652033690)) (node (lf 8658067569) (lf 846770192460890148) (lf 8658067569) (lf 8658067569)) (lf 117658683621420)))) (node (node (node (node (lf 155655) (lf 1335368) (lf 155655) (lf 155655)) (node (lf 32438747504683) (lf 105564793733166) (lf 32438747504683) (lf 32438747504683)) (node (lf 876645) (lf 1099005860212703327) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 134148203675684) (lf 3293449) (lf 3293449))) (node (node (lf 9597722763) (lf 138551552344136) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023577) (lf 14630469716) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925227) (lf 972885280778911752) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 972885283060613162) (lf 3260741) (lf 3260741))) (node (node (lf 3691192343) (lf 102259413696528) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 119852807913550) (lf 1663171) (lf 1663171)) (node (lf 13724918087124272316500) (lf 1062926485121597452) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3449251) (lf 127557845188664) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 105563585773596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 981902380672499858) (lf 129749620613156) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072701) (lf 7305757411287486660628) (lf 2072701) (lf 2072701)) (node (lf 963859940656201752) (lf 1098987168514932806) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 1597587) (lf 107214598111286) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 1135002771931119662) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990891) (lf 6936642379230459625480) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 1062958370958917668) (lf 3375385) (lf 3375385))) (node (node (lf 9887652997285959254020) (lf 981902379597906006) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7010609527555859234970) (lf 102260219117626) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1941613) (lf 1044953869933412360) (lf 1941613) (lf 1941613)) (node (lf 3293515) (lf 1098971775352143914) (lf 3293515) (lf 3293515))) (node (node (lf 31338296188937) (lf 119852807913488) (lf 31338296188937) (lf 31338296188937)) (node (lf 98530627489893313900199942) (lf 630578720997998600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986667575) (lf 909804096717406220) (lf 7986667575) (lf 7986667575)) (node (lf 3539327) (lf 8560199080687033729084) (lf 3539327) (lf 3539327))) (node (node (lf 1319055) (lf 85767544700956) (lf 1319055) (lf 1319055)) (node (lf 12618104422856248672278) (lf 97862910967858) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719037) (lf 7748524305053594992660) (lf 141304224719037) (lf 141304224719037)) (node (lf 878307490923020316) (lf 9003056058540317540434) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 10000375941) (lf 963872585778118714) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 12214501430) (lf 131403384971431) (lf 131403384971431)) (node (lf 6778560549) (lf 118756382900232) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 7231889380094826070054) (lf 3309861) (lf 3309861))) (node (node (lf 1224996691971784716) (lf 10200743952) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 106115557187741) (lf 963875879145504832) (lf 106115557187741) (lf 106115557187741)) (node (lf 7584210991) (lf 8707529812508821061644) (lf 7584210991) (lf 7584210991)) (node (lf 3391835) (lf 1098997068280528946) (lf 3391835) (lf 3391835))) (node (node (lf 972865490711117960) (lf 1134990677302935576) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1663051) (lf 765688908842614796) (lf 1663051) (lf 1663051)) (node (lf 113643749955258445950943288) (lf 846758097832935444) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 10939334672) (lf 891820484533469252) (lf 10939334672) (lf 10939334672))) (node (node (lf 12953329817) (lf 14362001452) (lf 12953329817) (lf 12953329817)) (node (lf 136903762043033) (lf 107758515617860) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105591) (lf 1062968269248233492) (lf 2105591) (lf 2105591)) (lf 1335340))) (node (node (node (lf 13356032135) (lf 963877535526600768) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 119859653066816) (lf 1499191) (lf 1499191)) (node (lf 16040911047) (lf 9002812823478508863496) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 8707664936990316838954) (lf 3424567) (lf 3424567))) (node (node (lf 14161436819) (lf 119852807585808) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 1116998268758130752) (lf 1564847) (lf 1564847)) (node (lf 16577896691) (lf 7231889365801174908940) (lf 16577896691) (lf 16577896691)) (node (lf 3244397) (lf 107758314094648) (lf 3244397) (lf 3244397))) (node (node (lf 1286173) (lf 7896071238244798824472) (lf 1286173) (lf 1286173)) (node (lf 1941645) (lf 909808494965243924) (lf 1941645) (lf 1941645)) (node (lf 2056315) (lf 8707628896098669903892) (lf 2056315) (lf 2056315)) (node (lf 734172511369134104) (lf 1044942872669552708) (lf 734172511369134104) (lf 734172511369134104))) (node (node (lf 10846928735012479320070) (lf 119852807815212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51133398294557) (lf 1062960569982378058) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 118758664650788) (lf 8657969217) (lf 8657969217)) (lf 136350381572140)))) (node (node (node (node (lf 1138821) (lf 1597518) (lf 1138821) (lf 1138821)) (node (lf 129205167055019) (lf 119858445107246) (lf 129205167055019) (lf 129205167055019)) (node (lf 942187) (lf 6272523563778688778248) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 1098981670956531748) (lf 3293453) (lf 3293453))) (node (node (lf 11476787339) (lf 119859854393422) (lf 11476787339) (lf 11476787339)) (node (lf 33539064487979) (lf 138552827412566) (lf 33539064487979) (lf 33539064487979)) (node (lf 8255266859) (lf 9002893888271801679880) (lf 8255266859) (lf 8255266859)) (node (lf 3211591) (lf 9002893906963499352106) (lf 3211591) (lf 3211591))) (node (node (lf 10268893319) (lf 105558753935376) (lf 10268893319) (lf 10268893319)) (node (lf 46734143692805) (lf 117655261069390) (lf 46734143692805) (lf 46734143692805)) (node (lf 139104933028069) (lf 9002857861673805905932) (lf 139104933028069) (lf 139104933028069)) (node (lf 3187075) (lf 134148203970616) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413179532) (lf 117658213859356) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 51132995625029) (lf 945847187588923430) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329366077) (lf 846758099980615700) (lf 68727329366077) (lf 68727329366077)) (node (lf 107212585173016) (lf 1044953874362597450) (lf 107212585173016) (lf 107212585173016)))) (node (node (node (lf 1409359877) (lf 963877534855512118) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723149) (lf 1135002771931168814) (lf 59927477723149) (lf 59927477723149)) (node (lf 1990819) (lf 7748299118475156291592) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 1044950569250865188) (lf 3473693) (lf 3473693))) (node (node (lf 1171471) (lf 1135024766928781398) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 102260219166778) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68727060930605) (lf 8707908112678497615880) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457359) (lf 846774590507515954) (lf 3457359) (lf 3457359))) (node (node (lf 84122774184073) (lf 7084252369413516525592) (lf 84122774184073) (lf 84122774184073)) (node (lf 126458200121538) (lf 882780300131205128) (lf 126458200121538) (lf 126458200121538)) (node (lf 16712130743) (lf 9002956940865608237068) (lf 16712130743) (lf 16712130743)) (node (lf 107212852920336) (lf 9002956967253887303740) (lf 107212852920336) (lf 107212852920336))) (node (node (lf 1237135) (lf 85769423847452) (lf 1237135) (lf 1237135)) (node (lf 119311441748119) (lf 107758515421240) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513900345131196) (lf 8707754996888236507156) (lf 9445872513900345131196) (lf 9445872513900345131196)) (node (lf 107212853329948) (lf 1099008065946943596) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 1105927) (lf 1116994973108994106) (lf 1105927) (lf 1105927)) (node (lf 1573038) (lf 138550679928886) (lf 1573038) (lf 1573038)) (node (lf 16443613413) (lf 1098953083654012936) (lf 16443613413) (lf 16443613413)) (node (lf 3260711) (lf 118758396330022) (lf 3260711) (lf 3260711))) (node (node (lf 3422724115) (lf 864776894657298448) (lf 3422724115) (lf 3422724115)) (node (lf 105565801365660) (lf 1135012667535720512) (lf 105565801365660) (lf 105565801365660)) (node (lf 131407344877742) (lf 846753699786424332) (lf 131407344877742) (lf 131407344877742)) (node (lf 3277149) (lf 882808885621522488) (lf 3277149) (lf 3277149))) (node (node (lf 6107127827) (lf 105563317338136) (lf 6107127827) (lf 6107127827)) (node (lf 12175328519691862294538) (lf 891789698409218060) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905775554777) (lf 81370034765844) (lf 136905775554777) (lf 136905775554777)) (node (lf 10939432976) (lf 7748542345840383574084) (lf 10939432976) (lf 10939432976))) (node (node (lf 319523) (lf 16912449580) (lf 319523) (lf 319523)) (node (lf 51133398278219) (lf 909835982755938374) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 1098959680724238356) (lf 2056431) (lf 2056431)) (lf 102265520603180))) (node (node (node (lf 13745036271621) (lf 1116998271643877440) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617327796375) (lf 639048) (lf 100617327796375) (lf 100617327796375)) (node (lf 15503777959) (lf 945830694041878536) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 891806189405798442) (lf 3473723) (lf 3473723))) (node (node (lf 10182728842672787832836) (lf 95662343831568) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 96718788228421268288241696) (lf 7516831816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577880275) (lf 8560054939110678544396) (lf 16577880275) (lf 16577880275)) (node (lf 3375473) (lf 945864778902454328) (lf 3375473) (lf 3375473))) (node (node (lf 51131384569877) (lf 83568521445400) (lf 51131384569877) (lf 51131384569877)) (node (lf 12322920488879339945998) (lf 1044916484390510612) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389615675) (lf 9002812830075578630164) (lf 8389615675) (lf 8389615675)) (node (lf 878297595049787416) (lf 9003056050843736145988) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 11745419399) (lf 5637783596) (lf 11745419399) (lf 11745419399)) (node (lf 1567303803656110108) (lf 1062964968028889170) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2105593) (lf 1098971775351734308) (lf 2105593) (lf 2105593)) (lf 13087653934)))) (node (node (node (node (lf 1138823) (lf 1335408) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 837765193034842158) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1925349) (lf 972854494452875272) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 118760409694244) (lf 3440913) (lf 3440913))) (node (node (lf 13624500363) (lf 136352529055822) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 138555109113976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906726091) (lf 891787499184635912) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 9002902914162754109482) (lf 3342663) (lf 3342663))) (node (node (lf 14429642899) (lf 5235081232) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115941660810297348) (lf 1117010363385823316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355885498596) (lf 8560172032700990390284) (lf 136355885498596) (lf 136355885498596)) (node (lf 3416479) (lf 972885284268572732) (lf 3416479) (lf 3416479))) (node (node (lf 778273) (lf 138548935098396) (lf 778273) (lf 778273)) (node (lf 46734814781461) (lf 1098969576328912934) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658288700) (lf 7305793440084505690132) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 89620667007004) (lf 9003074068540780544074) (lf 89620667007004) (lf 89620667007004)))) (node (node (node (lf 2483134469) (lf 1116999922186387510) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 981880383795314734) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852597349) (lf 8707529810309797806088) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 129756868476964) (lf 3440927) (lf 3440927))) (node (node (lf 11745222795) (lf 1135026965952036954) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 963872582355566650) (lf 68723839311931) (lf 68723839311931)) (node (lf 13429788191944845590572) (lf 666609714423037964) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195219) (lf 8560136024794692288562) (lf 3195219) (lf 3195219))) (node (node (lf 119307817394325) (lf 837753097467297816) (lf 119307817394325) (lf 119307817394325)) (node (lf 1035945575395639430) (lf 118756383383560) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781943) (lf 1044912086343974924) (lf 16577781943) (lf 16577781943)) (node (lf 1335312) (lf 1062952873400959036) (lf 1335312) (lf 1335312))) (node (node (lf 2214830097) (lf 95662343831596) (lf 2214830097) (lf 2214830097)) (node (lf 118211661586583) (lf 909830485197799484) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609204256956) (lf 9002920916466635718676) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 963877533110681628))) (node (node (node (lf 9597689991) (lf 105564055601216) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357025861650) (lf 12482936890) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892455) (lf 765686707202113544) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 972885282792177702) (lf 3309867) (lf 3309867))) (node (node (lf 10134659219) (lf 95660598984720) (lf 10134659219) (lf 10134659219)) (node (lf 138551351550108) (lf 1116998268757852224) (lf 138551351550108) (lf 138551351550108)) (node (lf 1657395039200723052) (lf 118756651335692) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3514795) (lf 118759872757816) (lf 3514795) (lf 3514795))) (node (node (lf 12550643867) (lf 117657945423896) (lf 12550643867) (lf 12550643867)) (node (lf 1053962173196812426) (lf 76972190040076) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905641238745) (lf 7231871355800711905300) (lf 136905641238745) (lf 136905641238745)) (node (lf 119857706909712) (lf 945863680062013508) (lf 119857706909712) (lf 119857706909712))) (node (node (lf 1400995) (lf 105558351282220) (lf 1400995) (lf 1400995)) (node (lf 138003407855771) (lf 1044943972181205062) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958079) (lf 91263223513124) (lf 1958079) (lf 1958079)) (lf 13086818348))) (node (node (node (lf 10268778631) (lf 13086867528) (lf 10268778631) (lf 10268778631)) (node (lf 855784546461073558) (lf 16643981384) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 62129454243913) (lf 1062924286098341896) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440961) (lf 93464662835242) (lf 3440961) (lf 3440961))) (node (node (lf 86321931657349) (lf 589840) (lf 86321931657349) (lf 86321931657349)) (node (lf 17248559293) (lf 7516880968) (lf 17248559293) (lf 17248559293)) (node (lf 16309182643) (lf 9002812825677532119052) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 1062958370958917688) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280076) (lf 1116976278525345816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102158438020456222141603906) (lf 93464864047140) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599003) (lf 909808493555810324) (lf 16980599003) (lf 16980599003)) (node (lf 878304192119652376) (lf 972892981521170502) (lf 878304192119652376) (lf 878304192119652376))) (node (node (lf 15503515783) (lf 119852807913516) (lf 15503515783) (lf 15503515783)) (node (lf 778331) (lf 129756868477023) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 107756703383588) (lf 3187075) (lf 3187075)) (lf 107214061338670))))) (node (node (node (node (node (lf 155653) (lf 12885450816) (lf 155653) (lf 155653)) (node (lf 1908873) (lf 136347495825452) (lf 1908873) (lf 1908873)) (node (lf 2105505) (lf 134148203995228) (lf 2105505) (lf 2105505)) (node (lf 3318163) (lf 6174474276) (lf 3318163) (lf 3318163))) (node (node (lf 2885787659) (lf 10939662408) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558553) (lf 16643981390) (lf 35737953558553) (lf 35737953558553)) (node (lf 16712016103) (lf 8560136001704948105224) (lf 16712016103) (lf 16712016103)) (node (lf 3178821) (lf 8707709972986590625834) (lf 3178821) (lf 3178821))) (node (node (lf 85771907383428) (lf 16643981328) (lf 85771907383428) (lf 85771907383428)) (node (lf 680003) (lf 136347495825480) (lf 680003) (lf 680003)) (node (lf 112434676557187077582389332) (lf 945832893065134092) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3342709) (lf 115454895603768) (lf 3342709) (lf 3342709))) (node (node (lf 103914654638229) (lf 783712101901647900) (lf 103914654638229) (lf 103914654638229)) (node (lf 133605092909203) (lf 14496292900) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250171) (lf 1062930883168108564) (lf 16846250171) (lf 16846250171)) (node (lf 89620398850072) (lf 1044953874094161990) (lf 89620398850072) (lf 89620398850072)))) (node (node (node (lf 1335435) (lf 864791194952532022) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 1135002771931070510) (lf 59926403964965) (lf 59926403964965)) (node (lf 1990887) (lf 666607514057605128) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 118760543928356) (lf 3277077) (lf 3277077))) (node (node (lf 15944059559941) (lf 13087146068) (lf 15944059559941) (lf 15944059559941)) (node (lf 138001394393259) (lf 963870383332311094) (lf 138001394393259) (lf 138001394393259)) (node (lf 16846250155) (lf 8560235080896750436360) (lf 16846250155) (lf 16846250155)) (node (lf 3195211) (lf 9002956957358282653738) (lf 3195211) (lf 3195211))) (node (node (lf 1253401) (lf 138546787188752) (lf 1253401) (lf 1253401)) (node (lf 47834058006599) (lf 9298276023513268551766) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147479) (lf 8560181039900245147660) (lf 8121147479) (lf 8121147479)) (node (lf 3441023) (lf 8560181066288524214332) (lf 3441023) (lf 3441023))) (node (node (lf 86441664369572614215221262) (lf 7896071240443822080028) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327135043605) (lf 1098971775352168490) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067245757) (lf 8560172037099036901396) (lf 139105067245757) (lf 139105067245757)) (node (lf 837759151358033948) (lf 1044950569250947154) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 9463472261) (lf 102265520767034) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 105565330604086) (lf 16040452263) (lf 16040452263)) (node (lf 7315693605) (lf 891787497707962376) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 1062977062656868388) (lf 3195173) (lf 3195173))) (node (node (lf 10035172900632860393480) (lf 1135043458626453624) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311917) (lf 9298276008120105762874) (lf 68723839311917) (lf 68723839311917)) (node (lf 1957999) (lf 972858892767887372) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 9002902918560800620594) (lf 3424599) (lf 3424599))) (node (node (lf 972865490711134356) (lf 963853888912719896) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1477237857281687620) (lf 666609717040283660) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 66528306077753) (lf 9003074034455920082956) (lf 66528306077753) (lf 66528306077753)) (node (lf 107214866432016) (lf 7453376426261984362564) (lf 107214866432016) (lf 107214866432016))) (node (node (lf 10805813401) (lf 589868) (lf 10805813401) (lf 10805813401)) (node (lf 1108003719927611542) (lf 909834883244310596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 909407) (lf 9002956945263654748180) (lf 909407) (lf 909407)) (lf 1116999920441557020))) (node (node (node (lf 13355835527) (lf 107215269249088) (lf 13355835527) (lf 13355835527)) (node (lf 1089971177395601554) (lf 12885540928) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16577798375) (lf 8707628889501600137224) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 801734195918815274) (lf 3522863) (lf 3522863))) (node (node (lf 14161207443) (lf 5234851856) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 1135012667535818816) (lf 1581247) (lf 1581247)) (node (lf 7852679251) (lf 7231871351402665394188) (lf 7852679251) (lf 7852679251)) (node (lf 3178857) (lf 891820483057057848) (lf 3178857) (lf 3178857))) (node (node (lf 14698111115) (lf 837753098406936600) (lf 14698111115) (lf 14698111115)) (node (lf 15906463885) (lf 747678908379611156) (lf 15906463885) (lf 15906463885)) (node (lf 1121531563521933528) (lf 972870987932844052) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 136352529055760) (lf 1044953873959944260) (lf 136352529055760) (lf 136352529055760))) (node (node (lf 1315106069256880132) (lf 5235081260) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 137453651968154) (lf 111063492952138) (lf 137453651968154) (lf 137453651968154)) (node (lf 8658067521) (lf 882798990016725028) (lf 8658067521) (lf 8658067521)) (lf 117660831105068)))) (node (node (node (node (lf 155659) (lf 589891) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 11677532206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 942181) (lf 1099008059235991647) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 103360267517988) (lf 3326217) (lf 3326217))) (node (node (lf 10403029131) (lf 13086916686) (lf 10403029131) (lf 10403029131)) (node (lf 1405189058732695606) (lf 917588) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 7315742795) (lf 882780299929878536) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 882798991627550762) (lf 3293509) (lf 3293509))) (node (node (lf 5838675991) (lf 102260219002896) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 7516880974) (lf 1728707) (lf 1728707)) (node (lf 13724936101522781798484) (lf 1098955282677432332) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3473785) (lf 129756868476984) (lf 3473785) (lf 3473785))) (node (node (lf 846764701413228692) (lf 10469572636) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1089988771729391762) (lf 134148203995172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727732019293) (lf 7453331363877431509012) (lf 68727732019293) (lf 68727732019293)) (node (lf 963877532842246168) (lf 8707908146763358076998) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 7158066364012550996100) (lf 100066497511478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 963865983540953134) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925315) (lf 7231790284410349322248) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 1098987168514752548) (lf 3424537) (lf 3424537))) (node (node (lf 10537246859) (lf 117658683834454) (lf 10537246859) (lf 10537246859)) (node (lf 9224227824150620029098) (lf 981886979388538938) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68727060930667) (lf 1062968268442927112) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342667) (lf 8707908131370195288106) (lf 3342667) (lf 3342667))) (node (node (lf 10330320810210796666888) (lf 136347495596048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 98531217785703672605851654) (lf 666607518017028104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130803) (lf 9002920912068589207564) (lf 16712130803) (lf 16712130803)) (node (lf 89620398407696) (lf 9002920938456868274236) (lf 89620398407696) (lf 89620398407696))) (node (node (lf 1269911) (lf 981870486714122268) (lf 1269911) (lf 1269911)) (node (lf 12618104422856248573974) (lf 1098976173398417458) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224653501) (lf 972886381095862292) (lf 141304224653501) (lf 141304224653501)) (node (lf 89620667236380) (lf 9003074072938827055186) (lf 89620667236380) (lf 89620667236380)))) (node (node (node (lf 13221601413) (lf 963877535123947578) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 117659958689846) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906709733) (lf 74772964999176) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 7305676356389798494246) (lf 3326245) (lf 3326245))) (node (node (lf 1224996691971784712) (lf 864774695634010128) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 139101174472891) (lf 981890277923422272) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449731119) (lf 9002677717688710758412) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 1098976173398655026) (lf 3490139) (lf 3490139))) (node (node (lf 1269787) (lf 95667712540696) (lf 1269787) (lf 1269787)) (node (lf 12175328519692063694914) (lf 801717705861644300) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13872528070710259515448) (lf 882786895388770324) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 13086818320) (lf 8560181070686570725444) (lf 13086818320) (lf 13086818320))) (node (node (lf 1319065) (lf 14630469676) (lf 1319065) (lf 1319065)) (node (lf 16711884953) (lf 1044942872669577284) (lf 16711884953) (lf 16711884953)) (node (lf 2105583) (lf 1098997066267262996) (lf 2105583) (lf 2105583)) (lf 1597484))) (node (node (node (lf 7305658333200028598407) (lf 981890282822516800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 12885819456) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040911015) (lf 846751500763332616) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 9002812842170206535722) (lf 3211577) (lf 3211577))) (node (node (lf 7748434236364146507923) (lf 7516553232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 9298276011418640646208) (lf 1581121) (lf 1581121)) (node (lf 16846332147) (lf 7305676342096147333132) (lf 16846332147) (lf 16846332147)) (node (lf 3260781) (lf 1044942872669356088) (lf 3260781) (lf 3260781))) (node (node (lf 51129237069845) (lf 864774698855563288) (lf 51129237069845) (lf 51129237069845)) (node (lf 15906414733) (lf 945837291984273428) (lf 15906414733) (lf 15906414733)) (node (lf 8389615731) (lf 9002776801278559600660) (lf 8389615731) (lf 8389615731)) (node (lf 878287699444989976) (lf 1062957271447470148) (lf 878287699444989976) (lf 878287699444989976))) (node (node (lf 10847144907794593103878) (lf 7516782636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 68725718605853) (lf 1098989367538212938) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050873) (lf 93464662720548) (lf 17249050873) (lf 17249050873)) (lf 136352529055788)))) (node (node (node (node (lf 1204357) (lf 1597524) (lf 1204357) (lf 1204357)) (node (lf 129204361715851) (lf 11677859886) (lf 129204361715851) (lf 129204361715851)) (node (lf 942115) (lf 630578718380752904) (lf 942115) (lf 942115)) (node (lf 3326221) (lf 891820483057057828) (lf 3326221) (lf 3326221))) (node (node (lf 13624270987) (lf 10939662414) (lf 13624270987) (lf 13624270987)) (node (lf 33539064422427) (lf 14630649946) (lf 33539064422427) (lf 33539064422427)) (node (lf 7181262891) (lf 7453376393276635529224) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 7748524317148222898218) (lf 3227975) (lf 3227975))) (node (node (lf 12282175639) (lf 963875879145439248) (lf 12282175639) (lf 12282175639)) (node (lf 11953940565910847266882) (lf 119854284357710) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1135043461982863588) (lf 7305793435686459179020) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3219847) (lf 1099008059235991608) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 119857237147676) (lf 270363) (lf 270363)) (node (lf 64327672045651) (lf 118758396649510) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329235005) (lf 8560136008302017871892) (lf 68727329235005) (lf 68727329235005)) (node (lf 1116999920173121560) (lf 1062960569982353482) (lf 1116999920173121560) (lf 1116999920173121560)))) (node (node (node (lf 2483101701) (lf 981891933365026870) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 8043744282121173909550) (lf 1433647) (lf 1433647)) (node (lf 8929278100447367282850) (lf 972858892499451912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 1062964968028782628) (lf 3490077) (lf 3490077))) (node (node (lf 3154255887) (lf 119857707090010) (lf 3154255887) (lf 3154255887)) (node (lf 1548349) (lf 981886979388588090) (lf 1548349) (lf 1548349)) (node (lf 13429788193594314408036) (lf 9003074032256896827400) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 118759201636402) (lf 3490127) (lf 3490127))) (node (node (lf 119307280507029) (lf 702645109585575960) (lf 119307280507029) (lf 119307280507029)) (node (lf 117661100425350) (lf 891787499385962504) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577880279) (lf 1044953870201847820) (lf 16577880279) (lf 16577880279)) (node (lf 10939105296) (lf 1044953873423073340) (lf 10939105296) (lf 10939105296))) (node (node (lf 855771900466610318) (lf 1134992876326518812) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 135804250415303) (lf 14497079352) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606975676) (lf 9002902902068126203924) (lf 1153060609606975676) (lf 1153060609606975676)) (node (lf 89620667334684) (lf 1099005860212703324) (lf 89620667334684) (lf 89620667334684)))) (node (node (node (lf 2617319431) (lf 1116999922454822970) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 105565599039546) (lf 1466419) (lf 1466419)) (node (lf 15906676933) (lf 6272640657369000624136) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 846767995585265702) (lf 3309863) (lf 3309863))) (node (node (lf 5570207763) (lf 85766739034128) (lf 5570207763) (lf 5570207763)) (node (lf 138551351550138) (lf 105558754050112) (lf 138551351550138) (lf 138551351550138)) (node (lf 70926084186217) (lf 882782497342259212) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293533) (lf 891816085010481208) (lf 3293533) (lf 3293533))) (node (node (lf 6107389979) (lf 10201137176) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233317385788735498) (lf 909804096918732812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905775456473) (lf 1044916484390027284) (lf 136905775456473) (lf 136905775456473)) (node (lf 13086916624) (lf 972888583340376132) (lf 13086916624) (lf 13086916624))) (node (node (lf 352291) (lf 1116992771199516716) (lf 352291) (lf 352291)) (node (lf 104576584825608357357961242) (lf 945864779774967878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 8707908119275567382548) (lf 2056383) (lf 2056383)) (lf 105564055535660))) (node (node (node (lf 40133852274697) (lf 1116999922857476160) (lf 40133852274697) (lf 40133852274697)) (node (lf 135801968418983) (lf 688200) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076870068535266164902) (lf 118756383064072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 909820588183715882) (lf 3350935) (lf 3350935))) (node (node (lf 10182981044251920580612) (lf 12214255632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11806492703664705601568) (lf 138546787237960) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577880243) (lf 8707628891700623392780) (lf 16577880243) (lf 16577880243)) (node (lf 3408241) (lf 118760543928376) (lf 3408241) (lf 3408241))) (node (node (lf 51131384569869) (lf 83570400493592) (lf 51131384569869) (lf 51131384569869)) (node (lf 12322920488879339913230) (lf 1062930883168428052) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255135803) (lf 846758097833099284) (lf 8255135803) (lf 8255135803)) (node (lf 13087473688) (lf 9003074065242245660740) (lf 13087473688) (lf 13087473688))) (node (node (lf 15503581351) (lf 7516831788) (lf 15503581351) (lf 15503581351)) (node (lf 1567320846287716380) (lf 1098993765584724050) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249018049) (lf 97860293378084) (lf 17249018049) (lf 17249018049)) (lf 878301994572759086)))) (node (node (node (node (lf 1204359) (lf 1597552) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 95663149350958) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1990885) (lf 630578720796672008) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 107758314094628) (lf 3457297) (lf 3457297))) (node (node (lf 7453250302387237781643) (lf 138551552344142) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648939) (lf 837769593765707830) (lf 103916399648939) (lf 103916399648939)) (node (lf 15906726059) (lf 8707754990291166740488) (lf 15906726059) (lf 15906726059)) (node (lf 3375433) (lf 909820589391822890) (lf 3375433) (lf 3375433))) (node (node (lf 12282159239) (lf 5637734416) (lf 12282159239) (lf 12282159239)) (node (lf 11953940565910645915652) (lf 119854284357716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554908754148) (lf 8707745985290935238668) (lf 138554908754148) (lf 138554908754148)) (node (lf 3539325) (lf 882808887232200764) (lf 3539325) (lf 3539325))) (node (node (lf 221207) (lf 837755297430192156) (lf 221207) (lf 221207)) (node (lf 64327135158293) (lf 93462716678186) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672121417788) (lf 7453367392674450538516) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 107212853051420) (lf 118761349414994) (lf 107212853051420) (lf 107212853051420)))) (node (node (node (lf 4630618117) (lf 1135014320695902262) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 9150566940944269787182) (lf 11745452199) (lf 11745452199)) (node (lf 7047258181) (lf 9002677715489687502856) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 134154915053604) (lf 3473695) (lf 3473695))) (node (node (lf 11745222791) (lf 136350381572208) (lf 11745222791) (lf 11745222791)) (node (lf 33539064438813) (lf 9298122885732774887482) (lf 33539064438813) (lf 33539064438813)) (node (lf 13429788193594314358828) (lf 6936642381429482881036) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227987) (lf 9002857882564526833714) (lf 3227987) (lf 3227987))) (node (node (lf 119307280490633) (lf 864774695634173976) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729259987013) (lf 74773166784520) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577650871) (lf 1062926485121892364) (lf 16577650871) (lf 16577650871)) (node (lf 1597456) (lf 1098981670956793916) (lf 1597456) (lf 1597456))) (node (node (lf 4362346525) (lf 963865983540641836) (lf 4362346525) (lf 4362346525)) (node (lf 1108004270019068102) (lf 103360469106748) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056891) (lf 972892978165727252) (lf 1056891) (lf 1056891)) (lf 981874339434151964))) (node (node (node (lf 10134560903) (lf 107215269199936) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 119859250413626) (lf 102816619585683) (lf 102816619585683)) (node (lf 7047274567) (lf 7231889363602151653384) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 972886382303821862) (lf 3359023) (lf 3359023))) (node (node (lf 10403094675) (lf 360464) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 963875879145603136) (lf 532543) (lf 532543)) (node (lf 1657395039200723048) (lf 76971988254732) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162467) (lf 103360267518008) (lf 3162467) (lf 3162467))) (node (node (lf 14698127515) (lf 10201464856) (lf 14698127515) (lf 14698127515)) (node (lf 1663173) (lf 1044912086343999500) (lf 1663173) (lf 1663173)) (node (lf 141303956185305) (lf 972868788909555732) (lf 141303956185305) (lf 141303956185305)) (node (lf 119859854393360) (lf 8560235113882099269700) (lf 119859854393360) (lf 119859854393360))) (node (node (lf 1466531) (lf 105558753935404) (lf 1466531) (lf 1466531)) (node (lf 138003407790235) (lf 1062958370959122502) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058960071049406) (lf 882796790993436708) (lf 1153058960071049406) (lf 1153058960071049406)) (lf 10939383852))) (node (node (node (lf 10268778629) (lf 10939433032) (lf 10268778629) (lf 10268778629)) (node (lf 1107989974220161190) (lf 16912449608) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66528037642341) (lf 1098953083654176776) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473729) (lf 1044928579018096682) (lf 3473729) (lf 3473729))) (node (node (lf 702645114753925252) (lf 638992) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1153027620231151776) (lf 136347495596104) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9224480056519836713138) (lf 846753699786588172) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506545) (lf 1098987168514752568) (lf 3506545) (lf 3506545))) (node (node (lf 86322065875085) (lf 10469343260) (lf 86322065875085) (lf 86322065875085)) (node (lf 102157552558725185994768402) (lf 107758515421220) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980598971) (lf 945837291111645204) (lf 16980598971) (lf 16980598971)) (node (lf 864780748853870616) (lf 945864779573641286) (lf 864780748853870616) (lf 864780748853870616))) (node (node (lf 8486322024707295297670) (lf 7516880940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 778327) (lf 134154915053663) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 108856349229092) (lf 3219847) (lf 3219847)) (lf 13087719478))))) (node (node (node (node (node (lf 286725) (lf 13087801408) (lf 286725) (lf 286725)) (node (lf 15570616456) (lf 1135043453861691436) (lf 15570616456) (lf 15570616456)) (node (lf 17181638816) (lf 1062977062656868447) (lf 17181638816) (lf 17181638816)) (node (lf 3178761) (lf 127550328602660) (lf 3178761) (lf 3178761))) (node (node (lf 5033271307) (lf 13087146056) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023607) (lf 16912449614) (lf 66524816023607) (lf 66524816023607)) (node (lf 16712016101) (lf 9002857859474782650376) (lf 16712016101) (lf 16712016101)) (node (lf 3195205) (lf 7305793452179133595690) (lf 3195205) (lf 3195205))) (node (node (lf 85772108734596) (lf 16912449552) (lf 85772108734596) (lf 85772108734596)) (node (lf 1614019) (lf 138546787516488) (lf 1614019) (lf 1614019)) (node (lf 13724936103172250681444) (lf 118756651499532) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3252619) (lf 1098993765584617528) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638221) (lf 100066027552796) (lf 103914654638221) (lf 103914654638221)) (node (lf 133605361344659) (lf 6376095780) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846119099) (lf 1098959680723943444) (lf 16846119099) (lf 16846119099)) (node (lf 107212584894488) (lf 1062968272603676742) (lf 107212584894488) (lf 107212584894488)))) (node (node (node (lf 1597579) (lf 878307492667850806) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 95663149400110) (lf 33538124898317) (lf 33538124898317)) (node (lf 1892547) (lf 6272559592575707807752) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 108857825738788) (lf 3293461) (lf 3293461))) (node (node (lf 24740957921293) (lf 136352529055828) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816351084699) (lf 864793387868880954) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772246187) (lf 9002956938666584981512) (lf 15772246187) (lf 15772246187)) (node (lf 3244363) (lf 1062968270724628522) (lf 3244363) (lf 3244363))) (node (node (lf 31337759301641) (lf 5637783568) (lf 31337759301641) (lf 31337759301641)) (node (lf 47833655336967) (lf 9298276025712291807322) (lf 47833655336967) (lf 47833655336967)) (node (lf 8121147447) (lf 8707754992490189996044) (lf 8121147447) (lf 8121147447)) (node (lf 3473791) (lf 9002902924058358759484) (lf 3473791) (lf 3473791))) (node (node (lf 1319067) (lf 9150449837458353291292) (lf 1319067) (lf 1319067)) (node (lf 1761367) (lf 882803389875388466) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 8707745989688981749780) (lf 139105067180221) (lf 139105067180221)) (node (lf 878304192388087836) (lf 1062964968028864594) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 10000343173) (lf 107214866595898) (lf 10000343173) (lf 10000343173)) (node (lf 16040452239) (lf 12214403126) (lf 16040452239) (lf 16040452239)) (node (lf 7852564549) (lf 909801896485879816) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 1099005860212703268) (lf 3227941) (lf 3227941))) (node (node (lf 10035172900632860393480) (lf 702645106632753168) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311901) (lf 105558351347776) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584211051) (lf 666609716838957068) (lf 7584211051) (lf 7584211051)) (node (lf 3473751) (lf 9002920932959310135346) (lf 3473751) (lf 3473751))) (node (node (lf 972861642219094152) (lf 981868287690637336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1477237857281687560) (lf 76972189581324) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 70926621024313) (lf 765693303332306964) (lf 70926621024313) (lf 70926621024313)) (node (lf 105564055535632) (lf 7748524331441874059332) (lf 105564055535632) (lf 105564055535632))) (node (node (lf 12953329821) (lf 639020) (lf 12953329821) (lf 12953329821)) (node (lf 16711885015) (lf 945863680263340100) (lf 16711885015) (lf 16711885015)) (node (lf 115457138689183988937637950) (lf 118757188665364) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1134996726765027356))) (node (node (node (lf 11208417415) (lf 105564055699520) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376418857106) (lf 12885590080) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15638257863) (lf 9002776794681489833992) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 7231925411090868355114) (lf 3162419) (lf 3162419))) (node (node (lf 12013756563) (lf 5637505040) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 963875880890449984) (lf 1564859) (lf 1564859)) (node (lf 7852679219) (lf 765688906225369100) (lf 7852679219) (lf 7852679219)) (node (lf 3211625) (lf 945863679390810168) (lf 3211625) (lf 3211625))) (node (node (lf 14698373275) (lf 9297996766251510611992) (lf 14698373275) (lf 14698373275)) (node (lf 1941701) (lf 882786897200971796) (lf 1941701) (lf 1941701)) (node (lf 1153058410315186392) (lf 765693306687799316) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 138549404860432) (lf 1062968272469459012) (lf 138549404860432) (lf 138549404860432))) (node (node (lf 10773348923200854310916) (lf 5637734444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1126020317460381850) (lf 111057050501194) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658034801) (lf 891806189405683748) (lf 8658034801) (lf 8658034801)) (lf 10939662380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 11677581358) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 876647) (lf 5460866824533992112136) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 1044938474622779428) (lf 3178765) (lf 3178765))) (node (node (lf 11476770955) (lf 117658683621454) (lf 11476770955) (lf 11476770955)) (node (lf 1405189058732695576) (lf 16912449620) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7315742763) (lf 8560172030501967134728) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 8560172049193664806954) (lf 3342661) (lf 3342661))) (node (node (lf 5838921751) (lf 105557948629008) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 136347495596110) (lf 1613893) (lf 1613893)) (node (lf 13724936103172250566740) (lf 8560136003903971360780) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3506553) (lf 134154915053624) (lf 3506553) (lf 3506553))) (node (node (lf 846764701413228684) (lf 10469621788) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1089990970752647314) (lf 882796792805621798) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732019261) (lf 7748479269057321205780) (lf 68727732019261) (lf 68727732019261)) (node (lf 981891931351760920) (lf 9003074066341757288518) (lf 981891931351760920) (lf 981891931351760920)))) (node (node (node (lf 1089541) (lf 107214598160438) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 95665028497454) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925283) (lf 7305577260705321746440) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 111056849027108) (lf 3490073) (lf 3490073))) (node (node (lf 10537246853) (lf 117660831318102) (lf 10537246853) (lf 10537246853)) (node (lf 9224227824150620029082) (lf 102262098165818) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68727060930661) (lf 1044909887320719368) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359055) (lf 9003056036550084984874) (lf 3359055) (lf 3359055))) (node (node (lf 10330428900450345598996) (lf 138546787287056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 98531217821732469624815622) (lf 74773166325768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712130791) (lf 945832893736435724) (lf 16712130791) (lf 16712130791)) (node (lf 107212584452112) (lf 945859282015502396) (lf 107212584452112) (lf 107212584452112))) (node (node (lf 1269903) (lf 85769423749148) (lf 1269903) (lf 1269903)) (node (lf 119311441748167) (lf 1098983324385181746) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664527037) (lf 891794096254402580) (lf 139104664527037) (lf 139104664527037)) (node (lf 107212853280796) (lf 127557845188700) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 13221666949) (lf 102265521045562) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 12214730806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443580645) (lf 1044909887320260616) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 8707628905994274553894) (lf 3162407) (lf 3162407))) (node (node (lf 1224996691971768328) (lf 83568521052176) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 139100906021021) (lf 105560633049152) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040943791) (lf 765688905285795852) (lf 16040943791) (lf 16040943791)) (node (lf 3178845) (lf 9003056040948131495986) (lf 3178845) (lf 3178845))) (node (node (lf 3959660571) (lf 100065759117336) (lf 3959660571) (lf 3959660571)) (node (lf 12175256455500754599946) (lf 846753702135431180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13872528070710259417144) (lf 945837291111481364) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 10939383824) (lf 8707755023276515573828) (lf 10939383824) (lf 10939383824))) (node (node (lf 1581217) (lf 917548) (lf 1581217) (lf 1581217)) (node (lf 136354006220952) (lf 1062957271447494724) (lf 136354006220952) (lf 136354006220952)) (node (lf 2105535) (lf 1044916484390486036) (lf 2105535) (lf 2105535)) (lf 100066497314860))) (node (node (node (lf 1122313) (lf 105564055928896) (lf 1122313) (lf 1122313)) (node (lf 65424633258007) (lf 136352327729216) (lf 65424633258007) (lf 65424633258007)) (node (lf 16577781959) (lf 882780298319167496) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 846770192461004842) (lf 3359035) (lf 3359035))) (node (node (lf 1220629) (lf 136347495268368) (lf 1220629) (lf 1220629)) (node (lf 11806208975238779568160) (lf 5637783624) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443662547) (lf 972870987395973132) (lf 16443662547) (lf 16443662547)) (node (lf 3309933) (lf 1062957271447273528) (lf 3309933) (lf 3309933))) (node (node (lf 33537050976269) (lf 9150449835259330035736) (lf 33537050976269) (lf 33537050976269)) (node (lf 129755929673868) (lf 118757188689940) (lf 129755929673868) (lf 129755929673868)) (node (lf 8389615723) (lf 801722101290909716) (lf 8389615723) (lf 8389615723)) (node (lf 89620398571544) (lf 1098986069003305028) (lf 89620398571544) (lf 89620398571544))) (node (node (lf 10847144912192639614982) (lf 136347495497772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 68725718556701) (lf 115455097012306) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105597) (lf 1044928579017981988) (lf 2105597) (lf 2105597)) (lf 138549404860460)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 136351119769646) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 106994141370981130044981282) (lf 7231754255613330292744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 909834881834975268) (lf 3375377) (lf 3375377))) (node (node (lf 11476885643) (lf 13087146062) (lf 11476885643) (lf 11476885643)) (node (lf 67624059232299) (lf 16643981424) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040960235) (lf 7748524298456525225992) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 8560181056392919564330) (lf 3260743) (lf 3260743))) (node (node (lf 14429659287) (lf 105560632983568) (lf 14429659287) (lf 14429659287)) (node (lf 11953868501719538221060) (lf 136347495825486) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1135043461982863588) (lf 972885281047347212) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3375485) (lf 7305793462074738245692) (lf 3375485) (lf 3375485))) (node (node (lf 270359) (lf 10469900316) (lf 270359) (lf 270359)) (node (lf 51132995624981) (lf 1044926379995160614) (lf 51132995624981) (lf 51132995624981)) (node (lf 68726792364093) (lf 8707709960891962720276) (lf 68726792364093) (lf 68726792364093)) (node (lf 1134996726496591896) (lf 1098989367538188362) (lf 1134996726496591896) (lf 1134996726496591896)))) (node (node (node (lf 4630585349) (lf 100066497790006) (lf 4630585349) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 963865985285799982) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1876069) (lf 666607517815701512) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1098993765584617508) (lf 3522845) (lf 3522845))) (node (node (lf 5301739535) (lf 119859854573658) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026797) (lf 1116994970222968890) (lf 35738222026797) (lf 35738222026797)) (node (lf 13429734148749317144620) (lf 666609713080860684) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3539279) (lf 1098976173398360114) (lf 3539279) (lf 3539279))) (node (node (lf 119307280507017) (lf 702645109988229144) (lf 119307280507017) (lf 119307280507017)) (node (lf 126457193447558) (lf 909801897895477256) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577880247) (lf 1062968268711362572) (lf 16577880247) (lf 16577880247)) (node (lf 13086588944) (lf 1098997068951617596) (lf 13086588944) (lf 13086588944))) (node (node (lf 1318945) (lf 11677319212) (lf 1318945) (lf 1318945)) (node (lf 119311441649815) (lf 6376095800) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910140) (lf 7748542319452104507412) (lf 1153060609606910140) (lf 1153060609606910140)) (node (lf 107212853379100) (lf 1099008059235991644) (lf 107212853379100) (lf 107212853379100)))) (node (node (node (lf 4764803079) (lf 1135009371618508858) (lf 4764803079) (lf 4764803079)) (node (lf 11289920815357227327522) (lf 12482838586) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16443547845) (lf 972868788104249352) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 8560136018197622521894) (lf 3162411) (lf 3162411))) (node (node (lf 5570256915) (lf 85767544340496) (lf 5570256915) (lf 5570256915)) (node (lf 1135012671898730652) (lf 963875879145553984) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13577380161132323242088) (lf 891789696731217932) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342685) (lf 909830483788398648) (lf 3342685) (lf 3342685))) (node (node (lf 10537361555) (lf 10201186328) (lf 10537361555) (lf 10537361555)) (node (lf 15772377291) (lf 945832893937762316) (lf 15772377291) (lf 15772377291)) (node (lf 141303956283625) (lf 1062930883167944724) (lf 141303956283625) (lf 141303956283625)) (node (lf 117658683621392) (lf 9002920942854914785348) (lf 117658683621392) (lf 117658683621392))) (node (node (lf 417827) (lf 102259413696556) (lf 417827) (lf 417827)) (node (lf 138003407855819) (lf 118760544133190) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 9003056024455457079316) (lf 2023663) (lf 2023663)) (lf 107215269134380))) (node (node (node (lf 9740205138888510980100) (lf 1135012670153392192) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135801968418967) (lf 14630469704) (lf 135801968418967) (lf 135801968418967)) (node (lf 1908841) (lf 74772965163016) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 945849385739550762) (lf 3375425) (lf 3375425))) (node (node (lf 10182981046450943836164) (lf 12482723856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705568800) (lf 117653516222536) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846315731) (lf 9002776796880513089548) (lf 16846315731) (lf 16846315731)) (node (lf 3441009) (lf 108857825738808) (lf 3441009) (lf 3441009))) (node (node (lf 85835946946058649289785356) (lf 83568521494552) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 50033618231379) (lf 1098983322371915796) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599027) (lf 882786895388934164) (lf 16980599027) (lf 16980599027)) (node (lf 878301993096364056) (lf 972888583474593862) (lf 878301993096364056) (lf 878301993096364056))) (node (node (lf 12282290311) (lf 136347495546924) (lf 12282290311) (lf 12282290311)) (node (lf 12839492372788973043740) (lf 14496292956) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105537) (lf 1098976173398310948) (lf 2105537) (lf 2105537)) (lf 878304193596047406)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 963865983540854830) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1876163) (lf 8559919828922833928200) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 1044942872669356068) (lf 3490065) (lf 3490065))) (node (node (lf 1155085) (lf 117660831105108) (lf 1155085) (lf 1155085)) (node (lf 103916399648923) (lf 864791188845625398) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040943819) (lf 8560199052099731406856) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 9002920928561263624234) (lf 3424585) (lf 3424585))) (node (node (lf 14429642887) (lf 117653516124176) (lf 14429642887) (lf 14429642887)) (node (lf 15369543813) (lf 1135043453861691476) (lf 15369543813) (lf 15369543813)) (node (lf 138555110105316) (lf 9002893890470824935436) (lf 138555110105316) (lf 138555110105316)) (node (lf 3359103) (lf 8560172059089269456956) (lf 3359103) (lf 3359103))) (node (node (lf 221199) (lf 864776895194464284) (lf 221199) (lf 221199)) (node (lf 64327672045637) (lf 882798991828877354) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852565098911132447113276) (lf 7748515297854340235284) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (node (lf 878297595318222876) (lf 1044953874899468370) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 2483200005) (lf 864793393975787578) (lf 2483200005) (lf 2483200005)) (node (lf 11745452175) (lf 1116988373153480750) (lf 11745452175) (lf 11745452175)) (node (lf 7047258149) (lf 765686706262540296) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 127550328897572) (lf 3490079) (lf 3490079))) (node (node (lf 95667109314694) (lf 136352529055856) (lf 95667109314694) (lf 95667109314694)) (node (lf 68723570860077) (lf 981886980865081402) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980484331) (lf 7231790286609372577804) (lf 16980484331) (lf 16980484331)) (node (lf 3277139) (lf 972885283597484082) (lf 3277139) (lf 3277139))) (node (node (lf 119307817394313) (lf 83567715909656) (lf 119307817394313) (lf 119307817394313)) (node (lf 40136939708425) (lf 1044909887320743944) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150697582724241866934) (lf 1098955282677727244) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 100066497314832) (lf 8707908141265799938108) (lf 100066497314832) (lf 100066497314832))) (node (node (lf 2214797329) (lf 12214255660) (lf 2214797329) (lf 2214797329)) (node (lf 972895731106496662) (lf 1062952873400983612) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1056879) (lf 945837291782946836) (lf 1056879) (lf 1056879)) (lf 981891931620196380))) (node (node (node (lf 11208302727) (lf 105558351282211) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 12483166266) (lf 133603213631667) (lf 133603213631667)) (node (lf 7047274535) (lf 7305676339897124077576) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 945847187387596838) (lf 3408175) (lf 3408175))) (node (node (lf 12013707411) (lf 102258474057744) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 981890277923520576) (lf 516155) (lf 516155)) (node (lf 1657395039200706664) (lf 1044912086343516172) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195235) (lf 1044938474622779448) (lf 3195235) (lf 3195235))) (node (node (lf 12550627475) (lf 136349643374616) (lf 12550627475) (lf 12550627475)) (node (lf 1941707) (lf 1062926485121916940) (lf 1941707) (lf 1941707)) (node (lf 9445854497302812360920) (lf 747678908178284564) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 10939662352) (lf 8707809066472044118084) (lf 10939662352) (lf 10939662352))) (node (node (lf 1315075282931302404) (lf 963875879145439276) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 137453652033738) (lf 1098987168514957382) (lf 137453652033738) (lf 137453652033738)) (node (lf 2105473) (lf 91265639432228) (lf 2105473) (lf 2105473)) (lf 13086867500))) (node (node (node (lf 83572078723204) (lf 13086916680) (lf 83572078723204) (lf 83572078723204)) (node (lf 1107989974220161174) (lf 688206) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66528037642313) (lf 7231970428395444469768) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 1062942977796014122) (lf 3506497) (lf 3506497))) (node (node (lf 702645114753925252) (lf 688144) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 565315) (lf 138546787287112) (lf 565315) (lf 565315)) (node (lf 2007157) (lf 882782497342423052) (lf 2007157) (lf 2007157)) (node (lf 3539313) (lf 118760812396600) (lf 3539313) (lf 3539313))) (node (node (lf 103914386186389) (lf 85766739165212) (lf 103914386186389) (lf 103914386186389)) (node (lf 102158438002440724053245970) (lf 108858027065380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315739) (lf 118757188370452) (lf 16846315739) (lf 16846315739)) (node (lf 878307490654584856) (lf 8560235114981610897478) (lf 878307490654584856) (lf 878307490654584856))) (node (node (lf 1368201) (lf 136347495596076) (lf 1368201) (lf 1368201)) (node (lf 778319) (lf 127550328922204) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 111055640920100) (lf 3252619) (lf 3252619)) (lf 12483584058))))) (node (node (node (node (node (lf 90119) (lf 589859) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 100067235512366) (lf 1400875) (lf 1400875)) (node (lf 843877) (lf 1099005860212703295) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 129749620293668) (lf 3211529) (lf 3211529))) (node (node (lf 5033517067) (lf 136352529055816) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136281) (lf 14362001492) (lf 66524279136281) (lf 66524279136281)) (node (lf 136355080093924) (lf 7748515291257270468616) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227973) (lf 7748515309948968140842) (lf 3227973) (lf 3227973))) (node (node (lf 1237015) (lf 963870381587218448) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 1135043453861691464) (lf 1630403) (lf 1630403)) (node (lf 13724936103172250681428) (lf 76971988418572) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3424633) (lf 14496268344) (lf 3424633) (lf 3424633))) (node (node (lf 103914386137229) (lf 102265050841116) (lf 103914386137229) (lf 103914386137229)) (node (lf 1089990970954113218) (lf 127550328922148) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298289549712696230074) (lf 7231970434992514236436) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 107212584943640) (lf 1044943972181180486) (lf 107212584943640) (lf 107212584943640)))) (node (node (node (lf 1335443) (lf 100066497462326) (lf 1335443) (lf 1335443)) (node (lf 59927477723179) (lf 981880382318821422) (lf 59927477723179) (lf 59927477723179)) (node (lf 1892515) (lf 666607515399782408) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 1044943972181000228) (lf 3326229) (lf 3326229))) (node (node (lf 9887652990688889487364) (lf 138551552344148) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138001260044443) (lf 9298023806540972556346) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224444023324234301610) (lf 118756383358984) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260747) (lf 1062942977796309034) (lf 3260747) (lf 3260747))) (node (node (lf 31337759285257) (lf 117653516222480) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821735768226848834) (lf 630578718850514952) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986896983) (lf 9002902897670079692812) (lf 7986896983) (lf 7986896983)) (node (lf 3506559) (lf 909830484996472892) (lf 3506559) (lf 3506559))) (node (node (lf 1319063) (lf 85767142047772) (lf 1319063) (lf 1319063)) (node (lf 47834326425623) (lf 891810589130145842) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224719085) (lf 9002893894868871446548) (lf 141304224719085) (lf 141304224719085)) (node (lf 864780749122306076) (lf 1098993765584699474) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 13221568645) (lf 107214866645050) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 12214452278) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852564517) (lf 945830694041714696) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 1099008059235991588) (lf 3260709) (lf 3260709))) (node (node (lf 1224988445433233416) (lf 83565836697616) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 68723570745373) (lf 105558754000960) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584211023) (lf 8559955859918876213260) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 9002956961756329164850) (lf 3490135) (lf 3490135))) (node (node (lf 972865490711134344) (lf 83570400264216) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1477237857281671176) (lf 747674510333100044) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13872528070710259515496) (lf 81367618846740) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 107215269134352) (lf 972886384317087812) (lf 107215269134352) (lf 107215269134352))) (node (node (lf 1319069) (lf 688172) (lf 1319069) (lf 1319069)) (node (lf 14564384921) (lf 118760409915460) (lf 14564384921) (lf 14564384921)) (node (lf 2105595) (lf 1044953870738718740) (lf 2105595) (lf 2105595)) (lf 1135014318951071772))) (node (node (node (lf 13355901063) (lf 963875884313002048) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 117660629778496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15638257831) (lf 972875385174114312) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 7305712387385840779306) (lf 3195187) (lf 3195187))) (node (node (lf 14161240211) (lf 117653515894800) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 9150548936441364922432) (lf 1564855) (lf 1564855)) (node (lf 7718199347) (lf 6936741460621285212172) (lf 7718199347) (lf 7718199347)) (node (lf 3178861) (lf 118760409694264) (lf 3178861) (lf 3178861))) (node (node (lf 8043618171440365453450) (lf 864774696573861912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613965) (lf 891794096455729172) (lf 1613965) (lf 1613965)) (node (lf 1153058410180968664) (lf 8560054943508725055508) (lf 1153058410180968664) (lf 1153058410180968664)) (node (lf 138551552344080) (lf 1098997069488488516) (lf 138551552344080) (lf 138551552344080))) (node (node (lf 1368103) (lf 117653516124204) (lf 1368103) (lf 1368103)) (node (lf 68725718605909) (lf 1044946171204460618) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 945849385739436068) (lf 8658034753) (lf 8658034753)) (lf 13087146028)))) (node (node (node (node (lf 1106053) (lf 1335374) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 11677630510) (lf 102816082649227) (lf 102816082649227)) (node (lf 942183) (lf 630578717038575624) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 1062952873400696868) (lf 3244301) (lf 3244301))) (node (node (lf 13624254603) (lf 117660831105102) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 14362214486) (lf 1531963) (lf 1531963)) (node (lf 7449960491) (lf 8707745983091911983112) (lf 7449960491) (lf 7449960491)) (node (lf 3162439) (lf 8707746001783609655338) (lf 3162439) (lf 3162439))) (node (node (lf 10268893331) (lf 105558351282192) (lf 10268893331) (lf 10268893331)) (node (lf 55531042054213) (lf 138546787287118) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104933028083) (lf 8707709956493916209164) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539321) (lf 129749620588600) (lf 3539321) (lf 3539321))) (node (node (lf 846763051944411276) (lf 10469670940) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8929206034056095482002) (lf 909818390569893926) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366109) (lf 972880883537641492) (lf 68727329366109) (lf 68727329366109)) (node (lf 89620399128600) (lf 945866978596896842) (lf 89620399128600) (lf 89620399128600)))) (node (node (node (lf 872488965) (lf 107214598209590) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 1116988373153251374) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990851) (lf 7453151213295266594824) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 115454895603748) (lf 3391773) (lf 3391773))) (node (node (lf 85771370446980) (lf 1117010368419266646) (lf 85771370446980) (lf 85771370446980)) (node (lf 9224227824150619963546) (lf 1135009369000837178) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 62129722662957) (lf 1098953083654471688) (lf 62129722662957) (lf 62129722662957)) (node (lf 3440975) (lf 9003074050948594499626) (lf 3440975) (lf 3440975))) (node (node (lf 10330428900450345598984) (lf 85772107743256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 98531217821735768159698950) (lf 747672311309844488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712130775) (lf 8560235083095773691916) (lf 16712130775) (lf 16712130775)) (node (lf 89620666875920) (lf 8560235109484052758588) (lf 89620666875920) (lf 89620666875920))) (node (node (lf 1564827) (lf 85767544750108) (lf 1564827) (lf 1564827)) (node (lf 135804250415315) (lf 1098976173398679602) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606975724) (lf 8560181044298291658772) (lf 1153060609606975724) (lf 1153060609606975724)) (node (lf 89620667285532) (lf 134154915053660) (lf 89620667285532) (lf 89620667285532)))) (node (node (node (lf 882786900221427845) (lf 107214866874426) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1581231) (lf 136351656640566) (lf 1581231) (lf 1581231)) (node (lf 15638241477) (lf 1062924286098178056) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 9002812839971183280166) (lf 3211559) (lf 3211559))) (node (node (lf 1204243) (lf 10469212176) (lf 1204243) (lf 1204243)) (node (lf 139101174472861) (lf 1116998268757803072) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911023) (lf 76969572335628) (lf 16040911023) (lf 16040911023)) (node (lf 3244381) (lf 9003074055346641010738) (lf 3244381) (lf 3244381))) (node (node (lf 6107144219) (lf 102264782405656) (lf 6107144219) (lf 6107144219)) (node (lf 12175328513094792527882) (lf 882782499154460684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905775554793) (lf 118757188206612) (lf 136905775554793) (lf 136905775554793)) (node (lf 13086867472) (lf 9002902928456405270596) (lf 13086867472) (lf 13086867472))) (node (node (lf 303139) (lf 16643981356) (lf 303139) (lf 303139)) (node (lf 1794139) (lf 1098986069003329604) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 1062930883168403476) (lf 2056439) (lf 2056439)) (lf 107214597963820))) (node (node (node (lf 13745036271623) (lf 107215269527616) (lf 13745036271623) (lf 13745036271623)) (node (lf 93696104730989123407757334) (lf 138551351017536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577781927) (lf 891787497708126216) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 882798990016839722) (lf 3391803) (lf 3391803))) (node (node (lf 46731190542357) (lf 11677319184) (lf 46731190542357) (lf 46731190542357)) (node (lf 11806492703664705601592) (lf 119852807864392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443662515) (lf 765688908641288204) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 1098986069003108408) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 9298023787849274884120) (lf 51129237020685) (lf 51129237020685)) (node (lf 61028197556295) (lf 81370236551188) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389615707) (lf 7748434233061047418900) (lf 8389615707) (lf 8389615707)) (node (lf 107212584615960) (lf 8707908145663846449220) (lf 107212584615960) (lf 107212584615960))) (node (node (lf 12282355879) (lf 138546787188780) (lf 12282355879) (lf 12282355879)) (node (lf 1567320846287716436) (lf 1044950569250971730) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 17249050817) (lf 1062942977795899428) (lf 17249050817) (lf 17249050817)) (lf 11678277678)))) (node (node (node (node (lf 1597573) (lf 14631329882) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 138550143057966) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1892581) (lf 7305541231908302716936) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 945863679390810148) (lf 3408145) (lf 3408145))) (node (node (lf 13624369291) (lf 136350381572174) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 16912449648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846266603) (lf 972886380290555912) (lf 16846266603) (lf 16846266603)) (node (lf 3293511) (lf 8707755008982864412714) (lf 3293511) (lf 3293511))) (node (node (lf 12282159251) (lf 1116998268757737488) (lf 12282159251) (lf 12282159251)) (node (lf 11953940559313576148996) (lf 1135043453861691470) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 138555110105330) (lf 882782498953134092) (lf 138555110105330) (lf 138555110105330)) (node (lf 3391869) (lf 7748515319844572790844) (lf 3391869) (lf 3391869))) (node (node (lf 270351) (lf 136349911810076) (lf 270351) (lf 270351)) (node (lf 64327135158341) (lf 1062940778773078054) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658419804) (lf 9002857866071852417044) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 1135014318682636312) (lf 9003056054142271029322) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 1409392645) (lf 107214598438966) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 9298122879135705120814) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7315726437) (lf 8559955857719852957704) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 127557845188644) (lf 3359007) (lf 3359007))) (node (node (lf 5301985295) (lf 1117012567442522202) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026781) (lf 1135009369000935482) (lf 35738222026781) (lf 35738222026781)) (node (lf 13429788193594314407980) (lf 6272559594774731063308) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162451) (lf 846774592655032370) (lf 3162451) (lf 3162451))) (node (node (lf 88520954912905) (lf 10200907800) (lf 88520954912905) (lf 88520954912905)) (node (lf 1035945575395639430) (lf 945830694914506760) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781975) (lf 1098997065730392076) (lf 16577781975) (lf 16577781975)) (node (lf 107214061027344) (lf 1044938474623041596) (lf 107214061027344) (lf 107214061027344))) (node (node (lf 2214830105) (lf 819750793317302316) (lf 2214830105) (lf 2214830105)) (node (lf 135804116164807) (lf 882808887433527356) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139548161054703804) (lf 909808494763917332) (lf 1139548161054703804) (lf 1139548161054703804)) (node (lf 963859940924637212) (lf 9003074085033454960744) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 4765048839) (lf 1135014320964337722) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158002606098) (lf 12482887738) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1099008067021611204) (lf 6567806576947399835656) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195179) (lf 7748515307749944885286) (lf 3195179) (lf 3195179))) (node (node (lf 5570453523) (lf 85769423388688) (lf 5570453523) (lf 5570453523)) (node (lf 138551150198940) (lf 105560633098304) (lf 138551150198940) (lf 138551150198940)) (node (lf 1657386792662171752) (lf 945832893064970252) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3318163) (lf 945859281344233528) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 10201235480) (lf 10537361547) (lf 10537361547)) (node (lf 14698504331) (lf 118756651819020) (lf 14698504331) (lf 14698504331)) (node (lf 141303956283609) (lf 1098959680723779604) (lf 141303956283609) (lf 141303956283609)) (node (lf 117660831105040) (lf 972892981386952772) (lf 117660831105040) (lf 117660831105040))) (node (node (lf 1368227) (lf 105557948629036) (lf 1368227) (lf 1368227)) (node (lf 120410684874907) (lf 108858027245638) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 9003074038853966594068) (lf 2023615) (lf 2023615)) (lf 10939334700))) (node (node (node (lf 9740205143286557491204) (lf 10939383880) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 135801968320663) (lf 917576) (lf 135801968320663) (lf 135801968320663)) (node (lf 66528037642343) (lf 1044909887320424456) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 118758664765482) (lf 3408193) (lf 3408193))) (node (node (lf 86321931657363) (lf 12885426192) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953559201) (lf 119852807913544) (lf 12953559201) (lf 12953559201)) (node (lf 16846315699) (lf 801717703244398604) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 1044943972181000248) (lf 3457393) (lf 3457393))) (node (node (lf 85837127663781805736280084) (lf 963853888913047576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 63227757748243) (lf 91265840758820) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980599019) (lf 891794094777892884) (lf 16980599019) (lf 16980599019)) (node (lf 837759151089598488) (lf 8560199086184591867974) (lf 837759151089598488) (lf 837759151089598488))) (node (node (lf 15503646887) (lf 117653516222508) (lf 15503646887) (lf 15503646887)) (node (lf 1567320846287667228) (lf 127557845188703) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3162371) (lf 103358120001572) (lf 3162371) (lf 3162371)) (lf 107214061240366)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (node (lf 33538124898341) (lf 981880382318772270) (lf 33538124898341) (lf 33538124898341)) (node (lf 1876131) (lf 8707493781512778776584) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 1062957271447273508) (lf 3522833) (lf 3522833))) (node (node (lf 15944059559947) (lf 119859854393428) (lf 15944059559947) (lf 15944059559947)) (node (lf 138001394393267) (lf 864791189650931766) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040943787) (lf 972892977360420872) (lf 16040943787) (lf 16040943787)) (node (lf 3490121) (lf 945849386410852394) (lf 3490121) (lf 3490121))) (node (node (lf 14429905047) (lf 119852807815184) (lf 14429905047) (lf 14429905047)) (node (lf 125357547602052) (lf 9298140915524447191126) (lf 125357547602052) (lf 125357547602052)) (node (lf 2023543) (lf 972886380558991372) (lf 2023543) (lf 2023543)) (node (lf 3383707) (lf 9002893916859104002108) (lf 3383707) (lf 3383707))) (node (node (lf 188431) (lf 864776895597117468) (lf 188431) (lf 188431)) (node (lf 51132995510293) (lf 909820589593149482) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792886373586534460) (lf 972885281584218132) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 13087506460) (lf 1062968273408983122) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 4630683653) (lf 102265520717882) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 1135002771931398190) (lf 16040452267) (lf 16040452267)) (node (lf 7852630117) (lf 74770549080072) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 129749620588580) (lf 3522847) (lf 3522847))) (node (node (lf 9346855575561) (lf 138549404860528) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570860061) (lf 9150566947541339553850) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980484325) (lf 7305577262904345001996) (lf 16980484325) (lf 16980484325)) (node (lf 3342675) (lf 9002893911361545863218) (lf 3342675) (lf 3342675))) (node (node (lf 720660063086346376) (lf 83568118562840) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 57729259986953) (lf 1062924286098661384) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 8707908114877520871436) (lf 2039929) (lf 2039929)) (node (lf 107214597963792) (lf 9003056046445689634876) (lf 107214597963792) (lf 107214597963792))) (node (node (lf 4362346521) (lf 12482723884) (lf 4362346521) (lf 4362346521)) (node (lf 1108004270019068054) (lf 1098981670956818492) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007727) (lf 8560235087493820203028) (lf 1007727) (lf 1007727)) (lf 89620667564060))) (node (node (node (lf 13355786375) (lf 105564055650368) (lf 13355786375) (lf 13355786375)) (node (lf 837769598262853778) (lf 136351925076026) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6912794663) (lf 765686709618032648) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 1098969576328888358) (lf 3457327) (lf 3457327))) (node (node (lf 14161191059) (lf 105557411594256) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 105560633147456) (lf 516151) (lf 516151)) (node (lf 1990771) (lf 1062926485121433612) (lf 1990771) (lf 1990771)) (node (lf 3260771) (lf 1062952873400696888) (lf 3260771) (lf 3260771))) (node (node (lf 14698111123) (lf 138548666662936) (lf 14698111123) (lf 14698111123)) (node (lf 1663117) (lf 1098955282677751820) (lf 1663117) (lf 1663117)) (node (lf 1153058410315284712) (lf 9002758786880050085908) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 13087146000) (lf 9002956971651933814852) (lf 13087146000) (lf 13087146000))) (node (node (lf 1315106069726666786) (lf 105560632983596) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 120410617757850) (lf 945866978798223434) (lf 120410617757850) (lf 120410617757850)) (node (lf 8658067577) (lf 93462246801444) (lf 8658067577) (lf 8658067577)) (lf 10939433004))) (node (node (node (lf 1138699) (lf 117660831105096) (lf 1138699) (lf 1138699)) (node (lf 1107989974220062870) (lf 14362001486) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 13282160193960349040712) (lf 7305757404690416893960) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522881) (lf 1098971775351849002) (lf 3522881) (lf 3522881))) (node (node (lf 85772108734610) (lf 14630469648) (lf 85772108734610) (lf 85772108734610)) (node (lf 581699) (lf 119854284357704) (lf 581699) (lf 581699)) (node (lf 68727329415253) (lf 891789696731381772) (lf 68727329415253) (lf 68727329415253)) (node (lf 3277173) (lf 111056849027128) (lf 3277173) (lf 3277173))) (node (node (lf 103914386186381) (lf 85767544471580) (lf 103914386186381) (lf 103914386186381)) (node (lf 102158438020455122562727954) (lf 111057050353700) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315707) (lf 81370034929684) (lf 16846315707) (lf 16846315707)) (node (lf 89620398800920) (lf 9002956972751445442630) (lf 89620398800920) (lf 89620398800920))) (node (node (lf 1908903) (lf 138546787287084) (lf 1908903) (lf 1908903)) (node (lf 2105561) (lf 129749620613212) (lf 2105561) (lf 2105561)) (node (lf 3285391) (lf 115454224302116) (lf 3285391) (lf 3285391)) (lf 13087752250))))))
set_option maxRecDepth 524288 in
private def p26990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190c1dbc7130c0d00161db86490c061a2c0028f09089e3b9c17e8e0100821134786843520250ede0028f09089e3b9c81a8e00800b11d40028205000a31cc70085f9086a159c2298f0b0bfe3f0432285fd0dd20edc77e90291e1a409c7fb45ff883e1064111901f1fe639da2b3c00518e63b9c1a08e01039e17e41db8efd060210d482183168ac7159c2e485628bf300cc70043b7876e0d6c77343b9a06619121dbd029061a11d41ae8456866f1b0438f862883c3163c25c4005a0523c3420f841d0836105c5d980050032008403f85ff081e104420984e309ca3c0475981e11dce114c7008f0b203e406477e8099011e39dc6828039204a19042fc864d0caa08340fe828f1ca2099c13481ed00ae3bcc19b83b9076e09fa80cc00503c24064773501585221a0a0f0c30d205211d40f084568bff17fc78581e1886a40a4786800508a63b9c0f090150d16180c3248e01039e40dc0f145ff8bfe3802347c41d082e0cd22ffc4a9000a40a423a845720323bf48248005011e341401c80991cee123480f81cf003210d420e841708ba3f0432085f90db6105417f9020800b40a47868435083e10740028e0120763b9c22980471e1600ac8178d7d007a412c0fe8e510d1e191c2ff86ff208e3c1a825c4e309ca3c040748eb2a08f163c1d0850aa05f40a478680051c02107c20e903b1dce011c01580dd1d66139421a84531e1640bc06f8f01208e0e4c783504983fa3942817c1cf03ca34140ef822d205e3b620f2c1cf007208bc0f250478c8e17fc37f90270a15411624584b4a077380402082fd039e40a47868435207601146be9043201d40ee7008041039e00148148f0d086a107c20e802b2076410e34586030c92078a81dc2fd201e0c6c6be839701be3c021b0c48d045212d2002c3611c0200e468290371e16001481d8ed8a06f114c70080411dcd001681b8e7706c2017c779845b00ba3944028801b1c02089c246800103a240a47868435083e106c0ef86410bf2193432a866503da08340028269051e099c759503786c2017472881d1086a38040208ee708a63c2c81b822d03bd4106057817b030206ca81fc2a1036540ce38286e886c30d848198e00a077016c02c800f176640ea81ec185015d40ee0579039830a05fc0d9503380ba39440e890328d1f074421a81e31c010d86700801b00a2017c779868f1dce114c78586410bf21b6c32a864d00ba39440e8845b05fe40a47868435083e106c0f68269206e39dc2468223082a13947598267051e083404180871a0a0d8477e468f8c92180c34586410bf21a3c22d82ff20523c3421a841d08360cec1968319074a0e5c1c58f00a06f106420f805f1de6116c02e8e510c8217e4326805103a207ac1198218a05310d422a8e011dce0bf40209029206e1924301868b062d40de70084551dce40d602081cf206710d40f15031809240be0c380aea05311548148ee6a05b1a2c301902b8c923f02814c41d082e0cec1a08ef318e6017c19a5025886a3f02809d0130635408e29d811f04f90786812843503c21a2c301864920463c242258e011e16073c80f81e4a047105c8115025976600ec01f80351a0a35f463990178116405a0f0c417004a00640f08f0d089a40920f0c2fd086a0c6c20d802500422ecc80783971afa3c041c6816320523bcc19e81e118e6405c68241e1867a07846395029882e009400c8334a047009400c90228d431a843888682a04f163c78350259e12408e19d9021866a3bca80fc223045e39dc0468d04a033114c785848b0602380422a8f0d086a106c03f802500420d9c682822f1e0e163c7fb86e70bf21a841a883cf07a20e3478041e182c60f3c00c801100fa01fc5d98137026206cc04980911dfa39dc18081d309264064773901b086a114c7858e01045200e41a881e1203b1a843888640a0370094008831ea033124c18083510d4217e43208e010076074c110844903c1405e00c80110112404403e501585fa0c4c809c39d1e0d404609b81310365403e222803f07460c6a806c4f70b0a0992805c39b01a603d2804c44703c9401e29d811f077d401632386238dde188a801c6a10e221832800c54f0aaa176a7ffc54d1ffb18b436c870c820b15e41f040ff820a004c07f4ffb811a02ba7fcc4870977154c2ad85da896f12ec20484b69fef122c25c4ff5811a3fce11d82189fe3008405745b981b603640d945b78b6e171c2dc4fc783b63f1a7f7cfd103651a5e36b86969fbb3f7432a4fed8b8a136c38e8feb8e3e1bc27f4c7110d410a462fc868e800b001400182909fcf1a3c38886e29fcb1c4432a4fe38042040a372c11503651af62ff86bc8bf717ec37242918522139412c46918bf61a4232cc6a90cb13f86182831e9fbf12e43508fdd8e221b9a7edc5e109b5193e389864e9fb3037408146a98c061aa232bc64f0e26195a7ebc7110c993f5606f81028c371be430d411d823204740154fd38236045c0154fd18222043c0154fcf8af2056c1f04fcd8166032a179c2db05e53f2e06e82628a3b029406145178a3a106c28b4fc99dce0e447804fc781ba13bc1314fc5835206b40c64f05873a0e447824fc386760d0464b4fc1839e07827dfc5cd0b8e0564156406580c201940d94fbd822605127ddc04902053ee67dc8fbb005e00cc65a4fbb9f72308c01c8c0c9f7300c401b803d181d) (q (ReplayFast.packedGroup 6 0x12c426c84c7150519b62b887190992082437890190cda414c11b44dd82ca16141f144d789ba16f426b50ab837642a62f482f2a14f187433e50a5816a0dc2851c61b0195428637b84daa13f131c84ec32306e5421e33f86fc8c5b18b433e50838646136c7598372a0c70c8c1a25053833a0a62820c0cb016a2a0a81ec61f019540de3568614a06b132c11c502f819a186c31850278d7a1a221e9c56f07a5408681b859aa01306c40a34ff58026419a31ec05900b606ca006c00d0c793f360d186e08e53032426c861f8c3e1bf2393c0b501951c9607484f904c91c8e007801b02051c7e02490408e33178481a41e1887e078228ec1b90a391c5e1fc90868e27075c841471185c2418a384c2db205d1c1617e90528df30bf481045ff807e17fa36cc493204d1b5e01e90088bfb073c2fe46cb808640f2340c1d91fe907760e781dc85eb0b6c17a423785c208da105c1d304150d4e1808352869f07047e6432785fe0c9a196c2ff065909be16f826e83db07440f641eb83a207aa0f4c1d103d108e61708238846b0b8411a425986020d3a0f1c1cf03c5077e0e781de83ab075412c425583aa0952178c2db05e10bbe16d82ee85db0b6c176431785fa0c5a189c2fd06250c6e17e831a86fb0c0c1be432985fe0ca2195c2ff06550cbe17f832e86f30c0c1bc438186060e021bdc30306f50dc61fe83708c731a0431c467f8d0219fa331c6810cc5187e340861e83471b640d146338db218ca359c6d90d651a7e36c86ca8c3b1b6430e46738db21a7a316c6d90c59192e339864a8c2719cc309460b8ce6182a006c6d700191b4e36b86d28c231b5c30846f78df21bda358c6f90d61197e37c865e8d871c24361469d8e121a7237fc7190e2d1b2638c86c88cdf1c6433746dd8e3e1b72300c71f0c011b0638f86c08d5b1c7c356466d8e3e19b2377c6ef0dfd1b4637786d08d9f1c1436746a58e0a1a92307c7050c1d19ae389866a8c7f1c4431f45f78e2217da35bc7110d6d171639285c48e431ca42e2471d8e421712370c7270b891b7e39185c48dbb1c742e244158dbe105236dc6dd082918fe36d84148c7b1b8420a41a38c7a068a31dc63b034518e631f81a28c6f18e40d146018c6e068a006c601001917de2fb800c852f0b7414b429985ba0a621e9c3f907a50ea61fd83a887570fec1d5437387fa0dca1a6c30106990d46180835086970c041a5437f86060dfa849c1d921250c7e182831ea0d30b8c83450778ba241da837c2e520dd41e61859078a0ab124c82a502589f24092807c2fd201d426e22181e48d1f017c347500d83b64032303c2dd0c0d17e617f85f8a133113c7f0424d85d2093210ac1d9042908660ec8218842f076410b435986120d627e5c1db1f9509ee173827a84ff0b9c13f428185ce0a021c3c30b070d0ac617282b085570b9415542a985ca0aa20fdc1d703f5086e0ec821a84bf076c12f426383b6098a1c7c30b071d0e26185838884f30b9c13c427d85ce09f2133c1db04cd09860ed826084cb076c132421d83b2087219cc30706710cd6183833486630c1c1984333860e0cca1c6c30b07190bee17182faa0bb076482e460383b6180a811c2e7204518ae384862aa12f05f40d95095807e0c62363c6d90d8d19a638486688e031a2c3805093847a024410c46258c4a1c02237c46f08ce157a848c0bb017200aa18cc2fd063136ee6dd839b072e367a6ddcdbb07463d5a847c5790b650e2e185838aa11b05340bb508b87363d62844c3a307363d6a31ac6810c69421e0a9857306ea0f4a836d06d1c2e352c1ca8e1a863f011c18f508585ce044c13c47078e121c1a841c23b042d42066e88f6d07323e9a83fc5c90b9e16ba1c5c4f907153cc66cb8f3107323c7a1c5c0e9071541f60248ffa855b0b94156507b834a06ac09f507981be0e3283bc5cb092a16d283ac46f08d6176a12bc1d504ad41ce18580df071541c61cc8f2ca0df15ec156506da0d635341c88d50a0d70e7c1cc8e2ea0d317bc17d506786160e2a304c6d70c114196183846506693fae26d865b9fd6196a831c0b304710abe17282aea0c30b942bd82aea0bf05640c6505d894a026410d4f8388761202527c4cf099a10ca18ac2fd062908360e98083041925764ae8f63067e3d1a4aec341067a3e0a4a6c94d12ba290c1448a4e92bb0a0c1438a6c929b25744a6828512a1416e2e785c70ac9416608a83bea0af00ec829505583a6021c106505388820c6a345c6d70d1541460d281ab028d189636b8624a09f11442d685148bff0bf40b7900f0bfe1a34313c6730c4d41366508caf072e322a825d04b07420e54652504b99420e6c65750498832106c2c3504785c617d40e682fa832b0fec35686b10e3e1be430a86c5019206541d550438bde16d281dc4c905c202cc11b50378e2e1c643795035899212c426c502f8bc60bc2814cbb30bd6176a813c0870415199638886648293052422384431ee5052670f843f1c4105160a281a702914096074838e876f0edc3425021806a0c5a80fc02b02aa06ca80cc71f0cb518be38c862ea02707247f9c115028d3c0626d8eb39fd61ab25d9c5770aea10ca374c49d09a119562bc85b48c9b132426d46078ae6054c14b460389f203a4131419189d210cc2968518831f063c0d281908bff0e8c06880f48bfb10f40f145f988be015c196456780ea) (ReplayFast.packedGroup 6 0x17da900c29b04c9096604282588657116c19f8055065509662458258841b1234114820ca3ff117489851fd88b60cfc24040f38c4e03ca8fdc3a50a7e0f328a7c53b229d3f7e042848b1fbe096289cc2cd227147e601c8033182947de813831aa3eb11248f9c04103c547c622684ed0ab214628f7c3ad0661475e22491d6a3cf035c8f351ed889201047e051eb88920104816831aa3d3119419851e789ce0dfa8f2c48d0971478e15c89c08e1f19fc38751e18a7e12028efc5e70a961c3c33f82f48c4703d431186890635477620c91b6a3b717dc31051d99fae07aa8ebc041239e078a54fc28705122a7a8eac465090d474e2258486a34705a40574703a3461c0a8e8c05f237d45b6009916ca39f1924345831a83c312340f051cd810e472e1e883509fd700cc7e044b58106190432486451fca1844819820b014e12d425c84c90bc23fac38851c988b611fa8e3c05d237d47162769066a387078c86b8316a383156424351bf808a04ec03e51bd9ffa04b28ddd1670cb61c428d8c0412362078a8dcc05500ed46de2148514a36b003c00d8100a36716b428d51b18c8617ec8be51af84c2097c211801b03f546b604180a6a357192c7e051a9806617f2887d10f0901469e2498258a1eb10f487a85fca34b11c403481faa347192c0f151a1810a467e32486110151467622d8326a3370eb48ccc05f0671465e043849306a1465604280a88a0b191c3778504a32713b42895191809a4262390d0330971183e30780a68cc7198c390518f85ca0ba48c2518d85ca0ba4872518b89de09828c4c0830151183e3078644a30f26244c382b9133146160468214a30711f44815181867e116c02a832ca2ff00f4079900503c545f619d845b1f0545ee17482e304a145e61d69072a2ef0eb48bac465067145ce06f8100a2e3115418f516f948a254c1418a60a2db006c03e516b889e0c7a8b4c4ed20f1459e26484d8a2cb298415c8a54a17f17a427bc1c1217d0e0e211833507060f0a279c4f709e5458e0e58115080a17241e051618a46151a87dc0b721f5457e08a8140a2bb05942c283e0a2b717c42b051598be2455a853d0a705e90a5e0a68571052d455e0e384048753042c29183a8a2ab1bdc2e2515388920c628a8c4c709b118c637b863084df0a1c084852504dd2ace2b8856f1565453e08f83c281c7039c07181b2a29b011407e4abd8ae215bc55e419b833604aa8a5c2e502b206ca1aac15b06aa0f8a52fc07314bd42ee10490baa293121c1025147830616e28a2c04d0201450e14c867785e619bc33b510ba2160c5a8a0c49b0431440e1669102a27f16f4179513d82b241ba89dc4ef0a3144e60e3905ea26f15cc88c49978dba265a89ac9cf019144ce02180aea05f40bc0ba512ba256057c12f513180a607b2897c073025d44ae301912b04c144b6251821a8b3715bc2cd500d84ca403427c83e0a25713dc1f05129808a01f2893c11704f14496059903d0e31448e12d9090a243001c054511f823e0f0288ec1150781446e185830907bd4466104903b22260a621abc35702c60f8a88bc5e1037212c4820c0a50e511ad682086ae8c7318e435a511580da032a81bd03701952afe2b8856f157d18d631a8178a22719bc32e46378c5618da888c049015d443e2fd86daa21b184c346510b89021a162fd8684a213174c2da5107808a18f401551058c5619e417a50f1827603fa874c41908521462810d0210e312a56226851894f302d40644a6d82aa055c0154a5f821204ba50ac4ed20e5273e30d863a932f1bc426c4903952a285448185e921d1240e4818a15132e0704874499792062a544cb81c7142a29e44e79105049e29b48548a5f21e1441650a904704a1440e0ac9060953317242e785b494bf17a450a8a7906d242a415a82c314be2a64880c5ed0af616d287fc6ad06e143f629985daa1f7132c1b844f389e6176a87cc4cb046d43de0e2905ea1eb1204879c5fb0c8543c682f82b514bd43be2c182aea1db02cc2648728a16b0b1485a50e7816603224cbd0e7132d43ae2ea824ca1cf240c50a90e721d3411c53650e7952a06e42f48a7921520b044e750e58936085a871c4551fc1437e2f182f30b36432637f8676a0a703e407b802aa0831b0c1d54ff3878e3fca50aca9520820acc50a82cf14da240c2f481c121bd28564818a99152a41041598a15038243245364a15952a2a6415989cf142a29b4854867b0dee414a50aca9520820acc1648a14a1c301cc06550dfa15229e633d86f70cfa1acc30e8a78a1bb03b409550c98592273c50aca5f0cda093c50a5041952a240c15989970372432453690ab0cf61bdc33e86b30c3a17a40dc8a7994f24102864d0c9132e093c16589cf142a297c86dc0a521a942f62f490bca1b318ac30c50d78c961a3286ac0b30412032481d90d3a0321852868c1b1027d433e0e58404a19b3f4c13f50cb816e0dca864c9971532273c16c824f1206285454a81b9014a02cc26485e1218f12c439450c58b0a0f92861c10d07554296089827c9507131c8524a7994f22a0c26390c1816a0dcc19f84daa17f0bcc85380c8a17b42ac38dd08709b118d631a871aa177054c2b9829899db33b41178ea4a173044c13f50b7a14e0bca85ac5e305e542ce0ad83e2a163131c1b850af88e20ce2856c443045e426c1dcc3b90971414e54c85e1139e))) (q (q (ReplayFast.packedGroup 6 0x11a41985331882e4cc299ad27b06d94cce1448952a66310642684a4b850a292c523832314894c1e2129306a65f17642e885cb26354cb67b68fb306763e22995c47d195a4ca67c3833d1ed14c9e045808903654c9602580aea647176498c92f5207d4c860078011017932a603183348757148c1918ca907554c7e24f8218a63b02540d9531ba0ea07ea60cc3411831208e38e8822940f0a1c5035319893e085a98bc05b024120963be828710494c563ec87d708654c4e359867ca623007419a410d8a4a0432384c1bb058a1c24387854aa61f108c21484d0a37b042429291bca61b0c2c183914f0fc54c2e4bd82b7137d4c261e2911ea60f10ac2685305892a130238ec1d703b609ea364c6c90e3936ae23084868a97177c280854a9867367c6d5833d1865407e7e8901e821b0434954406b83e201aa981c30b060e0eea980c1db061613e421952ff8eda1dbc21952fd8fd21fac2194e279c4e0cf470e52fb816a1ad27bbd2e5126d3d0e27685189927324c7bb83411e854be60ad8188a5ef02f40d952dd87824b741dd52f5812208624c0c0ef13014bce05b86b5821a1ad2978c90325df140450746b5864614a435a52ed93820a2449b52eb8a02271a8ded1bd0a954ba6010801b01794b9e4ca80ef15154b964bd80ef138d135623e84d4a5c7172c2ea855ea5c30b2c13246b58d6a0dca96fc10b151d0cde19b812ea5bb04641c64dc79b3e36ac19d8dc6a4eb00840ab9274a5b70f8c1ee815f20cd4b661918523075532a60cf837292bb257465452d786820cfc70950f588b643d296ac04106354b4e29282870a9904b631b812ca5a303940d952cf850626f2966c45f065d4b2e0b2815d0719159e019928d067e01542b34ffd825e3ff42a552c9823e09fa34dc3730d5a1a6a963c3c50ac947668ec86408ce719cc37d4f8b867a3a52658ccb11ede0cf47c552c58ba2172c16685b4a05b0104816520b88be482a14ec0e5053946b627f863ea05b40b4926502b807240ac8d652c3829e18d42cd4cab99563d9419e8f84a03b40741a852c19206232414388f2a57f240c526828712b5195e0458656a57b055c0b082d6a57705941584fff8a4a3ffc52f4fc385e21c3c2a64ca999523f0c64452b982ca056c16b52b780ce0ed419c429d853a099295ac07320994ace6d192731ba9488e29281091f9937ee0079222987f37e46fd8c3e8caf05fc05741eb8cae07aa94bc011252d38ae1e3911c98a3314419e8e2aa563312470c833d1c454abe191906307561b0434d4dfb867a37ea4fec9fd0512276a26ac5e509a94ab60188c40a5570a8410d52a986460eaa953c5b901f53d3619f83411e994a960f7827ea54707bc85c52a18a4a153294ec03525394a7e02f9064a53b01d41dbc3b70df1135629284d50a9a4a6e38386f4a533092426851dba3b603d294bc01900f94a560708262a527017c19a41d589ca03440ea520fa41e0c5a1fac39107e9164e1ca8592a37713248dd51b1887646c252fc1bd14bd19b615e866ca4e3039493850958876425236bc1cf0dad4a4601d831aa51f11047fb52898382439a926c449249907d611492888237046c0fa528d806603528fcc04123f1458e1e39162852f0afc14b50b5837642d27f9c1cb1fe5415e17e90568db3074c36c528b83b6076416982d902b20ac2924c43b24914a26041848d04154a1e2dc8102a50b011409d8100a3e710ec8f9511f8a76447a7cec46108c6176a7c8cf911f5a0f447ce52839f023de41e88f74a503109420e8486a4ff019c199527d8356069c0c44383803604641c1527b893a0d6293cc469066949de03181b283eb07d413f527582020622939c39d0746373225ac48d096949c60d7926f89e609923c5c1bf02591e263c4878b086523160dd81c1037e23121fac3d124760fd4936c6cf0d7549ae4c48a6501de2542934c37507d236f2860c4c7016a19f433d861d0d661bdc86080caa4cf12c42f084d8a4cb02d42638372a4c707342fa8404a4c3023410d525f8b9617442d7525d838a0bea92dc4e504ad425619d9094a4b3034c8bf451589de145292bc18720f9413e228904f0b5a10a4260520787a2481c8e5525586561a5e34b8648a4a700f40f1450987361422312c18701fd164e0b885930c4949460248100a49f023410c51b388a246ca8e1c0412385493602083169f07012c7f046858d0a3e0a925c02101f5487622885ad243949261a086f8a48f126c10d51ab887a46aa922c9cf0195490e1b285aea48318e41b8523f8936130291ec0391f8148ee1e891e6a47303741325237893648d622885ad098144368c4910d0e091b7e2a387070dbd18962718625201548ce3508704a463122c35d86bd0d4a1a241a880010e0948be22a922d809a3f820f0c22903c148ae214838e81e703cc3465229813212941ac522781ba48962778264a447006405747018e020c6a910c29b05a1487e06e81008c4b1894285521d89de146a87cc0b721f1003606984e30019486e2f484c70382486617a90a1a14219ea90bc0df071140961859024a42b017c19952138bda455a908c58502ca0aba857c069215d483e342847ea41b038c833520b80ae07aa8e5c08523951b5e11786d6a4130884631520788220dfa815c61120550df61be8009065948162bc83dca40708ec8a040d5887a3f02053c085014d020618180d50102) (ReplayFast.packedGroup 6 0x420428b85890b5a41b41af8fa5273e3e3c24584b30e163dea390c0ab038e0e741cf83911b8636fc28b843b0b1216b4836835f1b824e7c6da848b096636a4385c6ed06761a2c926430f82fe05640ad8a6b151e297454982b506ea1c2a0cac0ad0156018c1e5825115a20ba41e3809d038e06543ea818b0356056c0aa838906ce131448189cd061e270a385cd8d1e5a0e7c78b430f93920c3c4e344c5840604fa187c47d061e368c188cf69072a3d6a187c47d0bca0c44939830f22c234d438585170dee16248368fc109b6135c32284c50e411f56159817f0366043c0898111026a1f5c3f388091fa21f5439a87eb0f9e070423e8fc29013075c56547e78fce1f947e84195816206b40c582b3032a23ac4ef89f3101227aa0cac19511be238447688e711c617a423e84c72105065685f89e113ba275c4ec852303292b4617480f7026604ec38f8acf84822b2c8488acda5020812565c427083e4522562c0b503291c36226848708462a52363c90f121a24544898917098e148c950847d0a8e1c343638a9d8d660eaa491c451236e1302490c5e709ed202605a81c109ee03242de85e70c2a2c84356909c900b108c24340c38c3a030a3ecca65138e0ad452c4195864606520a0cd351ee1018e05580ad038e498c20292130b8e17342f8836706be42cc0a083070bba3f44031805f20a6050a031c307015602b42ee8fd122be1f6403190528bbb109c98841418b9a02ac056809d0bba050440488051242270c53082c314f524869d29378900b02ac05680b10fb22b147e84141900a0504213841f090e25720a0c0ab015a3f440a087d901ee42441284805a50225723ecc0ab0e3e05022eec5cd0b8e177405580ad12421f620cac195213d1f6603c806d013a2a743ec81b305664a2c7e8873b100a248c27b4ac9898e4e32491c197016a248c525d0b70199248e431885f203d24862ee85c90b8e172c2e6911d124201e405e92a300f206c4058806d013a080c0a180f70712240c39c80c70c2a186c49181c10d5a19ec17a8285149629349328a469247240c5358a6908fa3e4239cc7390e76414a490c09d03fa094485c8921153a2b2405889230e352b2612687d9036607641598fd10e362b163a580b510f12a760d5817b0285248e15981ad047a0abc8b28a7a8e3713dc9a9871a92432b3c56289d715922b345688acb153a0ff426385230ade0b7c8aa92668e3713dc49089191246238425884c70e354e963a5885b217e22129d1c0b5217d1f66808818a8faf1f5c3ec802aa2bf457c93f8140a743105c21084c0a7274e4c26d52fb898e4bea9cfd337215e0cc493f83330842018c8a591e3843609324dfc9bf23c627429cec1b9058e029496148ff8af223fa8a1c1fd027d064e15a82090bd213240c98237032e06748a141938cba406433786750532064c854539ba1f243ec9ccc6b30cc11c6e2f4871b05dd4966224839924b14e5e5458a6511fa486c53e539588c247029c9d29b0a8d11ae24f846aa70711249c1499d89522672468c1bd11a14e462bc83e2a197132c86543838a660e0a964c5792165490629d92c886ab16041aa513d859a44f225ac22909693aae1fe92409c1f08bc6ef4ced999a383a674cce9045e08a46f14ce999d2088c6694cd1915a22d41ba88a2999b33346684ce79c863aac69f4ccd8462089c1168ccc99a333b4668822319cd33b61178ceca6cb025415280e502cd4a6623084d0a413383468682211d01470e229831e9d4b11a49494e7d87de1a1e36786869c7311248e14d359f520e646ea4cd999b234d26f4d365269d11ae23592989bc3381c68482211cf933b611482311bc130f661e920899b333b46f4822919b130f6114822f187934d67528d35044238e29c7c46909a14e369b290a8a7170e7418d4c1d982e0cec60e5365a10e4d928d3c087234d32961ce8391194917662ec920ca71338bc6a8839b1c814e1e2228e44a70b10f47db5383888210ec7214f6f887a110c2248f6ea7034e046158c31072e30ea9c0d38107460e64652538199220e6c64344e589ca142a9bfc6831fd20d429bec4e30a1548266088223181d3aae1108eaa983f307c9048c4e99db088c676537b84924c7a9bccfd1028d4dde7b28fb1072e3e7a074c4f901d14dd601e8c2a954b110c0f1499d888205224bec97d133a275c15d8aa4a14317a485090aa92fb25f416082b713a925f64be82b513354dce0a7814d155546f614391bc9d0734341178e0c9c1f343c74182211c1d4dc60718388a6df11f426d536d9b7a0e5c6d0534f8bd20bd2816c449205920969a7828910494dae0df812aa6d33464691c33d1a454d9e84390a8a057088481553658bd213629b1c4510a294d86392914ea6bf015c0f652af80e611f4291810b255d4d760d38404a6b74c3c9988518a6b30f1c0a148d1837e06dc46840e981d20e3263dcc7b067a3bba9abc90311ee0a24464535591ee4d4e481828511e53f0e29282851f854b3602b92cca6a3010c03e470f8e1e241a950c5e70bca2452483c54d2542148c483534f904a0a143ba534d9a9e00e4661534b9de63c2419d8ee6a6931764968c0e125a14d1e213842d09a14d162f382f0a687037c07e53418a3216ba99fc4ef04c53f0e2f38fc29547148c2928aa2994f3d84653833d1f014cf64a68004a6773ccc78c834119014ce624f821ca66f)) (q (ReplayFast.packedGroup 6 0x5f407c80f707560b4c9459091229649fc7e88357041e026c1c4824d06b60d740ff895d0a2e270c53d8a7714e612c49bb46c7838e41440c64547838e018c0619213080a172c2c985c70a8e06347e2815700f207f41d5905303b209322a3c2e902fa18f480880b90756151a061c0c30ce7498c128465b89921aba2c9d27d0285151e94590528187030c262c251096b0b3c82344b383820bca061c0c304a10dc60e085e906ab4304179410d9f2e3ecc1e88fa881870f2c1ff851705c60f1c03181c705f60b24061817d01ee04cc07c813b036602c40868421083210a41aa8ca91fc2121c8398265040a079c03081fb017a4294049851f06da12a41b8410d816204ec07b817d0592145c08684a906ca4e84260835d1952474c20d820520e609940f3806103f60f7c852851f06e312cc1b892f1098a4cb42a385930ade0f9c25a8a25061e28aa2c9ca39144e0c3c519454794760f9c51744b38cb6132c11c86610d6612cc2a38a97213e164c59144b3899608e433086b3219619cc2ef84af157a12ca339cabf0966178458183231641196e28b8a851566196c4fa870f1629196e2ef84af096a2bc2257c4c909b2196c11c410da5ea02c409d80f901ee12bc1a4809306b202f48068061021a0dc454284cb21f64e6c35686f10ce61b1c3578a968d8f2b0c1048a048d5f17949b7467393de08245574371947e29045118a29061e28da086d0850ce61bb450684c706e21abc35686c30de2499c4db89b90d8e04344dd46ed8dda1c2a387c66d15691c2e4e2866d14ad1bb626485e121f61ab437884db0dcf11d410246c793da280435a89d28ce719cc5018a3d162a2b04358c209273519ce5098a8105c22a8c2ef83fd099643ec35786b10d8617142b88aad1536043455c4663899643ec9cc8238895f02c409d851706da46447f08417086a106c654907304ca08141ef81e700c207ec852851f095e151c262866315e22af458185df096513162628a208cc7132411c90190de21c64470866313c5131650d92ef143a131450f46638bc246ec25984b10ae227522a3cb05160e2abc5118b0115e617942a344af8a2e12bc54b859314822b0c58b8a05163a2c8c592820906ea0c8c74945938bca2a141878a3715762c7c2a3c573096512be2578abd120612d62ef84b516222c2c5898501098b0f9c1ba8fa6896b12cc5168a390dce28d2259c3fd05c2132c3318238895f12bc481847d25d63edc7568e451a8200e425a909a895f12c48c18ce68187018c1d581c703124ae40ab815520f601e403d802b085a107c1ac8fe101850eae184830508561074061c4c106d9018e0e380ad0156018c1e583c701860b8c2fa824f05f60b24167818702fe0eac212842b003e10bc983911b0b0e02f42ed81b3022614f21d5c673095e06cc03c80bc861f131c2f2847d09b61bd437d86c31539030e03183c7079602ac05681c704a22b44262830f0e164e7c06183ab12222434489890f08fa0c8c3638daf07423e1a1d5c063078e0c3c38580c314c60274530854714cd065685380c88187071c05680ab00c60f2c1288ad1075619cc2c9830f0186131c38585e5032a0f1c04e83670dda070405a8729217e08b43ec84b320d91bb603183ff06d2071c05680ab0796094456883ab095e07f43398593061e030c263870b032a0f1c37682b511e91bb62f281c705de4a8c13c851f0b9e1754938818b05a616bc27e88f908fa4e4a177c5e526aa0bbc33c8707120e11f447c4673826a12ba2c9c0ad0156018c1e5825115a2071c0ac818b059a0acc1d5870b061e0ba41e3809d036602c412090bf0b2609e40ed91228b2717949aa871b05de11f438740c391f60eac18780ad0156018c1e5825115a20ba40e384af00da04d403c80c303160554407802a8187070404e82b302fe42a40d9867d0162030a257c6ed027d0eae385830f038e02b405580630796094456884c5032a0f1c04e84af0b260eac3a78879038211f43398fc3105a1c86089813e8ce70acc15a818b02b221121d5c80d098e179423e84db0dea1bec361861d0d660eac3ab81c114f1164e2c9885a895f0c1418585e500da12bc42d887d10f21d2c83684c7016a07049d2822d0e5112be18585e508fa164c257874f0eae131c831867309b5164e434874710c6151e2918ac4895f11f42f281c1019a186430d861d0d3a1c1c33d86fb068e0bcc26d84d70b8212bc11685471aa638f4718803f0b251c2e03183cb12050c3e54581c7015a02ac03183cb04a22b442628367061d13169408203098a1bb64048fd08dcf0c8c1ba83e71ef50c3e05680ab00c60f2c1288ad1078e0c3c259c251038e0d7c1ff84b302b64b2426e82d3031512ce1748389070e038c27a84f1048a176a078c03d03c64014078430f832a02b405580630796094456883c7038e0c3c0c5870b096636847ac872107363f3c28b908089671c2c11980ab038e1bb46ce83a11ebe145c2c485ad20da0d7c7ae8f6f273e3d4424584b304463d143738e871fae08ec9058e568ddb05a41c983951b4e145c2c485ad20da0d7c6d28f6f1b36122c25983d10dda1b4c1f9472185d236847ac8cd10736420428b85ad20da3dac1118e8b03b208f47f7470b8156071c39087d5072e0e648408dcd0a2e10ec2c485ad20da0d7c6e7939f1b6e122c259870b1b591f5639080ab038e36f47d183a30876) (ReplayFast.packedGroup 6 0x6a41265083860a0c2c7cd4f59860a0c2c6d68f5907363682831c42f083a146a6d6c3070616416419d8f7b073236b282ccfa3073237327cdcf9b1ec20e5c7d747318ed6007c18280170e6201f40398ca120b2322c1cc8c34a0b30e541c88c2a99430c141858c3119420e7c64350438ab22a52820c15b223540de18283071ed2322c81ac33f1e91409e263888a8e5312a4394501f816a222a806c82f229e2272802d2250e4a03940824fff89ea0e1a1eac5db07aa3a1a7f7c27f08da14ec8cc4fdd812e0d627e8c495092e176a7e1d32725ed3ea6973895a8a5317ac2b243378a52042c19b90c29f3f29344ad828314d53e5e276838c9f1717542e585649edf3dbc9c18e1f086e38727b5c50f0a2210ca7b2ce370a8638ea7aec52f077d3d4601f83169df710ec22e920e8793045429783c9077d3ab60848a428d0b4054926437786821a14924430380aa0c0c14885f706ee4602749c23324153a3e238902303f53a3609e9296894b026425282189d0f26dc1c64e578846106c2434e4588aa146a71ecf3b07463c6a525c1c10582029452542b7856e42aa26ac28709a9089e11384b91fba4152718c3eb258538be9b090229c571064214851a87730ee47e04e27873a4a426dbca411f810a0608f853b03de0a02512c5b90202040c09990968e730e440cbc449252103360228a24818f031c0cb80cc8a9b179433c867b0e0e1bdc39c854c9b6b15ec2f69139059a0da42da4d9b838235be05a903724c9354e2bd90429a83105c211851a9a6b0b248234d1b82b64b2432a8363031933ce10a8ce981224c7266fc5310ac931ee0dc90da98b703a48a7425781ae095a626c483090a10ca621ccdf043e33ca592c231199d2c8e21d93869643108420c8486818707640614b15845e2c5258fc53104f92c7629890b8962f33a47478e1f0442346a58acdc91eca0e647cf4b1389964bca381c4470e064df2588c44b09812c1e5838d71072e35ba583c3a307323b1a204c08303d72c1c204840703d6082a583cfc1160e19042068fe504152c2e21e928d21e647f2583d1d91f812c160e58142960701cc0954b01816644d2579c2cb20dd2b1617484cf0bb5058e0b18ac48c6b18d42cc4af18b3243249a24709850a1c22568c1650b0a0ab2567c46523312b2e5e69171167d2a76184845115392b160af802a95870a1c7ff458182ca43122bec57d0b0210ca560c3fd07f22c2255fc015004e03f255ec01124952aee2318533086500061fe83f900012ae68bc842323352ad61ce8bf4956728bc557c16f155b1a9c551c6d107e12a7624c8432953700ec51786a1062d0d4e1fe83f9010e124c1a94a27946a289c51c4a5da2f22fc252bc64b2135290624683b880031a4c14886a50d060d340008316945f0ff41fc8a2e94730fe451c4a3f87f20fec2718378947b0cbc22f81ff171928ee1fc83fb09c60e4c51d926d06f128ee1fc858f07260fba51bc3f907f60e5c2718a370e0928e62c783ee946f409c1bc4a3587fa0fe4245834a94670ff41fd919c945f02141a64a2d82de0fc2515c3f907f6034c1bd4a29869a289e7f486cc944b037c0154a2380aa0ca212bc4e704ad2886245835080eb00bc03a4663816e198a50ec2e70a62176a4f7c06913dd2816297855e940701940fd4a0186823e2a4face851d1a0cfc62d49f39a2a347c19d8d3293db27b496b8e2693df11c419a49ed989a310419d8c4293c314dc1e049df854644b24eec4f304c1274e53d8a731377140448149b789ea13c42ed490d8726385a275c3971c5d13a627584e90bb5241e2bd82b08b2f15bc1f3859685e7070416182f291db06e482048eb83820ad417948df816e40d2295c52d0a5610ca3ecc2f5033e19e431587d8901f0704141910514bd1f9e0e087e68fd74a6c35747e7a14e032a3ecc1bd225d18b6316934e8fab17ac2d747398b82136a38dc52f07811c3e02590988e170cc499b86fd88da176a376cf9d090d0bbe20c842905dd1b1e2298fe08cff31ec77d45939f9e15e450a85ae8a8f17c41e5840487570e441ce8fa8871303e407b82e9212206cc0ab905285df15dc9a041418282422495940c383ae0932031c0c3049e151c1e383cb01860ba403181c705de0eac1c480f7026603e409d8809212206cc0ab939f00d600aa1c4c18f0312056416942ef8a8e0ffc1e383cb0186018c0e391390d8e063c0c4927d056606b40ad815702aa0e2437684a9097a12fc2d685a504361c2c8a1824d0b26175426184fb12061c3c2f284d90dfa1c6c33f84b305dd1c6e5338a61061e298a387c8191036293a385c25f24e2175495146ed8186018c0e3854707960f1c1ff91390d8e49f40c481ad02ae4e7c03581550dca1bb4015807b027d1bb60ec81d7083e10c4126851924bd01ae03c806a8dcb0c24182836c8d8f0ba407b813301f204ec40486e50d8e0c2484881b302b6055c0be83590aee16d2372c80901f203dc17484bd097e2b3c0d9815702fa086c372870d0a32081421781f120a51b962d985cf0ba24a8c12681f303e21ce45d9881b102220543fd92fb10191b1e174836d060a3f848488455036605f42db4593a1d60a022a3c0c305d2018c0e384050b92172c2c980f701f2151c98181151c5641642ee90910dca452c0ad815720f2414c214806923c5151e0e380630186484c20285cb0be2171c2a386c70b26)))) (q (q (q (ReplayFast.packedGroup 6 0xf7445c47538c6e1c5c44d86370e2e230431b87170ece0ff431486370e2e347c16e84c70dc21acc0a681b9016a3f3470487971f0e22c484f88888e2f0b74314830706120c2c2b885df0e2e0fac1f6889f10721d4c451911b07ba06ac2e7888b203e409c1e183fd0dc22274359909f10f91c5e409842f083a18dc28986290a0205a40148305002e0c2c364c103210118de3d482dd0c52221c1fc8573115218dc41c887d116e228a31bc887115218a416e85730c6e054c1f487750f2615cc1fc82dd110a21fc2f284c70a461b2438b4793910e18dc1f4928102d210bc20e85190f251dd61f4928102d20fe43148029060a005c183830b229e3e1c3ba80fd01de1fac6d68da08c6f22a431492810c6e297c03187b50f821eb43dc847d064621ba52fc01f002e0f3475e463785ba221c2b988a92502054c1fc8629060e0c2c8a78f870eea1fac31b882f8c521d4c451882f11871794431c47d15851fae442874b1052179426380b510c518de00f801700fa0b743f580b5037a01cc45e883702120a1c31b8a5e917b0c14183830b08fa4cac646839119451dd61fc86290f221dd43c088b78bca22be263847d1fd922a6454874f8c521ec43a7806324260f343c28879112a0e942f2847d158621ca454c8870c52007c182830706120c2c44583e9112a4a0443c847d26563e447b491bf1b5922960df934e91330dd444748398c520c1c1858838910f18a445a85e5113e0c1c185875b25022204448847d10de0c8c454914f1f0e20cc561878c9073148c292900c8f870c1c18585230a4a32aa3b1cd171a5a0e5c69e4629914a10bc20e8887250218a428988c30ec622dc82087c307da1e4e0148305002e0c1c185932d21063d6407e813b209a40dc1a0833d10dd1d8e31488c3085e10742899281110e229400f8305060e0c2c1f38899115e1e4c99690831eb246fc95a87628c53221c3d488b7113222bc3d49281110e22f4864801f002e0c1c185862900fa20e48a78c928c531e4c443801f060a005c183876300fa01cc31488539916326419d8cac8c531d8c0de80b502120b7c3d488b707f222941f487c31b6a214c0a98eab0c020f4431490dd194122be452830706163e1c457832306ea3dec1f480630f853b0641480730e7d3af603e837e8feb0b7417087f49d1302d43d84e7f908201cc3a14d1f860e0c2c2918d1e9cb720a423e88368eeb10bc20e842b084a0c1c18585230a4a1e248a78774993b18540624c9587f60fe44544c93860a0c1c1858c93193a0c8c72d8c951d1201cc3af8e7f0ec53a26182830706161e4c3c88e7f88fa4cac1e88f7c992b0c1c1858c9907a2325272dc75b116a1e3495788b6993b10bc20e842b060a1094183830b0f1222bc3ab88ad115201cc23e90972655324e217841d085610941848c9306461e244578757115a01cc23e8c9c99270c14183830919251b1603980b5037a042c96c90a30d893966184830b1e950afe15f908c90e70c1c185882d229e223a1e9c307061621ca0a8c15107a53826183830b021604248554d1f8a4a42aa655c8a9229e20ca653c5f10809327e9709068992f0c8c8654c898bd2136a0a3cb1d028e08042b24c679c1239fc1108d0a98ab212c2c088a88d53010422486a88ff308bc68246a9a3ee48ea327c53104f5095e135864f04ad199e42d87f88c9f199c32790b68ca73c8419d8f3287030fec1fc8380881300e4204437f885e00a41828307101a25740ff837f04d2194c7798e5b04d6098c760465386fe09a41828307101a25740ff842f0052194c19e8ee71cb209ac1318ebc8ca70c14183880d12ba0dfc13481ff085e00a46398c5504d6098c633437f86fe0c1c182880d12ba07fc940802508560c241858c971956322419e8f531eae396485b8f610ca60f4435491971d12086410d823f162216042bd85eb143a20ca644c307101a0c141bf895d256207fc1858c89193e315486d8449194d325e1bf8305060e20344ae92b103fe0c2c2218c971912327c62a90db194f42dc329868b06360e446534c97860a00cc19e8e59216e3f5c3208aa486ff0c14183880d12ba4ac40ff8c971e8e396c2248d1f1f0a0c1c1848f7509160c147a3803506163de47c09283072248c418d86831fae3fa48988351081e002c1bf4d1f860e396c1858f79060a3d1c1848f7506d23e0468f839125221a0c7eb8fe9226210348e550f38be2433a875c87f1c620dd443e50db806a010462450c9898e22621dbc3b700ed43162e785c70ac1430e1e89196a16f117c9af4dbb9b763d9c6e583991f4142ae41d914f11613e1e08a830706160f1c1de4f4b8f1a16043bc4e3186120c2c42085811101207e40f88170bc212c41638e3090e71cfc8a787568fd71d7c3a5847d0e9e131c183830b10de0c8c3ab914f22c61cfc3a5847d0bca1cb43f592d290df0c14183830b1f0e3d2c1c88f7c90d3230442b889b1172230c3cb883b098e179416e815307fa02d42b98863837a488a42dc24f0e8d1ea6184830b24091cc63da87310f591df67978f3707223c720a0c42f0052107418280170616040c28c81408e8f1d1c3d4886310de216c039877d03960c1c8b1854710d20c3c43950a78396151a3d4c74710de218c26380b50f52032c30a861d10b61ab437d909f0d5e21a4439909d8a5e0f1498147a9837206f43d480630ef9425e1e88ca2a113) (ReplayFast.packedGroup 6 0x5c1b782348b17054c0a6888120821eb22c0c10d04ce1356103842f0052132e132864e86df08243eb4267804a081c215821d003e005c091807d085e00a41828425060e099c0fd836f0e8e132c2c087430e961cdc39a820909aa162c1358e49067a392a2c5c305060e399c19e8e648b031fc4103836f0e8e132c00f842503f600a42178267002e048c03e858100e620322c0c0250856087426a87ff04121f2a26acc5704d6314a265c01f004a10ac10e8017024601f44108ec10e7e1fcc26587a1015e1f3c10480a51821132e20e842b096a20ec3e784c1106e08242588c6286df0a0c3fd4237837e043430a909d10620fec085860102a6053441990410f41081e1b782830ff61cec26a836f0246204410383070616453c00f8017102a206c3c985e9046e1bec26d847500fa07bc10242378d66427c4064207902213541b787f1040e17a440d4207821a0b6c0df830b06121604183914f192a132c40a810b0b16205c11b814f0f3e081c87c86610d661662103c1230052007c18280170616081c88185968b33203484f881a846f132c18581bf05b6048c014801f060a005c300863b0cea197c25982370566081c8308597a0c6204c080807d101a01cc9c0458b829606ac31d83b70cbe152e0f3823889ab1cec05a8810876f14c413f436f86160c242c08747043204342f982df0f3e06dc3e5873b1036029440f42df8592497210cc747059617bc42d857b004a10ac17d81a504320aba16ac035076d05061658250821b043416a8029003e107400b81411f0e0dbc3c387791cb20b7c07e876b25020fa403e87811b5a40da1b7c1411f0e043416a86290052007c20e8025060a005c184836f0e96210443c81bd05be221405787d7098e02d426a85e506da0294394436f82823e1c00f801700fa0dbc183830b229e04343d4862900521074940882f0a960b7c07e84d501de162c45a875f07d201cc61a458b860a0c1c23e932b0722368a2a5c2d50c52213c2a5874286df05047c3810d05aa18a400f8017250201f41b78db5108e210442787430ef2152e03988bc86df05047c3801f002e01f494083070616453c16a862900520c1407e84d506de1e1c72c87910f020fa499544d58052005c07e873086df0b542a58305060e0c2c65080ef1b5236746de833d07d238c216fc57b0bda0b3431b913c8283050416f810d0f5218a4185887911161d3c448889525020fa423e8fa285bf050408687a9111622644484141821a1ea431482df14be3344940836f00c60504187889c828318a423e814086df0b5487542df85be0b54014801f004a005c1858a5f10fa38c43a58063015e1eb43eb83e9014a34b216fc10d05aa18a4012801705be0c8c44e87eb10961f8c3ab8db5250222b43dc80af08fa0fa40528d3885bf0c1c1858f79079a0c2c1838f7b021a1ea4314806325023df423e88a3116a0fa43e0410d85aa18a418383090616199c3cd810d10ae160445c82df11620dd44609281111211f41918f7c85bf0434185830905aa215c2c088b906de1f1c0a7879b07fa199c3148307229e3e1c41d879705be042414381b701de04b405a876686df0434314830706161dd4031914f0f2e230441d87670bca218c444410d8cce0b5436483ed0ea60434364866707da162c3cd82d50c520c1c18587bd116a1dd403184c7229e396441984d51c610436314879b07fa177c2b7842f083a144c333850107ce30042c585970e2a1ed438b836f0dba14942cc879d0219162e364866707ce162c1f686290a02177c3cd83fd085e107428982d5250238c43a987c3116a131c23e8c070dbd1d4e184830b0b0241043d246c98cce18a428087530b3215bc217841d0a260b5418283071c624a0499645998d9210bc20e85130cce18a42808c010e2e1e6c3da836f0bbe0ff416a830706120c2c2cc87150dba148c29282f10b021f0c52f914f021b18a4184830b2502396c08647eb86120c2c62a46c98cce18a42808667085e10742898029060a005c18580630d911ed61838f888ea70acc3da879d0cce18a4280842f083a144c17587531f0e209478847538cce18a42808667085e107428982d5060a0c1c1858fa725024cb43a9479d860e0c2c8a782b30f3a1ed682387468f3b0b143ba879e8adb15b42b586da8f3721e4333842f083a144c16a862906120c2c44a92811136211423e85010b02043444846679116229c185830905aa211c2c0889f0ade18a42ef866706160c2416a88470b02227c1fc88390c52228c457887c8ccf0b6c17086668ea721fc1ba8e308e2f0c247ca4637a27616ca178c3070616212c8a7882085ab0b54183830b0eea018c8a782f10f0e152e417887c85e30b54183830b0eea453c03190410c521d4c00f8425002e0bc442d81fb00fa2b32178c57105d60ae441282f1038206fc39642f18a02177c1788af10cf20f9c38387c30a950b5638b842f083a18dc28987b50ea618a4280879b0e8e0a3c18282b906161e7416a8f308f3b1d4c3cd8747057218a438b87b50a0210bc20e86370a260a3c014801701fa0b5418283071e6a3c9478f813b190a0cf43d6479b8e2e0bac42d879d0ea61e6c33687c08f27206c26388108ea71c5c31b830706161f1c3a9914f0eeb018c52f47538c6e1c5c3e39041051e018c43487668e2f18a431b87170eea1d4c2f288c08eeb0c2418585690ae6)) (q (ReplayFast.packedGroup 6 0xbce37b861b03ae131c39384db04a701b43734237920e0b420dac5e305e5030e05a87e681631fbc12787ef0162018c00e801500fa030c0eb81b5040900a60e085e9005106d60ed841f03ae109c23a848722b2193c1e28553036a21dc44188590efe209c141921a836b06d4449886d0f1e20d445581c100e60a0c1918336836b06d442f8783043220aa0dac0b5098e10740da88230d6a219a0dac37105660ad426a87fc8187076c0eb874d0eba1cac263824f0e8a06fc102880908ea193c09482830e7902c63f7824f0fde177420f8023084e00547f080af036a02c424380c3046e21dc3a487ab1106094c42c4237846e1d34449885f0f5e225c2f480a508fa4da45254237846e1d743a2872f0ec2131c23e90a0846f07641aa886d0f4e21c42638237014a11f42178cf1044633721aac0b506e21efc45d80a51241030e218841f085a109c39987db0fca1f4c98a87e9038217941aa40b1836a005401180af0862007420f842d084e030c1e283cb00fa2afc265858b01621ccc3ed87e5262a1f842a5876c8b171ebc39787bf0ed21eac3db854b864601cc6cd40b18862009c833841f002a3f842ee854b0b1602c443b874904a6220a2c5c755111a094c455454b8e561e3c1298782816307642a5874d112602940398c3d0161152e191854b0eba1d44263906d01de42f41178cbe8a9702940398c168997005401180af0bba1d1442f87d30f4e1dec42c8867014a01cc1918c16836b0acc26a859f0fa61e9c15d883c818717c400a8023015e107c7f085dd0862009c216854b20ce101487981b5034a06a426580c3098617441f0835906da12a42c5859d271a167e3e482b505821e8a2cecabf0862009c83387bf11421e3c45583e51165162e55f8431004e419c3d388650ef6219c1f2886a8b0317a40e090c12169152e9ae871a8a8f07049a744cb83b607640d281a909960ac226ac1db03b20aa415581ad09971744061442f816a2b243d3887108571794476442583822b22058c1c1217e02c49c684c3018510763f08431083e10b421387db0f9a1ad498a43e581de49a2129c0a5274505960b2825287a71334126437f8b3e16ec2ce431986461ab436083730b824aa212ac1ed081e0952185c2ad0552128c927430992b612c44af43078aa2155c2ed4305a37e405c02d80590e3d0bc680a831684cf0e7c1cc8f0284a7076c0ec8585056108de0dd81b90e8904a62f49218821b043463e833f1e39043619e833b190500a6860934e804b01cc3f3401f837e18b43c54017803e005c406401f825204341e58772802f007c00b812300fa00a418280250e7601cc6368c750722204a11ac445063108767008f0b044639da10cc5e9101d081e19f8ee2834731bc19d8c7682f30cf41a08ef680530094182830706163bc4772833d18e10096012810d085e107401483cb06fe080c28d85628053081c014872d0ede1e5c3c881c1058612c45648784804b0094014810d02520f2c3c84129821a007c00b837f21e601f2012c207004a005c2f4821903821ea411a80af0252068c33e86330c3a05e41bf87cb00da032c5258e8882f3081c0e08029021a0f2c3b7878d0f0e1dac16080a5029e0fa40bc41a3840e17a410e84b28253081c2f481290df6454425486e4825302d4086909d0346081c0e08029085e107421584250c3a1acc065909f00da04a43c44235821a081c0e085e9034600a490983cb0ede1e146da90c111d61de210ec7dd05821ec210cc029021a429c3964207840e1d1c0e485470219081e014842f083a10ac21292ff00521e443a3872d10b61dc4103877918f619b43b584b50f2d081e01487910e8e0434396885b0ee202cc26485f304320b7c3cb91170ed5068e0148781214e0432094c3cb06fd0496264854a8053081c086802508560c24185812910b60a0c10e81251d8207bc1db864f035606c4129821b049a17441f28e7f10b606fc014875f0bd21cd415a875b0cee181a014c85b037e0b6c014801f004a005c0398879110a162c1fe80b50bd2068c33e88eb0fad087642d81bf05b60c1c185821d046a0f4c13382f110e6453c11b426790b6212c418888f115a17a486088eb261908d610e885b046a1d0c42283231b36213a11ac85b037e0b6c11a882d0e7e08de05a8237019508d6086842f005207bc265421d90b606fc16d830706162104414874b10f2453c1fe80b510fe162c11a4129840e0c1c18587f504ce453c094821d10821d2c3fb887f0b1606f405983fb046b042c922421d84ce043410e81ff09a908760868267040e10bc014821d04ca2c7a10ec10d04ce14c411a821d0abd08d600f8017024601f43f8812904ce081c3fa8234852730f460f428b869e434c3884235820e0c1c182830b229e0b9c1348207021a10bc01482650c9e079c4f6828b0e8e06fc39d87ff102a02cc1a783fb0c2a186c80c86010cf608d411c8293227d0a2e1bf810d0aae069c29f842b060a005c18382eb05f648d47b78581051630dc61591b118590a2e929828b0b2f19ac32145818362069c512421d8be20432094c1290e6e01cc3fb41298b02007c00b812300fa04a40398025040e10ac10e87430b2e082439a45998ba216ca2cbc1ff060a0c1c50089f486df0d0474a41298b02079c0928129060e0c2c133914f040e1fd4420874b10fe02cc1fd858b03461984014801f004a) (ReplayFast.packedGroup 6 0xba609981390365043608682e91e291e8e6998c191a291e862d985cf08e61aa23cfc08d061608523cec08b015d1e6e1ce8f3e8f331e3c2604797824e363a3cac5cf0b8e157a3c9c79305860b044d9479395c60b1c4d042498896126c1244791824206ca174cf23068231fa124c4c105d2092423384870f1f14ac35a478d8b4e13a23c5c4e908650ed61da83328f1304d409e81b28f0f1b9c0d9463581ba00aa2b7c14f0ade18d23c2c8fd119203bc46740eb835a06c40754783a44a098408b876e8f031aa42d7477f8afa12323bdc903140e252a3bcc9bd13821dde142890287c3058c1f047758afa0f723b9c5d109f61b223b8d19f03b91dbe1db827f08c6121a3b6c44724a51dae22184471bad16ee11785ba8ed3122c80e4767812e024c808476589e6098a1edc3db09191d7e3af87651a4a088474b4765844608bc675448d89420d621ecc3d90ccd089e24682268c4315f41f144d981a605bc01b84d90c4203d23b0c72509ba40923afccd51c5208a46f2475d9bd6336c1148e3e82c305840ae802a8eb7320419e8f208eb306a4868475785ce044c0d94147879617c40e585310226051a3aac29b0e491d4e2ed806724f11d462f6840486ff14041f6837e8e9f072c08a93588e9b112496a474b8b3e09323a4c23b094900c602a833f024e00c403b4747a10a49041c54745804204023a1c17b03651d0602292a68e7f1cfc3a08dc3073a36723a0c3910726369a39fd36d1ba11cce2bd82cb0b651cbe298855e8e5b192c929470388a238ac26046f1900a144a338c52b0ac119be0bd92a68cc3019c19a465d83ae16842d384bd20ea10ca31dc039006e351a307c6d107dd181e25284dc8b8b13bc90045bba13600e4307459b884614622c3ca670646298a2b8c22f2059139619e902c89b708a488644d99fd21adc903443180661c0a217c22323c9109e9158358883b111c27243bd8c9647b21ddc43b007e0c6a079d00f007e03ca1aac3650b690cde05a84c7218d0bce303911311bd0ade1c684ed0aea16ca14cc2e50bda15ec37e4297837a1cb2136cd4304423aba0c9c4bd097e14aa08cc3bb02320ef20b2c5790b5d05062978560804f08a4723401d9482426a00ac42f032620640a0816509960b240e682e3016208cc9a38431004e007420f842d03ae109c00a806300fa498c1028ff90cc2161c08092f882cb1f142f084cb056602c43cc866d09621c643d186f302ca1bfc3dd83550b35064e058819310320504119934709960acc2188027085e0b8c16782cb0bde1ebc3cc87a30a9608243dd939b0af20d242ed926307ba0ebc83341938282206426580b10e5e1d341368765059e0b343a187410e6608240c9939b0ad215cc1a490b30eb109b621784cb01620b243a38732828302c41198819268e008c00e80bd028209b43a687410e66053405884c909960acc33682090eca4e6c87c85ed0692197480c866f0cea1bc414c82b70b7615a42b9874509b21d6417181cd09520f742ed92630b5e0ebc2c5426d828220640dc833704da029439f426d866e20640a087db0fda17841fe87d10ae205340dc80b10166132417081db03ae0bcc338863b0b8a0a5c083826d09b50cde40c81410e921d3c0dc80b10166132400e84270e960cd43a887db24c61d4c06580730eda0cdc8b1841c8ea702c42648431083e10b421386150c3a1ab437d909f0d5e1f841e292fc8ea317bc00e8427066a0b8c0dc80b1016608cc9a384c90862029463d90e71086185430e86ad0df6427c357884910a214bc1e285db0af24b723a7c0b10fa631ec41e474b837202c4059874b0192185480c903b01621d3c104883e8e9f009c00e8023002a1f5a3a5c027003a008c00a80a50fad1d2605880b309960acc013801d004600542f487370fb60dc43eb41418e92207426580b1046605023a4c16510321d240588819099202cc88b87c88e93178426582b301621d64399856f07d612c4810474389960acc058885f10ea0b3441e87d304124e6c87c83490cba4b2433790bb10d519863e4809d099602c43a1875d11261d2443682c9109a082487c866100c618743c781bd21cd1d2605880b309960acc27b92890bc6185445f9019059a43e4104884c8e8702c4119809d0f92094426580b105920b3c3a187650e8f19b43a0474389960b3c164873f037a018c05887950cda1dda39fc0b121ce435430e88550df61c6239ec44d0a35019e03392768e770fac9ce4737814a13da39ac6c1031114ce87f8614825f067c09743bb8776447c29982628e6338bc4f792408e5b02d4085807306323272395c1bd00e61ca681e86ae8e2f01348b946fd88d21bf200bc0171ed5033600b80cc8e2b005c626457d802e15f2388c0171575058e00b81628dcf005c536452b802e14aa1c4c01707111b9600b90cc8dbf005c82946c9802e293a360c017220d1ad600b90288323005c0c846a9802e2eca33bc0171fa5047600b811c8057005c0154433802e10ca335c47d22c1199e0d785da8cbf0e4435446558992322205dc0691d1d01ae05d806a8c6f11349ca459d847e1672319c4451c4d18b62248b228c5310f49294601811a277a2cfc017046602c4848459d893e4c8a2c5c4ed2419152e0a9913689b709e43e644d58bda1952217c42f0161132e0589047085f08cc12843e7807646221aac3e70f650cde0ed81d72109))) (q (q (ReplayFast.packedGroup 6 0x4541df85c9154d0aae84782b68553484407482ab055213d49654ab79c7a3642553c5cf0baa1f5a550c18f20be48e254ac341205929b61ce83911c69297e1708b00949f421c26b45d78b9e17542eb87d694830e4c7ab4a31920625541448a62940f240c5328285149114d629a90b8940b240c522828514c128060098ff093fb4bd440b452f826608269939110840f14bc96341a39462082455b4179840e05e40d149f595420a0c57043d5875e0f524f0c01b017a4b424edc7a706de088c4f6483b907626fa4b7c5a3060d1f1e530933312051f163e38d750f8a3612424d18f109249824b0cafb12e20a2456342079dd6081c636487f845a40b242fc1b110bd206e2bd82d0857b27f44a042b5856a25bc15e89608e23206c219871110fd26764db83868eb71d6c78c48ed9dce40b47004597803623b2146c28d0b2e078a479c9ef11e5261e02692868fdb168c3f685da8e6f02d439b49818022040a4bfc1d91175259617c87fd0bb525260d490088fe311943f8493b9bce335c1148e328427084c12649398bb63e74268465987a219621ecc3d90365248629a827e91e74904198927f08da09fa15ac2c3056a259229ec5db0dfa14f2476c01902ce0192475c53504f5237e80d821a804f33840138df0916b127c2519000908f2af4888450d8a1a22d44238e06908b08946ef450d916a211459245078a1a102c28348c1a2a23acc93248b98cf61bdc45c48bf847e4c7a45ec4ef053922ee2aa854f0d6a13a439e48b98962135a45bd2d104c922d667d8df7045e3b7a459c22b1a7d22c67418f3c911f10a444748af872a3c5a425cccd10951e4e3c989ff13b60b144bf48ad8b4e16843f143e387c60e32402c5d51009220e132930f24dd21e62dc81008e7f21e439f83a1110522ae2f885ed0a2d22a62f88cde914f175c2e6855e914711447e885a1098121d62bc848d06d90f661ec8874912f17ac2af4889a566225c44448a1a61e13a2250c49d0941227e0b79120913b123493d8a1c91370a2448148998d6a1ec426542c7858e0b0453748938082224a44bd2b324e60e7c7d945bf8b7e437a44ac5eb0f491f8e17387e290ab00ec42a4893807200f465e489187223e8240ac5eb1029223e20d84c0911b3f9c8be488b9f5a3d8419d8f8091133dc41d08f688cb31b6432c91968cbb12fc32e473785821cda204c22108110e260e1838890b32164985442f888610ba335c5e50cd5136e01d84da8e6717bc39944138082454a035c11100d50c0e2098302910f3d847b383a11b3d221613e871d0ced220e1ca87dd1ebd1b9638e86e491033ba477a833d18e921fe4db83be90fb005c2b0438384be0e0c1304879a1021f6c845873e90ef262c53082c514f521d60718e8690e714bc2944871a5da240a3ebc7d70bb521ae4e8886b13810ae615c893a90df4d2412f48158a5620542d085da90db13a454a486b858a25ea434c5d10b690ae64a482b91271219e1d1839b1e2d08de11b82d890cb45741c5858490c745ec83a44d9872a136242fc1ab013619da42dc9890586266215dc2bb1311216615a82c1130d215e67d8df7044239b23c8c63d0f21215601f8cb48a6f14dc2394385870a0412428ce6f19fa08846fc45b18996005c2d8484f844608bc678484da2e2157a425cced188608941158dee9093128c2ed484784563422422c22d045e33ea421ccdd045237b21dac067076a06ca420c795140a1c2a41fc7e106de08a43d3483d9bc220f41148e0e907b333c1118ce48ff33c2c3fc8e009077461c16082c705762a9a41cc3c5106d1c063808502906f0d74200939126e120d629a90a4906702549554831873a163c6d2482f824e0e8c1d08c8a905b049c657839f192103ce1d180f29057025410d482988962032413ca13149a2a045898a8e904b26044a54823888a11244ce8e468f9b11342d186ec8aff0ac42bf87cc9043112c8e993a10b561694376481f811e129a40ec5d50b9615822c1c57f0b061c5240dc46513c120162e7880490333bb463c833d1df1205e81f8cf2902b14ac2ae48138f124a5a408c5ad08a220367e884c0901311bc2af853103f51ff625187fc900b129c29a45858b0a4aea296c52d03f51ffe25f84bd0a691ede00c87b68ffb0a8c10b47fb936e419a3fbcd330a8634da3fac0a513291fce2f9872e8fe3019c19c47ef804202f23f6c4e90a32105c29e47eba0ea280a384c5250e111fa696d83868fcb10f407847e38a6a176a3f0c7e1183a0d0469147e19a26346419f8c148233180c08c47dd873e1cfa3edc73f0746420224bc4970afe10ca3ebd0fd0a6e10ca39dc5df0e751f4e47b88c9050623ca3e8c341067e3d147a783931e911f3e00b92e28f9b160c21947cb9a4e347419e8c208f9326dc90647c78f8e0e7c1d08eee8f8f3ba41d18f108f8b0e746bf47c387460e847b047c18dfa0cd23dfc7bf1b4630dc19e8dae8f7f1efc1a0833b18591efe615833f1b3114d629c853508651ef60b183e2894312842ed47bb9c6e386419d8e228f73312471b83411c311ede01081208f6b451c0c1817d0f211ece1508095248d1ec62d285ab0bb51ebe8e98ff9092e1e623cbc79719011eb66358ed1067a3b4a3d5cc1319fa0cf467f4091812202f23d4ced91e66150c79a47a799623d34647833b19350dbe4fa87a706de31723d3c33b067a31823d2c52b0abd) (ReplayFast.packedGroup 6 0x12d4964887922d23e3c90989c713960dd44e48063078a21c243ccf270b6e38b47ca92c90b120da4694822b19aa138627089ca8ba72f8c9098401059a061c6948e2d04423a6c923849b2126004451245699f2638b4116822f1e4e061c69444e1938613f44e689c10bda271466f84e119ae16ca270d21306ca12a427e89cd138a131c4e085e9138e0b6c200858907f20f3c2b485d30b4a15d483c84eb06d2018c46d893710f21f644cb802d09c22aea66fc9c5138616dc66bc2b306e2236a66ac4b513a1040693184510896158c08084bf05b20b1c3d489029603240c49b89cd138626d465b88da9263466449849b78372029481745cd844239ea229cd1704423a2a1e0d06709e90af60b9897a82030af422583c1049e11442b184b506d22104102810108a62c044ae89b68783112c15e8205020209440f784510896158c3bc8004857b498c08084510896158c229841f0836071c8ab83690b921734031868f22da4a5c39a81ab0782419c00284f5057904069318100960342bc58087250175040625f841708961144229836904a2158c0808205047607c40f78063066a25340bc89d318cd0406128836903fa04040c78cd185a605641c4c1c70311040620f810100f20e22080c04508a2112c2b1921f0202449c99e438982620e22666c60322ba44aa65fc83923a532f62a685468a4706fc291828923bd1fb63f68516996f02cc264872a996b23cc98448a5851222923ecc1bd00e6179c14487d90fcd32c60f39240863302d439383190c2932be38e827b09de10ca49cc4a1127130b64ef8c2c995b0c8c5474499893248d2449ccb71992088c65a485591262152655d3670ca921f62f58193097a21f2652cee723d63802651ce0323d63ba2650c39d23d532767738e391c0121a67e48f068b97172c4344c9ba2ea24c264cd39109ba0b5a64ad3311611324e225878f23a532461c8874c97670e7c8eb49b793a62eca1c7c9b70fae0e3a647c5590de12a9e02c80bc8a6f0eb429b47d195f22b1c576842512351ee62f684bf154d1e8e99d87a304561ee21d5c8910fa20eaa646d05d06d90abe9d0923f055d322e2d585a5097a1f5a303c7fd0b3a176a2c2c6070b0932261d8920c83db11740f64c8782ca12342d74c858ab21c32294c5630a52146a640c6fd067121368b5884c98ff02145104c7d9ee632cc19e8f8c98b7316c81148239376274229ec5a10b4e14f2333c667054e21220a4c823029122be1cf88ae98f339e470182231e1d1dce11980b1075a27bc1d9877304990abe26582ae9133134444c4c7780223f8a63acee904ce35fa390d17b0e4241ec5014c6fa2f63f44637481b8b5e206c2db4c71898e42f2637c5ab0b4a1ec41218abe98db4834635d30f0ff5318e4f28a1b15522be43368afc8b37105c2cd4c618b5a1c0a589c57925b510c61cb843094bf125c1e1497d8b9a4422435c97d20de21da3bbc77714990b1e163886a87bb0a4c58b833d0ebd039e1ee85a52571025e07380968b8f173c2e388a2884f270c4e289c9137a2c4c4da43d793da1f84115810c812f025c1eb84269483210c149833f0ebd1fc63f88931a15e08122a6c47d0a99209e23e8826909f08c466e484399ce210c4278ce6918b088c67a48a7837a297a08cd11f0231216e67182211c911d967aa8d1d19223884042822100a607aa163c2c710b50b96172876481f705f407d45398a722b123eec8c512611f6e1ca8ee4848f005c2958ac48123091c04843ab87562902075c24d01d61d2a337c1af0cdd0cde2f08336870b1f743ed415f82be0e12420c2c921ed081e2f88206842702e4109424b893e092a1edc09707b518d60ed86348f0713bc3c1401d88860072417c8a710811f362d487cc905b20bc416456f87d615ba378c44d0de119be0d2866e8b6317ac2d847db861a1f6a3eec30d0fb921e67e28879031d31763a2924698af13742bc8357248d3156041877098a730740b98171197131366628d3d073634b23b8c0390ee13126373818c988707cc1264c3d83de1d2a616c8bf0bb5308612780bc983f0da40c74c1d9ae63b6c0b78cfa94a73c14777427d90be09f242bc23f09a1211642b822b108910ae05a84c7085521660f782508577216452982bb138130662f6908e8497092c97a4c17848a09422ebc1ef2481125e2e485d6855f125c157489191224132609c27b04f217249ae4add853a0622329c6531e31060e0c1817d0c7924361d08adc8c5b24343168e21087238721ecc3b1075e0f62608cfe51fae1b64742920b1c91149629281091ff90b96172825e980f1b441fb4c01837a43b25d9ce3b205a3d9a592c5a10b4e1bb23f7c723250e1fbc0814b23806a00fc6114b1b81be0f52584c8a10a312c06857900723492bc68388f1a8c4341cc90b84230c412b761ce8d86959b365c1cf8f1e92532c244948add084a2c6a370c4c90dc12afe55f85da95933f449c785da8b33172c2cc4ac390de4dc427d474580221d1255fc86309a12aee22385051f812a9e35485b2936326c44d088d5084a26ba536c5791ffd22962a688a4921b18b4223843d1ee113ae2758a6d1219293e1e2833287570eac52744f589ea3e6a486c90d1c41293e7ad83931ee11e6e3cd8f1c89d739042758e1a94833ecc7b483971f4522466528c870726324227ac4f5073a290227ac8911ecd0efe527934e822b)) (q (ReplayFast.packedGroup 6 0x3ae4f788f30cc20ed4033842308d211b423281b10112092c1998fc304c208141d6804301d512762178e6e891b484c8bd82cf0502123224bc3b30502026c90984010bda06b40d7815702b605fc24b83c526e212748f4870b0b4620ba24ec49d048a4cd44b7449d8ab212142418553040630fc92f873f0d6a20643d5822f0fbd125e0bf815b02ae0a042f6836d06b243a464343b380c60b3c166828124260ecc8bd848d802a17b424680d98b5e0364122448d802a0f0e4b7851105cf143c20a411b85ce14c4952811b1f850ece4a683b18e620f32140c09b22f60ec42d685a5059a0d749649213080217b4140844b10423e747fc83c50aa6125494c8369002a062493e8433035a4a94561438390660622140c365076216b4316809b22f6169416782cd05660d749649213080217b40b482810dfa1f0438592b7252632a43308051076640e43d98fd115923ee411983ad0e7e32a42ee89ef0952162425f89290ee610cc1c184df04d20f0c18d86830d1a1a247eb86270da207a41fb8d5d1cba402c72f43c38e7e13ec1e18f551ebe0f447b643c3893a191c328876d03d23562140c09b06ca45ec1d885ad0b4a0b3c1ae92c9242610042f6858900c60da425e84bf002a062493e81550f6612341e687d7092e0f0c1c680e909be4c3c140894d0f8a18b44e38c6710a2215418d8689093b1bbc285448d802a12fc25e85ad1129114e00a84158d9209421d8c09b183d0c5647e8a0f151205f6545854b14b1026e04d835d02f9063664481b282fb026c90984010bda06340be917b082a0b3c24e8c17062a06cc7e783b10b25105604d85ed242610547e78b1b0b25105604d85ed2426105483f896f21d20c5618a8358882b176c246831580c61d120c6d213080217b468d85b506be15dc7ee818c85571a1c18d42458f2a16ba06cc5770aea1c52054c8f3229d026e96492130802036404d818d02aa02a42f69169055502a690992c901b2026c200818d02aa0c540548063048a4a144f289f911ca25040398c4518960f446234245a4264b2406c809b099a12fc25e8365080206340d780a9002a018c2f6824509d5026e96480d900c6484c20082cf22f6094404d836d232201348a28a2522da0dd6120820481370b3c96480d904a245ec0be82b3062a02a400a9213080217b425483650b5a169428284530baa305c267823f0ea6451c04d86c113da32fc27589c6862b45ec27092c901b202a40318db5242610042f683150b6e16bc1b6817d0aee1c5c8c8804d1fc245143a2841722da086c330875d1276009c520839314e50c560318db518ba4b2405484e106ea16940be82cf0566484c1b284a901b2018c20081690c1a105431684531042080c60b83c510721fc451284eb005a24a427d844518a20c5227dce1b1c2a0f4470b441582d2484c9648063015203642708375059e05f430685a5097e0d9400a84010bda162427d8e1b1c2a378c180849304a2074c22985d504861b243a98ddb09be174c709845f180e1052229d2c901b2005403192130bda114a306c5a5097e00542f684530d121b443418fd70b4a0d9420085ed0b1217543a985d307ee389463782511d2637722e9c01509d618841d8887889f74b2405484e106ea16940be82cf097e484c1b280d9002a018c20085ed08a617543a984fb06360c5c27591b50e8a188406683c5104227b227dc17d002a00ec01a8c17181e451c04d86c088a7114c2ed437581b216642628db5242610040c681571f8a00541ba44e1a592036400a8063242610042f6922f06da16b425e84bf031a06bc122c5d309f5036606c921281534b2490980a901b3061c1b480ab12fa16dc54c916901b2012400a83c5023a0f0c38f859b195103662f6818706d216d42bb92130b6e25f42e58a9902f600540318401079a005c2ac9251236a03642dc8fc30666090423940a9802a018c90984010bda02a40098021003645b4624917b0b7202f4229824504821ec41b691910409114e2e785d508a612f425f84e088a7114c2d745698072468491e424b93be092c2ed40a9a2f602a2282c9e313ae238421289ea815302a42b4817d002a13340ab8db5035a0dd426244fb8b421f5c18383cc899b16dc229d22f06d90dd62f684bd097e491c12681f30f161ee2054c01500c64b2490984010bda16242ea85d10ba606343a982cf182e09448a284fb036608cc2668243047e0db442f811f246a12fc0168045106e0f34364853f09be02a41ba8453089214141ce87008a0b18341108e9d1d323194751833d0a0918366958d310f9614161c883d115ed114e42d84310eca3a42218c4470a0a078a1bac37515763d547af86591d210dd681691eb073a22441c8833d1efd02a62c4816906ea10c42298085015218343088c110c9247b2229cd170ec647aa218c453086208843b191d688633aa474f843118bd174e2e885d5002a018c2f69213035605f42cc90770b9645a422885d307860f3412384c48ba746d493c44fb8ba2175400a80631b6a484c200818d03660b3c128914510de13341b69235097e1b2427d83b10c4115a69098401031a018c8a2836d097e12f42d280150bda1ec4270c7d703260f321bace2d06ea061c69484e1045e174c7c944e18ad23e541ba82cf2592138243ccc17036515a61ba8187245e16b41b643759c5a3c9c1ba822b1a520da42b443759dfe) (ReplayFast.packedGroup 6 0xb5c17187b0891b063c4bd447f89da322215cc2b914a63c4215cc2b91e060e5c77442b99e0a0e4c77242b5856a0ae21facedb1dae3b4475883f51da911c654c85cb0d6911be2e485cf0baa055a236d16d228911a64818a51050a29ba223c1f70a6910f61cf803f0c4510c62288b248767112c9d083b3090d10be4e189c511b626f44e692fb1391104e101814487ef09441e1c23b04090ece2ad855310510e0e6a0846e86eb1d7c19d8b1686d722d44bf8339847e4a620d7c1ab035e205a07dc0db01f50c4e24d8ce90435058e0b1838c86173e2c40a421388661b2410942f38f6e33a2173c9c70a022742166c4e30a110a8e38a879480ef01dc42342a180420044107874a8503166c19a424b88ca082e22691c0827300e42188411215902ee223803303c500c66fa81390c921a2c0188ebf0e9a493405d8c6924920cf47668ec91d86077476383911d9507761d691e8817704e4324868b1bea00c475f924d0e9a080c766833b1d923b0c02f91bf160e023e1d692148063023c0188ecf017637d422181390c8a40cc3208fe906b63b1476580851fee15a41f58a2080630d94018836919f100c675f80150062393c0ee8e6b1bea082c766820318d2014c2048233089608845d6824b1d8611948e98ec90ab6154c5648fd10d522c42125c4e51be9082e09c86490d16082a0eec1390c921a2c0ee8ecd04173b247658df508924a44924924d073e31a419d824b00be3b0a0eec49b03b237d45d68b1106ba1d347658c5707220e7c7638d7120f2108c14041399bea082c67c803902720772140c8571925082e6fa83671d7e11248f6820b1d760da476782231cd6023481892531ae1082e6fa822d070504e605d8ebf23ea37d2078c051237d02ee6fa836719f208bc1b28ece811f0d9c67c4075808a04ec9a1404b80aa0cf403a4031806207fc7664031806208ec73582331bea2ebc5d5843d03fa31a475a808f19f20b9c110923d0c82190c7f285fb059a1b641058ec5081a1244247804b08fe12042f28541132d023e018823b1cd637d41d98031047607f46348eb5017635c40f781f1049e11d4735823303ae37d45d6928d0c823f944e087790db24b3c2b18ec5126e023c36f8076817737d431486490d1649241404077827214ba025c34106b63afa018c313009635c40ff8ecd1bea00c475a404b975a012c67c807701e237d41158ebb044239ac1178ecf0936480c12882a305420b2417b82f9157a27f408987ea80ef07f463480771bea07fc7668567067101de0258cf903fa31a46fa81ff1d9a4a3475a86430bf601dc17381e7067202fc6fa928d0c9218243208039039e0bfc19f8055161646e42fb85450246033c4da9145095e15c475f407783fe3b346fa843d017601dc76140f19bea08bc1108ecf21ca39aa03bc33f2391012e02582f301e23aec4238d7100ee05c476540f182d207fc7668df5009607f463482f31d7601dc0bd879f061639ac10f8eb501e246944de8ec316160a1c49b40f1a08e21c44df8531112d01de0fe8c6903fe3b346b88077024e3ad2025c1ff1d9a048c1ba8d71009605a418980779bea00f421e91a901e21924004860900ee0d04140404b85e63aec0ff8ecd1bea07f463491a90c921914345903324923afc025836b1ff63b3c7658e6b0b2a10ba1bacbad00920f0c3ce837522210f0e07b804903ae2eb40e1817b00ca00ac1bac08905d23b2207bc0f714010bce6fa82f306ea061c83e8e6b0767088c1c1c3691d9d0dd675a81fd18d207fc7668df51ae200c631486490c1200c2179cdf503fe3b340fe8c69251a192430482f31ae23ad4018c03106733b0c05dc47100d202ec19c42f383fe3b340f382f3062707f463442f38092061c1598df5251a19047f28fe9015e41f40478e6b1d8a465c8d386d905e64152166c23304760b32173c08501063b143a48e6a859b07d4735428186ce3afa125d1bf1ae106160c2866082af176c18390e9032105564ab89030512299208dc6c9267103ae2878714815b2b740c7409b815a0d9c140815724be02b42f68155059a026c9098401031206b42d7857701d60b3c00a8251049a310c08d8781063a1b9a0c5c9c311b627344e083711389055e0568155059e484c140809b080217b42d1845506ce0d6c0318fe1031249f400a92c9001e004c0d787c11f2e055c173896e82af0f3408e8a5e82ab026c1b3818e81d7026c909840101d50476210841921d21e02075d261070502b604d9213080203ac0c582811532172c0c785ed0cce0554056811d0e96131208ed213013610040c584cb031e02b437384b5023707c412840eb8136484c20080eb0312056c0ab81af050217b41b6835924f6321c20c842912de1462075c0eb059e484c200817f023a005403180ad015645bc3e38677023504761d981692426026c14082cd059e03ac8bd831302fe092c200801500c602b405583c3002a0f3408e81b306ea09421d9c09b059e03ac04e82b30f8a2b1c5768af92746246a189c3130ab21214241855324be1f1443d86b4862716243e68b210f8a0524930841307ee1b4434483131bf20ecc776441398f2328a1d9c6890dd6104c24e40eb859a0a0404d9213080217b42c481690766125c0c4917b091a03ac1258179110220643e68b21187e1f1433f926107ee1b54368864b0dd61db42178d608497100431e806326a1))))) (q (q (q (ReplayFast.packedGroup 6 0x374c6e682dd048a1444287896f266e1b2498c8d67068a08a411192972266337216ed17b11ce238c4bd88e506460fa46d788e90af21c2a05bd17b01361e1400a8475048a1444287896f266e1b2498c834711ba239c46388e312f6236416e814d07f6042c05b8c97036e18e21a3c47501fe0d1494b917122660dd21a2c7bf06ce2902192c1bd21c102862708325014217942f0891712da2b645758297013602944d2432595ce244c4b48ad5016a131c39540a18d8a259c42e8861121e2b640de8073021611f426b86f50df618ac34e86c30e0e18740958345068e0ea433580c707460c9401d80d3014202948ed46c586460c3c460891689c325ac48a8ae915ca1b1456b44cd808a3f620e1d17b03861e1a0b5c39f12362bd457689711352031c0dc80b5021605ac4e741d788a2075c2779363086616842d38862802f45ec22585550a9e120c7e8801710190af66a484cd1b0e0af46ca836706b632ec6c584af1b2113362708c2903fa138461487010dc2352402082bd1b2a110426683168dc3138461486e10e03080c6c946e189c230a419d8d891d4a11d46b98d8f1b224a4c47992150a6e411c103874f1b1a0e4428344e19a921b842708d928dc31b846c746e7a2f621b2370c30d1b221b842268559090e11946c4833d1c711b661ce81e48d0f45ec3d742bd8d0e30a48e18d871a9238e46c386871852352436c8d930676363c6c48ea51b221b848eb917b0b8e0c1c22884cb0722248c6c684bd0f1a0eb415e46e19b0e35240f2890d23ad1a1e1b286d91b26361c1a086868db30d941018d871852352436c833d1b12363c23291d30ab207948eb839d1b211b6671c8d488d0f3524926868d0cff192c8d4467793862984160898a84ef45ec11d82f70ffa0be443181af1406205c13b846b05c519be33786771c2208bc7a04677845608c4723466f99c2350c1168d10827f01e409f466792be0b144974659930a290c1628a508ca30b84370464d9eca3802321c07900f60582283c507153e255a283c9f512f1141631486470dde150c1d0858f0a0d0b3632386ef05990f9e28288d10fb90afe09d82be83eb112401d8fc10c921a2c82b8645206618443208fe5205607d41f343618876442a15fd1b5237d08368b680fc83eb06e41b081f5041a0f9c8f283ed0bc20afc318864c8c5b13b48bc416d82da365466481731b9d05b6316817102da34ea316cd0f02de3ce2306c60d1e75188e4338f308c43221c3e1839f1f5d18360b8816d1a79182698c82e28473132411c421388661aa47e885b48047008c10944af888612ba0d7c1ad035d0ce624f83388237076408d45fb835a19ba182d17b060917768bd901682cb17b40b245d38596354a048c30d10a9018603080908b9f126c84940af809202bc2e6c18122f61d0a2c9c44d1175159e226878284fb1c7413e43d587aa1fea171c2e312c915162d08874803b088c00e4209a2f608222a0c8f3223d14b62f88565115214b229ec4cb03863122297c04d1fa9142e53d88f91316270c39d8a748a130ddc4e14505836e06e40dd88ca8627313418981e5072a34c2189c39307423302124d3890492355c1ca8e3484930e4c1d08d4c8173126c19c918d07ee12fc2f6852f03b20924200836506d2026c24d8c93084611947ce84630af6228c2d2924706260bec01080b904ca1c5447582bb0a0a25340998c890e7e281a282c7ad0a0a0ddc67d43f7a31a0764931850b034e072c28484bf0bda0d941ae8c5707ee14d423a918d093607642e785d10aea228c388838709ea1c540aa93968a6b12fc3768f9d10f914be8c6849b03b2439494c857b1f3a324a1fbd26307ed142e3a88509820248fa282cedb1da23b846508df68a03314c60e8d0702da35fa27dc0a90799134e2f582471129089666e8ded044a4822262c49509a1125e2e68e04870b011c03e437791f202944c542bd915a14f20f2cdcb03ca355a129c053006a1104924834108ba1a0c77d929d05aa0ddc7eb84d3037a46f48ff41e58a0207946dc84c51b4e125c61d8341067a37546d9846504a6332c1c28dd108ca4adc15e8dd7098a369c5ba8223045a35ac6cb808d0c0222fc7fc84192126498481c829b1bf600c48bb865f1b850e168f591ef0e7d094e15e8dd7098a369c22084af1ba1079624b8c3b057a375c2628da704a637540f2833d1b661194198835f075a332c1c284cf845e47aa0f2c4c51b4e0af46eb8441249a1a34325835f03ca332a129c2bd1bae13146d38253068240b411187491ad5125e27d8ccb00860af4262820308ae133c6d9805f26a2125c6ab8501898a38e46d344fb857a375c6ab822f040637542628da7205a47ac19d873f011e36ca275c6a91ff10af61b48ccb06ba36e40428dd11aae0af46cb822b02e61dc215ec2bd1876355c2758dd508960da4665835d1b72021400a84c51b4e01045ba81ff1abe014c6e583b3104212f42d585a5097614ac19c8d6b044207ac8168233067a2b246d944eb9aae13146d384e1868238e215ecd5706d2332c2678db31d4a00545ba8dd10d1e4a4c90a93a11916026c6cb822b0579133e2628da70406375419d8d57249a1336346864b23e513166ab835b1b7237441b28dd706ce332c3b584af810a426c3b4848b045e15a41f590ac893b46ac3554497840637543a792151b660cec7f08da6892308848f5448f85a2) (q (ReplayFast.packedGroup 6 0x162e8bd87c08ae745ec3c7454ba2f61e62032d17b00c914ce8bd874089e745ec32e4067a2f6019a275d17b0df913a68bd8734860f45ec18344bba2f63f4224ed17b0975123e8bd937087c345ec93743dba2f61bb21d8d17b264d0d5e8bd84e8868b45ec385431da2f6280a18ad17b20210ba68bd8f9c85ab45ec2c5427da2f613ca071d17b01c5095e8bd86c0836745ec31e418da2f61ad20bed17b200105ae8bd85b882cf45ec2ed4153a2f606ca099d17b0f9101de8bd818c805b00b431b8164805b45ec1ff857902ca3e742268ff8803b45ec0e6809b005a0074026824f0fdd00768bd81cd0ea2026c823802d21e20b2c2c485f501fe01dc3918123078e04cc199824f0fde33cc008801326420ba463681670af248141a4835d0b5e32141028f6f03ce0074090875f05262c5c02a82d48243278c33189b8803b27b43f0836f003a1e9a048c39f0db100b601690471206054c0908091062a05f416581cd0ea2026c2fa824f04ae05ac13e8731063a2a2c95f87c4863b11f4444898f11fa296463d8a0e84fb240c1e6816ba2f60f1c083873f18d6419a0a9c1cd0ea200b41278b01078e0d1a090c24f208e048404885f5039a0d942d7907f06ce0d6c3a8802d02fa0d143fe8153063a09f40b54153802a1e0418f820503ee05aa090c0910bea0d942d7857502ca0d9c8238315013600b40be82cb071a048412787fd1086240c23e8901132a2a2c05283128243093c12b4091a2f617d4016809108aa0482048d0470b4616b42fa81cd01361d44016817d0596054c04843479206270c4e689c5061e27220a9d17b21d2004410d800f0f82166c1278153040a1c841d8931a82a701b403d8043079a0db439883491602210c41e8b170ebe1dec96092bf067602cc2648a7102a614cc28e4091a2f600b4823859b21d216b42fa81cd01361d440be83450596093c64a8b09042e0d1c0fe868f01220f3484287ec81233dbc1d283c7252e01f489980511602210c58b875f0122116c19d82f106590d1e10289ef0e422c044ed8256862b45ec0e6809b005a411c00a80130042006c5008315068e168c871836d21d20d641f08c2101c5057e01090e90a32057c1ac43478bea073404d802d208e05f43a88345062a28040108013059616bc83f8c8713be22141b6824f1402006c0098fe1082e07ec102916d078e10bc4218903104e095a18ad17b0036008400982cb056600542d6836506ba16943de824f017a038c39f8315138d0d16165824f05bb45ec441802113c105f68bd904705960acc01681cd0bea395c41081ff0f9a093c2d7925f20fe1ff40be8c9f13ba038413f417d813605f44e1825791f229dc4c58a5518f6282a0bec75103fe05941018e5701360b741a2883d068e113c24384650ebe05f447f8a1114b6264c63d8a9282fb3f840be8013071a0c4c124822f0442393475082571cd105f6507817d11f90d1e8bd836d07ba0f6c2328660868b0d9c500838d0e7e0c5216ed07f03fe09ec0b5cb01078e10ba0a6c4431b6d052e9308c8c8243093c584410795162a1c1878a7c805b07342fa802d05f502de16e8956805b45ec0e680150ea2026c2fa82cb049e00b405b8107048a120c24284ea820f064c24740b7a5c6497c24a9298805b45ec0e6824f05961d441e5809b01fe0f1429f85510ab225bc2d68609266e00b494b917122660db43748459016e1d7c58b884301220cec1b040b7a2f616b40e6802d01361d44287851112de168c1e2824f068e152c97081fd0c9e109a016d17b039a1d441e2824f0a1e25bc1a393370596154430485a30b5a156428883cb013603fc2fa802d00220d5c7f081071eee25ec3df8374805b45ec0e68751078a093c287896f068e02dc16585510c1216b42ac82b30796026c2fa814b162600b42cb8204805b45ec165851112de16b42d1824f0a1e0d1c2a58b1302ce4b842a886090ab203fc00a80bd005600b40d981210c9e2afc08384891eee30dc61a8c31185e308c612849d2399052e99b84c301360d241af835b24f604140a5814d107e0d140a980a5136e306c5948b2702d630520a6c0ff1eee05344bd454b802a004c010801b14023f841f09334868f176497491c4816f45ec0e68751078a25bc99b84c30b5a156412782cb0796026c07f83471eee25ec05b920506be0d6c0a640b7813625ec0e6875107963ddc07f83c506ea138403980b689c325144a1926912ad0dd64f282e193ce49a44f4414d8f7e0db447089b913c6275449e89e7069206e417080b3029a042c7554347a2f607343a883c512de0b2c12785510c12168c2d685590a1e14441e5809b0bea041a1a2c91912121ac447841539306266c35889a6820f45ec99b824f05960acc00a8205157e218c25087750b2e4cbc1ba83671fc22904008801326420d140b381b3020e0d1c0a980a5135a260c4cd854b13550d1e07f834686eb0b2c15980ff13b60db404e8a0125c22c7c083834502a60d1e3c2891d11a649a448f415382a62bfc4d58a1f18f62aaa0a9c3f902a6258c50c899b26e6229a0a9c3f902a615cc5059119114e25ca1a2c91b15f22aa457b854b14350b7653988fd138e2a1c53e898f014a0a5a05bc2cb039a1d441e583c5013617d41a285590b5a02dc16e43458596005404d8345097a12fc0c9848f112a093c94c4345802a17d406c42dda2f6174c3c280ff002a) (ReplayFast.packedGroup 6 0xff41fd857d14660ca42fc8bcb00aa2e341008b308afb1e2c5e08bc90f0e1e342be468788962f2c19f9285166115f606f838d0f162f04219857d092a42cc343807517960cfc598478d87fa0fec22c832f00a201548df8b308f0f0fe4214841b0f0e2cc403a816907e61624260478787fa0fec19f8055147a2f2a3bac4390746061c22287750f062a6c1cb839d0d0a2fb406f878717ae1e2e8bc83ad08460cc23c3c33d250a2cea3bac439074601fc1b4818716861dd41ce8b588eeb2d641fe83f907f61d04341868905223fa435b86d1069a0d2c51f83ef000e10345aa8589065e0d4c5a847418e9a2d1221cc3a306ca0da40c38bc7088a2ad43c18b5687470d740c3836916a60d945e1807f16d22f941fc8633073a1a0c34482910d6e1b4451f83f117be05a41d18bd10e3a2cd403a877487471e1c1ce86330d061adc51f8bdf0b122f841a9c88f22f101fe1b2835d06d2061c1fc807f06a62f0c1d1878c86a7061c1b4835d06ca1d0421c807f0f161e643a0843900fe1e2c3c741d587f228b203fc3fd07f22d3c5a983a3201e2d6434186890cca3fa43688353069a0d2c1f88b4900fe12240b8821b169a0a3c14d81d516951d063ce8791169e2d4c5ad844b201e2d6434186891fd21b441a987411692162491f47918f3a0fe43c88bc30f1b403c5f2878d0d111e761d1879987422f223c8c78f088a1e0a3c7c3f9145e2abc5e4478d82de2a8a3c5c3a30f051e261fc8b3515662cea3c3c3f90c660e7473e4783945e1a849484775888a00ec18d86831fd228bc5f04773867622345194235867608d43b5d01514651da632586d482830f142f881408e830fe41f74685873a0e8c5b7445f867628ca0c3cb8b030e302c22f8b4106ca2f3c1ae8beb06d22d7c5178fe90d06492460486a30d221c745ee8c0319222fcc0ee8bfa88bf061c60591c3179e117c5c5868517d60da46018b5f145e3fa43418197192202445f98ab917f51a160c3835d1815117e5c58bdd030e302c8e18bcf07fa0fec1b4835d16be2fac517845f0d460cec3488c0904024b345cc445f88922a6a0c3c18717150ef62208316830f0ef422f8bcf030e2f7419e86850e39061e0c38b5f08be2f3c2b883bd08be2f3c1a08c0908ca2fec0c38b5f045e0cc460183ad23d60e445f94187830e19047f48a350e811c761fe83fb00aa0cf41944187877a00cc2218fc10886061c024925303c9117e3b5836716bd0ef65a083bd181245ac5e7929f17ba117c38e43bd877a2d7c3b48bcf0ed70d6c60184af17d51da660183bd16be1da4324868b20ae4934048833b17f647445ee4769877a426c5af469788b60ff41fd80571f821a5c197474387fa096452b86aa877b0ef41b38bce877b0ef43a0c35f17d50ef6021818707fa0fe4245834b077a1aaa0c3c3fd07f2088c116835f17462efc5f58ffb06ce061c2458169179e300c1a5809115591c7602084410ae22d7c1af8beb062e1a8451a445f88820ff41fd833b17f630241008b9900ae117c19786990c96426c9298b5f060a079212ac26b04a9164e039832521b204aa0e1c4510e06169c0ab41958a8e4c4c93241318382065207cc01501f204c40e14573917206d22b2c1cb0ea114b638e80cc88e711cc4ab45078f9e15ca239c283149111ae2eb8506876b10041da43b988860ee21aaca9908e6084a108c74306aa168c3a08015003a17b4235821102ae321410283b784860942108c35504221d0c2d68741002a026c00e85ed080a0d6c0d281a71fc2004c11b84ef267e1464402856503fe0eda235c741063d08463a191710e860d542d187410bda0844235852d0d8a0f6c102452d86aa1d0c2f685d521c60044380446b8e8611ac9bd801121c511ae2f687430b461d0400a815684231d0c3a08015003a17b43b4846b0bda0d5c2d1886301363f8400784330a320b442c982110a591da62d182050bb60ba419c859286ab1d042f6835506ca16d42bb857b11bd1d96286850112f50d563b28743003a17b412883550ba209340d4840522e21d9e642820486ab17b41aa47658e861d0400a801d0bda094412181f306ae1aa427985b48ec7224c114822f1a891d4e6118c2f187230342578c348e9737f46ff83d11c050dde1bb874991f2298453b93a314e11d0e3a183650b6d1d0e04d801d0bda0b442bd92428433299447e8a8b12ae0864524473183fa1cc23a0c4bf0bda11542d7857b0b6e026c00e82d08e7709241898221045e1cea38bc71713bd1cee6b48ea7072a3a8239aca6314c229ac52192fb14cd1cc685c807c8a6b45ec29a4213a2f6084a23fd17b08fd11be8bd846e86d745ec1b542f3a2f60bca38fd17b10250c2e8bd830a876745ec1d94471a2f611c2218d17b08611c768bd8766830745ec0c14185a2f6061238bd17b19d11c468bd87ec82af45ec0ab470ba2f624e2380d17b1859181e8bd8606871f45ec1c746fda2f6320237ad17b16111bb68bd89868dd345ec64446e1a2f622621ecd17b07b11b668bd8abe822b45ec08a43d5a2f60f52362d17b12dd1b068bd899c8b2745ec2c946b5a2f61fea358d17b116d1a768bd88b48cd745ec9684663a2f620322e3d17b0b8d19868bd920c894345ec250465da2f6228231ed17b102118e68bd87b08c6f45ec3eb4609a2f61e421dad17b0769176e8bd87cc8bb345ec3da45b9a2f61e222cbd17b1041))) (q (q (ReplayFast.packedGroup 6 0x2ec5a183f922f22d445ac833b14661a5414886d10d060fcc37c816900ea2ca202bc0bb1686001c228805703ba16842d685a716b2132c1c88b55142a13b48bc83af16a2084c174886316b62d1c21d833b034200041ae8b5283bb015c003845101762d0c6478b5b16b20e445aa84ed232645e429f877316a1015e003845103ba015c05d8b43000e285464782072325015e0ee80bb1686001c50a83ad16a20fe42c4809b16b201d41f78b2900ae1b320eec00708a202ec5a183fd07f20fec5aa87410d060a447f486b706f2479c1bd8411081e137c5a580090696076c89d9227065e2d4c54e851b0aae15ec2758b508177001c5ab80bb190a2d6a05dcb5901762d440ee8b4f073e01fa0eec00707fa45c4594836506b60cac5ae8b53030f1a4c3528a3481772d5c5ac800701760e541cf8b55169e13b41d68ff521c502ee05d8b29030e2d3c1ad836516a62d145ae8a350d56192c31441878682078205dcb5716b2001c8b88b4f073e0eec34186b71456023c5aa407f86761dac84a4007800e07745ac800703ba0aac5a1807f16ba02ec0c383a1144e0d6c5a942ab83ba001c1558b5500fe2d740c38a3b16b10aae05d800700fe07745ae818707f22d141558b2906b62d645a9858f146a2d5c35380750da205a41f942ab800e077405d919116b601fc5ae835b16a628d433f86aa83bb0d9c05d40f387fa0fec51140bb800e01fc0c380f303ba2d3c5e68b7b0556190405d42ab9fd20d7c11aca35178507760ee80f300fe061c1ce8397156a2ffc5f68b85017619041488fe90e3a28d45eb809717c907760798187046a111401a81dd06361a3432580ba83bb01fc0c38b8503ba2e2211ac18700fe2f345e48a271786001c1af8b4e81e7001c03f818701e62d3c5e68bc9046a289c1af8bc2846b03cc5988bc9000e2d3c0c383a107262f1c5b28235178903ce0c382ab01e60e741cb8685156a2cec5f68235a37e01d409ac05b00b21732079c2ab00fe03cc5ff8b850082013417840f3855601fc0c38327007e077459f8bf900fe061c01f81dd01e630141008b970086111409a8bdb03421a643259253171104d602f8acf078e01f2079c043030e00fc0ee801500fe08d45fc8bdb00be01f40918135027a0ec401580cf01e50c9e155832700fe061c5c48b8316c22cb451c91bf238e1b3402f8b77052206845be432780fe061c02081dd16e62cfc1828bf88557061c0038b59073a0aac0208b4485e30d7c5f241dd888a0772155c187088a001c03f8b5d16b207761558a3880af0a4438e404da46628d2003c057000e061c0ee804c83c30ff457641dd807610fc18d86890da228e434681398c96426c5c2400780ae01340c3813903ba0d6c00380ed05e1001e09c81dd06b62f940f0800717c10bc65bf8be516d228e43b486d683c304e402b804d030e07845ef8a3f0d761b3c51c8be483c30d6c0eec1391786015c026807f030e0ff45e4858f14721b4437581e1173a48a40b28b0e8333426c5bd413980ae061c02683fd04b21a9c3688a3917920ff412c86a70da228e435e8a3f17da2e141fe82590d56192c3098039045e1b5c8ca8b6f02d214ba02bc04d030e0ff402b8139156a06645e441a187fa0fec966413985e2068402b8187009a10fc5e4803b146e2fb40ee8b3b04062ff45c28bb50a8604e20eec1dd00762a6c18b8be50d06025c148871d17ad0bc60d08057030e013421f809d00fe16445e48685177600ec51b82f117d9077619e834117ae07745fe42f197920db404b8bd7064e2cec19e82f10e390c9e00a807502764a5c0c180cc8343015c02683fd03332e1484d86411fd209641ad8be480af061c026843f07fa163c1ce83930742015c0038bc506b62e041148bde80af0e742c7843f07fa2f1c1ad8b8304522f82003c04d030e163c21f809d07fa001c02b819916c20d6c1d1419987fa0d6c916841b22f22df41148bd080af01fc5e0809706d9001e2c7843f00ae2dec2c7822f0072170c1fe819903420fec84d90ad0c8219142068411052240cc55d8327065e12dc00380550e5216ea02bc35b07fa015c5b083a396d208a61178fde80af0ff41fd9191245a106420d907909ba0e8c5bf8b8704b23f7c22d86a304521a445bc832f0e26015c5bb43a387fa00e41178fdf17ce1a5c5c791c7166a4954194404d80fe061c1fe83f907f60e8c5e68bf9009a2ffc1c983a117e22dcc916835b2322106c5f48c0522f202141a68bdb0d46116c348832f230201448df8b3e809b01fc5fc83a3179a15f45ed835b17d22ffc042807f030e0ff41fc8439069a2dcc353804d0d7a3f8451f841b14b915f603f857d180a2fe41d18bcd17fe1a1c1ad8be88d0f01fc0c383fd07f20fec0428439069a2dcc35386a30d7a1b443488a3f07e246045f8816900ea2cfa21cc08507fa0fe421c457d80fe0e8c5e683fd07f246445b98bff06b62fa40428439945207521d1c07f17f2061c222807f08722f6c2be8bf1012e2fa41d18782812f0eb419980970802019a2bec07f030e0e5c51f86bd0d1218cc5ff443980fe10e4602818717fe18cc34182910e3a080c59f44398076061c03f823507470e745ff4329845e4a3203fc3650eea10e40c3835d07460da45a7807f16ca2f2451786a70d461af43688691002a0ca45e28393147d0ca606f878b17820ca4225868714662f2a194c78b1782) (ReplayFast.packedGroup 6 0x2f220eac003178e075406b86b90d2206845c68231238e2cc2118c00707fa0fec02a9181065e2f2c22c820a83ab00dc02480ed174a03747ec806303a907761008bca83ab00dc928807f806e0d9c5b2400380060e445fa800307220e6403f80d70d7e1ae4325869101e901fe03f871d05221a0c924800717fa2ea42268559227501fe59d82bf16dd000e00186830d1a0a4435b864b0e3a068422f8a2b03a9000e1fc83fb00fe0dec1bc800308160c6a03fc6bf0d72192c348871d034201fc22f81d580ae03d622f81a101ea080c09ccb71238e2e5207ac71d012e2cfc5968041154901fe35c869103421c74003807f00ae03d459e8b2f089a1564233848681eb00fc03f86b90d221afc32580f5170e112492940f58342080404b8705172d025e1b4803680af2ce45c9820117ed00de09c809716da025c0ee813900ae0ff401b815b05e226ba01bc0f5012e075402b922905e2077401b805720ae1a2436883f907e2136c5d040258506009207ac0f506ba075207acbf9012f07740ea8057006e0fe414080f5046205bc1f886cd0da21adc344832720ae0d740ea8bdb012e2fc2118c1d5027200dc00384fd16ce27bc1ae832916c62dcc595825304962dc207ac057006e075409c823101ea2dc41ae8b7320ae0ba434140f580ae00dc01d83fd07f20fec0b783f10d9a1b5436882910c4e1a249488407065e002407a432987fe001c02f92790d1e293c2c58357158215e42894281970a04e45b780370892494c0ee8057006e00ec8e741dd806e07741cf8bf507322fb41408bd7065208c45fe4329806e07741cf8bf507322fb418bd1f1000d077609c803716de2db41c88b6b05022d9c11881dd16e10ba6148871d03422cac1008b628503025c0ea4231806e10ec02b803b06761dac18b41dd800e04e401b8b6f07222dac276904316d9075609c8057006e001c1fc81d517ca2da45f0816f073e0fc436886890776415c5f382e917d1075609c8057006e00ec0038a2f0d4e1b441188281009a07740ea82e98ab210c464741d5806e015c3c1843b02722ff40ea8b708503015c5178fe90d0604e401b828116de0e445b582e916e210ec9248a9b16560cec0478b6685d300dc18682e9000d0a0601b830d000e0e7c1cc8bed05022ff4174cc8f0ab210c41b64281806e10ec9248f5116760cec0478bd6846304e401b805717ea2db41cf81d4845303ac2ed41e18676301209cc00707fa0fec0cc813903c203fc8b18a7e83c3001c45583fd07f6026c8ab8517078a29fa0ccc72300c646d209cc8ab0272145c8538a4f22ae03fa09cc09b01fe429c14040d589da46ca01bc05703c2035401b800706b60d940cc9171027107761148b728273001c917813916d22dcc3a18b60827304e43c4822903ba2e1421c8b7e84532ffc21c8be883bb0fe43a1832917ca19240b786d307e104e600384551fc2004c09c8007072a077411884ed20ce0ba41d68229067e2b2c3a18b3485d32f843a18bf884632f7c3a18bf084532f6c3a18bd083bb001c5968b8317020cfc2769067075a2df20cccbe7180a1d0c5c3403781aa0d6c00380d5245e015c0cc81dd04622dcc5f48bbd02da00dc114822b171108c61b280d483bb066406a8057000e115491782e903fe001c5b48be517722e3c01b817103ba08c436686d50522184c0d0918917a22e7c232836b090d066606a916b000e1154917805707f23ee40cc81ff05d22da45f28b7f171e05bc117909b0c82192414886b70c221b4c0d0832723120fcc5e88bdf173e1624232836b23250ba600383fd07f209643a186a716c22e14368816f07e616246478b828333001c0cc82aba46a10b400b8b208333001c5fc85590bb6323a06ac057000e2f2406a8bcb089a07fc5c68199178628bc35386a30da21a440d08bc108ca121c5bd85550a9e0aac5e6834b09762c420cccbc9000e0ba40cc8499179906661c081ff171a11945e081a103321a621c0c007089a121c2ac8bc685d32edc1ae8bcd03ba1b540ccc64b033103561c08bcd00ae0354323819881ab1b441c08bcd178e2f240f08057072e2cc41748bc116f6116c21b83fd07f600e411780d50d2e19043248b8d052218448e3832f113e2d92174c38105d10e5e23a806d067e2f041c4c9ef04090e065e38bc900ae001c228835d178628bc35386d10696171c982830712450d2e00383f90b1216b41f98173176d0c9e1ca8a2a85d32f2402b8007179a07745db929305d2168c2d484ea85d3001c6a0929285571d0c5e1415b82b60e220f0c2ab03c22d9402b82e9064e2f22174c2ab05d1078615581e105d3071c0c4815b07fa0fe45774229945e400c8ca41e180ae0d941ad81e105d205bc09ccbff17ca28bc09c86aa83c30d6c1b283fd16de2dcc5b482e903c20fb45b0844304510c9e0b782e885e305bc5fa42e987fa269a155c00700ae48bc1fe82ab179a2dec11789e28557001c91783fd16f6278c003822b04422edc91b8b9c83bb0fe40b9859507e502ee51980f31679015e00380bb1686015c9178b4e81af139c06b838080af2d5c02b82ab1651015e5ab8007017607746478b5b00ae2d7427e924904a61a0c5a382910e3a27bc5a842ab81760afc5a141dd8b1207745a283f90e9a1a243078b5883bb077400384ed0555077600381dd20862d6a0eec1dd05572d541c88b5883bb162402b8b5d0882)) (q (ReplayFast.packedGroup 6 0x57e24583011f820ee48d6864082af24fc0528934829b0c8c34d83428263270c057ca7b096229da02cc5e70261015e94b805722520164057411d812247aa08dc03326e904161c9839503c902ee94b804326a2195c36581b2812f38a470f833d189d024e0e5875680ef11149c5404f811a44ca011c0770a2216a42d18093143a02ec2d6804f0046336402785ad004601dc28885a90b46024c50e80bb0136025a05dc4ef05361714010811a812f16240a38f7701fe353c6e48d63269a0532049c0770a22026c2d185ad009e13bc2d48fc7252a462c1318603199a3d7414d801300361bf47f08093004645b466c897b1eee30cc1ba40938b52013c86740778b5216b427781db00ee098c66680210a32047422a802306b20db203bc04f09de16b403b8093017609d4139913b089a1154102809b00463fbc266838b0832025c4e18cd90536488484982f70d61025e3dd89f31116371c0b7898f162a25ea049c5ad030e008c03b804f09de0a741c5810501260994010933481270a6c66c834680ef14ec05d804f223e401c2d185a90b1616b404b872300a227bc75281db023a1d54011938f1f7a08cc66c8f771986358c6ad84091a9d013e2d681870046024c277829d0b52076c03b836d0022004c970804f028e055c05d853b238a04140bf404f8b5a13bc03b80130022008c0c3836d01260a7402781fd2482471408281850799013e2d68077013603fc0118187009d055e2ea83b72171024e2778263002616b403bc187004613bc1b68157083201dc1318ccd00420d6203bc157089a10640c3802306da13bc14e85a902be096c03b80bb07aa09d4139810506b2024c0a98e8d040901de011818706da01dc0afc5a909de0994802815e80ef055c28884ef053a096c998859f080201dc3ab84fa82af061c011836d0b52168c27781db02ae44ec2988a1d0ab2128436486d9163a1b9494b820482af061c011836d09de16a42d181db04c63334010927b02ad064e7008f071e1634142578efc830f13bc0c382650026438a0c3c29b08aa168c0ed8187017606441ad84a6830f13bc165845503b61052011c5a90b46026c277818705962804131885904a214e40c9845500464c920c9c4ef0136061c50082630596094442c8dfb032644cc02182a10baa1cc20c9c18705960944277809b1402098c42c8dfb053602742d485a303b6162c3b38405032606a44ae83d30451064e1598748830f13bc04d8a0104c906162d4889c82bf00841ac889d0832057a0bfc11d06b104e60c98166825b45c41b640b1846602c436440f5802249d2079c23f26310006000865081b3000409640d780021b7205dc5a90b46059a04bd2c50e49016e2f580d880af016c894404d85b20b1c026890d1599013616c82c7156d00de443862101223712003c55f0a62098a001c17f030900060038003089a000423280372382015a01bc04d000600041258006800300045be800117ae00040018bd5000e156422680371e862f4a01bc00117aa000c01b83671782001c2ac844d19221a0c35b80d722762e9a001c001006e025c00183671781000e000809717b2000c1a08e3916f9025e001806d0711000e04b8001000e000c59c8b33165a2cec8fa86490d161d34648839f166e18b45954003812e000c026cb83009a1aac045c64b23e9013601b835f17c228d404540038176025c0008037000601341828b66809b02ec000809700062df431486490d1601341cf8bd6809b025c1dd80ba800700dc04480150086017c1af807f237e00ac0918369019e023c001803f01e641ac5bf804d1711000e01b801500862dbc5b08b6b0722000a079c43b0c5219048bf8fe9073e2f9451a8bfe8177025c000803717ee2f6459e8b8700be010c2248bfd237e01f400a808916e2048c015839f019e45fa04bc001000e015c04b917117822dec02f80bb237e1aac5b2864b0c522f2a04bc037000e025c59840d384464a3204bc4551f0501fe02f9350801711348ea4003800200dc1fe83f907f60d7c3a686831fd21adc1bd800b019e0d34015805f17a1000603f800300022fdc19d845f05222e0c341924c81170da45fc407f8002015e03f8bc68007000403f8bc7006e0d7c04b800100061a4c3528bf9146a2f82001c47500021c740d080568003001c00184ed2086000401b808b06d201fc069408b811601fc0798bc3030e08c2079c00101160cec2208be7146a1aac351864b0d2203d49298b8681a707845e64003800201fc0018037178a0cec19e8bef166e025c1008bf11722068434986a5146a0d7c5ef4001800601fc0008bc501162f7c07980d3170103ce01b836917e1034e51a86a12499022e1af8036800301fc000808b166203cc34986a5017700dc1b4835f046a2f32045c00100fe00dc1b4835f179a2f0c51a86a30d22068451981dd17190226044808b0e3d0006000800709da02ec21d845b08be0a44371800723c2146205dc0bb05221a0c9268317170d02ee38e81a1017638e45c3820116ed02ee0d080bb03fe2cba000c007086a113400081a108be02ec5c38139249a1cb43464001806e0a440008683249a0d7c5bf407f86ce00da001c03706ce000c03f81d516c901fe03f800301a628ac35c869103422e341188201012e2cc45e68bb1024e2dec221917e846306845c683fd17960cac0fe8b3080ff000c0ea807f072a) (ReplayFast.packedGroup 6 0x5cc00a874f022a14b40c9407f81fa3804002805318e6080c77391ed0c8a40cc324868b0c82010417e8e511e1211740b98f0b088607441af8efd09161c14947815f11da18fc2c48f0d2696137c28990a700fd03f60b987f906ce03f4773417386d234140298c73238638041ae809504063bf473b82211e123b9c21d8f071c0232942b48869073a05cc78680d51db1014e02981871e121c3c00281871e123b9c029836901fa23b419e8ef308ca121c70084491fd6192434586411fd200cc78391eb00ee21a41cf8f0d09da002c1b590791cee0d7c1e791971df903f67858e01043a08b476c925700162ecc7834053830e3c240c48e011a0a00bc0ff8e5100a603f404a8e77010607ac119867281fb38046828f0b030a3b9c2b88d05030e3c240c48ee7067a3bcc0028465090e4194007801b214e456407e8f0712f605bc00541899c0234143fc8221012a39da0c3c005030e06247c18c9c8313061c70081891e1634142b881851dcd061e0c38e51067e27bc779418986ca38047738341012a39dc476822106d234120c3c47500da079c102418586b60d9c0c9416798ea099c3ed4157878a4562093c041164500fe01f803d2559047612789010bae2a3c4ad810b14d606fc53b807306322a0205bc61f064900d60938251024e156c2ac855323220d941b3844f006a063c93e81c522d607fc303876f031206b495c83c5091e04742134035a08e049c00a855923220d6c1b28367089e0c3423a82d709ba45ac01a8339261e3f841e583c50026419c0ab873b016d049e8c88367024e063c1278cd0824f093c1b2836705b20b1c093884b0315049e2278015047e127401a84a311bd0476149883d0e76047409390a712ad055e4bd815711ca231c47383e511d1055e4bd816702ae27ec4f889e513ee02d40c2415792f60c4c82580ef02ae02fc4a3893d12860616263814c82cf1d4c1ba807309c104763b188931aaa08846b4410582ce0a7c1f040d3820a3eac1d08dc081230c74102408f84a207fc1e9408b9aca35441118dce806b160c24e400b81a635dc01a84651afe002c65c808f1aea022c6a391eb0122082c6be4035801632e40478d750116351c6c08035152a309a01ac0d31aee002c65c808f1aea022c6be8d4723d627bc01a40d3801632e40478d750116351c08e8c27030a034c6c1411d9aea13946a340d3801632e42b8833d06760644613408f801632e46a38d7f06ca360c257835b1af1022e6a3822f030e360a005c369011635f464283671aea35fc00583911af6022c6be80d3023a023c6bb411d823a3602069cd811a8e0d9c6ba8d83184e08141a080d3205a3584116808d117e07646b989df060d047619d811c80170d9c6ba8d831afa351c045800b23d608b41118d731ac2180404688bf060e0764102804f00c602ea005c20b08ca35dc1018c27067a002a045c3671aea351c0208d7f03ca01dc045868c83b30234340823b23ba08542e982508017309c186800b10fe35ca0eac5a702cd06168e181848343005420b8421088d06461018d80830b0da41ae8cb91af2351c0c28187844202546b04185997235fc6ba844923da47ac2b486410f8a14041f48fe908a216b48cb923f1ac1047671c8d46806b3a9402f92931afe0ccc29b83911af5002e0058d750f8a00d46c1809506d235842488cb8806b002c6ba87c523d6088c6b081851aea0cf46be8d7708ca4adc01a859d0e2e127459090931066054a01ac4011af9002e01a9237001500d66b0844d1aea00d46be8559030e32e408e85ad06c6464c28a8d7f1af235ec32f8d6c830f11d411081f50556360a08ecd8304460472005cd7d1b0635d42ac8187197215c419e800b1aed061e2ac844d0c020ffc1ed40d3868200d41de90d701a506166a38e391ae904766a391ed0c921a2c1de833d068235f46bb8d8108ca082c08e8d7e82ff03fc0f2415d807600d40208c0e82b305fc0c2893280b7005402d4101821606f4039831881730e2c9208602814312fc25e8506812b02848a0809504a2126c2e780b909822c44080904704ee1c7c10240b9a2820254128849b042e17bc0c38af2814308ec05080b90409028624d80a1020213040ac85ed0321056624d81010982491c2b292968143173c24d80b907860284923882b0e3d0286050849b0982114411d80b9078608fc12783650b9e07640ae840107fe07540d582a502b2190c13c90f1034107562dc815322da0f3498b87951439057611d80a1047e0a8424d84c108a202e41e18369049e0d942e781d90bae05742dc916d080213a412b81a1809a06820aec5d70142126c260845101720f0c127836503b212a40ac864321e20b1c02682190fa1028605c83c3097e02e41b4823b047e093c24d83650b9e07641ae8c5707fe10040ea80a10e3e16e40a9821b22da15ec31b87e3262d028604d85890936076425481ab0f664d9441582a702ba09e43d086430c6e134c1c7816709fa0f9c4a685330a3e14041fa897b0cee02848ef890283ab4a4c1da8299105502e624d820301722c420c8c23f02020d7462b857b03b2126c31b86c102ce1f8c1278365032213d486781a1843229ca0c8c49b03b206420c3c57b0936076414d818704a208fc0b385b308a206420c3c29b0af616cc14d82fb034e126c0ec845109de13cc490824f2282008499f418581de254a0bfc0ef1315)))) (q (q (q (ReplayFast.packedGroup 6 0x2e649588cd05122442000ca070002246c49588f3124a04f418789268003281c05c81c100da17a406780cb0c3619ec854861d0df61854356901901f6283c2648655047240ec8b3843703ce42e428f80010b1a0a541138a83161a1abc576413d878e447a07dc0b9038201b42f480cf0196186c33d90a9056600540318a0702264a943c987ff1531033e031806d016a26bc52589f08173244405c80b515a502e64888063134206e40368ad315c22b1c263872881130c3c56d40878cfa03ec30e91148063009c11788c4805745b4894818322990066723803122d63ec401880871f6e00640238015237e02249a881e50056048c06791a30fc9021e0ea803106b63ec47da8d4300323e640438fab237e13640f240879f620064018813d008e0c7c20c841b083e02e4043413d827a0e1205ccd431f623ed400c91bf03ca05bc2b4822121263aba018cf731f6200648df81e517663ed200cc2031f6e0174730801903b6079402f8f8d1f6218a4320829100620d9c7b9833b03b246c2018c01903b60174730805f1f1a048c1b38f1303ca05247b9925324b219047d58fd7216e09a413586030061006605c8f7306b600620ecd1fb0bf100660ed81e51a863ed40b7801b00323e6404284d90ee23eac3378221063e3abc20c841b13be20cc1f140b983b6079402e8e6100be3e342248f1324a619043248fd70d1642dc1358031017242540ec40b983ca0e6405c8faa83b7006c9428fb083b3080c7db41d588864e120e9c7971db105560aa800483a311948e941cf929a00120e2c2870a49070e1278a0e836320945074093a0a225240494187834a06ac104907a81b71d7406d8223045e33ba09fc01d103503562f580d48237061c7414111822204fa020c041023506be0d281ae832f01242fd41938cba10ca0c8c009115e2bc2073c0e707bd062e159886a830b17ac122417d87b204ca0b1c1b108fd05761728273020904e617c82cf05be0f84132841b260904d609a8dcd1b460e446df413586220e7c82c41258b7e4e32081c52101ad013e021804f24ae04d401e40fb816607042f484b3195619d423a9019024a081207cca6b1136256a078c77714d5038e0dd81c1119d036e69d82211d4d03662f8872e81ab144412340d18be212140be8670805f05748fc8c41005e334a060c5eb027101f603e831501f2036c08140bf89da1fa2043c0e30dd2058c0a9408188b60d8203bc5310dc9012e01d80950a1900ee0438845107a021c1b2885100ee088473c803b18ce171c91a80d506ba12242168495038621a473a8e73032e1a848e5403b907a03441b28851010e01dc1108e79030a125c00286330d121bbc346860b0d061adc148839d0442062c0258423111e0d742c48e73083a398c27c8e7500760f447388379074a0cc2025c291044203c473a803b1ce20d74739865f1cc623cc7e5403b8d6e0a441108b9b039e00ec076833b08b60df41d38191010203ec62c804b017e46e406080d881f704ec022840122da4a5c00a80fb04ad06460288055237e3162078d07322f20e94738833b08b6460419680f118b1062e26f84e31cea41cc8bc83a51ce20afc8c08c58830b18cc34486ef073a112400283b30b2e16242d5853f0aa6140c25d84df0107005438a4077810e377c041883d06ba37f42498e0301a20d9442880771bfe035463386330d061a24377839d088a074c17e81850846137c44784f10b1216ac31f85030a7e31bc8e98dd908ba125a03bc03b0722430c7f48683063601dc21d819118cd061606f80d518ce0e3431983cf26fd034641e8365001620f40438851031611241108e79073e4a44346864b01a21db463340d18016088473c816f08a2061473180d10325062e41e8c610315064e21e843b03230aac24b418b90a2021c7018ddf0c76002c41e8c6700ee17fc3418df31fd20d746fe9197079e03a43a54087907a33941b2818b06ba341c6858cfd19ca34040c8800b199e124c043839d0e9a1a0c3448fe90dde0d4486183cf1a06037c074838d19ee223c2c4841c832333f4685900f0d1a192c3b68cce8317333c228835d1a020d9468385c719fa087c67d85ad260a00141838515232633dc32f8d0282ff3ddc0bf416d9046271a03cd209044a087c1158cf0807b132c83e808d02f6060431a802b0f3e08f40b5400980f2011c363917100120d9c0b6400980f20af48b8916b03221e540238fe10832105c36385b1032600f479b8edb0012382a01ec58f07422a32004c079057a00f48b880470d8e3f8421a81910a7e064c2fe85050316190479681fd1ca602e40048eb683273d04708835b06ce3cec79584af1a2106461b3916b22e2011c363807912060644337850d0a8622c20c8c2bd138e16dc17389d1091a0fb43064079808e45c48b58079041a04ec055c7a90ac6240a03cc4cb00f206040bd80ab03661b7c02b4079808e11b403c853c82db3ce47a082bd031e05b41d0898e83170b343b640098cca3f5c135925b001207b20c4c8b1030e22cc7214187845a213a0c2c4ef0046146a0b9c5a103a9057e07f800b022b056453940fd81fe49ac005407f9eee03fc00540538a2e26ec0f2400580a631cc0fe800502e60612002c0fd1c02014c639820302e63c2c773804123da1924345807f1a0a0ef482b934b00be4a4c90a8421000a44a4005839f1e0d0016002805318e6) (ReplayFast.packedGroup 6 0x180c01e8dbb24c600e206fcb0522d9033e279873281270b4416c825d0af612fc25e80cf0b562b1403a4017802e22a404985ed0ea212f406780df034e075c13f4093802e22a49b180df24c6005c454836506ba100c2a0876109ea05540498063022613340a140dfa4c6005c454836506ba433c2a0876109ea055200bc13b23a6068493181d10232005c72b836501be05520c4c7511621049e3fb8d0481ab12fc06a816a81ef49043a381c9079901062e58188807f049c020803e802b005407b40d5802a03520c1c0150305064e00a81928183005406040d1802a0342050c0150141062600a83548303005429a417b802a084a0b0c01502c105de00a846e82df0054185416b802a22520a7c0150f01046e00a877e819f00543ff40cd802a20d2053c0150f49026600a854a811b00542954079802a1aa203ac0150865019e16381d50b690196930849f1091017e1648fbf05bd015e58680cf12e90126024814080a305bc4f9403189420d62013c027006209b2027c0ff035501260478206807b023c102403988e62992019c1c102d5002602b803300ae34340048f1d1c1a112401c923d0c921a2c79980751e6e1ce47974039812a01e2019cd0d01da383479e8189007200f4740809906b63c7426785710092013c32991c70065013e265805f019a1df2024c10d26763cdc3be862d0f3500f607681f506b63c72019c0331a1a383479e818901da00e482e835b1e3a48a42678f3722ba2b443cd84ed03763f1a01cd09b0c8a40cc32486110c823fa422180391e5212bc042848b014e465412c9045097228840dc814f098e05dc3188fda806738340278c8300660d9c04a907d007a3c7479e818102f6014403280671caa04348168e0d08863b740f180490c823ae47eb866504d607a412a8233051e4612024c11b011a012431a907d030205ec032820e807b012401e4037806e281a0b7cdc702de222a10bc7c5238a002a02bc05700c61774899420f809e0812106c3cd2482281a0acc51702b1021e0e080b3010d082e3e380630cee270c3e3806306ed08264299329068240d2100c9010fea2732043c087096507b631182bc83a717241d786b4839349041c5864e837749041c5912720cd06ae08a82bc833716d40ea82bc831f083c38041758896120c2a986e082d74d9c26b416785e61c020a8c95d20b60d1209dc8a90a62023c8ad40558916116c17f84370c7e015417f8fe90bee0c0c0a88a20826f118c23086392741045e09b813b0ea103de2f5819a81e7262449782831309023e047870c81d7063c3b2408f802a03ac24182030a9e023c642844d24c609440b3915905b20b1c07f81d281d703ac241854f190a11340799263002a09440b382d881e732148ac40eb81d6120c00b844d1c56132c23840eb81ee03cc2659047011e11d4075895f12a215cc49b40f782ea411c24181ff0a9e023c22680f7195e1f4a07bc175208e07fc04787d30d3a11343b7864f035643bc2b340f382ea411c24181ff011e153c2268f9f0ede193c65781ab022e1a748779224811f321420980f7089a03cc2328c85090e080c0a28063011e0f243918c9a811f321422680f308ca121c1018145129200542768a150e2a404c34e808e81e7321420980f3190a1592079c203190a414403181ff0de22c740b580f3037505ae0ff86f1163a3f1c241854f0aaa32144a4905100c6005422681c9208e05ac16b857f13021c02079c5d1002e3f1c9178c8505b20ab4079883b10961d6c4e141bb8de215541ab873c81ef018c07b8fba831b018c11b41678a1e02c40c6400b82ce002a0dbc1c10376235a0d1c4c71e0242c201fc03f1a9505d6642800481bf0f0427a80df006d02de8538a8b003a02dc0ba892d03862bf4059823312ae17cc1928615203240ec16f81a313fd05d605b90a712ae2a2c0ba8157036e07b42f9824f05be283c3368ab083db2a2c8538957016e05d40ab81b7096206f42f0801d016a0cdc8a8809d0df6210430e8325049e318a0dbc9e513ee04044f84175816e17cc0ba82df121505d647281ed151502de0ba89a91516429c4ab801d016e2a343c28073037a093c507912525c905d654590a712ae007405b8a8d0f0a06f410040b7a14e00744ab9047056602dc4d9892d036e093c50789ff016602940ba8afc816f429c4ab8a8b041223541278a0f12f602cc4d480b70e31082654590a712ae06dc47e8201938e029419b8a7c83db19b40e141118e4604420cdc81d0ac24314060907e82eb01cc28e86190c2e18ac317819b02e907ae93184dd078e1294432413d81fe3ea4005408992222b7c23a8ac715a6131c05a808912ae04f4080832515b6185430e83c50d5a1bec9328fdb06422b8c38d81a70ea102260e581eb15c61d4485383c701122b820f5c0b5098e11d47ed86fb0d66080c84f8ff315b505660ac89d303c9078626e90b305a1077615981d50b65076e0528a7883b3194c949933a83ab0aec2bd82c680a7162402940d58b4203520c1c5770aea0a8a0bfc249045e0c4a0b6c0ff0f0a002a07dc16d02fd005e22680170de2153c2aa8662802f10c42d684cb002d033e1448ad28003000403680b901f6283c2648a07016604f40678cb1051504f65708ac70e56255a07dc46b0172033c5708ac712ae2b4c9578ada819f033c4bc8b19161a040457d40cf851225c44bb830f12e9)) (q (ReplayFast.packedGroup 6 0x20a028c09b11a20f140288079134604044cf4079813600ec1598079132a17a4860898c80f342a44ca405180760acc04d88d1078a014403c80ef002d01e603980790c32186c315867b26d642a496f407980e60c94393819f26d618ac33c90a91501014602880b5033a01cc01d82b300f226dc4ec407981de2b4a028c3c50136013e0918a6724d6042c026404182fe034c6e78fa507363ed201dc00b0bd6060c2d9400b811e0074020809b214e00ec00585a30422075499d804e8017144401d80790b46429c02880410126026c1e2821114da002c01e81f903ee326c043916e8077143c288803b08a60c1a01dc211214e010404d85eb10e622a41a2815122de00ea043c10d0f7e08240b880f280a3026c85380fe80870074128404180860144362855102e6321428785110bd6081c0fe9215008101460219171190a1544049850f0a22026c05880070b960acc01190a701fe45b400e820703fa085c13d8f9f0fa645bc03585e9010e0dc450640438132023c002850f0a2214a4046905b0136014402191331ff6207a028d1710a22143c294853110e6416c049809b012a429c07f916d042e498c8b7805101e502660478f8a812b17ac2759292812702dc04d898f14ca024c05b801681270b044e3407f8baa074a03ec019196501d60d3816280d71cd447b404d837a164a022c04500f9012e00c8c7c807304cc97486b4806f49ac6d1400985f20412003c04d00124874002804d056600242548365000e11d422583b30b2e04dc2d2809b003a12f40ba83cb01824c0404980ff09861cfc54589b10072428407e400786ca0d741b4804d001212a4003801d111e0a7401b8c9901d2012c39f80b7151629f447e89c7131e10ac481404b801201341b48007006e0074447829d06ba326407483651f9602a40534037827203740254007800e108c44780a10136013415984a9006d001e02682b30952001c04d84bf097a05ac01b4007809a00241ae8369000a0ffc16982d909ba018c02580e901ba3f2c05480070799013603a80050766223c004836908022a84823836500d64e840264075801201fc2778451097a01d42e3800508a217b48238177158a094203fc09b0bda411c60c85990b6607741b280e904fa15ec91c81ed002d01ae2e38451000a4c14183936280970014200809b111e02b201dc17902bd004e5028a0701e2460c09a400986d2004c01d800900d6413c02589c3139a236c4e28029138101ae00283ff06d215441e584510c7a198c025809b00fd00ee00e87028013001400983ff001200142a884bb190a114433180d504a100260028013190a11441b2835d07fe0da4481803b0b8e413c4918009068a018c25e8347019a02ac37a80bf140a281c23e806b07ae46fc09a403ba0460f1c4a6401381320d941b480050026007404a80c90076270c4e382b90f8a0d4c15f81788193004c00e93a101320d9400283ff080212a4053820720460f1c48192bf25821794127877b098a02cc8dd916703ce1bec102861d00da0afc94b8aa7019605f40de873f12ad029e00e888f2742411c1ae8369000a12a419880c901ce029c06c8903079a018c06740c9870e41cc26e815b05ad029e00e93a10662411c1ae8369000a12a407380a70192240c067c50b019e041a064c3cb016e03fc39f40a78802018c07a83cd016e1cfc0cc8c210bb1004e04c836506ba00141ff8369014e4e84447804d00c6032406c82070f2a20bc21787e9002600e48b780cf8e7e0afc1d540c9800a240c1e69023129a03244e189cd11b632f44e040c986d2004a026c2d9058e005c02682bf033203fc19a83cb078e04341bb8346814f00141ff84a9097a12fc04d80a703ba00de48180ab006e11f41bb89c2815727344ca8a6b12022a042f38736813300141ff84a908ea0ecc00e809b03ba00dc53b8a6b0402240454081b7016a032427b86150b7a179c356890306e605046564037806e233c47b8c7111f500de26b86fb0c3a00cc4c48a63138206e40ed401794e62a2c47e8a7d06e22992009c0950075002648187c701f24d5c51884c7016a0c3c3958958800b001400b844b03fe498c1288203001236ac590818907ee4222004d0c5103a034424d83d30352329a002c673012a005c2b1800524c6002453b8a61041623e40e0806d269e19f430e872714e1002600b85631206498c254800906d200ec4e689c111b611f40e083be8013005c0028563120619349318365002602641b48127182600dc4a680f10ef2018c08b847d04560b64004409983fa001600b856300260d9410283c3049e07bc04c8369000a1de44a680ab0f45026610281e7002e004c04c8a76815741440c640998ac628144818a6111f229140e0934f0cf219a4137895320a2018c0c582370f51005e93187030b5a004c1b285a10b4e026c22884bd030205bc00b82bb0132082c32984eb03b1026638185a10b5a026c009801705763b6200bc2ad034a1d42009c0170026098c20d842908464cfc055881d013102ae05580170026098c99f825f111e1ccc0e740ab802e004c13181cb0ea2223a009c013019e090c055888f0bda09f2055c013019e07cc05584bf097a01d2055c01704c2033c00982410cd6093c0ff80e5038e0b6416382af08a202aa067c0170026006c12881fb235e108c06793a08027004c363800501ba038406f8145002e) (ReplayFast.packedGroup 6 0x2c102916d008e4a5c426917100fe01dc020842e801700242fa824f00020e0c0058e2b08aa064a005c001039a17d41c1800906ce498c1b290470092429c05b824f000a000c3f9855f10120c7400d81af00fe1cec2174009800e00042fa81cd208e012493190a7016e093c00280030016002445e9263000217d40e69047009202dc1278005214e000c005855100124ae495e8031002202ec09640118012498c00085f5039a411c02480b7049e0014853800300164ae47158d41002224c400e4009839a02dc00285f50092498c853824f0002411c001800b1a8200444988e2b002600241028015163e005c00ec4d1007e41b409a85510a7e0d5c18382e30a36412402f801d13b602bc08a90f51b6100767bb897b0f7e0b8200bc3df0b0a0b5c1af927c802b3504715827102a61344974815c8013004c0e685f50092498c853824f0002411c05b80050006002c6a08e2b0aa245b40fe864f09a20022009c001039a17d48238049016e093c0029263214e000c0058d41063a00f4036916d036602f4304401185aa0e2c8e28075035a45b458f809080174b8c01c873e800714fc17583b3190a080c0ff8553006a1f1439f81c902ce002c013809d0006004453d8a7712a6282c09888f90bc23002008c149007e004c416801103ca022c418890480270c241468096802320b403981e501160e74615400b937a24dc46d89c3136a04244168010800b17d41279263208e002c002401181660132005c4850906154c8c880010766429c312874506da046c3854005a14e411c01586250bea093c024853f040a079c857800703321d1407f880902d20b7c917821506da00141a4812113da0dbc62a87e0800b00bc1ee875f1086020458b4001800e0014021824f000216dc2f685b50aea2a6401d859b02f6115417791010b96026c2a2814b0022008463b884b187a1de407540058bda000404d8043049e019c2db85b50aea2a6401d859b02f611542e586e709aa02740278a011f760adc0cd8033002e1d240c888af0411000600385ed0136004c00090a7039600b4108801d0016168c01180050baa4d6c17782d1031e044402d890710ca01ec7ee818706d9001600287108017026c01b4005a10a42e4011907e8003026c07f8001042217b4002800b002a0f140324005803a00144a680010422004c2f69241079a01940118c128003084400e800500260acc5458079041a258450380b90002015c479895d06e20222002c2b3013600741f3816d027a03f40af82ed000a153448140138026084400e81ff00d6021a009c2110106002c2ed808d0bda168c431809b0026014402e81f100d205e40af81cb0e410146041800b011a004c2f685a310c613f4159809b03f6093c02883e702be03f409e82ed0bd219e433d87070dee240c357847d0b821522028c5ed0106168c43181fb00160142046c5ed0b46218c005809b0e4603fc0fd8051805a090c02840138bda168c431800b0106004c00d81fb049e25340e5810f2285004e2f685a310c6002c2ed8083011a07ec127894d005a4714009408d83e2010a043c5ed08ae053a041c1ef008501b694b803c80d707cc12840658b5e29b439f405b82c20ac2028c5a90e21000e23280031bf645da027ca992202019201bc5ed027d007e0df82f50cf218ac09787e6801b0a2408585230752003400f403393de32a41264027804e036c1ce8b16805b0f1c867400f801e29bc53088f7006626240dc8a6b14c6131c05a802d1fb61bec30e86b3064a1c9c932895100da3fcc2c3402d94d6298423e890314c623dc01980b5005a2544935804f009a32d4756402d94d6298423e890308ea051c103806a801f23dc0078a61000a240c5318a6b0bca11f404e8007016a08441b683490345003e53088f714c629ac01b80051206003c2b283c700a1003e53088f7006e00144818a6b08fa003c0198a63000e254493580ff00e60a5c4618dcd1b8a30d45338a43005a4a7c62d403794c2299447b8033131206e453180b514de00dc4a8926b01fe01cc14b8053018a299c30c8cb50c56290c084812a806f429c537800f14ca240c28b89bb00b60f1c7d7400f801e298453280331312001c47b8a6b07d20e441f6839f14d229bc0b284d5000a176c481847d006e34bc6638d3301fe0afc7f98a14806f15e41af81e0801f298453280331312298c0038a6b098e23dc05a800f07d20fb45348a6f02ca135410880050bb6240c23e8d191ec605341af8a6727220f1c0cb8036801f298453288f700662624531800714d6131c05a88011006021c537911701060d9c69d8cdb095a077c320808d1a7242648c8800f198a419493591630b0e3482046c0071a7612ac25684790c7e137c27f8e451a79020e0438a6f14ca020c853851713763db2041c0330105021e530803314d6298c26388f7016a0844002890308fa05347b08a67078e020e93580ff1b41016e5318a6b14c201461878a66806700cc533806312a229ac47b81571206298465b88c31412175c521403391ee018c4a88a6302022982002c0050796026c07f80510016084401987c512ad00ce02d8211000a026c028800b010600cc4a8408381fe2a2c7cf873f03fe03da019c05b08ea00ca02dc00b030a1e5497180c0806700ec159800b006612a402d40798016016a028c051000b17ac005800520fe1f542ae85750aee))) (q (q (ReplayFast.packedGroup 5 0x6c00885e90016008c039802106e2263452589c48043008c091801f00360034481800b00220bac162898d005204040798cb50041008e0068903214e006c008800b000225543338370803f0004542800b00220034481801b0002429c4af801f00e617a40e082eb016a0dc40808d6f004a2a4419093090cb1007e005800102ae2a140808a90803729c40008a7b0022002c00d85731385006e00d8953100e202c0008a7b001a0044005801f036a270a00fc0b5098e17a40e082db0cfa19d433d861d0d661bdc393837322a201bc22d84ad0956443c240856b0dc6035c14885270659006e00690a712050036005801103820bac000801f0036201c53884c7016a00340918063131621dc85a90a1084a1d2433e80a3013e187434f86b30e4e42c41b991b90c0a3fa402a83eb18fd0036005801b14e202d400884c7100e202c00f853f0bd2070416d82eb0f8e254c2a380c3025206546f480590cf219f433a807100de11ec23b84ab0d861acc8588085001a4604348856d02061b6a00dc53f0016004417580010fb2006c4aa802906e20c3c4a682b30cce0ad44ac80a9023e071c92082a900c2452a00dc01f0022018c00d82eb00160004011802906e20a1432c4023948e26343848a7c8037004400f800b08fa15cc29f801b068d00860058a7f0b02264200fc53f00160044175800114f62a143ec8029061e257c234801b152100760008a8c802f0b0c49b401194ee0044481801712b61f640054017802229dc0008a9700c6265400b81a100362a3c54083310646000428b8a8b13760fb47c4401b878e150200bc001152e018c4ca8903149a1c245454011a14e002c53b895b00e6000454b82eb00223e7c08e8a13069e186c33d81b51399004653b895b001601cc0008a970bc6007a005c0110016000c007800100362412008c901001623ec26380110006003c0df8001120a4e3425888da8023002c85388c880170004482800b002e2324031801080370b0c46d401780160004482801b208e005c008c011119d005e00b89008037240c48088f908fa2294007401187da23f2005c9030016007482389010002241412788ef0992236c00884b124ce0b24379801b119d007600582b3208d006e37f837f11f9002e4808001120a003c46d84b1058604940df800a800b03fc0024017896a0b244828011049e23ba00ad27d2549004e4a78cb714a9004647a866d11b5002e07181c100c62322004c0ff0a7e014c00480ef0f0a06e42c480fb014a0cdc4aa400981fe14fc02987850b1224bc12781b1196e0562002cfa900a62a5a001c1cd0bea0124823800124c6429c05b824f000a000c004836506ce) (ReplayFast.packedGroup 4 0x6e41278a0b0a1204c48764007801a003c001801700260014000851712060024006800f049e000c4dd8001000e004c28b81cd0222006463b80bd0dda01147f98c9b0036012a00cc00d001e000c481800508fa26ec00080070a2e07343a7801b1f6e00647da8e570eb21984069401b800a0034007800309620d1a00bc013000a000453d80171331004e00d8063000a003400780030002240c005801f14f6093c5058d350cda004a00fc001000e006c0318005001a003c2fa801f12be0b7c127894f0cda252a00fc005001a003c00180010a2e240c0058073196e093c50b89bb096201f200dc063001a003c001824f16010016006800f000600140008a971376093c006800f0bea455c005806312b606f4001890300022a5c2ef81cd14ee0f3403981c5149a408c69a82dc800b0034007800300022a5c4dd89030bbe002c4ca80050372093c823820105ae0acc2b781eb1525005e00581b9001a003c00189030002093c4e88a17014a196c30f90e6802b32dc0e1401189620294876400d8016004400d801f0042018c0068955002e0dc2006c00d120600840ab801f0036002c00a82c3138a04044e44015801a240c010800b0022006c2f4880f00e6055c0e08371096629fc52386790cfa042c298862b0c3a2c0c063834f01da027400a8a0c8043)) (q (ReplayFast.packedGroup 1 0x544ab4005801a003c0018903000a177c000800b00c6093c4c789c7141e06e40084005803a0006009800d001e000c48180050bca002c00080071316) (ReplayFast.packedGroup 0 0x115160004006800f0006240c0058a73000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26990 : (runProg 6 (evenMask 217) (s26990,get4 s26990 0) p26990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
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
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [30] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h82 h84 h86 h88 h90 h92 h102 h104 h106 h110 h112
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26990 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4377 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1006 84),(R Z5406 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6697 u110 110),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3325,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z199 1),(R Z4572 u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1393,(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),Z1393,Z1393⟩,⟨(R Z2671 u20 20),(R Z6834 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3620,Z7441,Z3620,Z3620⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5782 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2977,(R Z6974 u92 92),Z2977,Z2977⟩,⟨Z3848,(R (R Z7673 u44 44) u92 92),Z3848,Z3848⟩⟩,⟨⟨Z708,(R (R Z5088 u26 26) u90 90),Z708,Z708⟩,⟨Z2109,(R Z6211 u82 82),Z2109,Z2109⟩,⟨(R u127 Z3164 127),(R Z7115 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4084 u100 100),(R (R Z7787 u44 44) u110 110),(R Z4084 u100 100),(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4424,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5471 u100 100),Z1082,Z1082⟩,⟨(R u113 Z2530 113),Z6730,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z7256 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z250,(R (R Z4662 u106 106) u120 120),Z250,Z250⟩,⟨Z1481,(R Z5636 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2743 113),(R Z6870 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,Z7477,Z3661,Z3661⟩⟩,⟨⟨Z562,(R (R (R Z4865 u72 72) u100 100) u120 120),Z562,Z562⟩,⟨Z1765,(R Z5860 u120 120),Z1765,Z1765⟩,⟨(R u63 Z3019 63),(R Z7005 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3882,(R Z7700 u44 44),Z3882,Z3882⟩⟩,⟨⟨(R u15 Z739 15),(R Z5141 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2155,(R Z6335 u110 110),Z2155,Z2155⟩,⟨Z3208,(R Z7133 u110 110),Z3208,Z3208⟩,⟨Z4140,(R Z7836 u44 44),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4476 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1161 88),Z5508,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u49 Z2547 49),(R Z6754 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R (R Z7289 u82 82) u110 110),Z3488,Z3488⟩⟩,⟨⟨Z364,(R Z4728 u120 120),Z364,Z364⟩,⟨Z1514,(R Z5705 u120 120),Z1514,Z1514⟩,⟨(R (R Z2801 u86 86) u120 120),Z6895,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3716,(R Z7600 u44 44),Z3716,Z3716⟩⟩,⟨⟨Z613,(R (R Z4945 u86 86) u106 106),Z613,Z613⟩,⟨Z1834,Z6027,Z1834,Z1834⟩,⟨Z3080,Z7035,Z3080,Z3080⟩,⟨(R Z4002 u72 72),Z7732,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5329 u26 26) u86 86) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2240 u111 111),Z6535,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3241 63),Z7161,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4523 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z5532 u26 26) u90 90) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2621 113),Z6790,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,Z7397,Z3542,Z3542⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4789 u72 72) u86 86) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5736 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2914 49),(R Z6916 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3773,(R Z7642 u92 92),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z658 79),Z4991,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1957 102),(R Z6103 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3120 u92 92),(R Z7070 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩,⟨(R Z4042 u72 72),(R (R Z7759 u44 44) u110 110),(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩,⟨⟨(R Z887 u20 20),(R Z5371 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6611 u44 44),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3266 63),(R Z7191 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4382 u26 26) u90 90) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,(R (R Z5420 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u49 Z2510 49),Z6707,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,(R (R Z7237 u82 82) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z221 65),(R Z4588 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1413,Z1413⟩,⟨Z2700,(R Z6843 u44 44),Z2700,Z2700⟩,⟨Z3637,(R Z7448 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4839 u72 72) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5818 u103 103) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2989 u26 26),(R Z6980 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3861,(R (R Z7679 u44 44) u92 92),Z3861,Z3861⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z5104 u26 26) u90 90),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z2131 u106 106),(R Z6227 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3177,Z7119,Z3177,Z3177⟩,⟨Z4098,(R Z7793 u110 110),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4432 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1086,(R Z5487 u103 103),Z1086,Z1086⟩,⟨(R u113 Z2534 113),Z6737,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z7263 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R Z272 u38 38),Z4676,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1494,(R (R Z5665 u100 100) u106 106),Z1494,Z1494⟩,⟨Z2753,(R Z6875 u44 44),Z2753,Z2753⟩,⟨Z3668,(R Z7485 u110 110),Z3668,Z3668⟩⟩,⟨⟨Z582,(R (R Z4884 u72 72) u106 106),Z582,Z582⟩,⟨Z1787,Z5955,Z1787,Z1787⟩,⟨(R u63 Z3037 63),(R Z7012 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3886,Z7709,Z3886,Z3886⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5150 u100 100) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2212 u44 44),(R Z6435 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3216,Z7139,Z3216,Z3216⟩,⟨Z4148,Z7841,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4490,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1168,Z1168⟩,⟨(R u49 Z2551 49),(R (R Z6759 u44 44) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,Z7297,Z3495,Z3495⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4737 u26 26) u72 72) u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1529,(R Z5711 u100 100),Z1529,Z1529⟩,⟨(R u63 Z2815 63),Z6899,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3735,(R Z7626 u44 44),Z3735,Z3735⟩⟩,⟨⟨(R Z617 u92 92),(R Z4951 u86 86),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1871,Z6043,Z1871,Z1871⟩,⟨Z3093,(R Z7042 u82 82),Z3093,Z3093⟩,⟨(R (R Z4010 u72 72) u100 100),(R Z7737 u110 110),(R (R Z4010 u72 72) u100 100),(R (R Z4010 u72 72) u100 100)⟩⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5334 u26 26) u86 86) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2278,(R Z6555 u110 110),Z2278,Z2278⟩,⟨(R u127 Z3249 127),(R Z7165 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R (R Z4258 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4532,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,(R (R Z5537 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u113 Z2632 113),Z6817,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,Z7421,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4794 u72 72) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5750 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2940 113),Z6936,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3813,(R (R Z7648 u92 92) u110 110),Z3813,Z3813⟩⟩,⟨⟨Z671,Z5006,Z671,Z671⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6139,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3124,Z7080,Z3124,Z3124⟩,⟨Z4050,(R Z7763 u110 110),Z4050,Z4050⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5377 u86 86) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2355,Z6623,Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R (R Z7197 u44 44) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4392 u26 26) u90 90) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1064,(R (R Z5426 u26 26) u90 90),Z1064,Z1064⟩,⟨(R u49 Z2518 49),Z6716,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,(R Z7247 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z232 65),(R Z4632 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1452,(R (R Z5576 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u49 Z2718 49),Z6847,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3644,Z7452,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4852 u72 72) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1727,(R (R Z5825 u103 103) u120 120),Z1727,Z1727⟩,⟨Z3002,Z6991,Z3002,Z3002⟩,⟨Z3866,(R (R Z7684 u92 92) u110 110),Z3866,Z3866⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5109 u26 26) u90 90),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z2141,Z6271,Z2141,Z2141⟩,⟨Z3195,(R Z7124 u110 110),Z3195,Z3195⟩,⟨(R Z4112 u120 120),(R Z7809 u44 44),(R Z4112 u120 120),(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4448,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,(R Z5493 u106 106),Z1096,Z1096⟩,⟨(R u113 Z2538 113),Z6742,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,(R Z7280 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z300,Z4692,Z300,Z300⟩,⟨Z1499,(R (R Z5680 u103 103) u106 106),Z1499,Z1499⟩,⟨Z2768,Z6881,Z2768,Z2768⟩,⟨Z3684,(R Z7567 u92 92),Z3684,Z3684⟩⟩,⟨⟨Z593,Z4910,Z593,Z593⟩,⟨(R (R Z1812 u100 100) u103 103),Z5991,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u127 Z3051 127),Z7026,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R Z3980 u72 72),Z7722,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5175 u106 106) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2219,(R Z6455 u92 92),Z2219,Z2219⟩,⟨Z3225,Z7143,Z3225,Z3225⟩,⟨(R Z4160 u103 103),(R Z7848 u44 44),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨Z88,Z4506,Z88,Z88⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R Z5520 u26 26) u90 90),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120)⟩,⟨(R u113 Z2572 113),(R Z6763 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3503,(R (R Z7338 u44 44) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z414 1),(R Z4757 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5716 u100 100),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6906 u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3746,(R Z7633 u92 92),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4968 u26 26) u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1896 u38 38),Z6067,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3100,(R (R Z7049 u82 82) u110 110),Z3100,Z3100⟩,⟨(R (R Z4022 u72 72) u106 106),Z7742,(R (R Z4022 u72 72) u106 106),(R (R Z4022 u72 72) u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2300,Z6571,Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R Z7169 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨Z152,Z4546,Z152,Z152⟩,⟨Z1381,(R (R (R (R Z5543 u26 26) u90 90) u100 100) u103 103),Z1381,Z1381⟩,⟨(R u113 Z2636 113),(R Z6823 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,(R Z7425 u92 92),Z3594,Z3594⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4803 u72 72) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1629,(R (R (R Z5765 u100 100) u103 103) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2952 113),Z6943,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3826,(R Z7654 u92 92),Z3826,Z3826⟩⟩,⟨⟨Z690,(R (R Z5014 u100 100) u106 106),Z690,Z690⟩,⟨(R Z2001 u40 40),Z6159,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3128 63),Z7106,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4064,Z7767,Z4064,Z4064⟩⟩,⟨⟨(R u84 Z949 84),(R (R (R Z5390 u86 86) u103 103) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6667,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7201 u82 82),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩,(R (R Z4316 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u86 86),(R Z5444 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u113 Z2526 113),(R Z6726 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R (R Z7252 u44 44) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z239 65),(R Z4644 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,(R (R Z5586 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u113 Z2732 113),(R Z6852 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3651,Z7460,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4860 u72 72) u100 100) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1736,(R Z5841 u106 106),Z1736,Z1736⟩,⟨(R (R Z3015 u90 90) u106 106),Z6998,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3875,(R Z7692 u44 44),Z3875,Z3875⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5114 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2145,Z6291,Z2145,Z2145⟩,⟨Z3200,Z7128,Z3200,Z3200⟩,⟨(R Z4126 u86 86),Z7817,(R Z4126 u86 86),(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4464,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),(R Z5500 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2543 49),Z6746,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,(R (R Z7285 u44 44) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z340 79),Z4708,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,(R Z5695 u120 120),Z1504,Z1504⟩,⟨(R Z2778 u38 38),(R Z6889 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3699,Z7585,Z3699,Z3699⟩⟩,⟨⟨Z604,(R Z4940 u86 86),Z604,Z604⟩,⟨(R Z1817 u103 103),(R Z6011 u44 44),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 Z3062 127),(R Z7031 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7728 u110 110),(R (R (R Z3994 u26 26) u72 72) u90 90),(R (R (R Z3994 u26 26) u72 72) u90 90)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5317 u86 86) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2230,Z6503,Z2230,Z2230⟩,⟨(R Z3229 u110 110),Z7151,(R Z3229 u110 110),(R Z3229 u110 110)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4514 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1260 u26 26),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2594,(R Z6781 u92 92),Z2594,Z2594⟩,⟨Z3524,(R Z7357 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4784 u72 72) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5730 u103 103),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6912 u44 44) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3763,(R (R Z7638 u44 44) u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4973 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1923 u103 103),(R Z6087 u110 110),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3111,Z7058,Z3111,Z3111⟩,⟨(R Z4030 u72 72),(R Z7755 u110 110),(R Z4030 u72 72),(R Z4030 u72 72)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5365 u86 86) u103 103),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2340,Z6591,Z2340,Z2340⟩,⟨(R u127 Z3261 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R Z4276 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4560 u100 100) u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1388 u92 92),(R (R (R Z5549 u26 26) u90 90) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2653,(R Z6827 u92 92),Z2653,Z2653⟩,⟨Z3616,(R (R Z7430 u92 92) u110 110),Z3616,Z3616⟩⟩,⟨⟨Z496,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z496,Z496⟩,⟨(R u88 Z1647 88),(R (R (R Z5771 u100 100) u106 106) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2958 113),Z6970,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3830,(R Z7658 u92 92),Z3830,Z3830⟩⟩,⟨⟨Z695,(R Z5040 u106 106),Z695,Z695⟩,⟨Z2104,(R Z6175 u82 82),Z2104,Z2104⟩,⟨(R u127 Z3153 127),(R Z7110 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4076,(R Z7782 u44 44),Z4076,Z4076⟩⟩,⟨⟨(R u84 Z953 84),(R (R Z5398 u86 86) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6683 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R (R Z7228 u82 82) u92 92),Z3318,Z3318⟩,(R Z4344 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4379 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5415 u86 86) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z6699 u110 110),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3326,(R (R (R Z7234 u82 82) u92 92) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4578 u100 100) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1400,(R (R (R Z5564 u26 26) u90 90) u103 103),Z1400,Z1400⟩,⟨(R u84 Z2682 84),Z6836,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3632,Z7442,Z3632,Z3632⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z4824 u26 26) u72 72) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5786 u100 100) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2986,(R Z6976 u92 92),Z2986,Z2986⟩,⟨Z3849,(R (R Z7674 u92 92) u110 110),Z3849,Z3849⟩⟩,⟨⟨Z709,(R Z5092 u100 100),Z709,Z709⟩,⟨Z2125,(R (R Z6215 u44 44) u82 82),Z2125,Z2125⟩,⟨(R u127 Z3165 127),(R Z7116 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4090 u103 103),(R Z7788 u44 44),(R Z4090 u103 103),(R Z4090 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4426,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,(R Z5472 u100 100),Z1083,Z1083⟩,⟨(R u113 Z2531 113),(R Z6731 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R (R Z7260 u44 44) u82 82),Z3417,Z3417⟩⟩,⟨⟨Z258,(R (R Z4664 u106 106) u120 120),Z258,Z258⟩,⟨Z1482,(R Z5640 u120 120),Z1482,Z1482⟩,⟨(R u113 Z2744 113),Z6871,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3663,Z7478,Z3663,Z3663⟩⟩,⟨⟨Z565,(R (R Z4867 u72 72) u100 100),Z565,Z565⟩,⟨Z1770,Z5862,Z1770,Z1770⟩,⟨(R u63 Z3024 63),Z7006,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3883,Z7702,Z3883,Z3883⟩⟩,⟨⟨(R u15 Z741 15),Z5142,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2156,Z6347,Z2156,Z2156⟩,⟨Z3210,Z7134,Z3210,Z3210⟩,⟨Z4142,(R Z7837 u110 110),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4482 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1162 88),(R (R Z5510 u26 26) u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u49 Z2548 49),(R Z6755 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,(R Z7290 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z374 u24 24),Z4732,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1515,Z5707,Z1515,Z1515⟩,⟨Z2806,(R Z6896 u44 44),Z2806,Z2806⟩,⟨Z3719,Z7604,Z3719,Z3719⟩⟩,⟨⟨(R Z614 u92 92),(R Z4946 u86 86),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6031,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z3086,Z7036,Z3086,Z3086⟩,⟨(R Z4004 u72 72),Z7733,(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩,⟨⟨(R u79 Z785 79),(R (R (R (R Z5330 u26 26) u86 86) u90 90) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2241 u111 111),Z6539,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3244 63),Z7162,(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4524 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5534 u26 26) u90 90) u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2622 113),Z6791,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,(R Z7411 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4791 u72 72) u86 86) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5737 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2920 49),Z6922,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3793,(R Z7643 u92 92),Z3793,Z3793⟩⟩,⟨⟨(R u79 Z659 79),(R Z4992 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1960 102),Z6107,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z3121 u92 92),(R Z7077 u44 44),(R Z3121 u92 92),(R Z3121 u92 92)⟩,⟨(R Z4044 u72 72),(R Z7760 u44 44),(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5374 u86 86) u100 100) u103 103),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6614 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3268 63),(R Z7192 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4292 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4383 u26 26) u90 90) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R (R (R Z5421 u26 26) u90 90) u100 100),Z1046,Z1046⟩,⟨(R u49 Z2511 49),Z6711,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R (R Z7244 u82 82) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4624 u103 103) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2706 49),(R Z6844 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7449 u110 110),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4842 u72 72) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2990 u26 26),(R Z6981 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3862,(R (R Z7680 u44 44) u92 92),Z3862,Z3862⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z5105 u26 26) u90 90) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z2133 u106 106),(R Z6231 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3185,Z7120,Z3185,Z3185⟩,⟨Z4100,Z7794,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4438 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,(R Z5488 u106 106),Z1093,Z1093⟩,⟨(R u113 Z2535 113),Z6738,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R Z7264 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u102 Z282 102),(R Z4682 u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1495,(R Z5667 u100 100),Z1495,Z1495⟩,⟨Z2755,(R Z6876 u44 44),Z2755,Z2755⟩,⟨Z3670,Z7486,Z3670,Z3670⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4887 u72 72) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1788,Z5959,Z1788,Z1788⟩,⟨(R u127 Z3045 127),Z7015,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z3974 u72 72),Z7711,(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5152 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2214 u44 44),Z6445,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3218,(R Z7140 u44 44),Z3218,Z3218⟩,⟨(R Z4150 u100 100),Z7842,(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4492,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1171,(R (R Z5515 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u113 Z2568 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3496,Z7298,Z3496,Z3496⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4740 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1530,(R Z5712 u100 100),Z1530,Z1530⟩,⟨(R u63 Z2826 63),Z6900,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3739,(R Z7629 u110 110),Z3739,Z3739⟩⟩,⟨⟨Z618,(R (R Z4952 u26 26) u90 90),Z618,Z618⟩,⟨(R Z1892 u38 38),Z6051,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3094 u44 44),(R Z7043 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R (R Z4012 u72 72) u100 100),Z7738,(R (R Z4012 u72 72) u100 100),(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R (R Z5335 u26 26) u86 86) u90 90),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u112 Z2287 112),Z6559,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u127 Z3250 127),(R Z7166 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R (R Z4260 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨Z139,Z4534,Z139,Z139⟩,⟨Z1343,(R (R (R Z5539 u26 26) u90 90) u120 120),Z1343,Z1343⟩,⟨(R u113 Z2633 113),(R Z6818 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3582,Z7422,Z3582,Z3582⟩⟩,⟨⟨Z455,(R (R (R Z4796 u72 72) u86 86) u120 120),Z455,Z455⟩,⟨Z1606,Z5752,Z1606,Z1606⟩,⟨(R u113 Z2943 113),Z6937,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3814,(R Z7649 u92 92),Z3814,Z3814⟩⟩,⟨⟨Z678,(R Z5009 u120 120),Z678,Z678⟩,⟨(R u102 Z1969 102),Z6147,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3125 63),Z7081,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z4052,(R Z7764 u110 110),Z4052,Z4052⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5379 u86 86) u100 100) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2358,Z6627,Z2358,Z2358⟩,⟨(R u127 Z3291 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R Z4308 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1065,Z1065⟩,⟨(R u49 Z2522 49),(R Z6719 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3380,(R Z7248 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4638 u103 103) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1455,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1455,Z1455⟩,⟨(R u49 Z2719 49),Z6848,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,Z7455,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z544 79),(R Z4853 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1733 u38 38),(R (R Z5829 u103 103) u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z3012 u106 106),Z6992,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3868,(R Z7687 u92 92),Z3868,Z3868⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5110 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2142,(R Z6275 u44 44),Z2142,Z2142⟩,⟨Z3196,Z7125,Z3196,Z3196⟩,⟨Z4116,(R Z7813 u110 110),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4452,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z5494,Z1129,Z1129⟩,⟨(R u113 Z2540 113),(R Z6743 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z7281 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z308 15),(R Z4698 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1500,(R Z5682 u103 103),Z1500,Z1500⟩,⟨(R Z2774 u38 38),Z6883,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3686,(R (R Z7573 u44 44) u92 92),Z3686,Z3686⟩⟩,⟨⟨Z595,(R Z4911 u100 100),Z595,Z595⟩,⟨(R (R Z1813 u100 100) u103 103),Z5995,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u127 Z3056 127),(R Z7028 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z3986 u72 72) u86 86),(R Z7724 u44 44),(R (R Z3986 u72 72) u86 86),(R (R Z3986 u72 72) u86 86)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5177 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2223,(R (R Z6474 u44 44) u92 92),Z2223,Z2223⟩,⟨(R Z3226 u110 110),Z7144,(R Z3226 u110 110),(R Z3226 u110 110)⟩,⟨(R Z4162 u106 106),(R Z7850 u110 110),(R Z4162 u106 106),(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4508,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,(R (R Z5521 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u113 Z2573 113),Z6764,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,(R Z7349 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4758 u72 72) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5725 u103 103) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2870,(R Z6907 u82 82),Z2870,Z2870⟩,⟨Z3747,(R Z7634 u92 92),Z3747,Z3747⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4969 u26 26) u90 90) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1897,Z6071,Z1897,Z1897⟩,⟨Z3105,(R Z7050 u82 82),Z3105,Z3105⟩,⟨(R (R Z4024 u72 72) u106 106),(R Z7743 u44 44),(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2318,Z6579,Z2318,Z2318⟩,⟨(R u127 Z3256 127),Z7170,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨Z159,Z4548,Z159,Z159⟩,⟨Z1382,(R (R (R (R Z5544 u26 26) u90 90) u100 100) u106 106),Z1382,Z1382⟩,⟨Z2645,(R (R Z6824 u44 44) u92 92),Z2645,Z2645⟩,⟨Z3613,(R Z7426 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1630 u24 24),(R (R Z5767 u100 100) u103 103),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2953 113),Z6944,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3827,(R (R Z7655 u44 44) u92 92),Z3827,Z3827⟩⟩,⟨⟨Z691,(R (R Z5018 u100 100) u120 120),Z691,Z691⟩,⟨(R Z2002 u40 40),Z6163,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3140 63),(R Z7107 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R (R Z4068 u26 26) u90 90),Z7768,(R (R Z4068 u26 26) u90 90),(R (R Z4068 u26 26) u90 90)⟩⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5394 u86 86) u103 103) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6671,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3297 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4412 u26 26) u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u86 86),(R (R Z5466 u100 100) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u113 Z2527 113),(R Z6727 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7253 u82 82) u110 110),Z3395,Z3395⟩⟩,⟨⟨Z244,(R Z4648 u103 103),Z244,Z244⟩,⟨Z1478,(R Z5595 u120 120),Z1478,Z1478⟩,⟨(R u113 Z2733 113),Z6854,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3652,(R Z7464 u110 110),Z3652,Z3652⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1737 u38 38),(R (R Z5844 u106 106) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6999,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3879,(R Z7693 u110 110),Z3879,Z3879⟩⟩,⟨⟨(R u15 Z731 15),(R Z5128 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2146,(R Z6301 u92 92),Z2146,Z2146⟩,⟨Z3201,Z7129,Z3201,Z3201⟩,⟨(R Z4128 u86 86),(R (R Z7833 u44 44) u110 110),(R Z4128 u86 86),(R Z4128 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4468,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1156 88),Z5501,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u49 Z2544 49),Z6747,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,(R (R Z7286 u44 44) u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z343 79),(R Z4722 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1508,Z5697,Z1508,Z1508⟩,⟨(R Z2779 u38 38),Z6890,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3701,Z7587,Z3701,Z3701⟩⟩,⟨⟨Z606,(R Z4941 u86 86),Z606,Z606⟩,⟨Z1821,(R Z6015 u110 110),Z1821,Z1821⟩,⟨(R u127 Z3063 127),(R Z7032 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R (R Z3996 u26 26) u72 72) u90 90),(R Z7729 u110 110),(R (R (R Z3996 u26 26) u72 72) u90 90),(R (R (R Z3996 u26 26) u72 72) u90 90)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5321 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2236 u111 111),(R Z6519 u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3232 63),(R Z7158 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4516 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,(R (R Z5527 u26 26) u90 90),Z1273,Z1273⟩,⟨(R u49 Z2597 49),Z6783,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z7365 u44 44),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z4785 u26 26) u72 72) u86 86) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5732 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6913 u82 82) u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3765,(R (R Z7639 u92 92) u110 110),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6091,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3114,(R Z7063 u44 44),Z3114,Z3114⟩,⟨(R Z4032 u72 72),Z7756,(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5366 u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2341,Z6595,Z2341,Z2341⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7178 u82 82),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩,(R (R Z4282 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4562 u100 100) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1389 u92 92),(R (R (R Z5550 u26 26) u90 90) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2658,(R Z6828 u92 92),Z2658,Z2658⟩,⟨Z3617,(R Z7431 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R Z506 u90 90),(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1655 u92 92),(R (R Z5772 u100 100) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2961,(R Z6971 u92 92),Z2961,Z2961⟩,⟨Z3831,(R Z7659 u92 92),Z3831,Z3831⟩⟩,⟨⟨Z702,(R (R (R Z5074 u26 26) u86 86) u90 90),Z702,Z702⟩,⟨Z2105,(R Z6195 u82 82),Z2105,Z2105⟩,⟨(R u127 Z3154 127),(R Z7112 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4078,(R Z7783 u110 110),Z4078,Z4078⟩⟩,⟨⟨Z969,(R (R (R Z5400 u86 86) u106 106) u120 120),Z969,Z969⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6687 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,(R (R Z7229 u82 82) u92 92),Z3320,Z3320⟩,(R (R Z4372 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4380 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z5417 u86 86),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6703,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3351,(R (R Z7235 u82 82) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4580 u100 100) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1401,(R (R (R Z5565 u26 26) u90 90) u103 103),Z1401,Z1401⟩,⟨(R u84 Z2688 84),Z6838,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3633,Z7444,Z3633,Z3633⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R (R Z4825 u26 26) u72 72) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5787 u100 100) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2987 u26 26),(R (R Z6977 u44 44) u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3854,(R Z7677 u92 92),Z3854,Z3854⟩⟩,⟨⟨Z711,(R (R Z5102 u26 26) u90 90),Z711,Z711⟩,⟨Z2128,(R (R Z6219 u82 82) u110 110),Z2128,Z2128⟩,⟨(R u127 Z3166 127),(R Z7117 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4092 u103 103),(R Z7789 u44 44),(R Z4092 u103 103),(R Z4092 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4428,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,(R (R Z5481 u103 103) u106 106),Z1084,Z1084⟩,⟨(R u113 Z2532 113),Z6733,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R (R Z7261 u82 82) u110 110),Z3418,Z3418⟩⟩,⟨⟨Z261,(R Z4668 u106 106),Z261,Z261⟩,⟨Z1490,(R Z5653 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2745 113),Z6873,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3665,(R Z7481 u44 44),Z3665,Z3665⟩⟩,⟨⟨Z573,(R (R (R Z4876 u72 72) u103 103) u106 106),Z573,Z573⟩,⟨Z1774,Z5868,Z1774,Z1774⟩,⟨(R u63 Z3025 63),Z7007,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3884,Z7704,Z3884,Z3884⟩⟩,⟨⟨(R u79 Z742 79),Z5146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2189,Z6411,Z2189,Z2189⟩,⟨Z3212,Z7135,Z3212,Z3212⟩,⟨Z4144,(R Z7838 u110 110),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4484 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u49 Z2549 49),(R Z6756 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R Z7291 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R Z375 u40 40),(R Z4733 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1516,(R (R Z5709 u100 100) u103 103),Z1516,Z1516⟩,⟨(R u63 Z2808 63),(R Z6897 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3721,Z7611,Z3721,Z3721⟩⟩,⟨⟨(R Z615 u92 92),(R Z4947 u86 86),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6035 u82 82),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z3089,(R Z7038 u82 82),Z3089,Z3089⟩,⟨(R Z4006 u72 72),Z7735,(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R (R Z5332 u26 26) u86 86) u90 90) u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u112 Z2274 112),Z6547,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3247 63),(R (R Z7163 u44 44) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4526 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5535 u26 26) u90 90) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2623 113),Z6792,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7413,Z3553,Z3553⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4792 u72 72) u86 86) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5740 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2921 49),(R Z6934 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3794,(R Z7646 u92 92),Z3794,Z3794⟩⟩,⟨⟨(R u79 Z660 79),Z5001,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6131,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z3122 u92 92),(R Z7078 u110 110),(R Z3122 u92 92),(R Z3122 u92 92)⟩,⟨(R Z4046 u72 72),(R Z7761 u44 44),(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5375 u86 86) u100 100) u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2347 u111 111),(R Z6615 u110 110),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3269 63),(R Z7193 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R Z4302 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1048,(R (R (R Z5423 u26 26) u90 90) u103 103),Z1048,Z1048⟩,⟨(R u49 Z2514 49),Z6713,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R Z7245 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z226 65),(R Z4626 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5571 u26 26) u90 90) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2707 49),Z6845,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,Z7450,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4849 u72 72) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,(R (R Z5821 u103 103) u106 106),Z1712,Z1712⟩,⟨(R Z2991 u26 26),Z6989,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3863,(R (R Z7681 u44 44) u92 92),Z3863,Z3863⟩⟩,⟨⟨(R Z721 u110 110),(R (R (R Z5107 u26 26) u90 90) u103 103),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z2134 u106 106),Z6255,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3186,Z7122,Z3186,Z3186⟩,⟨Z4104,Z7796,Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z35,(R Z4440 u103 103),Z35,Z35⟩,⟨Z1094,(R (R Z5491 u106 106) u120 120),Z1094,Z1094⟩,⟨(R u113 Z2536 113),Z6739,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,(R (R Z7268 u82 82) u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u102 Z291 102),(R Z4684 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1496,(R (R Z5669 u100 100) u120 120),Z1496,Z1496⟩,⟨Z2764,(R Z6878 u110 110),Z2764,Z2764⟩,⟨Z3680,Z7487,Z3680,Z3680⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4888 u72 72) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1789,(R Z5963 u82 82),Z1789,Z1789⟩,⟨(R u127 Z3049 127),(R Z7023 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z3976 u72 72),(R Z7719 u110 110),(R Z3976 u72 72),(R Z3976 u72 72)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5154 u100 100) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2217,Z6446,Z2217,Z2217⟩,⟨Z3221,(R Z7141 u110 110),Z3221,Z3221⟩,⟨(R Z4152 u100 100),(R (R Z7843 u44 44) u110 110),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4502 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1181,Z1181⟩,⟨(R u113 Z2569 113),(R Z6761 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,Z7305,Z3498,Z3498⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4744 u72 72) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1536,(R (R Z5714 u100 100) u120 120),Z1536,Z1536⟩,⟨(R u127 Z2847 127),(R Z6902 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3742,Z7631,Z3742,Z3742⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4966 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1893 u38 38),Z6059,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z3096 u44 44),(R Z7047 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R (R Z4018 u72 72) u103 103),Z7739,(R (R Z4018 u72 72) u103 103),(R (R Z4018 u72 72) u103 103)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R (R (R Z5337 u26 26) u86 86) u90 90) u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z2292 u100 100) u106 106),Z6563,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3252 127),(R Z7167 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4542 u120 120),Z141,Z141⟩,⟨Z1357,(R (R Z5540 u26 26) u90 90),Z1357,Z1357⟩,⟨(R u113 Z2634 113),(R Z6819 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7423 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z459,(R (R Z4797 u72 72) u86 86),Z459,Z459⟩,⟨(R Z1627 u24 24),(R (R (R Z5761 u100 100) u103 103) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2946 113),(R Z6941 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3816,(R Z7650 u92 92),Z3816,Z3816⟩⟩,⟨⟨Z688,Z5010,Z688,Z688⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6151 u44 44),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 Z3126 63),(R Z7095 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z4058 u86 86),(R Z7765 u110 110),(R Z4058 u86 86),(R Z4058 u86 86)⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5380 u86 86) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2367,(R Z6659 u110 110),Z2367,Z2367⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7199 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩,(R Z4310 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4400 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R (R Z5429 u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u49 Z2524 49),Z6721,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z7249 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4640 u103 103) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1456,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1456,Z1456⟩,⟨(R u113 Z2727 113),Z6850,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3647,Z7458,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4856 u72 72) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1734 u38 38),(R (R Z5835 u103 103) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z3013 u90 90),(R Z6996 u44 44),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3873,Z7688,Z3873,Z3873⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2143,Z6283,Z2143,Z2143⟩,⟨Z3197,Z7126,Z3197,Z3197⟩,⟨Z4118,(R Z7814 u110 110),Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4458 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1150 u24 24),(R Z5496 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2541,(R Z6744 u110 110),Z2541,Z2541⟩,⟨Z3458,(R Z7282 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z309 15),(R Z4700 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1502,(R Z5685 u103 103),Z1502,Z1502⟩,⟨(R Z2776 u38 38),(R Z6884 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3688,(R Z7577 u92 92),Z3688,Z3688⟩⟩,⟨⟨Z600,(R Z4913 u103 103),Z600,Z600⟩,⟨(R (R Z1814 u100 100) u103 103),Z5999,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u127 Z3057 127),(R Z7029 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R Z3988 u72 72) u86 86),(R Z7726 u44 44),(R (R Z3988 u72 72) u86 86),(R (R Z3988 u72 72) u86 86)⟩⟩,⟨⟨Z758,(R (R (R Z5313 u26 26) u86 86) u90 90),Z758,Z758⟩,⟨Z2224,(R (R Z6479 u92 92) u110 110),Z2224,Z2224⟩,⟨(R Z3227 u110 110),Z7146,(R Z3227 u110 110),(R Z3227 u110 110)⟩,⟨(R Z4164 u106 106),(R Z7851 u110 110),(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4510,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1257 u26 26),(R (R (R Z5522 u26 26) u90 90) u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2575 113),(R Z6774 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,Z7350,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4761 u72 72) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1550 u86 86),(R Z5726 u103 103),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2880 u40 40),(R Z6908 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3749,(R Z7635 u92 92),Z3749,Z3749⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4971 u26 26) u90 90) u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1905 102),Z6079,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3108,(R Z7051 u82 82),Z3108,Z3108⟩,⟨(R Z4026 u72 72),Z7747,(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5353 u86 86) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2338,(R Z6583 u44 44),Z2338,Z2338⟩,⟨(R u127 Z3257 127),Z7171,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4272 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4550,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1383,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1383,Z1383⟩,⟨Z2647,(R (R Z6825 u92 92) u110 110),Z2647,Z2647⟩,⟨Z3614,(R Z7428 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1631 u24 24),(R (R Z5768 u100 100) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2955 113),Z6945,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3828,(R (R Z7656 u92 92) u110 110),Z3828,Z3828⟩⟩,⟨⟨Z692,(R (R Z5029 u103 103) u106 106),Z692,Z692⟩,⟨Z2084,Z6166,Z2084,Z2084⟩,⟨(R u127 Z3151 127),(R Z7108 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4072,(R Z7771 u44 44),Z4072,Z4072⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z5395 u86 86) u103 103),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2373 u38 38),(R (R Z6675 u44 44) u110 110),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7226 u82 82),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4418 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,(R Z5467 u100 100),Z1075,Z1075⟩,⟨(R u113 Z2528 113),Z6728,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z7254 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z247,(R Z4652 u106 106),Z247,Z247⟩,⟨Z1479,(R Z5598 u100 100),Z1479,Z1479⟩,⟨(R u113 Z2738 113),Z6860,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3654,Z7467,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4862 u72 72) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1757 102),(R Z5852 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7000,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3880,Z7694,Z3880,Z3880⟩⟩,⟨⟨(R u15 Z732 15),(R Z5138 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2153,Z6311,Z2153,Z2153⟩,⟨Z3202,Z7131,Z3202,Z3202⟩,⟨Z4132,(R Z7834 u44 44),Z4132,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4470,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1158 88),(R Z5506 u120 120),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u49 Z2545 49),(R Z6749 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R (R Z7287 u82 82) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4724 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1509,(R Z5699 u120 120),Z1509,Z1509⟩,⟨(R u102 Z2787 102),Z6891,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3703,(R Z7592 u44 44),Z3703,Z3703⟩⟩,⟨⟨Z609,(R (R Z4942 u86 86) u100 100),Z609,Z609⟩,⟨Z1822,Z6019,Z1822,Z1822⟩,⟨Z3068,(R Z7033 u110 110),Z3068,Z3068⟩,⟨(R Z3998 u72 72),Z7730,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2237 u111 111),Z6527,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3234 63),(R Z7159 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4521 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1274,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1274,Z1274⟩,⟨(R u49 Z2598 49),Z6784,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3538,(R Z7384 u110 110),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4787 u72 72) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6914 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3767,(R Z7640 u92 92),Z3767,Z3767⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4977 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6095,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3118,(R Z7064 u110 110),Z3118,Z3118⟩,⟨(R (R Z4038 u72 72) u120 120),Z7757,(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5367 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6599,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3264,(R (R Z7184 u82 82) u110 110),Z3264,Z3264⟩,(R (R Z4284 u86 86) u103 103)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4564 u100 100) u106 106),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1390 u92 92),(R (R (R (R Z5559 u26 26) u90 90) u103 103) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2664,Z6829,Z2664,Z2664⟩,⟨Z3618,(R Z7432 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5773 u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2965,(R Z6972 u92 92),Z2965,Z2965⟩,⟨Z3832,(R (R Z7662 u44 44) u92 92),Z3832,Z3832⟩⟩,⟨⟨Z703,(R (R Z5078 u86 86) u100 100),Z703,Z703⟩,⟨Z2107,(R Z6199 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3162 127),(R (R Z7113 u44 44) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4080,Z7784,Z4080,Z4080⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5401 u86 86) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6691 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,(R (R Z7230 u82 82) u92 92),Z3322,Z3322⟩,(R (R Z4374 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4381 u26 26) u90 90) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z5418 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u49 Z2509 49),Z6705,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,(R (R Z7236 u82 82) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z213 1),(R Z4584 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1404,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1404,Z1404⟩,⟨(R (R Z2694 u100 100) u120 120),Z6842,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3635,Z7447,Z3635,Z3635⟩⟩,⟨⟨Z512,(R Z4832 u72 72),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5788 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2988 u26 26),(R (R Z6978 u92 92) u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3860,(R (R (R Z7678 u44 44) u92 92) u110 110),Z3860,Z3860⟩⟩,⟨⟨Z714,(R (R Z5103 u26 26) u90 90),Z714,Z714⟩,⟨(R Z2130 u106 106),(R Z6223 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3175,Z7118,Z3175,Z3175⟩,⟨(R Z4096 u106 106),(R Z7791 u110 110),(R Z4096 u106 106),(R Z4096 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4430 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1085,(R Z5483 u103 103),Z1085,Z1085⟩,⟨(R u113 Z2533 113),(R Z6736 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R Z7262 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R Z270 u38 38),(R Z4672 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1493,Z5662,Z1493,Z1493⟩,⟨Z2750,(R (R Z6874 u44 44) u110 110),Z2750,Z2750⟩,⟨Z3666,(R Z7484 u110 110),Z3666,Z3666⟩⟩,⟨⟨Z579,(R (R Z4883 u72 72) u106 106),Z579,Z579⟩,⟨Z1786,Z5953,Z1786,Z1786⟩,⟨(R u63 Z3030 63),Z7008,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3885,(R Z7708 u110 110),Z3885,Z3885⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5149 u100 100) u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2204,Z6415,Z2204,Z2204⟩,⟨Z3214,Z7136,Z3214,Z3214⟩,⟨Z4146,(R Z7839 u110 110),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4488 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R (R Z5513 u26 26) u90 90) u103 103),Z1167,Z1167⟩,⟨(R u49 Z2550 49),(R Z6758 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R Z7292 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4735 u72 72) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1520,(R (R Z5710 u100 100) u106 106),Z1520,Z1520⟩,⟨(R u63 Z2814 63),Z6898,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,Z7622,Z3722,Z3722⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4949 u86 86) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6039,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z7041 u82 82) u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4008 u72 72),(R Z7736 u44 44),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u112 Z2275 112),(R Z6551 u44 44),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u127 Z3248 127),(R Z7164 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4530,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1287,(R (R Z5536 u26 26) u90 90),Z1287,Z1287⟩,⟨(R u113 Z2624 113),(R Z6813 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3555,Z7414,Z3555,Z3555⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4793 u72 72) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5741,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2932 49),Z6935,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3810,(R (R Z7647 u44 44) u92 92),Z3810,Z3810⟩⟩,⟨⟨Z669,(R Z5004 u103 103),Z669,Z669⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6135,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z3123 u92 92),Z7079,(R Z3123 u92 92),(R Z3123 u92 92)⟩,⟨(R Z4048 u72 72),(R Z7762 u44 44),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩,⟨⟨Z917,(R (R Z5376 u86 86) u100 100),Z917,Z917⟩,⟨Z2354,Z6619,Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R Z7196 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4304 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4390 u26 26) u90 90) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1063,Z1063⟩,⟨(R u49 Z2515 49),(R Z6714 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,(R Z7246 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z227 65),(R Z4628 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1447,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1447,Z1447⟩,⟨(R u49 Z2713 49),Z6846,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3642,Z7451,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4851 u72 72) u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1726,(R (R Z5822 u103 103) u106 106),Z1726,Z1726⟩,⟨Z2992,Z6990,Z2992,Z2992⟩,⟨Z3864,(R (R Z7683 u92 92) u110 110),Z3864,Z3864⟩⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2135,Z6263,Z2135,Z2135⟩,⟨Z3194,(R Z7123 u44 44),Z3194,Z3194⟩,⟨(R Z4110 u120 120),(R Z7804 u110 110),(R Z4110 u120 120),(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4444 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R Z5492 u106 106),Z1095,Z1095⟩,⟨(R u113 Z2537 113),Z6740,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R Z7279 u82 82) u110 110),Z3452,Z3452⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4688,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1497,(R Z5671 u100 100),Z1497,Z1497⟩,⟨Z2766,(R Z6880 u110 110),Z2766,Z2766⟩,⟨Z3683,Z7488,Z3683,Z3683⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4907 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1791,Z5967,Z1791,Z1791⟩,⟨(R u127 Z3050 127),Z7024,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3978 u72 72),Z7720,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5165 u103 103) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2218,Z6447,Z2218,Z2218⟩,⟨(R Z3224 u110 110),Z7142,(R Z3224 u110 110),(R Z3224 u110 110)⟩,⟨(R Z4158 u103 103),(R (R Z7845 u44 44) u110 110),(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4504 u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5519 u26 26) u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u113 Z2570 113),(R Z6762 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,Z7331,Z3500,Z3500⟩⟩,⟨⟨Z406,(R (R (R Z4754 u26 26) u72 72) u90 90),Z406,Z406⟩,⟨Z1542,(R Z5715 u100 100),Z1542,Z1542⟩,⟨(R u127 Z2850 127),(R (R Z6905 u82 82) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3745,Z7632,Z3745,Z3745⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4967 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1894 u38 38),Z6063,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3099,(R (R Z7048 u44 44) u82 82),Z3099,Z3099⟩,⟨(R (R Z4020 u72 72) u103 103),Z7740,(R (R Z4020 u72 72) u103 103),(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5338 u26 26) u86 86) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2295,Z6567,Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R Z7168 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4264 u86 86)⟩⟩,⟨⟨⟨Z146,(R Z4544 u120 120),Z146,Z146⟩,⟨Z1366,(R (R Z5541 u26 26) u90 90),Z1366,Z1366⟩,⟨(R u113 Z2635 113),(R Z6820 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R Z7424 u92 92),Z3591,Z3591⟩⟩,⟨⟨Z472,(R (R (R Z4799 u26 26) u72 72) u90 90),Z472,Z472⟩,⟨(R Z1628 u24 24),(R (R Z5763 u100 100) u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2947 113),(R Z6942 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3823,(R Z7651 u92 92),Z3823,Z3823⟩⟩,⟨⟨Z689,Z5011,Z689,Z689⟩,⟨Z1989,(R Z6155 u110 110),Z1989,Z1989⟩,⟨(R u63 Z3127 63),Z7101,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4060 u86 86),Z7766,(R Z4060 u86 86),(R Z4060 u86 86)⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5381 u86 86) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6663,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3294 127),(R Z7200 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R (R Z4314 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4404 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1071 u86 86),(R (R Z5430 u26 26) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u113 Z2525 113),Z6722,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R Z7251 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z238 65),(R Z4642 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1470,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1470,Z1470⟩,⟨(R u113 Z2731 113),(R Z6851 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3649,Z7459,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z550 79),(R Z4857 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1735 u38 38),(R Z5837 u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6997 u110 110),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3874,Z7691,Z3874,Z3874⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5113 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2144,Z6287,Z2144,Z2144⟩,⟨Z3198,Z7127,Z3198,Z3198⟩,⟨Z4120,Z7816,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4460 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),Z5498,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2542 49),Z6745,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R (R Z7284 u44 44) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z320 15),Z4704,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1503,(R Z5692 u106 106),Z1503,Z1503⟩,⟨(R Z2777 u38 38),Z6886,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3697,(R Z7584 u110 110),Z3697,Z3697⟩⟩,⟨⟨Z602,(R (R (R Z4938 u26 26) u86 86) u90 90),Z602,Z602⟩,⟨(R Z1815 u100 100),Z6007,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z3061 127),(R Z7030 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z3992 u72 72),(R Z7727 u110 110),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5314 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2229,Z6495,Z2229,Z2229⟩,⟨(R Z3228 u110 110),(R Z7148 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩,⟨Z4166,Z7852,Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4512,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1259 u26 26),(R (R (R Z5524 u26 26) u90 90) u103 103),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2593 u82 82),Z6780,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3519,Z7356,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4765 u72 72) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5729 u103 103) u120 120),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6911 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3756,(R Z7637 u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4972 u26 26) u90 90) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1906 102),(R Z6083 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3109,(R Z7052 u82 82),Z3109,Z3109⟩,⟨(R Z4028 u72 72),(R Z7754 u44 44),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5363 u86 86) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2339,(R Z6587 u110 110),Z2339,Z2339⟩,⟨(R u127 Z3259 127),Z7172,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R Z4274 u86 86) u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4558 u100 100) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1387,(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),Z1387,Z1387⟩,⟨Z2652,(R Z6826 u92 92),Z2652,Z2652⟩,⟨Z3615,(R (R Z7429 u44 44) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z486,(R (R (R Z4815 u26 26) u72 72) u90 90),Z486,Z486⟩,⟨(R u88 Z1646 88),(R (R Z5769 u100 100) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2956 113),(R Z6959 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,(R Z7657 u92 92),Z3829,Z3829⟩⟩,⟨⟨Z694,(R Z5036 u106 106),Z694,Z694⟩,⟨Z2099,(R Z6171 u82 82),Z2099,Z2099⟩,⟨(R u127 Z3152 127),(R Z7109 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4074,Z7773,Z4074,Z4074⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5397 u86 86) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6679 u44 44),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3317,(R (R Z7227 u82 82) u92 92),Z3317,Z3317⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4420 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1081,(R Z5468 u100 100),Z1081,Z1081⟩,⟨(R u113 Z2529 113),Z6729,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R Z7255 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z249,(R Z4656 u106 106),Z249,Z249⟩,⟨Z1480,(R Z5601 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2739 113),(R Z6869 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3658,(R Z7475 u110 110),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4863 u72 72) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5856,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z3018,(R Z7004 u44 44),Z3018,Z3018⟩,⟨Z3881,Z7696,Z3881,Z3881⟩⟩,⟨⟨(R u15 Z735 15),(R Z5140 u103 103),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2154,Z6319,Z2154,Z2154⟩,⟨Z3203,(R Z7132 u44 44),Z3203,Z3203⟩,⟨(R (R Z4136 u26 26) u90 90),(R Z7835 u44 44),(R (R Z4136 u26 26) u90 90),(R (R Z4136 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4474 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1159 88),(R Z5507 u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u49 Z2546 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R (R Z7288 u82 82) u110 110),Z3467,Z3467⟩⟩,⟨⟨Z354,(R Z4726 u120 120),Z354,Z354⟩,⟨Z1510,Z5700,Z1510,Z1510⟩,⟨(R u102 Z2796 102),Z6892,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3706,Z7596,Z3706,Z3706⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4944 u86 86) u103 103),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1828,Z6023,Z1828,Z1828⟩,⟨Z3071,Z7034,Z3071,Z3071⟩,⟨(R Z4000 u72 72),Z7731,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2238 u111 111),Z6531,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3238 63),Z7160,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4522 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1282 u90 90),(R (R Z5530 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2610 49),(R Z6789 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R Z7394 u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4788 u72 72) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5735 u106 106) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2912,(R Z6915 u82 82),Z2912,Z2912⟩,⟨Z3771,(R Z7641 u92 92),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4978 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6099,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3119 u92 92),Z7067,(R Z3119 u92 92),(R Z3119 u92 92)⟩,⟨(R (R Z4040 u72 72) u120 120),Z7758,(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z5370 u86 86) u120 120),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6607,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3265 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨Z194,(R Z4568 u100 100),Z194,Z194⟩,⟨(R Z1392 u92 92),(R (R (R Z5560 u26 26) u90 90) u103 103),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2670 u20 20),Z6830,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3619,(R Z7433 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4821 u26 26) u72 72) u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5780 u100 100) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2971,(R Z6973 u92 92),Z2971,Z2971⟩,⟨Z3847,(R (R Z7663 u92 92) u110 110),Z3847,Z3847⟩⟩,⟨⟨Z705,(R (R Z5081 u86 86) u106 106),Z705,Z705⟩,⟨Z2108,(R Z6203 u82 82),Z2108,Z2108⟩,⟨(R u127 Z3163 127),(R (R Z7114 u92 92) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R Z4082 u100 100),Z7786,(R Z4082 u100 100),(R Z4082 u100 100)⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5402 u86 86) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z6695 u110 110),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3324,(R (R Z7232 u82 82) u92 92),Z3324,Z3324⟩,(R (R Z4376 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26990 ok26990)
