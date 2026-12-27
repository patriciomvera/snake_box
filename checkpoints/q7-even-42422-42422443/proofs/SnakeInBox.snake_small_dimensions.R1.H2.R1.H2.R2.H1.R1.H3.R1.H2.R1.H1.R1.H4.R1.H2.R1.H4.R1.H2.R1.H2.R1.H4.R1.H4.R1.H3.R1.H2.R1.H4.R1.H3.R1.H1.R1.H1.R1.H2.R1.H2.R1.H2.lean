import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 8707773011286746021908) (lf 57349)) (node (lf 1564833) (lf 918836589504331834) (lf 134153707094086) (lf 1564833)) (node (lf 127008023109831) (lf 7379562416274619760686) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 107758515585092) (lf 7852630117) (lf 7852630117))) (node (node (lf 4899151881) (lf 3227973) (lf 1044942872669356068) (lf 4899151881)) (node (lf 1333096278577676296) (lf 1135024766928781398) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 59928551710733) (lf 9298059838636526469184) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590604) (lf 747672307484622856) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745222795) (lf 3457393) (lf 129753513033766) (lf 11745222795)) (node (lf 4094058533) (lf 7600977371862391160848) (lf 4094058533) (lf 4094058533)) (node (lf 1098999269451923604) (lf 1004379691844468744) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566579) (lf 1098953083654438920) (lf 8389566579) (lf 8389566579))) (node (node (lf 48929945329673) (lf 112155286593560) (lf 129754720993336) (lf 48929945329673)) (node (lf 1126004372998013082) (lf 1080981565829988376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 122609640030244) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658288700) (lf 127552744914956) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335431) (lf 3408153) (lf 828753594659684388) (lf 1335431)) (node (lf 2214797329) (lf 963875884313002048) (lf 15570108504) (lf 2214797329)) (node (lf 57729259970569) (lf 8265060175009817395246) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1004423676739420234) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403029131) (lf 3391821) (lf 720932) (lf 10403029131)) (node (lf 129205167055019) (lf 837748699420622864) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886822541) (lf 8265123235300205346880) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 747672310840082440) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940489) (lf 3416479) (lf 134151828045866) (lf 9731940489)) (node (lf 11363716799950966112292) (lf 963856087935844376) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1108007568553951382) (lf 1004418174752014344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 76969840771084) (lf 2023655) (lf 2023655))) (node (node (lf 3959644171) (lf 783715955829489692) (lf 13556596796) (lf 3959644171)) (node (lf 516143) (lf 8855220867485170778140) (lf 516143) (lf 516143)) (node (lf 9298167940976811278492) (lf 1004418176765280294) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1056887) (lf 81369766330388) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 97860561813540) (lf 2483200005)) (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 7527136373262611120182) (lf 1663051) (lf 1663051)) (node (lf 7047258185) (lf 16376389748) (lf 7047258185) (lf 7047258185))) (node (node (lf 81000833945388945089052676) (lf 3342681) (lf 6567806593440074252326) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 8264843985735028801552) (lf 16040452267) (lf 16040452267)) (node (lf 999912930287337614) (lf 8855401035659521736776) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 828737104132898824) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 79169333690384) (lf 9002902918560800620594) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 900819985864507416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 122604942458892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153056760913526968) (lf 9002812825677532119052) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 51131384569877) (lf 1080971123422527516) (lf 127550328864828) (lf 51131384569877)) (node (lf 581699) (lf 9298023790048298139676) (lf 581699) (lf 581699)) (node (lf 12987084341976450662432) (lf 1004411580500721714) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023663) (lf 8707664924895688933396) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 1098979471933243428) (lf 10134560903)) (node (lf 127005338427527) (lf 1135019267223158860) (lf 127005338427527) (lf 127005338427527)) (node (lf 129206375243915) (lf 8043645209526441345082) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040960235) (lf 630578717038575624) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 3514795) (lf 9002839861568947552294) (lf 10537246853)) (node (lf 3691405331) (lf 8855274904083629555728) (lf 3691405331) (lf 3691405331)) (node (lf 14698569875) (lf 8855446073854818779212) (lf 14698569875) (lf 14698569875)) (node (lf 7986896979) (lf 8117450172732132589576) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 891813885987225656) (lf 1237015)) (node (lf 1531963) (lf 1135012667535654936) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 122605479329812) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 107761535320076) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084564) (lf 1080959579020197934) (lf 120959433146436) (lf 990879889489084564)) (node (lf 13758931077) (lf 8043744272225569259548) (lf 13758931077) (lf 13758931077)) (node (lf 1876131) (lf 122608700391484) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 1098959680723976212) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 90119) (lf 3293453) (lf 127553281785876) (lf 90119)) (node (lf 1564827) (lf 1008908582051905594) (lf 120959835799626) (lf 1564827)) (node (lf 8486430125394151096454) (lf 8265006131814288850990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517))) (node (node (lf 79174032212100) (lf 3162439) (lf 13288128548) (lf 79174032212100)) (node (lf 32438747488267) (lf 1080983770423492698) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625468941) (lf 8265060184905422045248) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726093) (lf 882780298319003656) (lf 15906726093) (lf 15906726093))) (node (node (lf 13892968591) (lf 3539315) (lf 8560280133385698639910) (lf 13892968591)) (node (lf 7852154917) (lf 8855401004873196158992) (lf 7852154917) (lf 7852154917)) (node (lf 65426915254355) (lf 122604673597448) (lf 65426915254355) (lf 65426915254355)) (node (lf 2007283) (lf 666609713080860684) (lf 2007283) (lf 2007283))) (node (node (lf 84626873552489231146975240) (lf 113262784528408) (lf 891820483057057852) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 1135026961187029016) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733389981) (lf 129749620613156) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067245789) (lf 9002956940865608237068) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1597579) (lf 3391773) (lf 990883183660941348) (lf 1597579)) (node (lf 6509830161) (lf 1008911876090232867) (lf 129757136912476) (lf 6509830161)) (node (lf 12101532535098123534344) (lf 9298086850338686091310) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577798375) (lf 14966997074) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3457359) (lf 16375513124) (lf 13624270987)) (node (lf 15906201741) (lf 927820693310210064) (lf 15906201741) (lf 15906201741)) (node (lf 1062970472097464460) (lf 9298167925027583557696) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194347) (lf 9002758780282980319240) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3539325) (lf 8117396152626348228658) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 1134992876326060056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 1044909887320743944) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 9395535884) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 878307490923020316) (lf 1044946171204288572) (lf 12550643867)) (node (lf 1564847) (lf 7084387479601361141788) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 1004400584847409194) (lf 778327) (lf 778327)) (node (lf 1007679) (lf 747678906030800916) (lf 1007679) (lf 1007679)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 945853783786012708) (lf 10000343173)) (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 8265042165009354391606) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404873) (lf 1044950569250971730) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797112474236461060) (lf 3473755) (lf 8560054953404329705510) (lf 9887797112474236461060)) (node (lf 1581231) (lf 7084333429808762830864) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 9298140907827865796680) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 882780298319200264) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161240211) (lf 819744752043212816) (lf 120958225186866) (lf 14161240211)) (node (lf 4362543159) (lf 1135007169977434136) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439131) (lf 860285395295158292) (lf 121510733439131) (lf 121510733439131)) (node (lf 140753864818872) (lf 882782497342455820) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 85837127663781805736280076) (lf 837765199141748782) (lf 1062970465587003452) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 8043681221830785957916) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 14966734898) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 101165002326036) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 491556) (lf 13355835527)) (node (lf 1035927981061849222) (lf 1008919577168183374) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768011) (lf 8855337977568157040698) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943787) (lf 7231754255613330292744) (lf 16040943787) (lf 16040943787))) (node (node (lf 7526974222789667537028) (lf 3228003) (lf 91265371176998) (lf 7526974222789667537028)) (node (lf 102816619585683) (lf 7600923328666862616592) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832787605) (lf 9298239990318203011150) (lf 14832787605) (lf 14832787605)) (node (lf 111830139851395719213236274) (lf 891787498916200456) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691175943) (lf 107212852920344) (lf 101160975827000) (lf 3691175943)) (node (lf 32439015923739) (lf 981894675969933336) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605901) (lf 122606686879780) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 8707745985290935238668) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 900827140072210486) (lf 8707809066472044118084) (lf 270363)) (node (lf 47834057990151) (lf 9298140883638609985564) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 778300) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 8117450179329202356244) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 9002956945263654748180) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 900825489529700416) (lf 8707809069770579001418) (lf 1826967)) (node (lf 48933166964805) (lf 7896107279136445759534) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 1004418178912763974) (lf 15638241477) (lf 15638241477))) (node (node (lf 109960827576454) (lf 3293511) (lf 13556596772) (lf 109960827576454)) (node (lf 10994736881380117200906) (lf 1080987068958376032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793849541) (lf 8043708263219759530048) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 990866690986508296) (lf 16175177933) (lf 16175177933))) (node (node (lf 10035172900632860393480) (lf 3309941) (lf 828755793951522858) (lf 10035172900632860393480)) (node (lf 7852236857) (lf 9298167898639304491024) (lf 7852236857) (lf 7852236857)) (node (lf 65426915254295) (lf 105012487749640) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007269) (lf 7305577262904345001996) (lf 2007269) (lf 2007269))) (node (node (lf 84628054252200188107210760) (lf 119859854393368) (lf 107758045659196) (lf 84628054252200188107210760)) (node (lf 4362575901) (lf 6715398554930970476572) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1004400584578973734) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 8707908114877520871436) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3359007) (lf 93462515236900) (lf 1089541)) (node (lf 15100813469) (lf 1080969471201902627) (lf 134156257230956) (lf 15100813469)) (node (lf 128106595147913) (lf 8265123225404600696878) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 14764728412) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 127550328864804) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1080943082922508304) (lf 25841409253391) (lf 25841409253391)) (node (lf 43435743043599) (lf 8043699260418551283784) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 7231925392399170682888) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570224147) (lf 3539327) (lf 11945869362) (lf 5570224147)) (node (lf 101717107957927) (lf 900815587817930776) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438467608) (lf 1004393985764278284) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577896681) (lf 1098955282677268492) (lf 16577896681) (lf 16577896681))) (node (node (lf 12550627467) (lf 927831143905607708) (lf 720956) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 8855274910680699322396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827031) (lf 11409285162) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 6567806583544469602324) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 1098976173398310948) (lf 13221666949)) (node (lf 3691372583) (lf 1135017068199903304) (lf 3691372583) (lf 3691372583)) (node (lf 99740291179273090748661770) (lf 8855355989767643299894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145161) (lf 1099000918718709842) (lf 16175145161) (lf 16175145161))) (node (node (lf 10537246859) (lf 3244381) (lf 97867675353126) (lf 10537246859)) (node (lf 16174669969) (lf 8264925050528321617936) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668972421186) (lf 8265069198701746569292) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16175194345) (lf 990866690986704904) (lf 16175194345) (lf 16175194345))) (node (node (lf 1677893651) (lf 864770297789153296) (lf 9002956961756329164850) (lf 1677893651)) (node (lf 35737953558553) (lf 1135009369000722456) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 122605479100436) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 945832893065166860) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 900827139535339566) (lf 108864805060676) (lf 121506572230805)) (node (lf 11953940561512800755778) (lf 7600977378459460927516) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 942181) (lf 1062972119552196658) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 882786895388966932) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 129749620326436) (lf 7305658333200028598407)) (node (lf 7046750245) (lf 1080977167783411779) (lf 7046750245) (lf 7046750245)) (node (lf 8634058123378647646346) (lf 9298167921729048674362) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234301610) (lf 8707493781512778776584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154255887) (lf 3178857) (lf 1098969576328626214) (lf 3154255887)) (node (lf 1089973376620322978) (lf 8855301925681393827856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443482309) (lf 9298239994716249522262) (lf 16443482309) (lf 16443482309)) (node (lf 16443662515) (lf 9127526408) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 102265520603160) (lf 1098979471933276216) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 927853678659469336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555702301) (lf 122607894986788) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727732084845) (lf 9002902897670079692812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221207) (lf 1008906383028650038) (lf 1062957271447437380) (lf 221207)) (node (lf 98531217821732469624815622) (lf 7600878309163263246382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 134153237332028) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 891794095985967124) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3391763) (lf 8707854076080038838292) (lf 1335429)) (node (lf 2214830105) (lf 927847081589604387) (lf 8707854105766852788298) (lf 2214830105)) (node (lf 48933166964745) (lf 9298059828740921819182) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008067021611204) (lf 13556768842) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 2885787659) (lf 3244363) (lf 1044946171204288548) (lf 2885787659)) (node (lf 15772016811) (lf 1135039060579942512) (lf 15772016811) (lf 15772016811)) (node (lf 121509793849485) (lf 8043744292016778559552) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007368016167116) (lf 6567788562548890320904) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1224996691971784712) (lf 3187075) (lf 1044928579018129450) (lf 1224996691971784712)) (node (lf 4093943829) (lf 837755296490422296) (lf 4093943829) (lf 4093943829)) (node (lf 103367511432038939215052822) (lf 1004411577682149384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 8559955859918876213260) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378251) (lf 131948912074776) (lf 909835981346619452) (lf 1946378251)) (node (lf 11658900736126696767516) (lf 7600842270470639566876) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16980353229) (lf 1004411579695415334) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609606910172) (lf 891794094777729044) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 1044928579017981988) (lf 4630585349)) (node (lf 1008911880453062800) (lf 1135012670153392192) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1044945627757707400) (lf 9298167915131978907694) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 15571083368) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3424599) (lf 1062970465587003428) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 7084252365015470014480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717255) (lf 8855365006862502707272) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 8560090965708674318344) (lf 16040714415) (lf 16040714415))) (node (node (lf 82814444134824463330082835) (lf 112161125400643) (lf 1098976173398392882) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 1008901980485435416) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 1004411577950584844) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248985273) (lf 91268860657676) (lf 17248985273) (lf 17248985273))) (node (node (lf 1286173) (lf 981891931620196380) (lf 16375513148) (lf 1286173)) (node (lf 17248559289) (lf 7600923335263932383260) (lf 17248559289) (lf 17248559289)) (node (lf 12987084341976450695256) (lf 860288695843356722) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056439) (lf 97866467393556) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 945857082320945188) (lf 4764803079)) (node (lf 6912663591) (lf 981896882039767116) (lf 6912663591) (lf 6912663591)) (node (lf 129206509478091) (lf 9298239977124063477814) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742763) (lf 134155384815704) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 3408225) (lf 828753594928267302) (lf 9731940485)) (node (lf 16174817425) (lf 7600878292670588829712) (lf 16174817425) (lf 16174817425)) (node (lf 14698602707) (lf 9298122895628379537484) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837160) (lf 7305793433487435923464) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182728842672787832836) (lf 927831143100301328) (lf 8707854092572713254962) (lf 10182728842672787832836)) (node (lf 466969) (lf 963875879145439256) (lf 466969) (lf 466969)) (node (lf 8191345281055680184474) (lf 9932890132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 1062926485121630220) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 963877534318641198) (lf 909834882774548548) (lf 121506840682637)) (node (lf 11953940561512599404548) (lf 8855355975473992138780) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892581) (lf 1004411580903374904) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 945837291111677972) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1140924421) (lf 3522881) (lf 13153894436) (lf 1140924421)) (node (lf 3825508361) (lf 1008923975214694486) (lf 3825508361) (lf 3825508361)) (node (lf 59928551710789) (lf 7896107289032050409536) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 81372987424776) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301985295) (lf 3309933) (lf 111061815083046) (lf 5301985295)) (node (lf 4094107699) (lf 8043681215233716191248) (lf 4094107699) (lf 4094107699)) (node (lf 134155184259268) (lf 122604673818632) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846315699) (lf 134149546344456) (lf 16846315699) (lf 16846315699))) (node (node (lf 963870385950048390) (lf 105557613084696) (lf 115461069619256) (lf 963870385950048390)) (node (lf 138001260044443) (lf 1080976068271767576) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305051) (lf 122609103093796) (lf 15101305051) (lf 15101305051)) (node (lf 68727329235005) (lf 8117477196528920117260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614215221262) (lf 864793393975787578) (lf 8707773038774536716358) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 9297978763947629002798) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315726437) (lf 13154902084) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 7748542319452104507412) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 9002920916466635718676) (lf 90117)) (node (lf 1826977) (lf 927843788759089210) (lf 9002956972751445442630) (lf 1826977)) (node (lf 118211393151111) (lf 7527136368864564609070) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 122608700555332) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760533807327459983364) (lf 3260741) (lf 1062957271447273508) (lf 79791760533807327459983364)) (node (lf 1333122668064718856) (lf 1008926174237950042) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 59929625468997) (lf 7600977398250670227520) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314358860) (lf 801715503818375176) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892706443) (lf 3482023) (lf 134151559610406) (lf 13892706443)) (node (lf 4094058517) (lf 7896125277042280857616) (lf 4094058517) (lf 4094058517)) (node (lf 134155184144532) (lf 666607518017028104) (lf 134155184144532) (lf 134155184144532)) (node (lf 8389566565) (lf 8560280116893024223240) (lf 8389566565) (lf 8389566565))) (node (node (lf 48932092846101) (lf 112161125400600) (lf 134152767569976) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 1135024762163740696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 14965997604) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 129751768203276) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597575) (lf 3424537) (lf 91263491948580) (lf 1597575)) (node (lf 4362346521) (lf 963877535526600768) (lf 15838576728) (lf 4362346521)) (node (lf 57730333745161) (lf 8855355985369596788782) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 1062972121162809418) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3359055) (lf 14764703780) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 864770297587499024) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970472097464516) (lf 8855419045659984740416) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 8117315064743311228936) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 3441021) (lf 1062942977796276266) (lf 10805715085)) (node (lf 11363716799950966112276) (lf 981870486713761816) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1108007568553853078) (lf 74773166751752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023639) (lf 882782497342259212) (lf 2023639) (lf 2023639))) (node (node (lf 6107389979) (lf 819744752848519196) (lf 945866977925742652) (lf 6107389979)) (node (lf 1581247) (lf 9297942725255005323292) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 1004423674323501094) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1044916484390027284) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 882803388063301668) (lf 4630683653)) (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 8043645207327418089526) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161865) (lf 115455096979538) (lf 7584161865) (lf 7584161865))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 765703200144965670) (lf 9887797105876965343236)) (node (lf 11745419407) (lf 8855139796094808195088) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998050958) (lf 9298122893429356281928) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 8117396129536604045320) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 107212047581200) (lf 909824987169898546) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 918834384642424856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1044957718492545036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140753999134904) (lf 828739301277106188) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 51131384569869) (lf 1134996726765027356) (lf 129749620555836) (lf 51131384569869)) (node (lf 614467) (lf 7527172387765978988572) (lf 614467) (lf 614467)) (node (lf 140752589668572) (lf 1004413779524010034) (lf 140752589668572) (lf 140752589668572)) (node (lf 2023647) (lf 9002812830075578630164) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 107756703416356) (lf 11208302727)) (node (lf 819750800901554310) (lf 1135019269370642508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 8265006138411358617658) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 6124949611188743929864) (lf 16846266603) (lf 16846266603))) (node (node (lf 112710479093893) (lf 3539297) (lf 882796790993616934) (lf 112710479093893)) (node (lf 7717969971) (lf 9297996761853464100880) (lf 7717969971) (lf 7717969971)) (node (lf 8929206034056095482002) (lf 9298167931624653324364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 8707745983091911983112) (lf 7986896947) (lf 7986896947))) (node (node (lf 3691192343) (lf 1080953530431176720) (lf 909828284765143096) (lf 3691192343)) (node (lf 33539064487979) (lf 918844280247222296) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817037) (lf 1004423673115541524) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 7748515293456293724172) (lf 16846315739) (lf 16846315739))) (node (node (lf 990879889489084556) (lf 1135002774548742190) (lf 127556503011396) (lf 990879889489084556)) (node (lf 8412634141899923931268) (lf 8265105201110486532124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 108856349286460) (lf 1925351) (lf 1925351)) (node (lf 2105569) (lf 7453367392674450538516) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 129752305074196) (lf 155655)) (node (lf 1826971) (lf 1008913531397734458) (lf 127556905664586) (lf 1826971)) (node (lf 8486466154191170060422) (lf 8855301942174068244526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 1004413780866187334) (lf 6778560549) (lf 6778560549))) (node (node (lf 900799099506311300) (lf 3211591) (lf 945864778902454308) (lf 900799099506311300)) (node (lf 58827831894059) (lf 1135026963804553306) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124504285601153092) (lf 8855355995265201438784) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177957) (lf 891787497707962376) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 8707908129171172032550) (lf 7600842263877932630150)) (node (lf 7852154901) (lf 8265123208911926280208) (lf 7852154901) (lf 7852154901)) (node (lf 48934106587159) (lf 1004393985495842824) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549875) (lf 6567707499954620760076) (lf 16980549875) (lf 16980549875))) (node (node (lf 84628054144109948558278664) (lf 117658683621400) (lf 909834881834975292) (lf 84628054144109948558278664)) (node (lf 4094124061) (lf 1080987063388209176) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766813) (lf 129757338239012) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 990868890010189836) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335443) (lf 3473693) (lf 1044926379994693668) (lf 1335443)) (node (lf 6510092321) (lf 1008911880586788928) (lf 134155183489116) (lf 6510092321)) (node (lf 12101532535098123517960) (lf 8265105211006091182126) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257863) (lf 1564760) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3490127) (lf 115454627168292) (lf 11476885643)) (node (lf 1941645) (lf 963849490866044944) (lf 1941645) (lf 1941645)) (node (lf 8707854107422429315212) (lf 9298239982621621616704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 6567806576947399835656) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3359103) (lf 8560118010396182773810) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 819750793317302296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106505241) (lf 1099000913752653832) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781975) (lf 945832893064970252) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 900827138327379996) (lf 1062960569982206012) (lf 14698127515)) (node (lf 1581121) (lf 7379535384781250838556) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 1004410480452206634) (lf 778319) (lf 778319)) (node (lf 974959) (lf 91269397528596) (lf 974959) (lf 974959)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 97862440861732) (lf 13221568645)) (node (lf 303109) (lf 1080973869248479267) (lf 303109) (lf 303109)) (node (lf 50033081278475) (lf 8855337975369133785142) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257865) (lf 1062964968028889170) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321394720907) (lf 3490139) (lf 801731997163995174) (lf 86321394720907)) (node (lf 1433745) (lf 7379481334988652527632) (lf 1433745) (lf 1433745)) (node (lf 63228026216531) (lf 8855446071655795523656) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657395039200706664) (lf 909801896486076424) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 127555295051826) (lf 14161436819)) (node (lf 466999) (lf 864793387331960856) (lf 466999) (lf 466999)) (node (lf 138003542139083) (lf 1004400583371014164) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 891789696731414540) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 864786796906020910) (lf 1098999263142838332) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 8265042150715703230492) (lf 1663171) (lf 1663171)) (node (lf 140752589668512) (lf 1004418177570586674) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445859000902036996286) (lf 7748461254658811691028) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208417415) (lf 3326269) (lf 5906071588) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1008919579315667022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456770) (lf 9298059835337991585850) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250187) (lf 7453115184498247565320) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3260771) (lf 990883183661121574) (lf 1171471)) (node (lf 133603213631667) (lf 7896071233846752313360) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443400389) (lf 8265123247394833252438) (lf 16443400389) (lf 16443400389)) (node (lf 16577896691) (lf 111059801817096) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 95668450738200) (lf 990893079265771576) (lf 5838659591)) (node (lf 67623924949035) (lf 1008916274136809496) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398229021) (lf 122606955348004) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 7453376395475658784780) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 918834390481076278) (lf 9002956971651933814852) (lf 270359)) (node (lf 98531217821735768226848834) (lf 8855446047466539712540) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 122609640030268) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 8707745989688981749780) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 990873288056700948) (lf 1106053)) (node (lf 1564815) (lf 900827140743299136) (lf 9002956974950468698186) (lf 1564815)) (node (lf 57729259987013) (lf 8043681231726390607918) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1004423676470984774) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960827576452) (lf 3424585) (lf 945866977925742628) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 1135030262339436640) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 8265069192104676802624) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484325) (lf 1044909887320260616) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 909820588183748650) (lf 10035172900632860393480)) (node (lf 3825508373) (lf 9298239956233342550032) (lf 3825508373) (lf 3825508373)) (node (lf 47834326425623) (lf 122604673794056) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 81373255860236) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107194376) (lf 123156241842200) (lf 990899676335603772) (lf 84628054252200188107194376)) (node (lf 8389140541) (lf 7084333436405832597532) (lf 8389140541) (lf 8389140541)) (node (lf 139103322218701) (lf 1004403883113906214) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345131228) (lf 747678904554389524) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3408159) (lf 882798990016725028) (lf 872488965)) (node (lf 12953329809) (lf 1080969474624847936) (lf 1098993765584666706) (lf 12953329809)) (node (lf 128106595131529) (lf 8855419035764380090414) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 14967079004) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3227987) (lf 129749620555812) (lf 1155085)) (node (lf 61026049810471) (lf 1134986279256260624) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339946054) (lf 8265060189303468556360) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943791) (lf 7453286321284087955464) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422773267) (lf 95668450910254) (lf 97862440943666) (lf 3422773267)) (node (lf 101717107957911) (lf 918829986595848216) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346977304) (lf 1004400582834143244) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577896633) (lf 6567788564747913576460) (lf 16577896633) (lf 16577896633))) (node (node (lf 14698111115) (lf 963859940924637212) (lf 14764703804) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 9297996768450533867548) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827023) (lf 1004418177033715754) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 93468420816916) (lf 2105583) (lf 2105583)))) (node (node (node (lf 882786900221427845) (lf 3391797) (lf 101159096746020) (lf 882786900221427845)) (node (lf 3154436103) (lf 1135017070347386952) (lf 3154436103) (lf 3154436103)) (node (lf 99740291233316286277107722) (lf 9298077847537477845046) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1080992019110461640) (lf 122610311200856) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093899) (lf 3277149) (lf 801731999043043366) (lf 112710479093899)) (node (lf 1581201) (lf 8855220860888101011472) (lf 1581201) (lf 1581201)) (node (lf 12470404365078690807826) (lf 8043744298613848326220) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175177961) (lf 1044909887320457224) (lf 16175177961) (lf 16175177961))) (node (node (lf 1946329107) (lf 878307490117713936) (lf 990889780731117618) (lf 1946329107)) (node (lf 3825655833) (lf 900825483422728216) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855771) (lf 1004410478975811604) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 76971720015884) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 918829992434565166) (lf 8707755023276515573828) (lf 121506572230797)) (node (lf 11953832472922519257092) (lf 7896125283639350624284) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 942187) (lf 1099000916571226162) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 891794094777925652) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1122313) (lf 3440961) (lf 134148203708452) (lf 1122313)) (node (lf 3825524745) (lf 1135020366734786638) (lf 3825524745) (lf 3825524745)) (node (lf 8634058124478159274122) (lf 9298239979323086733370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 666607514057605128) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3211625) (lf 107763280150566) (lf 5301739535)) (node (lf 1089971177395601554) (lf 9298023783451228373008) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832672917) (lf 9298167939321234718810) (lf 14832672917) (lf 14832672917)) (node (lf 16577880275) (lf 120955406614536) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 107214866432024) (lf 107764488110136) (lf 12282159239)) (node (lf 102816351084699) (lf 963882476215304216) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 14965768228) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 111060070252556) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 221199) (lf 1008913531129298998) (lf 8707854102468317904964) (lf 221199)) (node (lf 98531217821735768159698950) (lf 7896026214343152943150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 134155384815676) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 8707754996888236507156) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 9003074038853966594068) (lf 1597573)) (node (lf 2214830097) (lf 927847087293972544) (lf 8707908148962381332554) (lf 2214830097)) (node (lf 57729259986953) (lf 7600977388355065577518) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 14966931530) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3260747) (lf 1062960569982205988) (lf 5033271307)) (node (lf 12550758539) (lf 702640708586242064) (lf 12550758539) (lf 12550758539)) (node (lf 130305886871693) (lf 8265105220901695832128) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 6789149491433807593480) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971768328) (lf 3219847) (lf 1098971775351881770) (lf 1224996691971768328)) (node (lf 7852236837) (lf 864776894657298456) (lf 7852236837) (lf 7852236837)) (node (lf 103367511432038389123694614) (lf 9127583752) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 747674506507878412) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 131954482479128) (lf 13288128572) (lf 3959660571)) (node (lf 532543) (lf 7895990175650529263644) (lf 532543) (lf 532543)) (node (lf 14832738461) (lf 1004413778718703654) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703836) (lf 909808493555646484) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 1062942977795899428) (lf 1409392645)) (node (lf 1335331) (lf 1135012667535679552) (lf 1335331) (lf 1335331)) (node (lf 1044945627757707400) (lf 9298239972726016966702) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 15838576735) (lf 1908841) (lf 1908841))) (node (node (lf 42332338626565) (lf 3178841) (lf 1062977062656868388) (lf 42332338626565)) (node (lf 11142328850567594819598) (lf 7379400270195359711248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717199) (lf 9298086864632337252424) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 9002812823478508863496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 123158389325859) (lf 107764085456946) (lf 10134659219)) (node (lf 100617327796375) (lf 1080959575597105176) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 9396019212) (lf 67626072694859) (lf 67626072694859)) (node (lf 16443580601) (lf 8560036924712169029644) (lf 16443580601) (lf 16443580601))) (node (node (lf 33537051025421) (lf 1008895937198424092) (lf 115454627168316) (lf 33537051025421)) (node (lf 1153027620231119008) (lf 8043645193033766928412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517664) (lf 105015306321970) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056431) (lf 7748434233061047418900) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 101160975794212) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 1008918477656555596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455051) (lf 7379562422871689527354) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960523) (lf 1062970465587003455) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537279629) (lf 3440993) (lf 101166210285606) (lf 10537279629)) (node (lf 131954281660560) (lf 7896026197850478526480) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309215443) (lf 8265123241897275113548) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 7453367386077380771848) (lf 1990771) (lf 1990771))) (node (node (lf 10537312403) (lf 963877532305375248) (lf 9003056040948131495986) (lf 10537312403)) (node (lf 4362543129) (lf 981890277923356696) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 14966489108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1098955282677465100) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572181645) (lf 981880387217866798) (lf 8117477227315245695044) (lf 121506572181645)) (node (lf 13758963909) (lf 9298077833243826683932) (lf 13758963909) (lf 13758963909)) (node (lf 1925349) (lf 1004413779926663224) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 81369766526996) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1677860873) (lf 3547567) (lf 945863679390810148) (lf 1677860873)) (node (lf 7046897701) (lf 1008923977362178134) (lf 7046897701) (lf 7046897701)) (node (lf 42336231399437) (lf 8043681241621995257920) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 666607517547266056) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956875) (lf 3285391) (lf 11140792358) (lf 9731956875)) (node (lf 3825623077) (lf 8265042144118633463824) (lf 3825623077) (lf 3825623077)) (node (lf 120960373522580) (lf 14965792828) (lf 120960373522580) (lf 120960373522580)) (node (lf 16309182643) (lf 945830694444744712) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 107215269134360) (lf 12348751928) (lf 13745439023113)) (node (lf 855786745484361882) (lf 1135019264605519896) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890977997) (lf 1564708) (lf 123709890977997) (lf 123709890977997)) (node (lf 68726792364093) (lf 8707773006888699510796) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 878307492936286266) (lf 9002920943954426413126) (lf 1319067)) (node (lf 127008023060679) (lf 7084387489496965791790) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 13154115652) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 909808494495481876) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 9932832788) (lf 155653)) (node (lf 1269911) (lf 963877535123947578) (lf 8707854103567829532742) (lf 1269911)) (node (lf 8486466157489772093634) (lf 7896071250339426730030) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693605) (lf 1004423676336767044) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499207) (lf 3293509) (lf 1098986069003108388) (lf 110510650499207)) (node (lf 1333122668064702472) (lf 1008926176385433690) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 51132458639373) (lf 7896125303430559924288) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177963) (lf 828737101985251336) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222791) (lf 3506545) (lf 1044926379995103270) (lf 11745222791)) (node (lf 7852236851) (lf 8265060158517142978576) (lf 7852236851) (lf 7852236851)) (node (lf 1761367) (lf 105012487553032) (lf 1761367) (lf 1761367)) (node (lf 1675407238955417700) (lf 8707908112678497615880) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 48930482233353) (lf 112155286855704) (lf 990893079266000952) (lf 48930482233353)) (node (lf 4362575931) (lf 1008926169741606936) (lf 4362575931) (lf 4362575931)) (node (lf 14832853149) (lf 122610311200804) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 134149814779916) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1204363) (lf 3490073) (lf 11140382756) (lf 1204363)) (node (lf 6509830169) (lf 981890282822516800) (lf 16375513176) (lf 6509830169)) (node (lf 12101460469257547055112) (lf 9298077843139431333934) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6912794663) (lf 1099000918181838922) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3408207) (lf 15570108452) (lf 13624254603)) (node (lf 1400973) (lf 900799095143333904) (lf 1400973) (lf 1400973)) (node (lf 990904631520952460) (lf 9298140903429819285568) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927727) (lf 8560036922513145774088) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715081) (lf 3473789) (lf 828760191998033970) (lf 10805715081)) (node (lf 11363716799950965997588) (lf 1008892084880637976) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9076798001593970114710) (lf 122604674023432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023607) (lf 891789696731217932) (lf 2023607) (lf 2023607))) (node (node (lf 10537361555) (lf 837759151358033948) (lf 111056580591676) (lf 10537361555)) (node (lf 1564859) (lf 7527091322972686172188) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 1044926379995160614) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 1062930883167944724) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 891810587452260388) (lf 4630814725)) (node (lf 1368227) (lf 963880284506996808) (lf 1368227) (lf 1368227)) (node (lf 58829979623499) (lf 9298023804341949300790) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282160193960349040712) (lf 122609640079442) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797112474236461066) (lf 3391835) (lf 7453250308979743342630) (lf 9887797112474236461066)) (node (lf 16040452263) (lf 9297861653864642740240) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998018190) (lf 8265123239698251857992) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657386792662171752) (lf 8560117987306438590472) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 734172510832263184) (lf 8560199075189475590194) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1008906378532012056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 1099000914021089292) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 135256306679992) (lf 101164465455116) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 85835946946058649289785356) (lf 1135014318951071772) (lf 134148203937852) (lf 85835946946058649289785356)) (node (lf 680003) (lf 7600959364060951412764) (lf 680003) (lf 680003)) (node (lf 123709958095008) (lf 12819251250) (lf 123709958095008) (lf 123709958095008)) (node (lf 2023615) (lf 828743699323617300) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 108856349261860) (lf 13355786375)) (node (lf 1035927981531652258) (lf 963883583041880142) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416439435) (lf 8855301948771138011194) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 6789032397843495747592) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472325) (lf 3162467) (lf 909818389160493094) (lf 13758472325)) (node (lf 3959840787) (lf 7379562399781945344016) (lf 3959840787) (lf 3959840787)) (node (lf 14832787653) (lf 9298239989218691383372) (lf 14832787653) (lf 14832787653)) (node (lf 8255332435) (lf 9002893888271801679880) (lf 8255332435) (lf 8255332435))) (node (node (lf 5838675991) (lf 1134996725959720976) (lf 12348522552) (lf 5838675991)) (node (lf 33539064487963) (lf 927851479636181016) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057755) (lf 1044916484390510612) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 882782498684698636) (lf 16846315707) (lf 16846315707))) (node (node (lf 990878240020267148) (lf 837769597188259894) (lf 129755526299716) (lf 990878240020267148)) (node (lf 1630279) (lf 8855401011470265925660) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 122608834625596) (lf 1990887) (lf 1990887)) (node (lf 2105537) (lf 107762072190996) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 134150351650836) (lf 155659)) (node (lf 1237135) (lf 1080966176089964602) (lf 129755928952906) (lf 1237135)) (node (lf 8486466157489704943750) (lf 9298023799943902789678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906709733) (lf 13288333382) (lf 15906709733) (lf 15906709733))) (node (node (lf 900799099506311300) (lf 3227975) (lf 108857557303332) (lf 900799099506311300)) (node (lf 10994520702000933650442) (lf 1135026965952036954) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124504285601153036) (lf 9298077853035035983936) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091597) (lf 9127100424) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1187857) (lf 3228021) (lf 9003056034351061729318) (lf 1187857)) (node (lf 4094107685) (lf 8855419019271705673744) (lf 4094107685) (lf 4094107685)) (node (lf 65426915254343) (lf 1004400582565707784) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 6789068428839538032652) (lf 16980549861) (lf 16980549861))) (node (node (lf 84628054252200188107210772) (lf 117660831105048) (lf 13153894460) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 1135030259721961496) (lf 8389107771) (lf 8389107771)) (node (lf 15101305037) (lf 134155384815652) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719085) (lf 1062926485121859596) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3490077) (lf 1062940778772611108) (lf 1597587)) (node (lf 10805813393) (lf 1008911876090257472) (lf 129757942218856) (lf 10805813393)) (node (lf 128106595147973) (lf 8855401021365870575662) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 778328) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3539279) (lf 1098993765584617508) (lf 13624369291)) (node (lf 15839084684) (lf 981863889643962384) (lf 15839084684) (lf 15839084684)) (node (lf 1062970472097415308) (lf 7600977402648716738632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194319) (lf 93467615510536) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3383707) (lf 9002839868166017318962) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 837765192095219736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287234073) (lf 1004384090159480844) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577781943) (lf 1044912086343516172) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 918823944650850332) (lf 1098989367538040892) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 7527109337371195686940) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1843423) (lf 1004411579963850794) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 747678907909849108) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 1044932977064558628) (lf 10000375941)) (node (lf 827429) (lf 1080973869248479299) (lf 827429) (lf 827429)) (node (lf 99740291233317385855918146) (lf 9298059833138968330294) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175145189) (lf 1062972121699680338) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731940491) (lf 3539291) (lf 7231925408891845099558) (lf 9731940491)) (node (lf 1974447) (lf 7527055287578597376016) (lf 1974447) (lf 1974447)) (node (lf 50033618214931) (lf 9298167929425630068808) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192107241) (lf 9127297032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 864770297587589136) (lf 134152364916786) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 918836583665713176) (lf 3825655833) (lf 3825655833)) (node (lf 121510733373595) (lf 1004403881905946644) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 909804095509331980) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736230924) (lf 878307492130979886) (lf 1062977062656868412) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 8855337961075482624028) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 122607492595762) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 828743701202665492) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 120952453562404) (lf 13355901063)) (node (lf 3825524773) (lf 1080977167783411747) (lf 3825524773) (lf 3825524773)) (node (lf 8043708269824413548682) (lf 8265060181606887161914) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250155) (lf 76974940848136) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973579) (lf 3309923) (lf 1044926379994873894) (lf 1140973579)) (node (lf 133603213598867) (lf 8043645186436697161744) (lf 133603213598867) (lf 133603213598867)) (node (lf 14161584277) (lf 9298140915524447191126) (lf 14161584277) (lf 14161584277)) (node (lf 16846332147) (lf 909801897425715208) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 107214061027352) (lf 1044936275599523896) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 1080973869248479256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 122607492284452) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 108861046964236) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 963877534855512118) (lf 990899676335767620) (lf 270351)) (node (lf 98530627489893313900199942) (lf 9298167905236374257692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 14965997628) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 7453376399873705295892) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 1044916484390453268) (lf 1138821)) (node (lf 8191210140627507527822) (lf 918839888039215168) (lf 1062960569982320714) (lf 8191210140627507527822)) (node (lf 40136939708425) (lf 8265042160611307880494) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1062972120894373958) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3162443) (lf 111056580591652) (lf 1138699)) (node (lf 12550791339) (lf 1135030264486920288) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 8855365002464456196160) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1062924286098178056) (lf 15906676941) (lf 15906676941))) (node (node (lf 1224988445433233416) (lf 3277175) (lf 11408998442) (lf 1224988445433233416)) (node (lf 7852204069) (lf 783712100156669976) (lf 7852204069) (lf 7852204069)) (node (lf 103367511432038939215151174) (lf 882780300131205128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896983) (lf 7748299120674179547148) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269787) (lf 123158389325848) (lf 1044942872669356092) (lf 1269787)) (node (lf 68723839311901) (lf 7379481341585722294300) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890863261) (lf 122606687060006) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609606975724) (lf 81367887282196) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 909820588183601188) (lf 1409359877)) (node (lf 15100813457) (lf 1080971125838446656) (lf 1062970465587003480) (lf 15100813457)) (node (lf 127556839325892) (lf 9298140893534214635566) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577781927) (lf 15570821224) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559947) (lf 3277139) (lf 134148203937828) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 6420169578360718196752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879339945998) (lf 8855355999663247949896) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 97865662087176) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 102265520676922) (lf 990889780730888242) (lf 5570256915)) (node (lf 135802102669491) (lf 927837185984806936) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549287205854838808) (lf 122604942229516) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577798329) (lf 6789149493632830849036) (lf 16577798329) (lf 16577798329))) (node (node (lf 14698373275) (lf 963877533110681628) (lf 15570108476) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 7379562406379015110684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1843297) (lf 1004423674591936554) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 801722101559345172) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1105927) (lf 3424565) (lf 891813885987192868) (lf 1105927)) (node (lf 6912598055) (lf 927853684363739212) (lf 6912598055) (lf 6912598055)) (node (lf 99740291233317385788735498) (lf 8855419040162426601526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 127550328922200) (lf 1925227) (lf 1925227))) (node (node (lf 13758472331) (lf 3318163) (lf 8560090982201348735014) (lf 13758472331)) (node (lf 1974465) (lf 9297942718657935556624) (lf 1974465) (lf 1974465)) (node (lf 12470512451469747699730) (lf 8265105227498765598796) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952557) (lf 1062924286098374664) (lf 17248952557) (lf 17248952557))) (node (node (lf 1946361877) (lf 900827137522073616) (lf 1044932977064869938) (lf 1946361877)) (node (lf 532537) (lf 918839882200645656) (lf 532537) (lf 532537)) (node (lf 138003407790235) (lf 1004411578487455764) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255332443) (lf 990868890009960460) (lf 8255332443) (lf 8255332443))) (node (node (lf 88521223348365) (lf 927837191689322542) (lf 111063828348996) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 8043699236229295472668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876579) (lf 122607895019576) (lf 876579) (lf 876579)) (node (lf 8657969217) (lf 909808493555843092) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1140924423) (lf 3473729) (lf 891820483057057828) (lf 1140924423)) (node (lf 7046897703) (lf 981902377450422358) (lf 7046897703) (lf 7046897703)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 6124985639985762959368) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301723147) (lf 3178861) (lf 9002893904764476096550) (lf 5301723147)) (node (lf 1089973376418857106) (lf 7527172381168909221904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443482261) (lf 9298239996915272777818) (lf 16443482261) (lf 16443482261)) (node (lf 16577880243) (lf 127552476479496) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 105557411520536) (lf 108863999754296) (lf 14429642887)) (node (lf 138001260109995) (lf 981896874993221656) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718491165) (lf 122608700391460) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366109) (lf 7748542315054057996300) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 188431) (lf 1080963977066709046) (lf 8707908145663846449220) (lf 188431)) (node (lf 118211393167559) (lf 8264961095818015064110) (lf 118211393167559) (lf 118211393167559)) (node (lf 1597603) (lf 1004411581708681284) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 9002902902068126203924) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 765703198936973348) (lf 1138823)) (node (lf 4362346525) (lf 927848738507571264) (lf 134154512400466) (lf 4362346525)) (node (lf 57730333745221) (lf 7896125293534955274286) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 1004418179181199434) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3293515) (lf 1098989367538040868) (lf 5033517067)) (node (lf 15772115115) (lf 783705503086870544) (lf 15772115115) (lf 15772115115)) (node (lf 130306960629957) (lf 8855401031261475225664) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211051) (lf 747672308961034248) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956877) (lf 3375485) (lf 107763548586026) (lf 9731956877)) (node (lf 7852236821) (lf 900805692213133336) (lf 7852236821) (lf 7852236821)) (node (lf 1108007568553951430) (lf 14966390792) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13798700558169410289718) (lf 801717702841630732) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6107144219) (lf 138549404860440) (lf 108857557303356) (lf 6107144219)) (node (lf 516155) (lf 8043564128240474112028) (lf 516155) (lf 516155)) (node (lf 16980353181) (lf 12819152934) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609204256988) (lf 9932406804) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 1098971775351734308) (lf 2483134469)) (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 127556839325832) (lf 7527109351664846848054) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584161895) (lf 15839518828) (lf 7584161895) (lf 7584161895))) (node (node (lf 42333143965709) (lf 3211609) (lf 1099005860212703268) (lf 42333143965709)) (node (lf 11745452199) (lf 7526974222785304559632) (lf 11745452199) (lf 11745452199)) (node (lf 131405532684431) (lf 8043744296414825070664) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 828737102253850632) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 79167186206736) (lf 8707746006181656166450) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1135002771930857496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 14966423564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248886969) (lf 765688906493804556) (lf 17248886969) (lf 17248886969))) (node (node (lf 33537050976269) (lf 1008913529384468508) (lf 1098993765584617532) (lf 33537050976269)) (node (lf 1597507) (lf 8265006121918684200988) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095537184) (lf 122607492366386) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 801722103438393364) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4765048839) (lf 3473719) (lf 990893079265738788) (lf 4765048839)) (node (lf 100617059360903) (lf 1008918479804039244) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314784459) (lf 7527136375461634375738) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266891) (lf 1062972122370768988) (lf 8255266891) (lf 8255266891))) (node (node (lf 112710479126669) (lf 3473761) (lf 828753596807315494) (lf 112710479126669)) (node (lf 1466419) (lf 8855256889685120040976) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8855419052257054507084) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 107761266884616) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312389) (lf 981874338628845584) (lf 9003074055346641010738) (lf 10537312389)) (node (lf 12953526455) (lf 1008911876090232856) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 1004418175557320724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 7305793435686459179020) (lf 16980599019) (lf 16980599019))) (node (node (lf 720662262378037388) (lf 1008901984982138926) (lf 8707773037675025088580) (lf 720662262378037388)) (node (lf 15369576645) (lf 8043708243428550230044) (lf 15369576645) (lf 15369576645)) (node (lf 1990885) (lf 12819300408) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 990873288056471572) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 107758045659172) (lf 40133852274697)) (node (lf 7046733833) (lf 1080981571400237142) (lf 7046733833) (lf 7046733833)) (node (lf 59929625469003) (lf 8265042170506912530496) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429734148749317144652) (lf 8559955857719852957704) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956871) (lf 3375473) (lf 120957419880486) (lf 9731956871)) (node (lf 3825623061) (lf 8855337954478412857360) (lf 3825623061) (lf 3825623061)) (node (lf 134155184259220) (lf 122609640030271) (lf 134155184259220) (lf 134155184259220)) (node (lf 9224480056519836713138) (lf 990866690986934280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945346069) (lf 109955994902552) (lf 120958627840056) (lf 48929945346069)) (node (lf 1126004372998078634) (lf 1080977167783411736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103322218715) (lf 778276) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 9395961868) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319063) (lf 900822190994817082) (lf 13288276038) (lf 1319063)) (node (lf 118210990497927) (lf 7379535394676855488558) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 14966882372) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 8117477200926966628372) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 548869) (lf 3244301) (lf 120956211920916) (lf 548869)) (node (lf 1269903) (lf 981886984287633466) (lf 13556711498) (lf 1269903)) (node (lf 7896134315035445444742) (lf 8043645202929371578414) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564549) (lf 1062972120760156228) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499205) (lf 3342661) (lf 909835981346619428) (lf 110510650499205)) (node (lf 1400875) (lf 1080983768276009050) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 8043699256020504772672) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484331) (lf 74770817515528) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706439) (lf 3539313) (lf 1098969576328855590) (lf 13892706439)) (node (lf 3422855189) (lf 8855355968876922372112) (lf 3422855189) (lf 3422855189)) (node (lf 48934106587207) (lf 74773166325768) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549875) (lf 9003056017858387312648) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846089) (lf 112163272884248) (lf 1044936275599753272) (lf 48932092846089)) (node (lf 35738222026781) (lf 1080983764853276696) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766861) (lf 127550328922148) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067245805) (lf 8707809035685718540300) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1335435) (lf 3375389) (lf 91265370996772) (lf 1335435)) (node (lf 4362346513) (lf 981891934036115520) (lf 127558113624156) (lf 4362346513)) (node (lf 12101532526851584983048) (lf 8855364992568851546158) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040927463) (lf 14093639762) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3440975) (lf 15838576676) (lf 11476787339)) (node (lf 1941675) (lf 918813493921251344) (lf 1941675) (lf 1941675)) (node (lf 1062962225558880396) (lf 8855446067257749012544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 8707610875103090622472) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 3506557) (lf 101167015591986) (lf 720655664502898824)) (node (lf 1499191) (lf 1080949679992307736) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1004423672310235144) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880279) (lf 909804095509135372) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 864780749122306076) (lf 990902974870536252) (lf 10537361547)) (node (lf 1564855) (lf 8855256896282189807644) (lf 1564855) (lf 1564855)) (node (lf 778331) (lf 1099000915765919782) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 6567788569145960087572) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 11945787428) (lf 9463472261)) (node (lf 1400995) (lf 981894683016511560) (lf 1400995) (lf 1400995)) (node (lf 50032947060747) (lf 7896107283534492270646) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175145191) (lf 1004423677276291154) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797112474035109892) (lf 3440987) (lf 93469628776486) (lf 9887797112474035109892)) (node (lf 8781505959233624260750) (lf 6715398548333900709904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 8855419050058031251528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723052) (lf 9002839845076273135624) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013756563) (lf 783715955024183312) (lf 11946098738) (lf 12013756563)) (node (lf 1515577) (lf 1080963973643681816) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 122605478903828) (lf 121510733439179) (lf 121510733439179)) (node (lf 140753999036600) (lf 8117396131735627300876) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 85837127663781805736280084) (lf 819750800632234030) (lf 1044956066809086012) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 7896107269240841109532) (lf 1614019) (lf 1614019)) (node (lf 1153045214564941984) (lf 11946156082) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 7305739396888977145876) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 111055640952868) (lf 11208351879)) (node (lf 1035923583015338118) (lf 981897979403911246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461643) (lf 9298023806540972556346) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 630578718649188360) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758603405) (lf 3195235) (lf 11140562982) (lf 13758603405)) (node (lf 7718002739) (lf 7527136352371890192400) (lf 7718002739) (lf 7718002739)) (node (lf 16443482323) (lf 9298167932724164952142) (lf 16443482323) (lf 16443482323)) (node (lf 7718199347) (lf 108860778528776) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175955) (lf 89620666875928) (lf 945857082320977976) (lf 3691175955)) (node (lf 33539064422427) (lf 963880277192015896) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555816989) (lf 1099000914557960212) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 8117450174931155845132) (lf 16846250203) (lf 16846250203))) (node (node (lf 990879889489035404) (lf 864791194952532022) (lf 134153572876356) (lf 990879889489035404)) (node (lf 47834058006599) (lf 8265123215508996046876) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 122609103093820) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 882786896731209748) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 286739) (lf 3408145) (lf 945837291514511380) (lf 286739)) (node (lf 1564823) (lf 1135009371618508858) (lf 134153975529546) (lf 1564823)) (node (lf 1646665) (lf 7527172397661583638574) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 14966898758) (lf 16443580645) (lf 16443580645))) (node (node (lf 109960357789828) (lf 3260743) (lf 1098987168514752548) (lf 109960357789828)) (node (lf 10994736874783047434250) (lf 1080987066810892384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12249124504285601103884) (lf 7896134310629814681664) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16980517101) (lf 74772696563720) (lf 16980517101) (lf 16980517101))) (node (node (lf 9346855575561) (lf 3277173) (lf 801734196187250730) (lf 9346855575561)) (node (lf 4094107669) (lf 9298140877041540218896) (lf 4094107669) (lf 4094107669)) (node (lf 48934106488855) (lf 860288693024784392) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 7231790286609372577804) (lf 2072821) (lf 2072821))) (node (node (lf 84628054252196339615170568) (lf 119857706909720) (lf 945863679390810172) (lf 84628054252196339615170568)) (node (lf 68723570860061) (lf 1135039055815114776) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 801731999512805414) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653533) (lf 8707854071681992327180) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 1098969576328445988) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 1008913531800387648) (lf 134155988795496) (lf 12953329821)) (node (lf 110514274869385) (lf 9298122879135705120814) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1826904) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3162451) (lf 120952453791780) (lf 13624500363)) (node (lf 1433647) (lf 1008885487810838544) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 7896125307828606435400) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 801715504489578504) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422740499) (lf 3506559) (lf 882803388063383602) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 864786790262095896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549291054346977352) (lf 122604942032908) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577650871) (lf 1062926485121433612) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 918841536836894748) (lf 14093533244) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 8264979100320919928860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827035) (lf 1004413778987139114) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 8560036929110215540756) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 1062947375842476068) (lf 13221601413)) (node (lf 1368103) (lf 1080973874818842696) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8265060179407863906358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638241481) (lf 1098993765584617535) (lf 15638241481) (lf 15638241481))) (node (node (lf 112709673787531) (lf 3178845) (lf 7453286337776762372134) (lf 112709673787531)) (node (lf 16174817455) (lf 8043564121643404345360) (lf 16174817455) (lf 16174817455)) (node (lf 63228026183699) (lf 9298239987019668127816) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194349) (lf 74772696760328) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 864780748316999696) (lf 945853784188928050) (lf 1220629)) (node (lf 4362543159) (lf 1080966172666970136) (lf 4362543159) (lf 4362543159)) (node (lf 138003407855819) (lf 105013293056020) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 9395732492) (lf 8389615723) (lf 8389615723))) (node (node (lf 86322065875085) (lf 900815593925050414) (lf 7453376426261984362564) (lf 86322065875085)) (node (lf 1613893) (lf 9298059818845317169180) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1004423675128807474) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 8117396136133673811988) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 127550328635428) (lf 13356032135)) (node (lf 2617548809) (lf 1080977171206242382) (lf 2617548809) (lf 2617548809)) (node (lf 8634004080183119200394) (lf 9298077849736501100602) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 8559919828922833928200) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973575) (lf 3342691) (lf 1062940778772791334) (lf 1140973575)) (node (lf 837769598262853778) (lf 8265006115321614434320) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443400341) (lf 9298167937122211463254) (lf 16443400341) (lf 16443400341)) (node (lf 16443662547) (lf 8707773004689676255240) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 100066497314840) (lf 1062950674377441336) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1135017065582231576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 105015708942372) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 8707754992490189996044) (lf 2072701) (lf 2072701))) (node (node (lf 516129) (lf 981884785264377910) (lf 1044942872669519940) (lf 516129)) (node (lf 98531217785703672605851654) (lf 9298239962830412316700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 122610311200828) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1098959680724205588) (lf 1204357)) (node (lf 1318945) (lf 918841539252813888) (lf 1098989367538155594) (lf 1318945)) (node (lf 57730333745223) (lf 8855337970971087274030) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 1099000917913403462) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812045835) (lf 3195211) (lf 990902974870536228) (lf 1812045835)) (node (lf 11745452171) (lf 1135039058432458864) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629963) (lf 9298086860234290741312) (lf 130306960629963) (lf 130306960629963)) (node (lf 16980484301) (lf 1098953083654012936) (lf 16980484301) (lf 16980484301))) (node (node (lf 1224996691971784716) (lf 3449251) (lf 990885382684377130) (lf 1224996691971784716)) (node (lf 7852204053) (lf 819740897712504856) (lf 7852204053) (lf 7852204053)) (node (lf 103366625961301253300994070) (lf 1004410478170505224) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896951) (lf 666609716570521612) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946378259) (lf 131952334995480) (lf 1062957271447273532) (lf 1946378259)) (node (lf 8389107741) (lf 7527055294175667142684) (lf 8389107741) (lf 8389107741)) (node (lf 139103322218653) (lf 1004410480183771174) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 882786895388770324) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 11408850980) (lf 2483101701)) (node (lf 15101075617) (lf 1135012667535654947) (lf 9003074078436385194076) (lf 15101075617)) (node (lf 110514207752328) (lf 8855446057362144362542) (lf 110514207752328) (lf 110514207752328)) (node (lf 15503777959) (lf 15570108511) (lf 15503777959) (lf 15503777959))) (node (node (lf 42332338626571) (lf 3359063) (lf 1044956066809085988) (lf 42332338626571)) (node (lf 11142328850567594852390) (lf 6862891436130552741904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322920488879339913230) (lf 9298077857433082495048) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 801715506368626696) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 109964249595939) (lf 1044932977064640562) (lf 5570453523)) (node (lf 101717107859607) (lf 981880382318559256) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1004410478438940684) (lf 1794139) (lf 1794139)) (node (lf 17248985321) (lf 747674507984289804) (lf 17248985321) (lf 17248985321))) (node (node (lf 8043618171440365453450) (lf 981874339434151964) (lf 15838576700) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 7527136358968959959068) (lf 12953526433) (lf 12953526433)) (node (lf 53332555800609) (lf 1099000916034355242) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105535) (lf 7305712375291212873748) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 12348489764) (lf 1543577607)) (node (lf 3691307015) (lf 963882483530252364) (lf 3691307015) (lf 3691307015)) (node (lf 120410416455883) (lf 8855446061760190873654) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742795) (lf 129757338239064) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720901) (lf 3375457) (lf 9002812839971183280166) (lf 86321394720901)) (node (lf 1974417) (lf 7379517363785671557136) (lf 1974417) (lf 1974417)) (node (lf 12470512453668770955282) (lf 8855401037858544992332) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17248952553) (lf 1098953083654209544) (lf 17248952553) (lf 17248952553))) (node (node (lf 1946329093) (lf 918823943845543952) (lf 1098976173398622258) (lf 1946329093)) (node (lf 4362543129) (lf 927847081589604376) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675210) (lf 12819005460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266907) (lf 1044912086343712780) (lf 8255266907) (lf 8255266907))) (node (node (lf 121506840682645) (lf 963865988708352046) (lf 7748542345840383574084) (lf 121506840682645)) (node (lf 11953940559313576148996) (lf 8265060165114212745244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 106994141370981130044981282) (lf 891817741928415288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 9932603412) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 40133315338247) (lf 3506497) (lf 909834881834975268) (lf 40133315338247)) (node (lf 7046750217) (lf 981902379597906006) (lf 7046750217) (lf 7046750217)) (node (lf 51132458688581) (lf 7600959383852160712768) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930661) (lf 6567707497755597504520) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301723143) (lf 3244397) (lf 108862791794726) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 7896107262643771342864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443285653) (lf 9298240000213807661152) (lf 16443285653) (lf 16443285653)) (node (lf 16846315731) (lf 129751499767816) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 105564055535640) (lf 111063023042616) (lf 14429905047)) (node (lf 138001260109979) (lf 1008918473160097816) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839366271999406604316) (lf 122608834625572) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366077) (lf 909804096448970764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 516119) (lf 1135007172595253302) (lf 8560199086184591867974) (lf 516119)) (node (lf 127007486189767) (lf 8855256906177794457646) (lf 127007486189767) (lf 127007486189767)) (node (lf 8929278100447367282850) (lf 1004413780731969604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 111060607123476) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 801731996492808228) (lf 1204359)) (node (lf 6509830173) (lf 963875879145439267) (lf 14764703832) (lf 6509830173)) (node (lf 48933166948361) (lf 8043699246124900122670) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 122609103208522) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3342667) (lf 14093533220) (lf 9597722763)) (node (lf 102816082649227) (lf 819734300642705424) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793800333) (lf 9298122889031309770816) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 91268592222216) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956873) (lf 3391869) (lf 127554758180906) (lf 9731956873)) (node (lf 7852040213) (lf 918820090991050776) (lf 7852040213) (lf 7852040213)) (node (lf 999917328870719638) (lf 945830694914506760) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023667) (lf 828739301008506892) (lf 2023667) (lf 2023667))) (node (node (lf 3959644179) (lf 138551552344088) (lf 1098987168514752572) (lf 3959644179)) (node (lf 516151) (lf 8264925057125391384604) (lf 516151) (lf 516151)) (node (lf 139103053652125) (lf 14966636582) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056891) (lf 945837291111481364) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630618117) (lf 3375401) (lf 828760191729549348) (lf 4630618117)) (node (lf 319523) (lf 918844286085726280) (lf 319523) (lf 319523)) (node (lf 127556839309448) (lf 7379562420672666271798) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584161893) (lf 16375513183) (lf 7584161893) (lf 7584161893))) (node (node (lf 9887580933094851559428) (lf 3277145) (lf 1099008059235991588) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 8043483056850111528976) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998051014) (lf 8265105225299742343240) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 101164197019656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 89619861536784) (lf 9002893911361545863218) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 864791188308672536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104575551798932480008470554) (lf 1004418175020449804) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140753999134952) (lf 801717703512834060) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 51129237020685) (lf 1080953531236483100) (lf 120952453791804) (lf 51129237020685)) (node (lf 565315) (lf 8855301932278463594524) (lf 565315) (lf 565315)) (node (lf 12987084341976450695200) (lf 1004410480989077554) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 8560090972305744085012) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 1044936275599491108) (lf 9597689991)) (node (lf 127005875364007) (lf 1080976071694614604) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221707) (lf 7600923351756606799930) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 1099008066416705644) (lf 7181262891) (lf 7181262891))) (node (node (lf 13758505101) (lf 3490145) (lf 8560118003799113007142) (lf 13758505101)) (node (lf 3959873587) (lf 7084387473004291375120) (lf 3959873587) (lf 3959873587)) (node (lf 16309248211) (lf 9298140910026889052236) (lf 16309248211) (lf 16309248211)) (node (lf 7852679219) (lf 882780299661443080) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771907383428) (lf 1008895936393117712) (lf 882806686598266936) (lf 85771907383428)) (node (lf 12886417590) (lf 1080969471201902616) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956382669815962) (lf 81370236518420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 7453367388276404027404) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 1008913530592428078) (lf 13154058308) (lf 8117288054694580748428)) (node (lf 13490495621) (lf 8265069172313467502620) (lf 13490495621) (lf 13490495621)) (node (lf 1876163) (lf 14966784056) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 1044916484390223892) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4899086345) (lf 3195205) (lf 990899676335603748) (lf 4899086345)) (node (lf 7046897673) (lf 1135024764781297750) (lf 7046897673) (lf 7046897673)) (node (lf 51132458688525) (lf 8855337980866691924032) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408012) (lf 9002677715489687502856) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13892722831) (lf 3408241) (lf 127554489745446) (lf 13892722831)) (node (lf 7852204083) (lf 9298059812248247402512) (lf 7852204083) (lf 7852204083)) (node (lf 134154513055892) (lf 14965997631) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007157) (lf 1044909887320686600) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 109964249595928) (lf 127555697705016) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 981902372551442456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890977949) (lf 1826852) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 120955675049996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319055) (lf 900827140340645946) (lf 127556637229126) (lf 1319055)) (node (lf 127007083520135) (lf 8264979110216524578862) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258149) (lf 1004418178778546244) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 8560199058696801173524) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p37951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c9434683848a1a0a9bcc0492686057a9bbc18d26eb236c411c91710454dce92482690c5a10ea133c63704cd20ce41981f8a6e3010c1eb4841922e210242dc91710b54dbe14a837aa6db06a40ee4911910a244241fd2e5107d4dae033936525ad4da6031806f08754d9e037863708194d960828101005d0f5e1df83d6a6c7179c01192d6a6c316943eb85bc8b8f163c2e3512d836244b299dd3570db130fe61f835b267530fe5a98353187d4d7e10e838726bb066c0e3535b843e238c0e3882f90f620ba9a6c22b26994d663b0837c8b8316942e053578d561aa42fb535581b607929a9c06326a30124044534f879a0f1c27f534d8b4a1f5c2de92b307654d2e1e5866f0bed4d262f3802304d10dfe1d2837ea68f018c044484990da21229a2c01b004602229a1c01f01114d060318268a67f18d431887caa67b1d841bf43bb8fbe0eea99dcb41069e2d4a99cc34302e6023a99bc2450c5a0992933c6c91097499c425533581e20aea1c0c3a507014cce1d2876107014cc60d481e29f1f090404c828c9ef31adc35985f69ed3141c29a4f678482026414845cb8fce172a7afcf5f1ed23d9c23c8f8e9ed33d7c7bc84771ed13dee21085fd07ad3de623e8f5f9ef63de42418f5ea65f4994402532d8f721ebc3a34cdd99ba33942b28ce0a6571f343c052618786197c9309322a65311fc23d91f2a64f00fc1ec5325874a1bb4378837ca647090404e829087b3180c1ec488591aa221240dc8d510354c8636b86d10f954c7e443881d90da207298ec483090a39c298dc5e30bca1db2924c63724914c66306862d25b51efe3df87bb0f72097c1a2820d058d09863df87bb04c20b1a98bc3a30fd608dc1dd53158fbe1e62989c6a3074203c415c53118d8e4c3e48f892111fd4c363e883b0a61716943e985be8f3b039c06d80d10f3a019c0175309a5b61f643e55307879216cc2d8840ca6031fac98053058e6a1cf43e55303813a0a3a980c5ad046e172a97fc0ff024d4bf697d91e50c0e48c297dc6010c06479a97cc5f70e0e1a6297bc14b09c50cb61cf832ca55f0e6c95752f580720f52979c3c900d204242064267848a01bc1628266a5e30cc492452efa3be121c7be52ed814a11b2975c1ab034e11b2974c39b0fa64ac496092e790de4b96496884a842708041098126a5c72364970c92110514b7e36492dda4ce228a96dc75d0eb617da96cc6670d754b5e1228266a5ab02942375249848a4922906cf8323ca4b148ea4f83a41a11ec23c8f82a41b48342438f72a5a709bc85352d19dba4b3e77b84791dd54b361d183baa59707cc08b52c98ebe162c3cc52c7833a150a962c48108f23d82961c6a30d914b0635182510575130e2d9810909854afe0528470a57b1d8c26f855aa5773b7477b84871cd94ae695c91e5090a3e0a95cc48309123d8295bcf7f2452121c8f052b58b4a08ac95785bf256721dc46fc8e111bd4ac61cf834f255f08ac1da52ad8eb2068c1b752ab874a1da435487caa55316b42c885c6a54f16bc1d2876b0f954a9602883e2a547192c39f52a18e1e1e5a0f3c6fb02960bca0f2c1e503f6079a948c5d725221a0294fc35b06a6310294ec62500ba0fc294dc0ab0bd2179c2f182a3035a00ba3a4c87d07ad1d163a487b10e894a6645b892d103d4a5e3ba84890d014a563f7887c87a30efc1e852938bae4a4647a891911c94a3e1df83d8a51b196433e528b8eee19fa944c3d50d024a1644088f7922623da421d28510854a1e397817706814a1648c887ca5071be43b582f4a5031cbc0bb8520a4ff087c0fc85bd106224b446b527d83f223144908832912b225448c8804a4f71cc439b87caa4f3013c1f140938ebe156a048c0930026024293bc5ad0b9549c61e592708d0718b419b806b04d119fe34185cf0cfd49d6936815ea4e7195c23e8680a4e319bc057846ea4df1da41be526d827a04ec10a44c38d72130a91cc5b30d72131a3cec1cf03aa034410a813b24711e6e3cd87af0f3948e612280e9005e073c0ea9238a4d701b401752438492490a934c5b30985224646a8890a4b7496c4215267925a23f2444c91911291fbe3f78888a1670aac85950358cb2195c81a52659232210a45ac88b112d1fde3fb88b4800f001c00088f38c3a0fba3f8c7f111e5222e3f8888aa4c7226448988b2a4c3114492fc7fb108d4976340889524b7246447a489d8f9a1b223fdc7fb113920f648c883c908b244c4225259800e001426a5257844a169403d85bf24ab046c929c8dd1027240c409525182e205d4017524f82e605bc017524d8ebe06ac2ad524b81e20462924c06f04d1491e2d7845709852006431892d12390ece1cd83b28fff1a8c3e985a701e208a42df88d711ba20043ff88c3102624042a1811709021b1a15fc0a7057e0a8a922c13f05e5490e09f86f105e548f60fe820503c548ee0d381ab08e141460d481a724793d660ff820703c53d567aa8f59090a47227aac48709063d5217fd05105fe45c217cd23b24860be41869046a48744c417d9068a4833cfc79083091eb50bfe17f907305f644e2896c7b70f5e0a6c1c05051a25a0c4417c830d20a10bfe17f8315208148fe29c8a58a2e344b48b8523d827e00bc2f882f4a25b44b4182831b207d44b68308301225945c68299125061245c291dd12720ae0c048b2523980d608521e9c3bf07a5) (ReplayFast.packedGroup 6 0x50162b99372a8070f6c27c54018346150a9ffc06325ad4ff622b8558a7f74e1c2df52cba59607229fcc62d25ad4fde3e883b28b27164c2e153f58462165c2e453f3835615729f8c6a109694fbe03f8118a7db18dc20545958b2a4fae11885c4a7d3081c09353e78b1a4f9611a85c4a7c706742b693e18ea2150a9efc2310b2217129eec86d124d4f6e07986a1023209f436453d988ae15729ebc45709854f562c685c8a7a7115c9e8c1b50ed61572365c58d0b851b1636587a30d894f3e10e93cd8faa0eca9e5c7830f4e1b1a9e4c23524ed4f1e1ed84aca78b04649e1c81510ed49362d884d924994f063eb83b2a5c74b8c0e453738fae4dca9dfc0f309694ef647d86c8a777072497185bea7731a841f384b6a76f21e448353b58fda21f29d9c5610b854ec611a85c8a75f0d6c1d653ad846a171a9d5d3a10b8120964128876a753150c240811aa74f0f9c21453a58d421b229d1c5bf2743237c482539f914620329cec2d301214e6e32192c2a7331a9c15d53978c5a4d029cac119261a1b229c9c1c902364e46409882aa71f1fdc441538d8ea215029c5c47b20f14e2600680c6a70f1e0c9c2c8ef11b14e0e9919381a4a604629bfc0dd03bd4df69b783b0a6e70ecc9b7c87726d7237c2df5339910a20da99ac7fd11ad4ca602f806104294c9e3fc8836a4ab49549915319822e1b1c986c817120d4c0e35684c4a5f3007404452f58ac2140a963c6ad0db14ae61fa8522a56f1d4448052b581e60462958c7cf0ae616f2951c8fb0d8d21a643488e2a543052c37d82f4a52f1e0430087828f3b01343ce47498c0e1d22944c61325f149fe2d2927ea4c30efc94447ff8ac61ffa925c24526e541461d393389ef709149b549318c024a5a497c39b256924b695c92b6925709248284921874a4dba2e3c5ad0b8d247e24093289237121c993491980723dea48bc09d24c124561d093349227091498c490f87364c321ecc3bf07b124261df92f49207197c98149018b4e4b1a479c3c111e523863eb92b091ab1c8495148cb8fb24a821dac39b07690ae61d082b885230904148429384820a4a147c241051d11561e1845490f7089c92545bf8b4a16fa1f5c3c107d50fc61e083f0865f0e7c197425b847e096a15dc3a105750ad61d082b488a30f0c228432b873e0caa194c39f06510db61ce836c856f0e8415b428d84820a321d8c39b07610ebe1cd83ae875b0e6c1d643d5877e0f5226ac3c509a90fb61e083ec87df0f041f743f387820fca268c3c509a1134e1e284d28a7f169c29f45438b4e150a25ac5ab096914f62d3853c906321ec418487990f621e2434c87b10d1218643d8860902f21ec40b41f991c207e2416c8e1105922ae47088aa90db2384465481591c22052412c8e110490046436801090d721b4435480b90da202a401c86d10051fe646a87f89013235440448fb92062402454c9031151213e481884e90ab245c42a48b9922e22e2449c917112504e6490813891df248448f48c592422312450c9211141214e490885291d324b447447fd925a1ff2461c92d118522de49688b6914724b44514863925a218a42bc92d10ad1c7647d871c91db23ec48748d391f6234a45fc8fb117d234648988d09133244c44c48079226201a45ec91b117920ee48c883a8fdb24643f648af923222ba3d6c9310f5923ae49787ac91d324ac3d6471d922a1c72374c9090dd1175e47585d691cf23a42eb48e591ce175a41dc8e50bad20e647785d6906f23b42eb41f9907207e241ac83703f120c641d81f8903320d40fc47fd906207e209cc819027100463fe80108ff31fe400847f58fea00423f9c7f300211fb63f680109053087c2d285bf11b22484414819b038e247c3a9878111ae24b4431830b06dd4dee256847086df0e741b74371873a0dc22a2c5a70a8915062d385408a2b16a428a451b8b52146a28bc5a90a2d14662d48518896716ac25944b78b5612da227c3c3089d114e1e18452889b0f0c22644d7878a135a2dec5a50b7916e62d285b88b7716942dd536184564d829acc3a526b1024e2d780928b9716b42e543bb87460eea9a0c24526814d2e123934aa67b0e9499e52f18c6e4bc2991c22926154abe3eb92ae84c3197c9914105820a0982975c3cb25d54bb61e592eca5ef1bec97b52bf87964afa9b3c23125514a0e1249282a55b0e7495652d587964b5294ec3c125394a961e392a4a4f30f1c93c52bd8b5e4af2937c3a524dd49362c5924c858f0ea416344c78b66131a1f1c3c707c5155e2d7855688e70f2c239446d879611b2235c3cb08d549161249244898316cc26044bf8b6612fa262c5b309890cfe1d3833e86870e9c1a14345874e0d121c1c3a507050df61d2837c86f70e941bd4269848a09a2132c24504c909ae122826a857f091c15f42ef84920bba179c24905e5138e1e684e284c70914131440b8792102a292c5b10a49148e2d885228a4316c4290433d874e0cf21a0c3a706810bde12482f685e3092417842f584920bd2151c247054510361e4840c88130f24204440587921012203c3c9080d11be1e5846e88e30f2c238451d8b62147228fc5b10a3d491e35692468abf16bc2af455b8b5e156a2acc5af0ab115762d7855ca4770f2c91d45c58b5a17122e1c5ad0b8517262d685c8a6930f249b345f58bea4d22940c5b12501079e12481e6a50f)) (q (ReplayFast.packedGroup 6 0x31863f393b08227044c6308ba8a9a749dc0ff9268a8c718eca26d4d308754dae9b588eaa58b03e4a314c618e1e2fee1cb8c66822713d427885610dfe16442ce85850b36318c6338c6118ba1f3c3a88bfb042e08b40ec8b4b15be54d446b88d911ba230c47788130efa19e4632811300e6046c0398c5d15be3184240854303e60462089cc5d18c2044c243867325de4aec0c08fe497f71674633858518c21d442c88c630f9e166c62e84f509e2158437f8b4b044a4b1456f953511ae236446e88c311de204c3be867918ca2fec08980b3090207740ca85428227044c62d93a98ca210fa089c2250a5a01f476f811308f207cc2a14bfb95be158403993a90166044c0f980f301e2150c62f948117f54b163a887cf01b607740ca953511ae236446188ef0a864b143be53a980e607740ca93a890c315943a887cf043e51341cb8860a9ef08a407994f70b81552e06e822d03c549ae10a814524d555261f295478c7610e2aa2c1b50ed6156aaa1c7d92a831c3c3a153858f9e4e12a9fc7e30e8551be112807d28dd54f607d80fd005d54ee9e183b4aa73066ca9bc75306dd51d611b9474aa6b1f3c2b285be87ff0ffc3258434aa67158c2219208aa631f8c93b552f8fae54b2a43c229290d54b611485c0aa571c6c0b6832eaa5315cc0e4552790b62192a92c5752815548e30583d6a8170e3ca0552e3a5c616f2a90c4e70abd3c5e0e081c31e2d14960bb8524a85f0894a1752198aca2ca290ac75127f5476e112819082933d7c48f91db090e48620a2c149028a08528f8d2151f1a11ec8f8551f8c8610a25f4c56f0ae2158c5f4551d89b21472a8dd51b0ade15cc58f551b96f615c45945375a6ea0622a8cc56d08a5545e11183930fa20d5c1d85515874a06a410a551383520e02a88c1ab08ba15720d2c59b285a0694017550f8d720424262491192221c12a6fc16d29bd5436a7482fea5cf4b9c15c53c184564f02a85c759280150e62c39438a67b06a499e52a38aea19e43e6821f289a4a8c9fd548384361f3405e9482a8ef23a4a3b52cb8436205441692caaa0f02f4a83550981e6541e10d944d2a0b494c08b550382da1c6c0fc885f065951eea3d811682fb08a42d28119101a204c3fe88dd02fa1702a80c4d90a4153fe40c8823031153f60aa8219038d53ee10f944ca9f31d443c154cda99a071a045c049011553de25a94f591522372a79c0e7266153c612782dd068906960d2815b03bd53be07381dca9db0b7c95647ad82da1eb2a75c9050d8d53a609f82eea9cf05dc29153858b7a21869c287808f5b16a41ce871b05be0cb443087aca7f71f3c9fd54e585de0b7c89a54dda9ba13643dc855aa9c70f341e58558a9c306a40f054df8e360cb2a6ec4d90ab2148422f9250a9b7235c2df54d988be06cc2ae54d7803e057aa6ac8311159534e0398118a73f4e7c08c54d1a8120722a67c58127a553364168866a817066c3a9940b03914a8e46e87a7254520a62b98828a99712dc25a861d28b6114aa64c4d92501531e06194c59016221aa0fc7f9108d054e0a9941ea9871fc443f54c183ca3d640f194c1024d51161189444a9830124042947ea97f1da414e8380a97b0124994802ea9770124a5cd329011152de76890eb04de41b2a5ac2350b954f663af93d8a9671f9c2e154b188ae17142e181fb0f5e1572a57c3db094952b6436819d0ea207e42858540a9570fe42604ed59daa52a6877826f20e1529e924843ca7ab08dc3f593d4a94b4b9415b54a389ee1e6a9d6c7dd2759528623d91a0a93f14a40b285c10a2e22e446d549d9dea3a341388e9ea937166498a409389de024aa4cc5bf24a65142a4bc2792145525646288d8a55308c43f392a8a9274f0c95754698fa651a2a48c221291f01ec08c548d8766522e0e49489905a21daa43c0f3022d52163ee8592a90719e498c53f58fba4fd2a40c4410985511e0cd944690971a8c960884b0d8d51fe0d281a7005d511e1c79446a8fb06ac0f1547b902620d2a3cc8c5114951de47e86c6a8eb1fac2e453958c8601fc9ca547383524ccaa38c1a502b60782a37c5c126ea064a3ffc1a30eb21ffaa36c7b10f721e623aec0e70d2e4cc40f18799034e1d74a35c2a3055951a6a259322a8cf1f441c49410a8cb110ca31c6a709691bd637a87caa8c31a9c15c545f845e4cc2a2ec87711be1702a2dc7fb106d516601f80c6a8af19b4151545589b2156c3dc85208b8f08dc3ee85c6a63303c43519318a8a7066c1c381c8a7ef0e549fb545181e2045aa27c7c1058d51362b987cf0b7d512e46e88fb1026235c97280f10d464b0ca24c91504ee0462a02c3952809511e3a98370a88b1f9c2e454438fa251061d98783287f23bc438543d87b610fa923d24708ae041c081855909c200baa1dc07d023150e63af943783564f62a1ac22b26e550ce9d586c6a86308a403e852d285f17049ba8190a85b038c0ae81dea8571f4c9c39322a81b1f54a065429a4a61702a13d2e5101950963ac84430a85508e9278342a80b0874a0254218ed6157aa0fc197038d507634585f6a8370364066802ea83305b428c53bf8d424efaa0bc0f3096e106c364541581e25042a09c04d01d150461d993c3022d503e351940da79e4edc36353dd8cf21f342ba819d0ea2110c3c193dd0a85502e3c19409905e24a2a03c1a30eb20dc29c8d391022d) (q (ReplayFast.packedGroup 6 0x29423955e98b5e16cc24a92ecab5b105c2098e02a4ab08a492a4d37904a0ec2680cd0109ee34da429c8531afd546633a8644a9ab00940af53618662098a709c8871aa7202cacc485390a6354cb038d6381660ab26a9c8532bc611d401e8e390bfe358c4438e131aa5358e2d788530b6619942398025012a0054af184752c3200f440580c70372057c6b181c31aa1354e42985b32bc6124c71c85b11aa609f41388d172bde365a7b3c13f02bd3976b0d928e9137226c43f485390a657aa723c88908a1214e4298e2389ea356a710c4211211384e1ea841d1c5d361618d8d849c0f187c30e8e059ad24d246bb4dff84561f5c1da92b326c137dea6283d49bdf1fb4267883a9bcf535425a4ddb81e608a4a1481188feb0f0c67d81370fe9373e0248db580c6023a6d9c5b10b66369c9a48e169b5f16c42d795e89b0b0c246de4853abd6214c6ad4cfb8a7256b244dc7f10c89214e71c84f709de214c67d80990482226c7298e471c4238141e2865f0bfa00fc23d928f10fa221c93288af1b0a36ac6e781370dce1354008883b0a0e015430d93071c25226e71c84f709de214c67d8e1b0cbe36bc6ff85391b3a227c44d88490fee56b46df8d851b5536be32f847f0bfa00fc947887d24ca22246ce8d851b56372c6f5836304c136ae3788d9b827e0bd26c2c3611ecd33ee3de820b1b5636bc6d98db50bfa00fc29c960b10fa22bcad68da90de204fc1c082f490a713bc27b80b30b5a16c42d782a70956366c4298e031bfe37dc7028539123e33ea429ce391bb636141df88531235376e1df891b110223dc443880b10fa2224243803f1c7217e4a8c88531af1366e05984ab0b5a16c42d78e231cba395c7268e0708f614e467dccd319b614a45ba4853807a21f44438889115e202c13d827104fa366c23d809b018e030c0868cfb1bde37ac29c88529b37379c1808d9a90a71bfcad688531b37366c6ed8dc31b470cc49214853ab5a11ec04d844f018e114c06185d3021a086c07984d7026204d44298cfb8386349c9a98da290a7168c67d832310a620cab0dc8871016031ab0cc4972bc5585e02e862507dd1fd63fb87f4ac2b1fcc44c8450a6ef059411285290f9e4ddc2de561380ca4c1ab08c65708fa14e4226560fac0213e2b06c88307a5582e23d928eac1317ac27156078b5e16ccb02c0af0cde11ca07bc6f105e903d607a80f70fd9580e2b28b5aa87f50fc3bf56018b6216bcaf24b85890a4a3a591cb232c022e142b98b88ac03159c2b68b8ca8c303e4a3055ff8b6216bc669856519b157f610f95fbabe616fa98fd31f02b122f629888bd10fd57e63ea86a1044e57de6a183b4a9371a5ca4d55f58fa64c8caf9d3a10d9157c640387f2a77b1f541d74d43a77a21d2698c22b0fae1d442b283932aae34b6a1f87809a0334b41e78d430b6216cc697827104fa34c468095ef80c64d2402495ed886a023aaf5c7b50f861cfaaf4c14109c534b66968d35063234baaf3c33106bd57961e692f6abc716bc2d995e18cca11aaaefc065080d1e163e78784abbb1dac0da8380a8830e541c78b4aa7db1f443a89440a43301bc9f64b239646486459255db8fc21d1a9f4c1fb27d1576632986ad2609575e31695b8abab0af496b4d9d813611fc6ce55d3863e3a1aae8d5d106120c2c73955d19cee0c7c74155cf8ba6135aae6c62b0811572e3f0873f2b931f0436c55c78ebe155aae2c5e504d1570e332846eab831c1433c8644ab7f19bc23855bd8136120406155bb878a04d404b87ec88a3026c32b8450ab730cc4134445189021142adbc33105e5497624383d49b7702b405783808a4b1cbc2924d7b880a1034032843e9aaf026c32b848124ba11426a7c03d006e39a26a4c29b03620dea12ccd7b1aae096418083071a9d09666a483191b75095e11f825704b24c9aadad3f70ffa21baa46c21d291956b609b86e709ad519e23c86570d0137c6078822728cd355e6bd95a91aae0c7c18c95ad1be156ce00b802501d156c61eb938fa71e1352ad7c5a909a956b61d283a72ae556ae28c83e5098956a61d283a729d1561e16b86529b8b126cac349318cb224c26cec53908a534466888d9d2b363712a8cd2730cae546271ac3a907460b6a688cd7b1c6a09f46bd8d9d06023442acac0df05b538d6aca8e34ab4f026c22855a587520e8c10982daa5d303e497455a38bd60a8a448c891106d56863f7959f90fa0f5aaced265052155762f186989a235574688559b874a0e9c1d482f105de179400f826aa5ab178c30d92d5095e0fbaaccc099018530f61d283a705ce0b8c61e55978cde02bc1515595ab163672ac9c65f08a156462f1846eab1f1fdc447558d8b5603e40fc558b874e0ea499b55898ca21cfaac3c665257d546604d9519018d561600e80e8ab0718741f5558180ca102aabfc09d0cbe114aabec09b018d55ee0a586fb05ed55e63328698aaef10ccabac04b07c5128625083e2aae71bc417855718132031aab7c6591ecd55b620f83d6aad7106c30e805907e155a63db87c50e8d559e0229522aacb18ac20555638dce04dc26a55618ca20b6aaafc3a707460d7aaaec3a70752556e0318262aab31a8c36355578726243aaaac39d0ea623a2a77c1ff040e53baaa9c38d0726316aaa8c7d52823089ca0846f58df21bd2aa7c7530f0555367e49183063e415a9d8c61724f1) (ReplayFast.packedGroup 6 0x51427140c9819241fc23e9076819311e42419096818b032400180c4ac8b10c403295cc8d83237447d86c09e4f3c9c83b84811e453c9e24384791e4d590e83c84871e51090e04d8242ac8308b40ee47f580ca10223cec2450f391d261df87488487090c3fa55038b52540a930c60324c14e3e9c791e2a42b159490a546f8a5a51baa94c21f2a51503e3ea940ea82b089ca0a4829871a20a2ad8c6272b614dae9c7936aa5ef051c97b4d9f8452367a692c5671a49582e01f960a90ff17f443f4b85807e2e12a33c60328cd56361d0958ca8cb03e4a32542583465092a16c59b285951461139450a6e708a49b953af84424eba960c3a1258158ee305963a9a9f01146a75539871e54e2b1fc58d0b8954462c49510a7ef08749fb53d98b0e4f62a1bc589286d246e1df891a92330efc48c49038482240a981c0ff260558f606d9638ac7701141ea5639ac7258ec5078387138558ee1c48395134958e64fc8a39071e269a710c5fd1c4158de04c8659051d58d62a38470a98308b4a60563388b6040c26054e78e5e539ab18c6270c521f2aaeac62d2ba955de3089576ac5f184493c56258b0a5892b16c2952bb958ae2bf9444ac5316fca7a84b6ac4b1364b0fc1ab0ab5586e0368406ac3308140fe81deabdb199c23955b18cc218342fb55adab5a3ef41808fa0ab5b0c64181904aa96308b407e82149db33b64a58938f0836478aa58d36b1db93b66a58936b1db152c69c791d0a8a7104c8445417a82e0c1c18f914ca82f40341848fb89feb505c18483071fe9505e7db831f22814e3e210841523fd4dae77a84131dcd4bde105820923171bd417a4e578b6603fc10a498d844606324c5c98b131a17da729c21d044e088c54d4e4591a222ca712ce25090611e48d34e25a32611f48c54e1f9d1e3adc1808ece86470b7c1914e078d4203cc43b8875102a22ac47d9417023137f635885f69b6f15eca584d9f81e25414991492f8fae24ba6a0c0f30d4212da69fc0ad0a9a11c2699c7d90e7d34be11792cc9a4f1a84afa4d25833a3402690c21f038d342e11495349a03087c0e44cff843a514a67ece252c0e36da67cc5ad0b5e33145e485731991334e18f830b1ad921fe20993708107020c71748038a7211fc5ea40838106200c2788e329007364c20b8803010616b42d88203041616bc2b0887f0a0e33e427b81df19fa334c66a856b19d5334e2d885af0ae2159c6694cfd8b5a16c42d78bd317c2158c5f14cf98a0e15842d88203041633f467c84f703bd33f628385ad0b6216bc1ed8cbd0ace32fa67cc3db178d21fe04184eb1c51200e04184eb1b2613c4717880310fe38a25b3c56516f521fe27884f71c6657a42d685b10406082c2d785071c3614e46758cd30ae207845f04803abd238cc4018e290a72386a401c4170b6216bc714850707b632f2041cd930782342c2d785b30c7656b46fe85fd0106214c6ad8d0109de200c43f8d411b06395c7228dcd047a01143738b67107621f41ea847508f24bb470f4b678caa195caf78e1e90ff200c31d80831ab613bc4298dfd0bfa364cad6887f1a6634fc69786e7026e141c02295b090ff020c43f8d5a96cb141c3738137271d25f6283956290ff367c43f8dcf1a3a09f46bf487f9b26367c1f2863b2c2610ea401c0831ab6367c92183312c351ea63e19618810737f46c995ad01061ea4b0e96010bfa010c1eb8883117e364c7b48e288f53360c18c8dec8dcb15043d487fc8a271bbc27140839b3e020c6c983e50b6216bc31d85130dde138c00b80632bd9144e7178d930a26141c71445139b3e020c0318d93029e56b427d85b10c76381c04780470a26166c0aa8bc68a2716b4101820b0b5e1c3c0ee85a08107053c04185130ac213ec2d885af079a4bdc3728dcd060e360a372c5af0b620f3497b81811a1a0c1c68445138106144c2738e530302349a289c0831b260f9431d843b1bfa56b42fe804307ae21fc3f8887d115e1fbc2d685b11c5e06046908507025a32fc1128d0b0b46060429486451a4233e41f584d50d421f4c37086e526d5020e6c983e50c7610ec6fe95ad0bfa010c1eb88871006207443e8d9f0f6a16b42d887c30b5e16cc5b38b6916ca2dac4be961f2c4a020c094812d0256372c37895b70e8d020e1f483c10b46056407a87ed043e06742258cfd19fe349472280830a2602d4a3d4cfd8b46143c2838cfd24fa14fab12c5ad16d616bc5b485b100860f5c443881d0dfe1bbc271812902b21c3c4308b6eac3f053c2d885af0ac2159c27d81590dde04a42715613808e584ab0ed61d1ada0c646de561d860e0c0c6b9561380c6573e09080889b3b14e4ae78d9c9c0f0f9421a4e0580020f5a6ecc2bd070136ce2d885b31c09364e6c98e0e9b33166c0ef4d938b6216cc9a48d9e9a1718ec30d861f0c3a589468596131b3258746ad8e071b2637641848db31b9e13dc21a4d938c36187c30e96251a16584c703961f1b26589e1868de4ac3f584cb0f561d8c3e1874b128d0b0c363664703830706263764b0e8d92ac4b09f4703562389c613fab10c33105e6007cadc4dd98b6216cc6ec561f9b32587603195b8ac371f0c31d96198f6a1d1a6eccdc12692364268cc047011d342e2d885b31a324d246854d938b6216cc6ec93491b25381e2d885b31c0d34066ad885305563402250c615009e1282af7c5af0b66)))) (q (q (ReplayFast.packedGroup 6 0x5e7e313979d8c1a194abcdcec120b609bc86e578f870e5e3abcccef104fa4282afdc7d32bf55e5e4978ccaaf2b3bc4850826f21f5527674f949caf2731d41ad8b629d3f5e4474f8e8caf2309cc13c9024a93b436c82b826f1d7d432635892bf2dc540e6bb7949c9d3f09b474f501da07209dc13e901ca07340e413790c8aedf5dbc13b827d20495dbe852826f21fd4b6625c92d8ae430924b9056e9aede5ba2af9c7d32be5350e3ea8d43279d5e3e0cd948caf1b1d642a156e9ae025ba2bc5c7c10c5e5a94b7957898456088c5b5578784565e161118992af0706742b38d20af031f541da577f8faa1b1a847d08f27434e84362545da8ba4abaa19c7d328655df610280b0a56708ac3eb85c125664f02bbdc7d50d855de60c08fc4aeef1f543619775a76e4f32bb9c1fd041a049abb8c3c9078e10dabb7d70104460874592576daeda0e241ca8baeaedb31c41c38becaed7037c2535769829613fabb3c2952a2550263a9819b28115d963a8819d0ada1502a04d4090f055d8e45088d890d353ec4349446ae3b54042d0570d835e5c329ddc47b22ed34de3178d36a3bb15bc2df47c7aeb22bca053c7c90f8e19a4151971d014e08527afc5830f25247e11493ba82933d7c0a4891f091212148ee5761871a3172bafc87111de553a9ddc0bd0ae24eeabaec4431ee55d6e1cb8af2aeb32adc55c838f15bd5d5e2bc9474aeab19e4aa756cbad96511aba9c38b071a2f028b1d15f22de11e48b15751909e2172ba7c04701d107360aa81cc956f0e241ca8ab6ae9b0c64806574b8446086455c572382aa5c8aba4c6610d315d1e2b28bbaae8b3f14892830720a55d0e11585c0ae831a5c98a573f8d2617dab9ec8ef0ef95c86b90802eae77479c90084151df15986b30927687e701741f957398f9e58a2b9bc39307222b12b9ac1fb0b915cce2018070ae631eec3d98794ae5f4a84940572d8782195c94856238b02588ab54c7c12d5237f2b95c14109f15ca600c802701d15c9e1fc8070ab0b004cac24bab871a2eaab7acef12dea45eab92c31f06363f5ab91c2df29995c863e487c70286599ab8fc0f7254213fab8ec0ab2df55c6e16f8c4eae332ef4631838f19515c5e8349131061246e2b8acf53234a11ec8c8571382c60ca2b88c38917555c3e317840cae1b13842af570b8cf24fea827cfa50616413ab84c6f105e55b8e07f84c098cb5b8c632838b177d5c1e1848fc0ae0b137429057039de247f420d9220ae0308ac10f822516355976b2e90b0adff579427e56fd8f921f1c93a56fb8cd20a8ab7ccef123be10548fe56f79de2477c2109220adeb05fc80256f38c5e1012b73c5d92dcd5bc66558bbf071e3192b77cb1b072e2d82b76cff7201611e47f256eb9782159c6525699ad465a625d9c38507220e4c5d956e996ba08645de56d18de25b420e6c3912d7e52240e656e78bb61aeab72c5750ada336ab71c391070a2ec2b70c39107262fbab6fc66708dd5b76509839113555b6e050809f04295b66009801502155b5e16f94deadab4e8484756d3879a0f1c27c56d1ad4213fab67c1772d420d12b66c5810aad5b2e400954ea4ff159c0ce927ead9301840bc56a78b0a5a9a6bdcd7b08695b1e128952aad8b1ecc3e09588ad87189c32956c180421022b5fc21d07220ec2b5ec5e50bd61aeab5dc1fd0a415ae61a0833f02e64b5ab2cc7cf02aa15ccb2c56b789b61482b5ac68d0f255ace1ed8502ad630fd428e56af809a057ab56c59b03c95aae1228249067d596610c85bd11b6236441192e12cb20632a66d539071e066ca6656a987ea5a5a6fec6b51bf95a9e26f961ead4b148428e817508115a8e1e683c90a395a8612483cd0df617dab4fc3cf094d5a76185904aad371bec27f5699a4a2148ab4bc4db0a39555e26d9280a6df08ac3eb856f26de0d54aab56938f9e5a4ab4ac10b04295a4e2b785b8ad2348848ef841323f95096a129479a8f25192b47c751033a1e04a04d409038d5a3622092c486db1d4c1b6568b8b3612b2b44c7d7044615bc9b79516ad0f162c9f955f1abe2031ab42c17706895a0e0aa839729f615cc46d88d910464b840c581f11a415a063d987c10e7d4d6e9ad85beacff0d743a0564fa82e42a47ce830b208d072e0e5964eacfb0194260567b83f6156a72bc22d1cad4a6694c8190acf3058ca175677840a0d129bec7d726f959d63e985c0a11f1f4c2dc4ff59fea423ab39c57d0ab959c642d832eacdf3a3483c8421214959b6022928eacd749b40bc56698f921f1c3e0834506e6085269bc3f50d75063e1118155072234dc0c75667828e08523b8c77111d10fce31283f2accb05dc1a156638a5a54b2b30c1fd0a45597e18c91b8a43745cc75f841522e93e4690d8f9108f647d2b2ed015060e4552b2dc21d072a243aae8c8c510e139fe0aa81888397574473f83071d75064e0e581e90399063e0c981eb031d59660f881c690531f3c41454c3a9860f42b2bc00107a959560358268a11f423c7cc830b2089426e95083449e5f420c797847b2135594e8509079083e3a3285cc1b507050326064909b210611dc85c565180de4b5ab27d5d11d2d59362c084d909f1592e273851cac93005400e808eac8f018c030834487b34a141ec507588224222744d64720ea3a242088e8aa0eb106420f9074ac8f3a3c83e84152119425e1f38518a0ff) (ReplayFast.packedGroup 6 0x599cc5ac725068162cea3f81dcb163088c1138aaeb15f196434058ada98a0f4a737c23f1cdd62ae2d885b3085a1012c54cdaf09f1531ea638908b14f1b7426b58a58c2a55e2c51c04f01d162862b9821f2709627e391851cb13b1c4438485f6b1370ea435b87cab13308b406d81e2a5c7087c97144058c561012c4bc5c503f613ac2ad87af0b85620e0d99882b0c7011cc31589592521dfaa68d4d10f01624e3098698b1230d74697588f8ec617dc231855cb11b115c251588b836a1dac1bf4929925221e41d941cd86ae0732c44c62b2b014ae639192b8b10f0e54bbb58258f661ec4c1258858af2170ac41c1af005d11a626c96972a3a147c3dc872b040a49442fb84690abd5b3622e96ccb1031ab4b61587f8a3e147410687c1098961f6024808ead7754c439196bab02f605c2fb582b8fba60aac3dc3f70d6a1312c3cc0dd094950860da9420ae6b19cc25356738fba15f4b9a96728ec71d8c3b385f6b0ef1ab4934587589b2336a5c2c607170961ce07f84c4b0e318a439385f6b0df0af4b28586d85965942001c5ab0b4e000ac35c6cf0f9561a62d585a7013a197c22a58678fc21b62c32c7e1305149ce3f1982891eb0194217808e911b23d49394003911a1fbc44c887d089e000c1ea5863814a00bac30c5a90b4a0604298985530bf22bc45d585d813e0294934585b8b56169c32b844cab0716ac2d49582b0b322fc2985263a4c66152722c1bf30aa39142bb5857837e15dac2ac5a70b5204b42695853889e2224467585180b20fb2bfac59f2fe9613e32b8452afc703e4bf1537d84564df2c26c3a70e4a1f2aa0ec6852839612e3ea9810ab7f02bcadf584580de6112c24c64d0c8e17dac23c7b30989200e0df8802b08b18dc20458438e56148ac20c6f505e1400603d8b1c8def40647f5847720011bce37b86f30f9560fe3168268b07b086410d8aa68ddb2d8c03d8af48dd71bb437587cab0771da43378380b073194436c53ef844e4fbac1bc15b02ba4d929ccc0f9273160d61ca9782b0671a9c1288914a8bb1f5c115945cb0631c8438f85f6ae7f1a1cb9f582f87ca543ac16c6a10d8d54ee113953ab057163c2e158298e461cfac13c723304b0fd495c820d0989608e32895daab7b56f444a8450b043089c03d953baa760462c0fc2e106594eae9d592c28f431e841da581d8c966072a96c7d32a59119623284c6b03b193c96d581b8fb21e4ac0cc3f52a1d605e0138470b02b1c1c69947ad8e46148a1a4c3490f59063e1ab818eb0271f8c2e158118d4603c49ca580f8cca11cac06c4052de6602e31987cab003554cc005809848a0b1ac03c227216d6016a2783448a27140c28984fa880f01a42035803844e0ecac00cc81070a31aabf1c6a7258a5f8c15d56c18bd25b02bffc6a1216d5ff6046805f00ca1312bfdc4052ff3102c0349268afef019404657f58d2e1e6abf9c3930fa234b4a8b57f18cd611aabf7c7af0f721d0abf6c70f2fd716743cd5287ae5e4a1a84dc17729ce4a04b28909aafd31c3c69957e78c9a191c96d57e5a8c24b14bf1c8ab10a15f860418e38afbf18ac2188652af97198c98255fd8fa657f225ac1f309695db61e497ca98bf2ee462f838f192d2fbe1c48beeae335db4b8c57dd8fa61f3c65557db977a5f66654856d19415f5e6668c7d072a2f2abeac6430d8955b601a956caf57182cbd5574b84425d2ab5bc7272d6d59ce3af9672ad2f1c9cb4b57d38fc64f22b53c7632d4d5a1e3af9686accb1cbcb3256518c6e5942a88c7672a2137be1e28deea4d70f2493554ad8b4e52b26f3c5ab1bcd57662d995d8a9bb538ca6e484b8742212a3aec59f0eb9491ea719246abe757ccb3a57d1a30e416c13890dcaf3f1b34bcf57cf9996331c2b38bccaf9b5f3413d8275204d5f36858826d22095f2e31785f6a1b745fc86d827120ad5f268c08f45090e45ca33dc67b2f8f4a141e84e139c260f52be2d0ff04da4292be1c017003e023abe0c6270c22194a8e6d0ef20e209c48e656cfad9e4a02bdfd1ff23a2105c8f157bd8032008404751ff882210748ff51df9efa481c23d91deaf77428487d827124415ee631386baaf6f0fd4a7357b5a38243a4138906aaf67439c83482712369209641283acaf63018cbd457af840a156abd6c4771ee54656871906304e24652bd1c043008a3e72884d079205343cc13891e29d233a44814827d04de4422ac9c22521754f363188264a74714a464e52d396aa14a46424ecfa1d23b3c137906aa217436475e90e184de414a85dc7d327461b1a781cf032f011b063e986c10b7d3c160408b5e9d8b3bfc75082711d1d3a9e88092d31ded3a5674a910b217609bc7824e959d8a3a541388ea69d8b09f476250dfa1b209dc8b650b79e064f3282fc08103213c0e9db977e9d470274ac94e919d463a441388f029e773cb41378f3a846708cc1dd502d84f209bc870502b84e640ba737c05d264d398e73182711cdd3c6e79682771e3540a685b827720513b16816827721753a968158ea51d263a0413a8e849d4b3b1413d826d1d493b16bd18ec4a057417c13f827304f240aa82fd0df204209dc82f50df84fa09bc86f57ab8c0617f485d51f58bfe181430591f4af5318c496b57a7a14e11e484857a58c620b1496b57a384e23a6abd0d7a11da63a1c1388e9caf435e84837827720455e86137827d21d9)) (q (ReplayFast.packedGroup 6 0x12fc50e4511a8f215f44e683a1151a28bc2d287cf043e15cc6858a232722289c0ce875124fe59cca568a13120a5b4c50e86a711d61424288927d0a815b4e1e383c9079610d425f863b0ca21a6c3648a34a4ff342c511857d139a0e8493f816512f551e62be89cd07920f2c07880f932a2254a9c8ca8d145e0f2c1e69421105227ea546ca8d03724c0e2c6993a951b1dbc54698bb2606654c50e94792722254c2bc8c60a7230f341e5876f151a62ecca98a1d28f250844fd857d139a03e450b8575043602f49c853038ede2a34c5d83c90796649cb694a8d87922a34c9996d332aa4c0c51a56d3945e087c3e78a170aea15f44e683cb079a28742df88d711b2228c97088ef28ca4b14513942113f663c424096d2b2672a34517821f0f9e285c2ba81b90ede00a41e3801b07960f344a980e9029216fc2d088d928424b84c9989fab2ab285c2be89cd07920f2ca4196e312a551e65138a170aea15f44e6844328f24ada546ca17037200a41e3801b07962a3451a920d05ae03a2ca9c3c90796649aca8d6e314392a362be89cd29065f4c4a949b993722a344e2594f8ce61a3451a86a1217515f6165857cb29b0f1c1e584ab0292285aca5c81311ba16faca4c2292175651e2948d0b14c965160b28529285d3cee1e583cd13fe50845234f1b9e3609f479d5943a4a64c8aca0ce951d221decbd0593f845e0eeac9ec56514b115f6164857c951b2a3454a593b805a0f1c00d83cd02be13ea546c567151964e62948968b26f0f2c1e695c6b26b1a84a1949b9937215b42b98a84937326f42b289b8a7234e44c99c0bd31e14cd699a85bab257160c51e457d859a15f2baed4e3144d5a8e2cd89a8ace714b44bd5547942e254c014801b07964fd4b3989a901d2289c05e975c8aff15fca714d0b8e465a8a2bed92d143a28d4350895301e60f1c1e493450afa28f43e6992b1a1628bcc99993502324e5440a8a13120a551c3645935843616544d45933946a28f43e683c7079662ec50b86791dc63bbcc16847b120a205408a56d3871e553a2bed345146a254cb698a270afa01fcbb88a12ada7254cc958a35325a287407996d3145e1f74c9993f1115a205c08c821b26ce26a2c99c7dd005a008c014801b08861b2cc6556d38452046440988dd2646158438796d28afb0f2c1e696870ebe26a42ab85610b0e15f450b8a2f326302f492a592d8d7264b2c97c9fb0ea250845134d0b81e608a408c881311ba4c8c68594fb0ac2289ca7189a8b25b0f241e58109098d64ae4a9807b12f564a60ff82c6b24f1ab425f54e38356538ac32c38928695e96a43942728c148e60849238a46f0d7439283a706820cfc10881732f4a1f2a8acc65130c9406680c9159061648da797c67921753c9e7938f2eb24b460c854830d2371648e3c7878b0f95648624b9268b23f087c2b3935aadb70e24aa75581815a11ca319c6330e465602b67c35f01ee0d12a6ec58129b95a5633086630f95405eb6d96949f7b0fec39796ce82275d4c0894fa1a02e3e841848fbcb23b1a5434485f6b2371e1c3c58502ade31c94aa156cb8fb21d1aa0cd8e5092e140a639c7cf0ae65b2a5f7c4c32fe12ec6b788bef17620e546394bef870e2fba9d1cb5f2746329a94cc71b02ca4a64a0c5919ad0a052c940590588f245dabd5c17131f55c163919704a3eb1f043d98746a107040cc825081a3ea5eac84185f92101645e383870d0bed63463f298d0b22b2d841c68b4ab22705c429058c7b18e3e02c88c40d0bc611cac87c725068964362d0854709fd5c36b8685a0b2173e8c181904caaaf0f241fd95570bed642602183d4b20f180c1e8590588ce49a2c81c4972af164063c89892b1ff5f4c04458fd8d5a5c3ac7dc7230a4119263248434b1f3087c2b385beb1ef35fc13c8d1cb1eb15c485d58e3918607cc2a0551facea236c449951eb1736274c1453ab8c861f4c29693aaa61f4c3c36156858e5e5a12c2cc3f530e5549e3b48382a9bf0e3416f94ed2a4e537abf8d8b92691570603398e2a293121c8a4913aaa3319ac2a5847091e3616444747f18a965fc209cc1391065003e283861d07821b743f8800f00160fc444787ef111623b447888e52a321c128a4c48931ea45242798fb88fe31b7430e86010a0e135445888af0fe2242cae058f589124524278814f2c9d63ce184831b063e3ed27e1cfc3060e0c6489c4fc39fc20c047e153c3a7860452933c6a324ce4c4a92dc387279d1a06340925b04c163c60cd838f039163be27881e097532eccba98ba8b1db1274abb58eb8dea0bdac74c5dd0d31639e28684b2b1cb140cb1a84fe835f06bc2708558b1c718b4c70c2c325ad045608a81ed0235637e1cf8163106163763e8819d0ada5232c6dc0f32aa163662b1844329294e7e079939f1a8152562df94950a85635e3b09314aeab1f34baa53a1a7424c8ac48c7e531214b7696e9464b1ab06ac2c592c90556078ac69c25101e21a8c48a9427023163461ae98cf8e4a1d1ac66c5e30bd60bd4b5c58c9b1923e12c65ca17142a00ba4c3c987130600ba9c5d38b212163268f384872461631e8f18487245963163328470acd759ac10a53bb9e8a4eec8b940c1a98a0302c61c24705596306252980f095962fe24390a6b17b17bc2f08698b17717b42ef8698b013091cc0458b9a5024922c5bd4e72ca25992b33c3a702de) (q (ReplayFast.packedGroup 6 0x15a45424449903a11222abc02d078e006c1e685571257057c27f481d878e0f2c8ef4557889211d401483c700360f3426684fb0aae03a48d8870f07960f34be982d30b421444a108bb28aaf11d42ef85ed078e0f2c29d87910d32155c40e82d50a2120761e383c9075661e4b6e4557878e0f2cb8a453ba3e224dc8ec84811ec911268508023078e179c22491912c7621f444088af11ee14ec40e892b13524c0c2ab84f51fb60c1c189913322d256e439d97b48aaf0f348dd83cb234a00b48df8cfb137244cc941855693530f2c8d283c723221dbca338697238524ae1e691bb0796469402e8023078e006c2cd91bf09f633ec89993451256552a40ec3c7079a47144d4859b09f114ee1e391912c76221c44088f7103a21f43f78045079a0f248ce802d004600a42f3801b135e14ec8e28315063e0c248b491332b7213e42ce90e9130e15842c88a63253a4ddc52e453b939a298c9ef8a5d0a76538cc9e91be8a771bfc0dc83cd23760f2c8d2856109ea16147ed8a59025a056429d8225270926be01680230052006c4d789a9238a64ec27a8fdb13d305544c349cd879a46ec1e591a5078e46443b7946723861e448df9937247d26a6016801b063e057c7ed4449a1421124016801b02be0c6418680230bce56b49a78fcd2b721cec7d68271202914969a2805c8893428402e802300360f2c4d4844906360c0418c9217228614947fd49a980ba008c00d83cd06360c0418c9233229e403c292c92b268a13d4c4c4449a14226a411e85f1005a0ef41e383c907960f34186831b06020c642cd89cd1fce56b47e68ff10c1658ec17a82f310fa2214a10852506621fbc52c8a571f5a132c3129617089220da4e6c59b0ac217c401680230052006c1e483cd130e167427a859114c6455c52e82f326ee149452b49a9878e0f2ca7189a90a7249fc52c49a980ba008c00d83010632454c809892b31324d1249bc479090e3dda02ec3c707925be402e45f5a20a09bc858444b84fa09dc813405daee20f1c02e8edf20fa0f1c13e893723dd0176bb885f1005a0f2c1e6805d212a42ac22589e905e6412c16f8f3b0a7242bc835904b060a56b427a90b488975dc402e844b2ee20d644bf444ba0b60f3485583cb212a41ac2fa8385089614e479d45f586ba1442225c3ab072637fcb6e8a5327ea292202ed77100ba112c2fa830104fa24dc8e0444baee20174225827d04f209bc49b91870662441249bc5df0bce561c4aa807b12fd17d62ef85e704fa09bc8aa90d30ca60b349b1444b8be200b4179844b04de17d4869444b86020c1c7ed89e905be27fc79d830705f6112c5298d0b148a13349ef897f149215949bb44cd805a006c0af444b8be200b4179801b267a057a02ed7710be200b41e583cd1df63bb4747805d13d20bcc75b8309060e0b7c78089cd1cf501767478a131d82182c4d48e1f2ee20f241e68525148a0f2c7768efb1dd224dc2f8802d077a0cc417a8ea106c2017479d84cd07ae21f43f787ed0896585a509c3cb1dda0f3477d97710be200b4189831505f639ec7808eb705ea0d844e6cf3b0a7213d477e49a980720114747497b8c0619f494289088d1b088c1ad97808b3f1ee43ca45878ac65092288c97b145e1a342888a3d005a008c01483c700360f2c4fd8a1d139a632c50b85871352087c50945878b0e00a41e3859f01ba630250bc511147a008c00d802d00521a344fd89cd3196161c513897b145e0f1c2b08567318203744d44a13b29e284a2c3c587326d27ee1e483cb2dc527362888a3d139a289c2c19936939b25ec50e8a2f0a2228f42be89cd0ac6110ca329425114a228c4fd88c511ae285c4d49473050e5f9250bc9010f3e63e24bdc68d0a224eb451e468d8afa0b6c2888a3d0046006c016802912f6632c34683c70796284e2cc84a292f725ec50985610a2228f43ed857d139a1a3c50b8a27284a27ec3b0870f0f29285e288992a942711d42888a3d326e289cca99533143a551c517495381e215fe11481168a23254c2bf8a2f0a2226a42b085652eb925eeca98a1c92a725ec339851113520f1c1e58a130b36285c511895301b64832511c97b0a2226a4509859b142e19e451a8585144e15fc51787cf0afa27341e483cb045216fc46b88a328ca649c50e4a1392f619cc2bf8a2f0f9e15f44e6994d0166284cb6989529427144406d89a892f715fc51787cf0a2226a493e857d139a0e845468a1329c6289c2b293911a16288c4bd877d124e237c43685bf0b7207a4284854092f749f42bf8a2f142614444d494e3144e15946858a23078e0f3437f8501029e25ec112937706224fea9c8c7cf0b4a0f1c1e688e9123a1df437f84f8942751e42bf8a2f142e4e4451a85111352284ca718a272a670f2cca995331439284e2bf8a2f142e15bc9c88a350afa2734ac98a130166654c50e946508862294450848c942715fc5179391146a0f1c1e483cb23be59cc50998798ca210d2b69c0f12d4708a4a82d5050b7d564e28889a90b0a289aa3cc5112d454e462bf8a2f272215842be89cd0d46564c4bd53918d7a15fc517851113521dbca718a270aca4e441e383cb245261e4c5d53918afa2734351994912a549fe07384a48aff14444d485950b2214444d4857f144e285c2b4876f288a28d4c5d8679245149f61e583cd0ea664ba546c57d139a0f241e5869b0d4e) (ReplayFast.packedGroup 6 0x3e1c2838f6e91d7141c7ae43e9878e0f241e583cd07d1196e243847911d512c61e383c9079a47a428391d281eb0f241e584b132a652d407a85910b1a15e4476865b0a5625a44c8898912860f9c22180bd1ed5196e25880f50b1a23b42bc94b532a6291c32d8a4312aa110c05e88ea89631f8c25885910b1e16342bc98bb11da24ac2958a4714a6293c32d867908a6110c521992d27922744a4189549257266c4b4899f132219e42298443131264b49e4896d2906250a476c02d004600a400d8a410a56261a475c3c907960f347b585071ee903d61e383c9296a03d202dcd0b00b523161e483c7079610d4452c6d3094d197635086c08cb716444d5413588f646b202dc05b136a158409a85110cb62964540465b8be2177c2f685e7072a262c0aa9517291228d2135c39529fa5224a8b413585a604d49808a7a826b17b42f385df0be2262c29683f11489016e02d82dd0ac216742c8859b0b0a2a0453d8a5714ee1f3c09a857d0a222764c4889ed05be28140d4837b06fe0a1c3dc822f0fca0b4c4ad81dd09ea0b5439f8a7d0c76499a09ac3cb072623ac532844326fa0bec833405b9a16016c09a89b50b36295c2c88a7b0b3a2a042f885df0bda179c4c596890be200b401183c70bce0f2c2be851113b262444f682f304d6094486690cf08f63cca266d2cd0e7610d209ac05b099a04d42eac02d004600a400d84d70b3606ee52e8529130d04d602d84cd026a135c2ea865b0a52175402d84cd026a135c2f8802d03760bccc4885110726267a0ddc9cd03760c6c27a8a128cb72a541c9857d0a22277cc4882d305aa27cc4ca89611522188e110807b31a5175602d84cd0a4b167426bd9391379114e1e483cb079a114a266c59112d214ac4d584b1afa60fc2229d2110a0e47e21ded3010a2104d645288c508f6149202dcd0b0796016c09a87e30b1a163c2bc8a57150229dc1cb83bd14ca110c9ee8f4d14fa02f4a5a895a877b64b49e4995313b2256ca418a7c837726e418c89cc826b04d402d81b91a16163c1c88511262e0e5c2f8802d00360d744cf815f05e6271209ac05b005a008c014801b114a2314292847b0b1a06ec27a89e907920f3409a4139805a0f1c00d83cd125504d67e985071fb1016e685856107960f3402d813514f629dc10f94210b06281454087532a721f3c1c794cd10c6053c48e934f0dfe1e0209ac05b07920f343118135118a04e42838f2506360c647b884f51e2104e6795831b06323e2427a8f14826b04d40de813907790fa68eb8507239d0ef61e583cd077a141c8498ff9063613d490943bd87920f2c8438fed063613d48fd4139837a17c401683c90272141c0dd84f513723e641c8830d05e614441ae8fc683770f1c1e684ff0372133209cc3c9079a135c27a813924060c6c8454139837a06ec293821f0a1e0e5c1e383cd027241ec18d91ea8273026c2d483bd079a00fc23d83d310fa220c44488ed08a6113c2e785d30baa0fa425887050fda393c09c44d7837a17c401683cd13723e7c1c8830d05e614441ae8fca826b149c1e483cd114a026c292803f08f60f4c43e8883111222bc47684530b9e174c32d865d235e087c2d485610a0e142426b8de3025a04d40e38fd3104e13d4474919f0f9e1c12292c3c707920f342924623878e0f241e583cd150a50842c085831416297454a838f114a231423d8525a31e141c8c4405b9a16016c3118a7b14d626542958525149123ae1e483cb26e65b8c4ad46239a16016c31148c587920f347a585071ea11c761cd94ad1189188e31185290a4e1b864c4852512fd188e2f885df0bda179c532898b0a5a2914292c9fb07e30f1c1e480f5a68a10da02dc19d0b4e342c2b085f10bbe17b42f38a630b3203d410f85250afa14443728a8113b21d443e7953507421a9c07c898b11ae238cb14852d11861ff447498df0a82016c31186e10e3a223c1f846e58a52087c0ce82d3128603cc4cf896d0f9e1a9c372962885b329f416c895a8a4b14945408833872a1f5c10f819d26b616fc0a788d9269e23bc37f8a268a4b14a429294348dcb1b94a6d4525872a267a07ac19d077a0f1c1e48a7b12762a543a88833073608741ca88a5118a20b443694ad038e07242a084b1007604b4832918901ea21f429248c590ee4fda419c751033a169c1e383c90afa277c1d086a701f226540b2852b043256344198a49118a150428488eb0f9a10d43288a9094c714dc0dc8a590b4122961e483cb079a466428391a28a1717c401680230bbe00a42f685e70036262c4c384430a1625b42be87d70b7e525446b87a71146230c25985070a7d142e22183a128ca1a9c07c88a51bce2314285853e94b306e401683c700360f34387892a947b1c943a14a3587960f349af8a2f140a508453b4a2f843a06740e34a278ea21f443c049c5938a2a040aa89b8944726442948a84943b17c42ef85ed0bce262c53b8a810ea25fca50bc09b08f600f4305865f251e567443e4a1387920f348a88507228127fe16a8a7c939b0f241e690490a0e41124dcc3c9079a3eec2838fb6935f1c94a9f46e5918616a4283850f0dc90b46168808c9353082c3e549378e4a0cfa224c1a906f5017622483c707920174b4845258c16582a02ec449081e017401185df0bce006c29245578022227c22a4525ab0e0232224c5570892036c292481d952a))))) (q (q (q (ReplayFast.packedGroup 6 0x27244999722939b0d741248245067e0cf43d889c583fa4b324dec96b138a26f41ae89c6937b008c4e4802100320b4c044894700f627144dc8249048a0b7c75d89bd1d321cec1388eb8938b008c4e4838b071a2684c9f89e29383088403d8188937326e418d830505a626f64a38249004200644b5808900f63a0a4dcc2d304920084122801913720c24865826f01123aba4dcc947004200644b5808900f63a1a4dac75f2e8124ce2b0857328ea2772011c249048e11244d08023088b05544b5425784923f0c83940238492091c224935906f607ec103820b06fa11144f189b5048a08143dc8345138e26841cb838313b615b4011825713b911161d1801924e90b8e878907305c309bc76b42579266092401382451fba3f847da8f951f521634a8c84f105c60b844e98fd51fa2111422380450c16095a4dac9a1072e0924015801912d6057c0aa89abb1e63e521c1c1b5070504e61ca8573043e04e4c1a8d211392276c0ca8382933f092412393589337279492d89a2932b1acc16345d58baa1d14392835e9323006cbf39320931b0f9c45188b7096e1eac84b44d789ae54ba4c5c6b92dbd262600d870f0f726074699497f84561a8432d497380361f84328933a878f14a41e3496d83b625a6052941292c333345e5856d1989256e39086389067010c096931f07ad0236025808c875f1f4469683ae903b5be4419881d08223b9a4aac7d72a75250e1c98bda92771684289492b8ae624ba476c01b0eca1da4c2448eb8b321e6a462c94b00fe27f2452c6251cdd20ce76e881d8832107c8e847159e9e46cc0df8fd68dcb087c10e821b15dd0e0e12482470ed60e0a370c21d0436253a361c5730f05197672983ac8cb71f54afb45f18c1a1a622f6ce072f01179e30383d68bbf08a498c45d58fc256222bec6a325ba5dfa292c625025a39ba288d4271229142e3f28d2e89af494c43d44d587360674ada44cd8e4a0d0a25ac7cf0b7912c6152951288ef1ee43cb43f19c4a46ac8cb847723910fa61119780879b1c54ab543cb82aa5e0a1e4c5990a010f1e0b2898c877b08a49c041cd915621b422184b527c104e61c7935c81eb039c0f2405dae7a236200dc05d1a16006a014c34b2d8d008e2b3821f0f9e5a3a00dc01b004600a453d93eb003664ea014c01b3276006c1e383cd27d6265427c80290a56144409c8a488053006ca7183c707960f3427c93df0dfe1c3c4ca8a85152a00a4a8b8751072621c4bf988ef103a1dfc52e86730945008e00d83c7079a16d427c86ff01ea008c0e6852932761c3ca71899f144604e428883551a61073607a802300360f341e384f90dfe64ec38794e3150229dc2b28a1d0a2204e611787e5078e0f2426640f58be2177c2f685e70a4e14b44c54023948a14a44bf401b9a1604e4011801b0a52149c4bf401b8046006c685865b0271008e07a801b039a0fc44fd83bd00460b4c28840238046037c68581390a52266c2b0822b26162364970801b004602cc1e583cd01b6135c67f89732842288c0ce850a839b0fc400d80f51522006c4ca801b1a1604e401180db09ae0864059856105a614443ea81cc877b29acca3898880531f5c3e88a94803716442c680230052006cbe980e885b30e54c6e41398272144416c83e9004600a400d859909610b661f483bd0272144401180b309aa043416c80df14f62a043e789b5043e15841e583cd14ae168433c94212816281226ac1390a220ef453d857d13b2008c059856112b6367c4ff43bd82720ef2258c2d301d10fa62c8802303b2076c09c851114f64d3c2f885df0bda0f1c2f383c90fca262c966852d0e7610d45224139804604e40ed83e90ac216149a786ff14390fa62ce813982722a0452c89b4827326d42f685e70bbe17c44c58223004602cc2b087d10399016e1ca9434805b3da428381370dce617c26a40238962008c2ce813880470f1c016805b00460fa423a83c930f262ea258c02d00b6008c1f4879108ea0fa4c5d80f5878e0f24c3c402d805a016c07a865a805b016c294852712fe016c01183e908ea03d42ef85ed005a1a64292802300b60fa42ef85ed08ea00b452c8698805b0f1c1e4843500b6008c36983e8804700b401183c70796129c36985d50962008a2eac02d004603d402d85d514921974ca98a6b07ce0f1c1e491ff23a119761e383cb1149175601688c5004500b601180f500b60f1c1e485d5005a12c421a865b949214ac4ca44b180b6149c2b083c7079210d42cc859b0b02294c4d584b1148d175607a805b0ac22a442cc859b0b022a644e08a890963149c29488330afa144437286e088a70a1c15641bb8faa1b22016c0f5005a114c4ef83a10c76008c02d83c707920f2c25384b12dc629ac07c85d5120a06ea2eac561132a17542cc858104322a54a568a84837719cc0dd86c30f9a166454a44b18ce60e8431d896101e2158436285990b3616044828a95137a2a1410d94ac88a703d4016802300b60f1c1e5857d094e19cc0dd863b132a16642ea8223310e2a520ddc6a10d4629acc9689de805b18ec011805b0ac20f1c1e5802d03765cd49d041bb8a52250a016c63b00b614a401180f50ac20f1c1e589fb094e19cc4c485d5043e1972011c0f500b600b40118029003606ea07ac0f500b50fa61e383c9079a114c32d83e9090223ac7b1445387920f34258845308f6) (ReplayFast.packedGroup 6 0x640449038933f092412290d1208e09c48a5459781e654ea287c02305921abc547850f14be008c4cf85ef0b2e009c23789d7146624bc2b88563137e5a1c54349e3804625fe164835e92b31abc011859712be25644bf894e8a1f008c164850e93bb411c18290a893b30f6c21a49d5a08e415c17e8f9c8a1f275435780230b2e2774287896314de2a3c51989bf01e61f5c4cf89d7141a1a5c1c398c301665042287c9dd13aa1abc0118597133e2764b1c8697318602cc4ef850f145627864dd83871411143eb1c85a50452278450d89a713f203cca43819b073a2034409947b114623740b08d41264654b41f2850f0ac22884a36852293c31f4c4f08387136203cc499896693c31f4c50180f3126625c24efc94f12960e1c4a249dd93aa1abc0118597048e039c4e882ad0ce61a5c4eb89dd145629a45048a9312be1a841c4980693bb27744ac894f12962594350822b071242da4eec021048a006411489d913ba022474f49dd93ba277c1c68a3893bf3c0c1c486a114e5277650189f913b71a8478149d98042091400c906921ce09bc0448ecc93af1abc0118597048a258c5378a8f1466283454b80f3071241a4873826f04da25524eac2cb0045274ebbd93b72779272e111835b0cb517b611387d50bd926f611397808d5f26f4123824500461ecc16381ff2c7e1aba4dec6cb0d5d267e124824706f60df410387bb3011266e2bd84728d5f008c35782cd05920b2c2cb82490bc217bc1228247137a19cc155869926b24fd44cd899f139625144df89a7044e1a847818347069e24dc4d149cb817a258c4a7894b0d420e1ca06499f92b202f44d8499b8492091c2f085ef0d324d6433985971336256453789b11436267c501499b848e17842f786990fba09144cd89c91396274c39d87970b921eecc9449d3848a273e78d8e631cc1272e2f085ef0b1e1a624e4c021003202224cdc5e10bde1a64124824726b219cc0108019011209241228ea50c7624dc4e4899b14660d3c4fa499b8d8a2414483881510f2266c4a789a701e6086c08b499b869e266a4e4c2451e6a3c7c1378e64933f0e1c4cf49bd859626f4c6149c7841a0b1a4ded3df2e51268611397fe933f089caa880eb216e1a6cc0449478712600a357c0230596255c0118245048e4f7cb94894714be1abc16381ff0b95251e4d6894714c2008c2cb8a550d42086c12382c9133e28545008387216e25ae33982ac928f1af4123876f317a0ab2499c35b3041165e08486b9301105ee350977e827306acc60411b84e23d5a011c11b1342008c4e5859713c60e5409c8021048a006416b817b31860c8e369893282f7165c4f180231396046c4d093f710ee2054416813905ae251c1ca832313ba08741cd80b32e5263744ed83831b6e27244ea819b0b5603cc0e281f9022205ec4b5459782720c8c4ee811b048e1a3c15682d7290a5ca2191c11b134204e401189cb048e1f5c19189e3133e1f6c34789c9055a02ccbc785610ace1e643af89da8647008c4e587d70236268410e8249048e0e542b9832313920e0c1be89db0e966374a2180b30ce6630a191c0231396046c4d0821d064602ccbc7411b8272165c4ee811b0ac251122cbc11b0ac204e41e389d30ade158c4f189db0fb61a3c3af8798878f039c34898c2823727444e481390046272c16b8947044e4aa44ee83230166008c4e582270fae16fc46e8813048a24bcbc8811a864704e401189cb318619cc34789e307121d4ca214139864604e44cf89c9078e26844e389bd0046272c1c289cf0b2e4df44ee49cf8492472c83683092269271e09c83c71342271c9fa89dc938f0c8c09c83c713425fd44e985610ac6276c222c75f11950f1e2228139133e272401189cb072208744f087d5137a0ec443b882d26be158409c83230046272c3cd869713a626e42b589dd13b61f743af879682730c8c4f080231396278c1e389a1072a277c43b886f10ea20b443188fb139e276c1c189c92a72095c09c89c713b9095e0a7830b04ad273e01189cb033a15b4135896a938f008c4e58395043a1f540cd935f038a15d42b680b313a6276cc618db70ce660b44ea43c7878e26f6011835513950f1e4f189e10046272c4e889c907124ef44ec89d113921d4c01189cb07121f54439887710e221d441188df11de23ec3c1856127be27742b2856f13b6274c0d580e72a96079491e894712d6053cc169663078e27544e792b913ad0c8e4f0870f13c61bfc01189cb049209141c9832313ba1f8c9ef89a113be21bc438886311de26f44ed83830af227242e4953905be07f4c8789c6937b15b451343238046272c4f183930dfe09240158245137a26844e889c90ea6277c43988711046215442d88ef265615842b2856f13b6274c073896b06ae0c8c4e39685126e1c944eb96cf078e053cb0c43238046272c4b5835702c60b7c19196d7065a053c4eb87132c3254024efc0231396545c4b549d18492091c22449bd8046272ca0289e2937315c4a1a49238d2e039cc614023924627344e389bd1372008c4e4824905be44e2491c9230e1e278a499c0892f41248e4e889cd138e26f44dc802313921d4c49989a1045e0b544f087cd13b21dfc491891d10aa218c16f832329da0dbc0a789db032a16140f049d9848e19cc33c82ad01ce274a4e8c9cd138e0d4c4b5493392d608644e689c70046)) (q (ReplayFast.packedGroup 6 0x1bfc15680b30326053c12b47858396030c0dc963904c220ac3c28877124e4fdc51589d125c22364a7d47858396030c0dc963904c220ac416878510c621bc48e93f713a3091c4fc8a2b0ea61f3ca948a490d851e1646f81cb018606e4b1c826110561e14a7d8a2a8f0b20b4124824727ee21c447789d1141215cca948d210166053c15686730f0a1bfc12bd8f304ae41024e8d3f710e223bca9c80230ea61f4412385450ae615d452d89d10efe19cc15680b301be29066f8895e93a306e401580190dfe0c2412b815f1f2920ae13081cb018620ac4e88023055e4f9416d49d19056072c0dc963913a21d4c2b081b90396008c2f08245048e27f42bd8a230ce6640c4cb90e520ce444c5198a25056609c451ac7cd14ad288e01182af048e565415649fdafa6290a4e8c561039606e4b1c8023048a27e4506821d0d464f3c43b886d256e281c2bd8a01317a19e4877907104e25dda415c1cb037258e441589f927ee21dc43689d113fa4adc503857b05ae1816122824713925ca43024a0b8da60ab24e8c7e70aea1b2c500482b8fce072c4d58a0b13a220ac2ba86cb142920ae41589fc93a3072c12380b3055a1a444e84a0b83960b5c37049fd848a43ac8368c6104de2724768482b833663c441388c327c2289441588130372008c122857b05ae253cb9480f102223cdc1378f2093571f9c9d98544933709141238605855a1b4cbd04545a7ee21c447787d10336091cb6d8a49291909860e580c3037258e45078261039628e42a294351525151613085450372181416b819b039628e42f085ef048e2a5c3ea93cf291a21dc059886d055a1a646db978d1515181601181cb055e0b6c4b2824513925e84302888d80f62672302c2471d963b4436982ad09325ca22a2c0270bde151454991a12366266c2374545839650d451c42618336072c51c821d0ac209844fb86051526159c2b88a8b14c222342a28a72911b115c8d04605849209142e281fd068a1ec42e14545804603e435383a1049209149628de7115a058443c8a23067909860cd81cb147208740118249048a091c128834f2186432c87283ad06d621cc43b886f10b621b4972952b273229fc53982610c0a2a2c2b38545152620fe26496ba8c0b07f41c1c4d931f509862b083831516115c530857104c10e0e2b0856704c3171454940c383960924123838306fa0dec41f874b0f5e06540fd81a9135628e44fb8a8b13860d3c10e80c304c218142a14261919a21e495797811526172c54b40c3804626ac41f89f704a2072c51c834f0492091c1bd81a9138606541b080c3055a02cc1c882608c0b15842b385c91525098610e8245048e0eb4861902321de21dc1308605105a499444681c881870d844d5883f13ee0924123837b0352270c220802304a2072c12282ab13fa430c8118f3704c24cbc06149fd93560924123837b0352270c0e583911471030e2f085ef007a030c34c8a6105ae02f44b249ab83960924123837b035226ac4fe8393134d27f61cb89aa93a317842f78a150d3202f416b894e8187008c1578245048e11d434882db021a5664061809b218926ae0e58023135609444e849ab8492091c1bd81a906fa1d2c41f838313ce27bc4d589a293a3091441f81cb06960d7c86c49ab843a15b4c6e8a492885265e10e944292c7110493441cb85a6072a49fc2df219520fe1248245048e0df41bd87b92ced072e0118249048a20fc52082d50396259454b82290fa6512ca96899d00f614a4c698a7f2d0a27da0e5c9c905aa20fc520893f12c6072c5438383141a09244cb807b06b20e347578a3505be27d20e5c229004603c42d28249048a26ac4cb807b06b2072c74d893704a227d20e5c99700460e84124802b00321cec1ae81cb13ea053c0af816329fe27440d18a0c935709241238a0b071a0e5c5068449137d24fe4e4883f148227f452a895d127e2914505493f8aca1d4401186a30f9e09240158247003218ec49f8a45044a3cbc4ab8a570ce60ab405980e7128a057c0ce81551356534252bd30f29f1295641f8a41139227f452a8a5714aa008c351893f044a3cbc2c0895694af091452294b694ab15842b9856f128a255c529c0e7149d27f601186a30f9e0914078822928964c8ca7d95350ac2263c0599319022e19cc40a9941120a27f24c7c02301e21a8c12382ad0ce61b1c48288152922263c4b38a4f845e51f2524c6731ac5291e1228247218609bc818483f8fd60b549b386cb14850a0e12892c1107e0a0a522c249048e0e341cb894b08922512521c5e10bde091c34c9729055929065498a410492091c1c68397141211244dd4a4192be00841228019148629040448e9c9483257c5218021003229040448e86948701ec4c94a418046008400c825104da09bc4f88089146b0d7475e4a23868e0eb250ed7cd2fa1284e139902694170914bd04a058492091449b49ff8e1e1d124fec63b0d91143e1ed84aa8047008c166850e93f71f84c1c49f38e260d124f6c7d12a9e4fb450483831505278e23e84891ee5143e01182cb0a1d25661228ea68a1f008412280190a1e0224a4e46af8d5e091486d82452f891abe122863b21b609d413d90248a1f1abc01182490042091400c83470a1e278cb4289d70c761cd41ae834512b20224106979530121a6c4f482270cb527a651589770a5228824ebc021048a) (q (ReplayFast.packedGroup 6 0x2924a2841578b52169c53a40c3832e064c0ab80c3039606640dc9639038a0b5c0118a230ce605ec4fc8a330d461f3412b856d262253e212bc10d08ea289412b8a2b0ae6087c6399409281655fc01d8d53113d095e11a857b0b8905ee511867308ea05ecbe993f710e223bc4378863043a1f441e180230476282454789ed0ea654e4a2386a32eee15b43bf86df0cbe55fc31f863d28b505ee9fb887511f621c447787d108ea091c36185730ea21d4c5068a0702f6245c2c09116838b072c0618199037258e40cb8193004628e416b8a23152e19cca074199832e064c0ab84410396008c06f81991472270c16b8595152e2a4c115859b133a4eaca578a508333030c0e5819907260daa0ccc193032e037c0ab84410186072c16b8a230ce6071415c8595033227e45038a090ea208ac4b7944283330ae416b8a230ce617842f482570c76561ca57856105221f44baf81988523008c5198a250d4628d212bc2d70042091400c97a1011e095c130d787145608944bb42578ea60ae4511867304ae28ac90a8a2484af288c33994430ac252ba0e2c1cb05ae288c3398023134e26fc4cb86a3137608ac85b41978326030c0e58023055e091c16d83c70d2258e415680b3032e269c4e189450fa203c411383b310ee20544c341978046065c4b280f10186072c51c86e1055e0b6c0c983c7048e1a4415680b32c720714088881310ea4ebc4ce41c5832e22344b241978396030c01182af05b6064c1e39639032e253c0e28023129e03c44fc819b0dc20abc12382db0d220ab40598111101e4b8447798f113a21584a5941c580f625da0cbc1cb0dc2030c01182af05b6064c1e382470d220ab4059963908ea055c9fb98dd10ee20540cb894b01e20444523865f013a55fc92f8290832f4fdc437886310ee205441698dd03961b841e18023047615140cd89ab2a72511c2b981c5013a55fc4af812b113203c4088807900ea1fca0c9c0c30326072c01182af0e9e0b6c3c18197147228942b482572c72181212bc023055e0b6c12392a914561f3c130419781861d3c01182af03960b6c3c296392552095c0cb478581861d3c01182af03960b6c3c1893502ad1e0e0e5802314c2280450a882b12ae1f444a3941510ee02cc40a899b00e621ea3a7c1570186072c3a78a1505ae1e123a7c15701860b5c0e585e10bde091c34c82ad2c7a1e0a0c9c1570186072c2f085ef048e1d3c51c8a1503260b5c51986990cf20ab409089588327072c50a8a3900460abc12382db126a58e4b158a2b0f9e064c130c26104a60ab249ac24521ce41a4138826f236a3b343699577236e11e48c6474f82ae030c3a787858396008c15782db048e17842f78699055a036cb1c89fd0f06072cb1c8a611402296c4d685730a891e0e12291b721ce41a4240826f1e9e0484766474f81860b5c123874f055a5ca4b1581968e9f0b5c12bc6d313ad046e08d8f20832f091c16b82ad01665ca43a78a9304ae24d40cb474f8166008c3e8874f032e24d42b7941512ad065e3c2943482af030c0e58023055e055c0cb878313e6269a3c1c783039658e42ca8023055e27223c1c7830396008c15789c313e716544e4d2a905b516562f085ef048e036c16b85948f071e0c4cbc5e10bde091c16b899701b6165615685950d31265e16b93e713f91e0e3e881cb00460abc16d89c90f0625140788227300621dc4cd88150166261e088807b12cd1e0e00d89c90be617842f782450bd20f1cb15981721ca419c1378eca832f030c3c1819692df283c2b28a06926b1f5c0e5963900460b5c1e3882b0ade25940788933133920ae530838914011e163eb822b004602cc3c283892932252a3c2c023293225923c1c783070a0e4c5074783839628e41b5c38d13f10ae60d585893131098601182af048a253c16d80f104521b4c2df976f2701065e0ab80c30396065c51c89a713f228ac130819380460abc2b085650ade289450a81ab078e064a130c1cb14721f3c3a98023055e09141238253055a19ccaa7892710da500451281ab0b0a43ac836989904e20b6c36991c684a7008c05980db2da6253a0cbc1570186065c50789c3152650d49e0887511f621bc3eb8023048e158413080b3055a094c33982d72ab22a5a130c7d70b4a008c1d08249048a091c12b923d1e6e3cf479f825105660dac4fb89f311d1095e3eb802301b650544b2419782ae030c3e8819910ee21c440a88ef032e095c059826101ce036c15c874f804629045044323848a52a215cc023005600840138019045615bc4ab80f1022201ec4c342618166008c4d289bb0ade26b406f8df11289095e0ab87d1033221c4477819710ea23ec0118247055a19cc12b89bb0ade26b43489559137d095e3e8819910e223bc0cb85610492091491e82533132643c0d58023048a095c12890e684af27c42b289ee84ab0d6c1a7896e84a7091c15681cb00460abc010824500320c8c16d419987664f04bc241978fa2055c0618023048e065c3c18673055a02cca1a8a091376036c52041978ea650d45044193aa960b6a0abc0c30396008c11d81b92c720984415878503e6066c0cc819713f224d450493f70ae621cc43b886f10e2215441692e511de064c3d3874f0e9a0aec15c825104aa094c14889e5108e211450287f911ce0d1c125870302ae0c920c9c7d10492091c4cb87810ce6) (ReplayFast.packedGroup 6 0xeb21b5c36b14b50eb6113802301e2030c1d082470d1e0ab4059836b28f60924122968514f205944c9436b82f64fd4061436385660cac1c2894e865705a416a8249048e030c9ac894b02d20ca64fc80c302f6092412393590652204c43a832b255e0a42195c249048a0d1c1a7893713c90ca612380c300461a3c15680b328a10ace16a8168856301ec0884291a7ea28220b4c19902d20a2e0118249048e030c9ac894b01e228344e689e52582214440a949112e105a6061817b033264fc0b4828b312227d2145c023049200841228019051505a60cc80c302f664fc01182490042091400c8169139a2524145c2df04a2407c18d90d70e76435413e80891d3105a6011817b055e030c0cc822f0fbe1d740bd80c30fbe08bcc6a81690046624412bc9ef13d61ffc0f5d3f513e105a600d802301e217cc2f485e10bde605c061817b327e0d1c16f81eb05be008c1d082490476091412382512582363c860901f219e2134428828b05120d9c126824b0786216c0fc832b02d2059c38c8717264d07ae01180f1018605ecc9f834703d6094496097510651072e3e985de832f1a5c156417b80460abc0bd81cb032e0b6a0e5c1cb02f7030c9d6817a8397030c0bd87dd048e1a3c15685932e51066601182af05b5065e06185c702f7092412380c326b205ec12b8199032e05ec124824701864d64506838b137d06660cc82d302f6092412380c326b2008c0e582ad016618146cf894b071625120e5c7d300461a8c1588199075605ec06186730d2e42ec0e58369135a070c98c41cb8562066416980230d4619cc85d856105561f4c2b88563131e25120ccc19902f6269c124824701864d641b54197839605ec0cb8249048e030c9ac802305aa1a3c16b82ad13be02cc15989e1052226941b18251069e2384439886f10b64b9419587ab12290a46113802301e20e1c14888e08567091c06182d502f609249ac83ac839705ec124824701864d640cc82b303960b541d6c9a706d70e2c4fc42b382f6092412380c326b2095e504838b1375072e0cc817b0492091c06193590396095c1c58a0c84af06640e5817b032e092412380c326b2008c35182b313f20d8c12b85952bfa18ec4cf42b382f6092412380c326b227342a289e48397269c4e689a28333091c061817b04924d640cc8385134906661c8817b8492091c061935902f6072c15989e513460dac4f387d703321f6c34782ad01665e3c2b085670f321d7c4f7419993ce030c4dc819913d50dae124824701864d644f289a303360ac401182d305aa25244fa87d3289616fcc7c891f0ac227bc4da89ea86d32854169895685670914873825100450ac61158229043e269c1698944839705ec4f880230492091c06193591412072612281c584a224fa0bdc2470186008c4e681c5145626ec10e817b12be0b5c54786a30faa072405982ad0ce65ddc31d87252fd107260e48a5b0492091c061935914125e3c2b0856b088a2a0a0bdc1c5139a28ac4dd81c914b6092412380c326b228240cb8023048a043405e97291e6e0ab4159868f151e05ec92d41c984920914b428a790b52087412380c326b228240cd80230d2e0ab405980df12be03c40e4887703960eb20e4c0c300460e841248245105a07e40e4816106d507164e68249048e030c9ac81c5032a0da41588697055a02cc06f93c110ee205436f89a5128a068ca4389b727b226c236fc1950492091c0619359033606744a58a07290e4f6450142b18492091c0619359056228040cd89ac8563092412380c326b20da43eb81f305620434b949411286a0ab405e84890d1e1b7a1b4c9f90336269a158c1e9032e008c12482450562066c1b489a7128a410486582d7056626fc13682710cb50ac6124824701864d644d289b913f107161228023032e071415890e68dc323dc3f946df84561b7c0114595934e15c450a41c58b4a273412482450186008c1d082af048e071416d868f055a02ccb9486050b2a1b8410f87fd02c20d142cc946c8dc309241229685134e26cc9a6852912cd1656413886f1a021652302c0c30ac21c3c3cd41c58b4a273412482450186008c1d082d70c0a19cc34b81c504564f0443b81f902c2643a36fc9bf0d4642da0e2c023134e28cc50a821f038918162d289cd0186008c1d08249048a091c15680b302425e8449b872504c21cec1a2879b02c215843fe882710de07242cad3c1134d0dae1a2856128d9065e0cb82d306d515161c589a286d700841228247003240dc863826f01123ab20cbc023055e09141238197134e28ac10f836b05b6095c5198a150d4615c4afe90bb0c7619cc80e82ad02423ab21b5c0c30046091c00c87db05ae1a3c4a782ad01665e9450d86ad30725ff4508807f1d59065e0cb8385048e40c4124910f048a430c13682712222446439d83092235095e0cc80c2838b1a8cc7a41978492091c06193591412092412380c326b226940cb89f900460abc16d8249048e030c9ac8023129603c44d2821f0fb61a3c15680b32f4a280c35681c5056a09444f28257052321dc40a811100f625c212bc249048a4abc0e5c347126d0716011894b01e2214440a8111307223120cbc249048e030c9ac89f900460b5c50681971402066634b8a22832f1a8c10f8571261657f449788d704ea52920c9c56d29f905ee43a88fb10ee205401182472efe)))) (q (q (ReplayFast.packedGroup 6 0x16bc2d992ed1c7a122469e49f78ade24ba4fac7cf286127ceb888bb48333510458c83891635038e0d5819907c2038a4f8c7e5138a62d24f7c6d530d527b6827831f2e0d27ae00a92f893d3011ca5c49e7aca2539a4f2c3db19991c9e39381710a3d270e43a88fb0f9a1a8c4e186c893c315bca1a49df8e461d0a4ebc7510ada0eba0c9c19d0325274ec1487af2c4927463e986c8939b1f8ca6949c983fe49da4e1c6a3045203c443b886f102a4b94a2449ab8b1206ac4d549bf8c9e192c2fb49b7817a4b2a4dac4df09f126ce2b7930a936324e40ef49ab845a4dfa4d4cdc508e219ac3cc49a785ea0bfa2eac6510ba9219643289a590b65c4a4d1c22f0fbe63524cfcdef2b3d2676083802e9337038406886ae932f594426198449327067410f9494931f08a49c147278a3a539c39382f2912322441f749878bd218b43158071005d07362b486a1039925de3e6867929f125c63e087b30e8125be2bc85c903fa54024b3c56f1e5d259631682450b29257e317980a81c7166c0d5819908ae038c252401b8036645a4aec01b3239256600d973e92af006cc5c4955803662724a7c01b30c5252e00d988e8ec7006c3b14469803611a24a4c01b30e1251e00d9882928b006cc59493f803660da49cc01b28fd24d600d981c9247006cc1849138036508a470c01b2839231600d9720911b006cb54482b803637f2413c01b29811ffe00d95b08fe7006ca9e41a5803606923eec01b1ef11f6e00d94bc8f47006ca0d479d80363dea3c2c01b26ad1e0e00d879c8e9f006c489471980364c2238bc01b25111b8600d92da8dbf006c92746af80364942017c01b005d17de00d85f68d4f15a435086790f9a1d440e689270ef918162cd94f28be70e34a7645df8e4a426a2e3c4972bc1165600d927b0cda62722c9c7d106b654ea2c5c7b12791161e35689fa8afb09c491645458b364f1a1e3c03f07a50eb610489a886d70924122990e839317740e441bb8d4606ea1b4c0ff32410d9e3f2923686cb08949d543638ebe3d7a195c2273095059e0b3981e865303cc9f743238fc61b2a148c7d72e850a2e11598b08513124cc5242618e3e605212bc7d72fb9094e35890828477006c157802326c907aeb11850283931794b6841c5843e5a0a0ccc581248d065e864987282f70e5cb2c4169873e540a0abc3852ea505260839726825f431c1378eac8187006c0978199018605ec0cb836b0be617a42f085ef0fb61a3c964981702ae24d40e2412f818606643ed817b0d1e4b2412382ad01660b5416b8157039204bc2b18149286a253a0a4c563048e0664061868f055a0b540a4815702f6008c124824501e208a4a1a81692d0a094c12889e6825f05240ab8197018606643ed817b0d1e4b2416b82d5048e0ab405981c90eb2068c2d286bd0ede008c1d0823b12ae285449c80f104524f0443b886f102a07e44318111255a0dc403c8075064604bc14486e10cfd07260118a2512ba1f5ca0a41c582ae46820ccc157048a439c0ab906902f6066406d8247055a19cc0e481c502ae09b413881eb0046279c4fa86a313a507ae0bd80c30492091439283450b3a48f20e2c2d3033307ac0a48157004609241228199038a27d20ccc9cd033107ae0bd81993122030c0bd81990046065c0f5822f0fbe63540a48257039305240ab8023049207220f5c1490332055c0118249048a27340e28948832f05ec49180c28293092412380c326b205244a5819705aa0ca20cbc2470492030c9ac81eb0166008c0a4894b01e2055c5069551032d07ae124824701864d640a4894b02ae008c15686730d1e28343519807032f0a2c4fc414982f6091c061814901ba065a0a4c249048e030c9ac817b0522008c124824701864d6416b8a0d05a627e43518a0102f608b40ab85ef045650d485b85610ce6036c23a81e503c648eca51814882af07ac0bd815701b6030c12382ad0d2e0434124935914020e141b441eb82f6030c9fa815704c25a1c0f580db048e0ab433982d705a608b412493590bc20cac1b292ff2dc60accbef869b0d5e0d1c1b18a0d070a28ca1b1cf0314560d8c5124365804629bc5348a670d460d8e2b190ba8657092412380c326b2008c35380f906560d8c515857d15050d8e0bd8023049209143e990bb109615842b1923d144a27bc781834706790cae0118a0d151e161c54342b381fe49a2130c01b0186091c0bd80db055a1a5c2f985e10bde17a491d981704ab162cc4c41eb82f6055c06182d327ea09820b4c1a302d2288451585a500460e844bb89e902ca4cd20b4c0c30fb64d9c0bd415786c60acc06181690fb605ec011824702ae07ac4f382510d1e0f1c15692c9142a289412993f51455094e059802301e208a42b1811704a620343d192e5122907ae12482452d0a055c1598a210b5207ac011836301e20cac0bd80c30742008400c89770112088403d816504aa1ff440f819127ea27a212ac249048e0d9c1b28eaa83d725dc1a38249048a0d4c49b89e682af09241228157068e24dc12a415786c6008c0788157255e21dc40a945112aa02cc0398169048a091c505903882af0d8c01180c302d2091c0ab81eb04a21a3c15680b328a2089c406881325ca21d448a87a3076907ae0bd81eb0185055e0b4832b06c605ec06193f501861f6c0bd868f2592055c0d18a8282af0924122968502ae) (q (ReplayFast.packedGroup 6 0xf441e985d124b1242e44787f712fa16b61368d808b47020c6ef43e7abca490c27c434d8c5610321a4c5070c12563cab142038106377c04187c30422080c1a187b5069227ec2d1834d07ce1d0a1a6c90b04060d244fd834d01061f0caa185ad0b5e27e65b48b6b0aca2dba2d1c9fb01061f0c10882030686242c3da8d770e86490c2d1434d81061f0c10883430f6a1d0c27b924313f216b42d8834d189214a462349fb9afe0c4c6ad4349869235841898d828693080c04187c304220d0c3da8d8306921d0a1f3c41109ee490c1f38d748693490c1a449f993f235dc2088d7493f30f9c2d1c2fb1b810f9e20882fb1b7d0d2617d8dcc85a30d641aa8b52840718b44fc86531216080c16883e71c1d0b460418561042216c43e185af00c64d049ff834105a25794025804909f5080e3e180832a86168c101818d041650b46da834893f3183c4fc49e59b060c346f64349810663dc6ef40838692093c6c9834913ca020a382c04902bd020e1a4818d0b6216cc9a4808307b610dc2b0818d01060f6c1a496b313f617949a982cb27fd020e1a487b50f862794041873e87cf347420c8e2e81070d244f280831b9e35fc1f38705140d0f9e1f387058b6616bc1a48331010649142f5862d2b720074239870514350f9e0418a1b09da0d244f2862d13f2194c5008d7f0b5a16c42d78a0b141e0f9c20c8507197a159465f4a1b869227946bf856109f2580450acd851ba60c046f94a079a560c2468649f98ac2177430889fa8107020c71c85610e7627e427e4a01831a15843de87b52d69020e1a4824f0f6a1f0c31d80830e7d27f6316865293e7333415d8b6e93cb093c39d97e0926358242394349869235fa485c5b10b6610121a4c349121638e21a4c3490c76020c1388e38921b36541378d1292171cec1a4479387b610da304c5072539168e2d685af12c233e42b38565179d0d261a4879304221f0c16985a3068a0d7a2d1c5612c1d0d261a495eb0c1a24343c9890b0b4618241f2856113f610dc2f286528b4706342b085af0b6601242d18088921b0d2436995ea92174bd43c9c609069206342b085b10b5e124c3c996ff13f91e662d785b113fa57945008d5c8f2706341ed870589da38bc7148e1b0a0e14e45034609abd61824c558e0e8c1318246bb8e170ac213e4b0083091b8118261a495eb031a15842d785b30c564c1c2d1c01d055663021a4d5eb031a15843c983491c2e62ac4f243498f260d242d195eb031a11d4304879913e662ac6aa8e1509da1dd470886dd0e0a242c4868889115e23dc4988e0b0a722846c27800d314d24c6b0395e91b5a24c469c49f3831a15846fa89e5944628523ccc349079e1e4c2d195eb0ac20c2427c818d0ac258046e08d4b142a36bc51084ac8f270d243c989e50782158427c89fb0992580436d87990c4a0c246c847998c12063423a87992cda0c246df47998c1208f443e883b06121e6432b865913e6581c6d449e586921e4c1e0823d031a11d42b08da71cbe382431292fb2cda21f44fd86db1076195c32c8cfc8f2738f43da87bd0ac21e4c4f28e40940f16b42d885af197a33ac2968b7e93cb1dd471783e7831a0f6c2d685b107ce1d6667782bb17050f9e0c683db0b5a0f9c4f2852916dd0f9e2d685b30a4e0f9c67343498b461ed43de85610f2657ac2d885af1b1a35a46c58d470c021d6411f8775140e0d246bc8a1b078620dc4428a151aee28946ba84ed1b0228446c1850719d928960c6847507a210446c14a15831a158450a43499b1a362c3ba87590c0215840c68475069235dcc558a23895a27ec510c5eb2bdd0d26503823f07820d2250dc18d0ac218946bb8a15b156128a503c6570cb235e4b038d6a8b47053c2d189f9ac0227f22d1c14f0b4527ce2d885af1b86579470e47998b6216bc6e895e51c991d6636d86dd1b5e36022d1c56109f912c65628abf0aca2b021b3c9f3179d0d263129290857714a42968cc283f3372c2838dc0831b15840c687bd119506360fc89f90ac216b4101820b0b5e2814aff81e1029e2824294822502ca0aec0c6882311b659d466e82d50522283215dc5af13f207e45028a090f6a0d1c1ab8d2f141907e64fc85610f7a16b4101820b03f231b415d8a070962078a15dc7bd0f6a082c99982a70f3107e62d689f9057607e458242bb8b5a16bc66d87590b6633442d88cd504221f0c16b82cb05a633846108c890d4203e41c287d506aa0d249de8c4f10de4b9443182bb29e24ab20fcc5ad13f216cc66880f303f2308416482cd191233843ea893316ed07e61b081f90b5a27e42d78cdb0b66334410887c31c5214e470d97e308d611b412785eb004a0bd450a8dc883f316b44fc87bd2c02286c63681f91912372416f8367189d07e6b0089f90b5a286c63685610f7a07e44658ce283f30e6c2d685af19b6068c2d98cd10b6233542d18b7702ca088ca8b887703f256340798c2105962c1250dc7bd04160dfa50ac3452e3528466bc85391b01283e72883091b95282e5058e58941b321c2b28c8c94170c246e64a0996ce2dd2503c9f90b5a16bc5028ce319b615b45eb4a0594062f6c2b28bd49407159c2b98cde9403394418f8d8093fb27f46b38d470612352a4feccd31ba60c1c6c649fbb152140a4fcc9fb13f2386c23f89fc93f727ec4fcd5e313f127f61558d3c93f738f423e8e1a93f3) (ReplayFast.packedGroup 6 0x1f0c0928657004227ec1d383a304861edc3e2855386be1d0a121c6570f86049401089fb074e007c101c73b0e12080a010c6570866018c00f804b00421cec398870920a2080e17982f880431f0c09081250cae0434030805f2aee11d421986110096008427685530ca6179431484930486082442981b9140a366c4ee820306364872101c20306363e12101c0c5100a0c6c915914d241e04dc10142438f860494090865700be18a4abb84930c2210cc2a986530bca018401084ed041201540258853140a366c83491af1e9e46848d99131007a090a314c6110866154c32985e30f86008432b8121003a55dc254847303560a7a2aac555151d154e16b87c288bb14ac67740218f86048430884331522195c030801f00425914abb85530c52194c3d6871f12461b4c25484fd08ba138a548c6d12d85154e104865700c6018400f96450866184402585530f5e1b5c32987ad12fa179427e905109c606d417b82fe8aa71f0c0928552951f19ac23945538412195c030805f2c8a1eb42a984fc8f8710cc04845538f86154c1d64a8d8ef619fa340c6590d01284685390a30ef641a2476c1c31751239e3b1855c86f30de415146dd874a23b43e54657809610cc047460183ce593a2ebc6010cae0f0c29c86dd11ce175c44c87f71421229609683c30cae42a47949025013600ec36e8601114914961e190a91e52429c84f90250dba180404d803b0cae1492067c7f3005e138c067894708be02c2545cfa1063e0c1c8ab42fb95120c4c17d8fb895133f241839126950f428c0df8f28950b117c2ac4a83a00a42841839146950315cc2b28bc894ff06b40174a7d8c2210ccc40804b14e929ee056847094f35efcb484a77844a0204a8f4a75b0e65ff2539c4d92d9919261fd864894df182cb364a6b84760b1a534c06b00ce0852533c20725d648ec35884c494cb052c37d95b694c7181c9b84a618092214a52fc6af02ba586252ec7252cfd296e10e83571cfd296607986a12729295e117936c8e9f1d3c2f84a55842a24e44294a518e461d1a397c72f02ee426cc8c802f0fe606c410a4a4981e608a440988fb28c62742041c083297127a604189e892cb020c4b2495f8106257a4f7c08313dd165604185949323020c4c84a4781066102522c083202d290e04196949483020cc914a39810659aa51ac08331d528ce041989a9457020cb334a258106462a379c0830de51bae04186ea9447020cc064a2181065f2a50dc0833099285604194b0941f020cb184a0b81064c8237ac0830de9281e041926a940b020ca8a4145810605123edc0830fb5280604194ba93f7020c99449e581064cfa3c1c0830f0525f604193048e33020c38c490d810649ea485c0832555214e04192749087020c93647cb81061f2a10ac08304291f0e04186f320fd1ef649187428f6b011cae747a98106073c93a479997d22812304d3ff068916ce2fe83d68b630f3c21a45af80c64fe22d1c5e50bba194a108c19d323d082e15e82ac83f331e42948b52831b2b9455b8afe8107020c0c697e11c7209c46bf418d81061cec0fc40838b6236346f98211063239646b3818d1ba6168c0fc80831c6616cc2798e09008a082c69596451c2e1044a91887d0fde18243da8da6841716c46c68df304220c646b3818d1ba607e43de820b04de16bc6d34211863206346e98d67010638cc42982111a8916c62d88ded0b621e640c68dbd1ae60c7c6a885a303f2020c71985b30f520124b228f671bca076c2798d351bc200f4208952310fa1fbc3048d950f6b018caeb47a98b6235cc0c68dbd03f21ea4198890c8f5316c46b9831f1aa206346de813f03f20bcc1af85e5059209944864799831a36f46b9831f1aa204fc0418e3310a634d40ed96ae8b630c6c6bf45af86624cdc6ec94e88b5b40d43bb92608b47168c6c08e51063637aa2d1c0831c66132427384e90f310f9e42183d683f307e46ef418d831a0c1418183011b1a020c7118e32831b0b74b0e818c869310641a4418d85ba063214fc01329ad06360c68a151ae506360c68d5083f30d1c0fc818d0f860d1c3da8742842301340ed8f66831b020c27a8e328107063404187a8840722244578d9c83f307e41018d4d061a3542101c313063237520fccd711a8e0c3c6b9418d8106063410885b10f8616cc10183db0b4607e414f85ad269259141a183e70b5e09e417d8d0c8b5f36cc1398d0887cf15842d885af07cd16b60fc85a32c4e35da14fc1f90b46063410183db0ac216c42d7851309f6007cb00829f1aaa0bf46e0429f8b6216cc1a641f9853e07e4b0085a30b5a352c1878dbc8b5b0a7c2d182fd05f6351a14fc1f90f86020c3da84ef0e8507e62d189e5040615840c683db09f613e42d181f9010616b410887c312160d046d5813f07ca10dc31682450f7a082c0318049005e4b5c14f83809217080c2b0818d07b613ec27c85a303f216b4207847524864e5c4858d811aea35b4684897d00721fdcb06490b92160bec6e5490b921609e468b490b831a11d4b1d887d115e25f413c8d0c8b5b06341ed840f010611d410887c3068636846b48d97248658ec5b28d9083f306341ed840f03f2242c30485ac921709b46c141f98ac213e427d818d08ea1fbc43e81f91c0658ec6c141f98fde21f444787f701061f0c108824f0686490c1f2818d08ea242c0fc8dbf1b96))) (q (ReplayFast.packedGroup 6 0x12644b64dbd8df236f2755c43131113a860b8970493cb093c4f24e9d8c6a1f2a2abc3c30aad1c762b6871c9d3700e4a6344d58b4e135274cc665283125ee32c897a801f17ec00746c38f9e1b0a743cfbd29cd39ee32193a49443198451048278186209a738c4c32ca107660ec81d313d1238634580c311c21e1431c4cd388ea334a737d2ef244539aec82918085db06b41764d0fa22245bc32c8d0e8ce3030c33841139766044a18bc3172a99399625384731cc716042564d839b064282717d29f1c5d3986b238dae9c7b38f4720c3931c81397e1aa835916b939661aa835916c139466468573176d122e24597630b7d393e9048f7f08f64782726cb5302aa2ed2720c397177938f65f683911951244eb5589129c731bcc29042ed81860bb41c04e33828e0852717cb55069e2d0a714d173082245d21d8d2e70761356e6ad8b60975f2ebc1c8838b18c52ebe5de8385175d388e175837c831f33345b58c7d031e2f2a70ec7d1287e243a70dcb5d0a56326a70bcb250a562f8a5fdc52b19a90bb614e82ed06fd055e0ab8bfa9c2b1abc2904e11870e31aa6e0cdc109ea5902338c7850ce1383e1128b549bfb15bc6fe4e0b9c1639ac23c8e709c17121c23d8eee9c1302ac1514e0789f605142894e038ade15c45e04dfd8f9e4e1cb49405d8f9e01742df4df5a59e3b82657ccaf0a4e14b45b94caf995e2d8a6f9c9232fd137c6873906904de3b326f7c9231a9a1e1c3e54ded815a11b269cc1ab1a7137ae12890dc9bcf0fdc4a545f586b65172225cec5089617d26f2c06312b534e610483ad035234e26f1cde304f209cc8114de39d0e09b474e4de1a36e3d3c243918c9bbf377c6f0906f04f23b4a6f0c27b04fe3a1a6efd16d20a609f475e4dc39b86414c811827520dd370e6e1827b04da43b2397c3a70e5d063e3e8818e9a0b1b6435486ab12a9137668884dd04e609b46824dd984f23a22687c6032f8e19f226ecd111a1e09bc6b7446189ba5a5c01784610bed375682d918704fa3b026e9c27904da3a826e8c24f04ca279668889e49b9b572c38689729b9758640ae8dbe93cf279cb424dc98f5e1eec36c4d358db22a063558d3485d70bac1af496192c22a045e7856719913716c1484eb31f5370e86c827122d9370606181e303ca012449c4dbf840a02c436f40c1807e03041e34dbd86ee051c17b4db3870206b4549837c9b5f0e9c36f802f042a051c1a24dad928e29ea6adc3531889037606e822d04265dcc9f48127142a356a630c9fb18c136a612893989b4f15ac2b38cb28c8b17f43224da180863c2247ac04b11e913760b884dc9b3f4e2c7944d9d8c2a55d26cbc9230db936561d282148f2b030c00d87949b271c3cc0d4d918f6257226c7c843028a13fa6c6c5e30819046e08d8f368c8b530c3224d8b892a58ba6c2d0f308f243e233dc6030eea19ea657c529195d360e83a90789b03030c0174d7f874e17dc67d86f52d7135e68538f29090242426bbc0ab005d35d6858827f1d1d35ce6598cb7178615cc659943518e935c60cc8b289adb01c449c4c6d96de2d4c58e82d916d10c5e6368317062a40326b5c6630ed935a6c2e95cc9acf239c59146718ce217da26ec4dd0a3d358e26f85a08ecb1da43b289be9ac31bac37984fe9abb24342814d5b81f606926aac7c10f661d0a684c62b3085242e1d287cb121634223e2c7c5041e148a6a9d2231dee107c8f24d519d7e107c8b94d4d92461cfa6a5c5732e8d351e0a284e29a8b050c5494d3d8ed642e269cca430ed934d635489552d89339e00e8ce69a63116c9344a5d8fca2972696ca6904c534ae11681de9a4333ec3e54d1d86be47d268bd70d005d344e3ec8a1a9a1b2794134472783ce1c9a0a6c14d005d34066808ca89a17198c684c7650bed2a2e7d08a8b2d3a42d2680cb610a52327a67fc225154533f64af840899f71cb439485f699f30abc01186b70d6633be4aa968099db19ac3e54ceb8e661ce43e54ce7804a05e2670c6f5248907e60fc8c7c99bf3af48af841f22d13376357961a99b73b3466d91b48e83248c3a04cdb8836466a669d2712419334675e977922d132fe3ec8794997b09a449c86df042931e63dc87af0e8131ce0ec81d3042931b618b8f9c98c305e410a42ed85da17da54bca972371311e8cd8ecd082a46325f2c9230e312dfeb5e87fe96cf576c3a2861312451e9609f802e8a2f048c08e82148a2b236c46b88b91186145428b87a503e215025b2c05f2cf92c66103820d02992b0607b82f102de133255fc9470ab52a6614e8670862f0c4c18b90a88ef31dec3bc9230914b3f243acc4f72305195e39196a48c5325543de45258a4a14ac2938b25171a0e545ae45258a4a18a41ca87588c532d646028c9d06ca326a292cb2117c62e6c1b28be4892342849128309228d008632b8063003e0074abb802109e263b427284f3093e16042cd84910c5206dcb228ab715323fd44528524956f0dcc1564a99a1222a64801831923592a6618d831f1fa9149655b8a990a4a3e7418d8fd8956f404485683192379149618f852495333fe418f9092914b2a64452965f20192a66b9288a4952f0c7c7eb46298c52195c21989fb024a024254ad225200a0c7c8504a938dea0bca452d0a71f3a229484447c3847a08fc8124629804213c43db8553874e1f141d1855284871edc3e287428043) (q (ReplayFast.packedGroup 6 0xb6a0a2c4670e66019408f8125010e0d7c14d817725020dac0a2802f30da36b214dc06508ce0484092864905351cbe3b68cea8c93021c4a284f5104d0a6e1659651023e04941af97d3010e0484233825b086223d403280c3055a3fd4057829b094e483438797bb1f2a5eca322caa7160a14a458144678862119c0328089008e096cae582db26a223d415682950d9d119e1659651024a0d7c0328087023e0484218825b11ea030c1568ff51aee0254057920d2c9e04342078a610372191212dc8f500ca030c12d811f024a021c1af872508ce0b2cb28872f1fea36b4092811f0242019415386489b5b00947ea82148c930b5c39c8725018608146df8dc110a619224f7cd170c5e37ba324cfd3092e117c703446788620d7c3928d332d02096c0438125023e0b5c06188f500ca0b2cb28872f1fea192423a8f651af60acc2338dad042a0ccc44dd717107b27743dfc31b06024532324c35f0e4a10c439f825b010e019409280c3023e0b2cb288ff5225a23d432486cf89fe4a84b27464984b6021c1af8065024a030c08f82cb2ca23fd404a8121021a10c447a840f14c229540dc83330c8b186c92080c12329186e30d831b06023d04060913e8c37186c0609085060a410a30dcf31060a3c72193c6871e690a3611293752615096e218806526a20a9c32282db0c920c8c47a843113d63b5c03293510112011c153864505b6192434b8475055e0d7c1938031018619cc20783470d9e1bfc39c8d450c360fec31b86b707ee257c163874b0f7e53bc07b92832dd20d84c60856104b638f402e892f1a025eea12dd19507a621f4932883d1136096c00489ef051a09c481849ef9eae3e3c88c489b9e6e3e3c86146cf8d9e17941fd81ea8d9f1a2434a80c32aae35ec74c84c28c930d7c32487250e723f4a324c7252d023c0c6998f652c9e0cc4163820725e60e04b97464586be1c9415380650112011c018935113d6030c339843111ea103c35e87e10d9e1a4434786850d160b342ea89ef0dd617dcb28861b0c920fdc0858f331bfe52cc9ef857926360d843228d9f11363b068c683191fc919163228943928632341cb8bb692870e444a14dff8e961bfc35e835f1dae0d1c760833301ee4a0c1b083770a2608542b082171bfe442444dc89b1e7537fe35e900f2f6a37fc646805d191137fe6ff839319c5403e322900f19c60e4c644500f925e4b4a760c345040a07f41bd81dd201e3b04884500fa0225974ad6900ea0233e54806900f91364652806cecb20dd19168ca864520de3d5c88c8a1723513e2e22f84571f153f7e6c78fdea00f1e343c38d20a00b1ae4b875003ab7e130a6bbc333028635dc10a4fff890a5eb27fdc3f708b217da66ec20519b93fe626098730d6234fa2a4c5030a9213fa7fac7251b5d3fc67b882a297df2fbcb284e3385ea5af45124143828638ca7f6c245066e295238bc78713ca1c5a7f3c7e3319d3f86392873e9fbf35840f54fdd9ee225527ecc25f12b53f561a281b101ed3f4e5218fac9fa3199c2354f959f2a38f2662c5610b3616044978ccd17962dac662819d04d53f3627f850331ca151cb044fcbae121bc46cac1470286365417845498a92138a7e3d2a109f13f0e33384709f7f4c34c164fbdb1ca13fc2f5846309c52cfe1ac835506962cfa318c6130d321c5c3188dee9f7741e4c5f8f289e231d146aa8f109f6f0d641aa8b549f6b0a247cc8d329f5b1c3cc494cedad7a1baa333c66719d93ea633386b519dd3e862a784fa9f3f4a04a8084e731812a3e54795ed1435063e0c78dff19022d4c0bd8bb49f331c3c1444f9597664b4a7c5c435322235ec2a5895e9f133d8423f91d49f0f08b49b64f3ba3c63cec9054f7f91ea29f27bec7891e05343650d8d0c9ef7537c5ff4c8f96ae14a46474f7981861c627bbccaf19653dd609f97688e5f1cbc12496849ac7358c27f4f73ac8e0d7a7b8c66d0cd233aa7b5ced70b361c127b4c3a70e4a290a7b2c5d92ab9351639c8d449ec73df4903847f243d1d0634987409e1f01147874f5f8ae22f3a7aecf1b0be13d463ec87409e9b1f643cb4d21874e34827a5c6990b42198c4a34f3fa3663dfc0de9006869f0d6c1a78b489e7b543c6694f3b88f63e0268bc26112b1251e4a3855d0162345a79ac6931bdd3cceb6f846f08da1d9c6754f2f9f1606f48094f2daca210d2795d6df2a321f2a792c3732b460bda78fc9eb2d313c6e2f185db0ca53c66b248db512253c56b4d81ea97f732bc5fd8b769e2310c4c394da1807e3682787c03d00823c3a784c1a91c113c0e3dc87af0e7d3beeadf988b2b2d3bbe94a96169ddb0e5462d4ee9899a38ba6f2c0c3011237942fb49b58b0226d44ae4def8fb237ba773c82b09893b8630a84932ae93b7e2f598e89daf005c9a14ed38a0613fc2bc84e29d973b2c18c83011f7d3b2e89b83071fbd3b168218f970606418a760c89b1d8211ec7968f5706323c6244dc5fd11353b0684c9145060e3ffa75bc90324be55fa44dc89b07ad35163998a4312a933760fe81dc8dbb1f8436e49938ace264a26ac21d09a925ee243897a801f105c007494581862512107c20f1a8929de2968a7696ff5b0466e46cd8d9a2dfa3a7c6630e9d280e2b88a0292ef15a44bb4e7b8faa39ea0e4c5eb03913abe10f92b094e71d9c5394a7d94fa0082542c1b3150927c61ae89f092db) (ReplayFast.packedGroup 6 0x5f0cb2497bd0182051439982990a9201246e78e6106bd152600797c30122048408f81250182051414c87390e661cec16596490e121c3c388835f0a923fc41564549ac8e023c02580910596279cbe9811f02425f0cb2497bd1f0e622c49d976b0cce2a3c2fb8ee70c6e024416b8a832f66149629281f906d30e4c1c88bce85335c2407b8333156e08520a2c0c1001e02441658125023e0484be196492f7a0d7c3928145009229846e786df140a0a64730414586be1c94060800f01220b2c09281212f865924bde8145009600bc4fd9647156e0a6617a85eb28d505161af80c1001e02441658125023e0484be1964909fe0a6426c85df13ce3e1c0a24299801e02441af8125023e5f0cb2783330392152410a41d199561594651418f990231f42b28c7a828b0ccc10a8ab7036d0306007809102420b5cbe196492f7a063c39d87330e72184c52180c100ca23d44f7808f312601243848d4506be5db40a282b308ae0da42008512828b577c0bb8f9e8183063c39987391486184c0078091024a047c09082d72c925ef43848fad1dce030427b8a6109ea0ae4c6040c1831e0d7ca73800f01220b5c399873914863eb4309811f2f7a1c247738d450e1e5f4c39d82a705960484be180c1028a29e40258db52f661494bdd414586be1c3c00780912fa61ccc39d8125023e5f0cb2497bd068e01cc0a281d1009636d473080f72bba258430d41d180e60d1c00780912fa61c3c0a287390e760484b2484a509f663042a795dd13ca07420a2c581028a33140fc418f801e024416b9649031e019447a8633011e012414c8e990baa3d947ae87f52d020aca2eac065011e012447a80910a06158416b863305325f4c1659651068e1a542cd97df0baa2a5c71e97bb0a5a24bcb7745d5952e166c6628dc11c9a3e721b5c41d21490a6634997df1a65096e631838d1951063e153800f01225f0cb2497bd031e29f40258d9d005e36d434b97d300c21eb4781968112b6257471181d12f765ecc12d8e1b0a5a645212dc38507262d4415d8c7083a36004bd9418f801e0244092811f2f865924bde835f0e4a063c0248a610fb6373c0e881a91f8e39820c7c2a7031e5774367418f86be539c27f95e52c9d05164b0818e81830b5cb2093551f0e1674102859b1ff23d947198608801f0304007814505ae030c39d87330e7210d402586170112018c12d86d912e63474378964684b71c2447040c18182021c0428125023e048400781450e761ccc21a825b048e0a9c324835f1aee37bc10a83370dbe02bc38789d909e25ecc4f1894284b7030409082ad001e051439d84350e721ccc0608087010a049408f812114863e64061835f1b7e096c6d68dae84b7276431841d9a2620c1c7eb40c1801e051416d873b0e6610d40258617011203043788f72818302240318ed704761cec06187dd19d60b1c3368de4801f17540a280c105b6543c1b5835f0e4a076453e804b128a0f6c1ee968101120a9414c82bd24e23f646f296470db65a8400784f30f86096c4f1cd790c36278c2bec57d2201096ebd98baf0636096a007ca950f863ccc6bc8dc1236a46bc8dc919b001e46da799d7b31b822eba0ecc14501820b6c1b5835f0e4a3b5c21a864f0c963ccc1568ed7008e1ed4b09823b2c8e2654b5084f909fe076414f4f338e7a1c94061829505320b0451289bf1ac2591c9a8436b8baa0daa6e0c31b2e992a5e54b906886d7370406080c30c9610cc0a282db2a1e27ac1b595c3136a603a1b5cdc10c9e288406080c30c9617dc39e843305563c741b58f31a6a2075c14f4f1d894a17c449a87969b83030415382db1b82251676b89449c9f011cb098a6a9bff393c7ff8f889b83051421a4cd384762652582ca430be12516025808904765a0403182c683af01240eb81d10105186e91390fd04e2428a12dd10304e248ba060c087010a049408f80c3160a0d7c3928d771bde085436f80af06be021c0618125023e021458287251aee37bc10a86df012a096c090810d028a103c2608dc10372251441384f319a6186c7a780c1231937be1028345057a4a6c9ff4dc1810a2c1408f8125010e030c1af8d7714c2593a632c73f0de626fa5d7d025214a42a48449091214e187c2fc87772e592c1612d812105592c0e2f193411329251e8f383092275096e1538087010a030c092811f0242096c4a28843005e209c2798939028a02c421a84970cca0b5c2ce85f084b70a9c12d46c19f5640241388f9c88cf1a8c3508b9884b7030c043811f02420b5c0a2825b14fa119c39187ad2d323ed4bbe446784b60f6c0a28a7d2d023c0c30a97d30186021c0428125023e048416b835f14c21c946898fb50d323d2c4a385eb1a8e13f212dc2cb028a030c21a82d7144226fc39a864b0c9e021c092811f04b61a647bc96fd06d70724b27429b98ca1b045d7425b828a10d40618a21137e5a5c39e8087010a049408f8d8f005e58cc3668a611fbd0516218825b08ce051414d80650112011c9a880c303ca0dac1fd8fdd05590dae39c836b05b60ab48028299052a33ac3758f7d0b0a1db21b5d8fd0db10a6e03281450112011c9a88ed708ce1ce4399825b086223d414d835f055a0af414c8295058203dc67586eb2d0a0dacbf4876d160648342a7854b09f52c0e4a197b286d712b41b58f7d0ed90dae2538f8b09590a6e06187391a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x566c7a04ee5a10a3b9413790f49e971a241fd8d370dea25727a4c22928953d061328d2d1b7a279279ace97217a09dc8174f339d2e0c147414f1d817a045277fcfa3063a42f2777d301001d3ba67d98f131fee285c7f241d783ae3a661ae800e83af075c2078e8e86d70dac83c4e8fa73a003a0ebc1d7170b0b4c00743ff944217c20ebc091001e0ee41db83a31dae030c15583ff0c122e1438293511402075c0328a67086a288478e4b85801e0e8c1dc83ff0c0218263998fd28c03180427f43ff801e0b24aad8091076e0e8c4f58ed701860a9c15584750c121c149a88f6b03724cc403283ff149e53a46a298c1095e2e12742c03f1e512e1641e8f4f23723a14831906d20ca408c7778b849d0b00f4184910f225e62b4ab84609801e0b24aad8ed7152e1cecb84860894f7199453d4d959b2a0bca738d50f2492334a737ccd3249248e254bca971b8235ce8548c3f863a3e72060c0c11ae519f661f867c9cd74c7477184891cd138e63b1855e9c372bcc2b98ab887b30f6433f4dd5827e28926dfc6f1126d35fe0fe8ee89a0b030c6824d758fa262526b8c3750ed935a63f080c30dba2892687c1751a1d35468c691a108f246da687c1072e653346b9b975b157131b62b7805c987f4a141ea4b59841a36fa4c8c0a9042925ce7aa8f49232e12248c9466b8cd6129a270c4e12c3d25260738544928b08a410f8a9a8cd7398cb02406980d2030c26dc6d30d0a2d9a0fcc1f908c7386c296852716b1102e1669650880b56ccb57418d85ee55ecc89406980d2044e3f091f50db101a603486510c9a191c08984630026136c0c64259926e2cfa0c6c069031a1f9c16a927703fa133459f41138226063432882cd05aa594440e82d0822701a43f3927703fa1334328818d00d20b5461f8d53103a1f9c93b820103fe4d9c2e186d1059a191c16b832330562514717834f08161014009801d2b0a49a40899519121a63243bb8ecd083e46320c6c6470c9a1944034818d08c6004c12c84db859a4b5a12cc18d04b201a2231c32307c5096632886470c9a1f9c93b81fd099a170c06183230c5213cc27284f104b20f8c2f58013002e102c179917b282e25ca0c6c6470c9a194403487e705ae030c16682d50da249dc9b381fd04025274b289337103a1c9450d98b51afe54fc4c886dd0ece19b46d58ebf055a02cc636807b031a334212cc7232d76139ca9f41879a1217dc4a48e388307060c0c38e7882d3136c27f411388ea4bbcac28d6901d101b6078816880d30b3432881130c9a01a41f1801327f25272034c2d701860b3416a86510226193432386d70c5217ac36882591c5645ec1688945103a1014205965104a6007c0368069099a49a4717866b08c639bc48684e32b0a3ef40ed84f884b30b3416a865104b20b4440e96511d3d2516c5b8b3e84b3030c16686510226193432386d70c523544a4e958b266e25143928f770cce242a089c2590da21b5c1668647022613dcbf78dd4948f385c5e541138186193432386d70c52096432886d1148e35c440e80c30c9a191c36b862905aa13740898d0f187e1c9433341138186193432386d70c521b441668113293a19ac6ba4a478e461d0c27a84ef09461164b52425984b21b5c36886110c8e030c31482cd148e19ac6eaca1b1ba9291e36886470186096430886d70c520f8426e82cd148e1b743a184f1095203546ea89ef12253756132949c948f1b4432380c304b2184436b86290e621c946ea829d148e593a6b8c40b080a01a422c92689abb13acb2742598ca21b4436b82d501861934323862904b2343c3358a1b167d343e323864d0da21b5c16a80c3094e128c07282a501aa37543a184e71c2a0b4440e8671aff2101212cc0c30c9a191c36b86290da2044c337866b055a126412c8d5c822711d416a86bd094e128c15280e70b32375433887430226337c687490b9cd645ca338c0c3074a242c3dc86710dea0df20ccc1991ae22d841c38b509a1f343c8af4e61890245da726cebf03023f226f7c4f128e9356e2789812869f0d3c6ad476d8cda1db26f2c14305e5165612385949bab1ee438f86709ba7355430796c29b5f1f2c6d6ca0f0d7525ce8108e8512e640fa29cc5391d6d35e6262810727f135d650d933691c32384bcd4cfb99f60d0a669c6b919a52ade6ea8d7504f62ada6bbce8f08364232669c109058d1cb6b32820d25e61cb41a142a18542334a6a3d6b9266d34ce4df8d1d8cd219b44864bef97de10f2662d651086d318e13790d897f739c49a44bafa2fe3afc13e905696830c6c8b24b0b8aca54d44c788d703e6230c9c64ab784f23bfa547c1ed12cd23866e988e0950740b48304a7d90560aca509ca6927f127be9fc801f3199279e92496550f59278e2b68b0a92e741541a4905892b70d2c1ac8b408c6b01d43f6451fa502492428e851f0c6a59524a2d8b704c659441328175308524ee315865291c3284c74747e9828e0e023e1c7e91a5d1cbe0a182f48d9f577495f464985e6079cbd54633aa8a079cc4546318fca4b3230dc5491eed1826bd986c106320c0c82345018b42351c280454789fe151c28145dfaec232322eac385072631ba1b4c36919020e5c5da400f801e0e9c1af4549881e2fea14cc7390dd61cba0a2c1eb1f9904e653087db0b3604e2060ccb718ea0e545e1400f801e0244092811f0242) (ReplayFast.packedGroup 6 0xaac0a582a1178e0a2415380c309e60144276815b247a3d6474781a7005e226c7bb833105b601c4261978b14d52f1e30a8697254a232a150ca9700da01447b3806d0c2a052c952868901860aac028892319e60b6cad2823902be0d7c429813b05860d120a5c2a7055601b430a8bc705120f6cba486990cc6052c15081e510d6139416d83a9132a25f40078bee854301b430a8bc707b60a9c0a5974907be0a2415580c309e6056c7ac81a7005e0b6c1af825d14d5052e0368615178e0f6c34c83df054e382470884fd1c2e4a840a58a6505420b6a70bd26f020a5c5a708c06d07be3d9c44d4e098c2a1a643318edf05125c342d095dd020a0bd4b8b41a7834e02c26a7c663074a49bc6d983a7066a290a5e3c0c3148e26247a64a4780da13cc54b43998732291c5e3852916390236031808c91db130cb2888ec9a730504698c82b24d12eae896802e8e2b2eac38a4d219eea3c5267cd5b70bca56e2679c29f0115251e4a3907899c70e941774c6b805e05046984c65a9d23d9c1178604929f030cad9894e989f04f40824ba989f22ea42714be999c615ac6794be58eca0dfa5d9c59b24792eae0e081c31e252ea6b95850283b3076418c83011f712d463d390ba964316342814a17a98a38824dac7e31a9926760f193311c1125fe0ff953092b30344070802e827b0134b578f67027a0dea48bcf651a8924467018e5091db130425f81072f51232e2ce81e490d7081c0ff81dc8e9f079c27f4607adee181c20e84231db9181e8f1841f1de90dde199833506ee0eb410a45558aaa181a37ec6fd17562f3a37ec397071631aa1b3c3671c223bb41b0838f06cd1aee63f8ccf072a2f32322c3e51a81181e18d85c79e0e09bc88645558636099e13e82711d51075e7418ebb060a3ccc80f82772099055ec8a838507262d42080c37d020901b606181d7055656940ab8267144201b41ff87350e7604041ae82c907720edc15385550b4637c441e92450c011556061864b086e26d42aa8df1018626fc21b8601053e11d441e8f4b0dea53a41a684b906c212bc7ca9037122e42422aac0c30b3612940f1958109f2129425c8c6482af075c08082ab054e01b4ad283b707720b241ae81572071098e1388e7482af49246968f4104ca098c9e682070bca1c847b289e50026007400f84c51a72057c2aa84a507a6160498d836102ae411c0d2c3031f39055e18c8ee88203075c080840f02ae1e2c40e415782020aac0eb95a520723b6420780c3054e4924978863724320cdc6a296b71e060df47c441018556075cad2806d0186171c1ff8a2104ce181c080977301ba0da439a80c3137e0d7c1a282eb020b2ea45d981568203181c06181d7055656942e3826700da0ffc30682a705b61914548865312fa0b1c082820703fe04040d283688c8b0b6c06181d7055656942e38267144201b41ff860d0e760a9c21b89bf0c8a166c1af8f5909f248f437d98048c8b1cec6698a9706be0a7c743834c8c0f030c0eb82ab2b4a171c6f8826794421cf4306873b13fa10dc4df965104ce0a6c1fa86f30e9e13e22e3c1d72072171c15582a703ae01b421f860727d20d7c198837b3001181e0eb85c70556569406182db19f2181c6a2835f0c6e3f62303c1d7087e01b41538f0306be0cc41be98008b8f075c1e944679dbe3e221e9d1b51d9a09f483443999c2e14b42938b2085c3098c99b936885374924aab9348831b3a44bd0818d128638f4aee8be8836f119ca19418d9d225e8447689ce8283040c4ce406db05601b209ac0c30d0e1a4c6f9406d8556075cad2806d01861a1c34989230e1e5fa43c585a3152225f4520991b0ec21d7c27c814109c6539c0c6889a80db030c343869312461f64387876f03ae0a9c1558673081e262446a88cb1a2e25642b0859d0c761b6c21b95a51a422f9434d806d05a65dcc71196e906be0d147ba81c902be00c414d813482f32edc1c58c5c826b04d4831860720e504d609a860721c609bc764413585c243c2036c0c31312232c2c181d7086e1a4c34387d90e1e235415595a517ca05e469089590db6103c3b7813500d905e625c85c6826b367c6a781351b3e353c7cc4135a31a181c09a406d85560a9c0eb876f0d261a5c343870f0fb2235406189891196160c2ce8d170c76256421b8d212b4a2f94491806d0d7625fc54b8e87053e1032036c69b0db6158420780c3068e12bc1fc83f519a612e425e82db07560edc1ae8d8f02f2180452a821509d200540188195036e1bf41b082dd142e01b41cc86071eb50e6684e8917207901b618d8ee507a62444443864510d60e64c1e8f9f184233540368c4e9f3f57d466b852916f13e667ca90a90c0e41e27cac31b1f1f3be47c5c26f22053d6e83b89172065285e50b90e31d9209bc8314a178c0e3d6c8d6911b142e41ca7c4ca971b36226a7c3cc7507222f0a7bec7b30c7111de3d884769e0327944ac4e83af423aec79a491186363c041379106826b04d47ad46078bce181c488493ba09a407c13b8e828f17183449d46bb8f1629044af86ba8e9f18ac979860d058a4d246909269092e1d3a357c0b10d5d348692482671a413de637087969eef53a492286f98df2544a1bbc21506ee1cba7b9c6df06893aee180831b1d7609f48ad4e119c223202638c20d1dcd096e12d8393070a31c27b5d85917a13d5e0d585589eab)) (q (ReplayFast.packedGroup 6 0x2b4c604f4b926e3d2a7b6c3a3001e0e9c7b64f7dac923c6c2394df7807e37dca2c4f118a3e513c28e41399ba63dfc092811f0242030c78881391ef30e8c1d3955f1edb2cfc6ee4139908604e2788c1212c9239d42cd88269ba7047c26296330c4e1ac46e98087010a2e147888d81005625526d0cf0f1b413d6e1ac91da9ba73a3c08f84c505ae374a0ddd7750375383e7078c8904462dda707c22b1c1d3d4e644835716ed3d2ec4f8c609e8714ac9d3496f8c9e255a2e4c57909b225bc2e487b92cf53d06347806c9e7f35847694f3b8802148a19cc33904c90eb61d6827d1e4d3cce0288f149e5f030c7284f258832108c8fb4f179e4a3c5c7974f259fb63d4c0df91be9e2b18441f14ee3894201b276dc22d27d20772764c61500d918be31792d89d3b31fc5e68cc705b2333a20dc41b1ed9382e1ef84689ae30b5c9d14a418dea35c43e545e99e3617a4306979f1eba248c5204a7f8c3235323a0d7a720f10eb67058a7e86f31e443a040ab81560eb4336837893db026cc2745e98bd21784329430793da457485f8307203534de0618d369d175b9cb6146e181861b847a64e69882a3fba340c4790d01394e3039565103937b677c8e8d06123ad24eac9232a85117e2c0845f09550bee17d89d49bcb3b2cc85900c9b3f15346f64d8d8b422ea26bbc989197d353e00e8d8c9a9748641638cd32de524c62ee8a908aa302b42a889309a930cc499b4cff9aee108c20b8e8a8ee308540a18f0683b303fc7fc41a583b2411c0d290688d7f1afc3b84a7b851629ea5f6c28b17da08845774cc58b5e3312671c58503c9177e9538335311517562ea85de97db0a2c53d8b5c975f1f3c2e04b1995da2bbc2b28af29607352cb754b0185aa003c9d44a93890611e47fe4a7f9dc63b6c2408e688e4f539c3934a0d9eea042a3c1ca0d0ade1e0a53dc22919fd28ce9cc89151601042e6718a92813f027c0854a038f9e495a4e3ce5316351abe35787ac8037006c4918a32922f45ac82e830122511e663d88f7c829b24e40a64783941a158c652472d94061e645eb8bed0ad22f9a37dc37b1a9229fa245c265279a4c6c74e434d8452122a0adc15b0f0506361a68436820304040c686d58d223b22233c19900f60e1a0c6c101031a0b541dc846707461822233c101031a0b5403686150772030c23386871a9a192c53d8a9688cf04040c682d500da18541dc82a72e921a646a78466831b040415582a70daa1bec34786d3059a003c21f843d09ee13c4b2894b303ca063237dc6d50e1e1b5408082db0752030c48b46d58202052c31cc6850d16030c36a86d31a9918a613a90a489f72ebc27d8ef504f63a3227dc27f04f2429226dd3bb1b3e09ec79d41018202136c34a868901861f9424bc9230e8e192c314429b858e2c64535410189b60c8c14d80c309b61a5434489230d220b6c34b82ab054e1c244aa89bf0fba4cb424b96ad047204041638639040e1cb41c08b3f0fd23c52080c3a90586097c59f8de502025d1224bc3db1c2d0a6e06184db0d2a1a2434882db054e1d146aa864b137e0f6c14d84f90df60bfa14dc3db0186125c2cd84c3053610dc9bc8a968537382414d89c72d6d136e1888613054e030c26d84fb07461f9458186870f0e006c4918a0f2d952c0ec498edf0cc62c0a5f7c6d316cd13ee188870f06220a9cc498edf0cc613ec581cf690fd20be227dcf250622184cba482db0752624c331890d2af23b7c7b282ab054e030c3f18b0303ca5ba426182f90e2a1fa427d83df09d62d649a38bee89f713ec6bd843f1bfe132426c807317ae2f645ed8bd516162af2581c3110c265d2416d83a93126198c48695791eca0a9c27384f1098635ec21f98fb250208345814f258622184cba482db0752624c331890d09ee385a78ac1052e892eae5628ee505fe0e9437a40a981523b9a3dec6870d261f643de480383ca46fc7a991bb234a200c7ed4b25aa362c92174c2e917552d665ac84cc9e031c2c3c3878d1e011d06343878f0e81365e3268d968baf11f42eb47a984121ea2562d50d062d253eac2894e9407280c5624f0d81ce5ab2783c0ab1e4909560d5825481c7030c0714a518fa64e6a083c10729551f1e39587c689c3161427047a58fc62942124c2490f4929263508a489b971f4ca254ac18de22b0265ec245197922461068dca87830f044484d978fc2365a3d4c1fb0f5126a605289a88e3b087438e47958fb21e5233dc4830cf53bb634e869f10753ba618b8f6705fd3b9618b924505fd33ee5ac8cfa9a17342ca8946af840a083435741c19c46070c0e08f0c9d930f6c0364ebb813255c4997828e9d0f39b413e8f809d0724e40f14e75802a5352728c15d02b600ba3f4c2f30fd20bc238ac7151e7d388e7e2916b037e3d0a029c0e500a538865ac83409adb400c6694a7b8c2a13cc7bc4945844a25124c8ca7b132263125c4cf59247a35b40f147298bca1ca4b5c4783849e34443c14b418ac62e22188c3111681385e21a843f00ca4d42708c57132612d06c9283159682415a188d92506220c548344d379a160e02679c23b05b52fa60a182ee95c734dc28e4ac5adca2fa20ebc1d72f411f1e1fd851c8297052c1918cf2870f1f1cbac8ae3070e2b12679ccf300da185434c814b0fc63da41af4e09a5e64d241634cf3b056052a150c6a10d462cd20a5ca9700da) (q (ReplayFast.packedGroup 6 0xba427588f5157e131427b89b12dd20ab489680af020a12a439688031cbe50d46b88d01191e0f6c35089671f6d1a561a38027265a47d459f8a1b010e0214092811f145600bc16587452ad21c2427884352ca224dc896872e85d324b42568fb684b32d6434a8689018627941a38125023e02140438259167e28ac5e382e9092d2f1e01380f70e892d6615389e5068e009c5e38b590c261d125acc0c3010e0d1c09082d72af22d6459f4bc781860d1c34386930fb2125a4f2c0c305960d1c01382d727fe17642f189e50e2e1a624f2c2cb2ca2009c4ec43398f721ec44f28338975b1ec419a810a947b1f941ae8a3c82f305e41c8838517592d9e0618988936b02cc2294299a65a47d468642018da60b5c061868516ce1a2c4da84f10fce1a3c93b820103f64d9c9808d450af21aac14c809106be0a9c1bd860706620da4bd047f594f21fd43034b898d06145c19893371b7a0b144be4a938cc6243253bc62b085a194a530c02708625fda52ac6d30f1527d60318d1893930404bce49ab8d2201b24cdc29f00be004c3d481d513f5211624a9278900f0264422880711ee55bc063838f315d2636277852091974f0c4de47c5803611dc2ce946d2d951ca600d97ec84ab030c4cd8cdc8037006c3e296490d2e024412a98c5054e51cc15597c30d1e1abc03686870d26030c39480491b6a33ec17782f88e2f1f6438b8f5080371a3c46586af08ee01b4c9f86870d26030c3ec8f510f0e006c16d48cb845a036c2ce8f59024d1f1608080db0b3a209a357d7ed0d5e040406d87c509e6209a3e2d7ed0d5e0404394c0db11951bde73c831d1df11b3608b857f17d90a2e14583b48aa3030c2a844778b3a1b3438797eb08ee3d04aa146cd8d9a036c073962f02025fb2366c59d0c22232c27b80511efe5fd43cd83e30202209c2798eda8d5f12845e346559a9648e2312c61113f9187e37b8a931fd211f47f145ef81862e222ebd0f120460c24865437786ee36520d9c5dd0bb258820b8c1710365110e102822f0746110c0ee812113d1110e102822f07460b4c50042918a5a0a420fbc443277d05f63e789f528de07d40f881f702f9167e1f28a768a8f0d6c1da446182ca14ac82f43bf8f9a19e4c1641cd86ba62da0d9c3f5304a272426241a781e64ad44c6880c831b0734a75417187ea1ecc3e096608163063421f40ad838613d4748402b8c3e175a013c02708623a3c01384312c8a3aac201808f00920b5cbef860f062d009e0928027005654c40d380ad29ce3a6405881398c3645ea058c0ad1d3202140618087015a049408f8a2b005e192c39283a702420c4439b89551a3a199c5ac80b11c4216bc16281b125ed02b601381a701860494a98813900563dfc08f812103661184056861b010e02140b882431b1e318401781b1158905c6a98861b0c9638a47e589550caa05c46888df91bae35bc6dc823f077e182c1e88625187a4ce20b8cd1d055902b623080c3024a1f143d681710e4e08142a38709015a59243ed82fa815b1cdc39187c5018626fc68e80ac8a8f1c9c015917108c3049408f81210e76557c230989f0f5a1c9c102964f14c213a40f14461aabe1cec0d98027034e030c09295311efe047c30d8087010a363c30096c914a906ce0158125023e38ac8bd873b152a12444218a610e4e2fa4b648a04834f00ac09c8f7f02422e14be441438f62167a09cc1391efe030c30682d700da1a1c4ea4139824a54c4013860d05ae0a9c0158f7f023e0484c5e85f11dbe3d74abc97490cc6021c042806d05961abc2d78b590272377448641398486363c0178c61034e06cc6c6402b8056030c16585af05a6009c09c87370e6218341a382d704b22cfc37883a71ed21ffc8038b048273049416585af00560b4c01382d7054e0d1c08f8d5504865fbc12c8b3f02861c942668d13040a17c41c098cc815b048404389bf0cce1aba015c02700560b4c7db402b868e009c7bf8125023e0484496920d015a183c09c85af0e62592c23084c51ff2189c358802b08e75aac19f86f10bed00ae092811f0f92183c16b96c30d621cdc1a38c610056125a230c7370e620b5c3f8846108e60e8c59f44738cce36ba230c3a71436199c6d64139a41a24b41a383a92a1e3cf42738d9f1e2208543f882af00460ea430787310e6e243479582c50fba339c378833e815b0b2c0908f7f241a24b41a38027024a3554c398d9f015a3dfca98920d125a04e40ee990c82730d1c067d7ef197d02b608f8125068e009c0908f7f241a24b46aa98731b3e090c42189fb00925fbc2d784e91e960924056858514c102b62358dbb0bd60bd2013c5471efe048401384a7018618342b080ad1eda0494a9880cf0e761cc439b879114860b4c16584e7092e16bcc4f86cd03f20d544978e292fae4592067c139152d009e4d58f6d0272374cb028e07004e11843258473019d154649a8cbe819f02140438f7f024a047c27f8d211b1e15440678c6113e2003c165872888e7255439887370ccd009e2f7802708e5381e16b8f7c88c3030c3d68061010e193c3258460935716042a346cda2f643ec13690a08a8f3db409c8dd31efe048425284ad1356030c16586cd0a8e3e8448649ab9ba604e47b689ab02423dfc25684a50cca630401396492d2e26fa4d5cf7f024a047c70340ad8272374c7bf8125024226ac2cd84a503be) (ReplayFast.packedGroup 6 0x12b2050c62f241a129c4a1407180e2041446287bb0702081c0fd8627055a2724013812680e30aac05981050f7623141c081b1035a081c10280c30142039406f802f05b60b145828b89086610b40384b89820a231416d82c519a257743dd8381036257b40d6820506fa128c2b08b891ef21f04218800f1e621c9c1a197091a412e263dd8105118a0e040fd863b0f661a6c74f92771c7a57d44978c95177e54246554b05820a1eec4628381035a5b0c30796af152d028608288c52bba1eec1c081b12bda250c0508b0506d23a2c1658cd12e9e01fc9684b058c9e02844a18105118a57743dd8381036257b41be80c3160a0b6ca0987dd264a2a5a582cf79004e5f4c2d0872d1bea0324137827912162e246c2922881433de43dd8105118a0e04103820503f60df4aee87b30f822c1431380c32aee184417697c1085a0ab4050804f24ee03a401785a10e5a01c45c4917d292e3bca462c295053a5ee2280c6ad0d720b6c0138f790f661f043568b050d721ac43dd810501860b6c07f8da7054a036406681232bba1b3c1be8c4f118a23b46d08d0f020e5b0c2d1860f2fa614026d3cf790d721ab416d87b30f822c143dd8943020a030c9f4837f1b4248343178d949b43184441582eb0de235526cac81d086e0da2367c6cf0559363e0828348947f08bc1af43c38786026cb0a49c7947e5d2c4e34d8d85ae01a432880909ae3039cb454a13ab16284a6a3c62d1a8d35be0318dcf010a4d426a5c1410981347600783b7010505669c481588ddb1bb403f8081154d344e20f92248d03180c3404089ae3214b4778405580aa0222688c6030f1d33fe042808894ab400455d49d59cd239e22f4c3371a5913f63878d76806f59449fc8438806b00dc7ce80351d190e8eb38884c85d3030c2d089890e1e0ba465f42438196073c36f85168427030c343860d13aa0aac34b86871f5a084c78a80170c1a4a9452a87350fb22a4432985a30bd21f2c27e875f09c63424a7381fd041a3654b2742138d2e36741d182430426052a67dc3312e1111f6905847923c611f4278922f214a13cc18f900888fb482c23e922699c35eac94082f2933756a467046958cd21a52174c79105d10826104899a8a8f088c2a346558212195267cc2451e011e4e04287928f53081c3d44ce5810a50f238bc6970e2d2eb63e08bac9967019cc70472b8e563cea232c3cf1b41040e081846497db2fb453dc5b514f5051e0a38f069963009c0484cad8d163b221d3c3a71fd930f61148dca93df27bc99b467d8c0619f21d2c3a51b652f960618e8296b3030c5f246718c5619c229ec7510aca14f2071c1ab0b0a030ca1c943708ae36dc0718ccf0f763d5c0d78ccb0f9e2d6426484d9178e2bf466084c704520f94a4f8b6c978f07fca16814094a716245294b5988ae0aca5a0c44127c5296e11a85790b89247e0f9891e815311c4054846a947f086410d821d154527fe67f90a4838307047118f47037a3f3a38bc717020227fc09ac13506ef1cec1bb49ff93fe1c5c08087978e1e0dda38bc7970e2e024c3e28f868f2f1a3c349806d07c64a946ce8a5b0026005c3cb863b2f421c3c67c964e8f2f024c63a83470d1e32d43ea806d0d5e2f0cb5f887511f619cc3624717812631d43e28bc3043a1a3c65a8673216e1e5c153809318ea1a3c65a87d50f8a2f0c10e83b310ea23ec51f86930d0e19cca0786c5181e18ec38b8cd294b7024c3578f868f2f1a84656409385aa0b4c57a8673196a2d045ac82ab0ac24c5c6598a5b01262f0cc9f8a4f196e159465840938ac24c5c65985731b4e32dc65887df07761d7c0fd80930f2d2d6698b8cb30fa608a498588dd11f655641648c0e968332d4169867300da3b2425092a50592303c3519301196a2bd465982292176158452dc1e50e2a2f0a412c2230722209452d4abf82324c344e84a478e22193c3a240418ac212a43964037806e010473c4a099d5a108c88f49e3845250a436649b1936242942fe9078936317fc30591e29007200c3ea87d119c9200e64587cd1919106e736841b1f011f263e485750ade2f2a3e4cf5f19991006200989e8f6f093c688958500ce01ac6394553840e07fc0ef4407a432334c2038d4a89bb15cc4f143a9941215bc5a04349a2d2449475e90d922ce0d248b042098f6e154c104955f2ad1082639d8209004e1372104c3a907461cec104806905b5082639d937903c7082409081e2841308240488101055a07540e789e90f6e1f24c1c8e3484130a9c1528208867b0a94a2f82c90545082628584f70092078c0448065012261e40f182ad05b60a5440141e389ea48f427b8049004e021411681e31b6a4cc4256892d1b560cf41698e2f21b5078e27a822d03c608244d889e5810a04024d8d23d0092023c0488a150352200e6d582f88f1f00fc72e472f897a10d237accb7072631d2370c1a91eee0dea34ac2c12f710dde343860d05d2030c4df85e50dc10ba63c7869301861a1c24b82d7148d02165c2808484b31bd41bb40af8cb24a4c9464085810a02bc01390da824b46047308f44810f2c0cbed40858596021c04298ff048a02bc0908125004e59443a289ff13b24cb421a84f709d613c44d88abf0e5a45f208fcfbb04f6631a057c2d301860d1c013874523ea4cb412c812502420b2c043808531fe047c59f8a2b316e344c50d802f0d2a)))) (q (q (ReplayFast.packedGroup 6 0x34ec23f8d9d09e219946ce84f71ab238c471d81bf0912169c2d285771b3a36e44674665892619943698fac88ff37ec69d8d9d09ee356470c84f108fe38c23d7c7af07612f2644a957c9377369c69d8d9d0b4e16946fd8d591b7636f471881bf13762f2cc4b8bc8937734ec71881bf1b3a16ac2d389bb17be625c5ee4bdf9a7638c40df8d9d0b4e16a40b8989717c126ee0df8d9d0c2e16ac2d385a90b4a2f7c4dd8be717c60fd47054dbb9b7636f47184db39b66346a6dec4f11b3936ee2b081e49b7322bcc2a8dac9b6761846d6c4eb1c4d369e6d38d9c9aaf17e46ab4da789ee37ea43fd5831b5a34a2373c4ef1b3904de37381372b5d16ce20e85b28827104c6d3887e9b5f198c31c48f18b5216940c0841911e236b62d585a930a1340e01c80431a05234e469888314df29bc6be4cd58b4e16a42d2987519a90fce2d585a907e511fe04d85ab0b4e11fcc298dac912f16ac2d488971112222c43e8e0507d936b62d385a508fe615a242cd3b1c6212146fd4da7a52a560a6cece3f1afa0c6c6f44d958fc6277a3edc4132b051f0e01f860324b918a62d585a900b210541f643a388f2616a1a0c3a31229047e08f83470f86037404898230e4a2cfa08fc0dd05b60d1c28540dd85a6037404296492f86048401380c3045a0d1c1a0811f1b3a3edc26d866524761f6cb20411f823e03740138628823f0d0406e80850242009c1a38db50096047c7db434181ba0d1c04283410e4a3c6402481212d590d0606e80270596365206ec0dd05a62cfa06ec2d301b909261ac96031cb1037639282cb0e52369c06d834701ba3edc11682d71db6049cbb993e901f603f46598341142609247b28051023d037606180dc9b4f0d1c06d9773099936865b7835b190136561a386292ab613ea6b0c2c50e3107761528f0903b935263dd951924d1264649689911bfd085e03e822111b623744118813032207d410b48b78dfe49ca3d0c7d91312140228cc65104c23732230c22302ca1184295881f104622dc43987a10a3135163e695248337066c1b74d3382aa3f5a696c62921b5347679c8487220118a6314826d04f643fa314c6292049047e08f97c884873de412145e99ef217a268ccf791a390a667bc829884b33de412c4d0d9ef23cfa5f4cf7917d133f67bc8f3093233de44c8448b9ef2122a1ffcf7907fd0c9e7bc83268c133de43044ced9ef237520c3cf79030d31ce7bc8c728b2b3de42ca4ceb9ef23f0a65ecf791ee131867bc8e328ccf3de43334c139ef23f42571cf7919d929a67bc8d0c948b3de46a24a439ef23182520cf791ac128e67bc8cfc946b3de46754a2f9ef234b2512cf7914d1288e7bc8cbc8a2f3de428b40839ef2020a4f4cf7913d125967bc896492bf3de44af48539ef2214a510cf79148928567bc8a42941f3de451a4a0b9ef22892379cf790de51bae7bc86ea940f3de45114a019ef228824fdcf79142925f67bc8a0e921f3de4505490d9ef25762421cf79140d1f6e7bc87da8f973de450047719ef227ea38ccf7912f91a2e7bc87188c733de448645df9ef2210a280cf790f9508567bc8214897b040415644b98e0a4de404297c28763540426c97ae84d7019468c42479ef2091c6994217844250ea0e3d6512f5261ca0c1c1832de906b60d682d705aa040436982a70d1e0b5c048860720720f4cc0084492bce13ea0d6c2ab05ae04043458691254a07940a3c4f10c71041e03d8b5481430b5c080404193d65d3a018c13f175a35a439e8247054a36846ca81470cd21a5401897c100a226fc25e821703fa057c279899c80633de409f8bad1ad2051c34a84af054e1cecb98873d1b42365415281c7020e06b40fd81fd076e103c16d835f021a395c9e48f67053e354c40e8e530062028425c94c91a92129c2d080412b7a469a0e3c13f175a35a40a386950e7a36846ca8247038e168c25e821703fa041a10bcf790cd2085c2ef8770842f3de40fd83b705b60bac72b8e750545071e7bc8475054e1cec0a39731027e2eb46b486950e7a36841528d9b248a0dcc1998a3d05b6395c2808de0835b3de4153873b028e5cc409f8bad1ad21a54334869b0e7a36846ca814f050e091c1a38107042e07ec0fe83b72bce0b6c72b93c91ece39d4b7d82eb137e0da41718ed504d606b42c0856109d2338476781f913e60e6448787d110ee20b40e38a2f03e60ec4609426b86d2303c65b8b6318ea200c5e18775076207cc1354107827e2eb46b481470d2a1cf46d08d95020e12e425d84370bbe168c92241479ef21cf44be8dd50ec2051a2efc333066259a405341479ef204fc5d6899b1baa177c52041079ef21cf46d08d95054a04fc5d68d69048e19a434a92ff05b60d740f39245028e168c08384bd15c628e26b4cf790da235a26a4c73d1a9236867bc8295058237526a4cf211b2a399c1378d491e6d36567bc8027001e4d4474c83b7028e27ea25ec4bd0282014421b4d79844a08645eb4d31995a1a62687cf79195a052cba48cea97130c5cab982fa960b1b7c71749399ff634c2344c93931dd189e7bc86d30c4e166c278806d0186183c39b87310e12290c2fb84970d1218b4048949c8c4f3de43c8860f0c4d1a2606180270f2213c4169868912aa18ac3168d951be12a4e356950f1af129de3088a76918b0b149fc4627b2025d2454941b180a23d9a0d6c051009a) (q (ReplayFast.packedGroup 6 0x8dc5ec83510a522f4c391852d178616d46bc89ad2f6e5ac45d284c909b2188c5ea8b9716161ae43d08bda86a30a441a3818709ae51745db42cf8bb2176c4b74291846e2f640c38b1f059e2e942308bb706a20fa443b88df052254b426e8abc852311845db8b1f046e2f640c382cf174a0d441f4887711be0a445e185b51af21f4c4d6852917a61c8c52395430b7e14662b0872d076213643e3876289bb11845db8187163e0b3c5d28351046e2f641f4887711be0a445e18085156e0b2c99b8deb172d11861678ba5163e08dc5ec82d3157a0b242d242cf859e118426bc531030e16d458f8d79046e2f643e9952d28961372230cbb7059e2c7c2fa8186859f061c2da8b1f1af208dc5ec85290a5a2f4c5e194e725025324bdb96f107ca13245ea8bd117b61cb43a886a12a6a5ce4c7188d6846f0b5411b8bc3059e2edc16b8abd030e0b345cb807f09ad08de11b85ab17a10b3e11b8bd105ae0b3c2c38bc2859f061c2968b1e846f0b5c55e80f3030e2edc3eb8933163d061e5eb8b1f0a860b5c55e8237178601f428c8bdb030e2f4407982cf0b262eda167c18717a20b5c55e823717862c7c03e8221256a204444984610c763d0c5e9880d25ca0b3c5cb81cd0b4d118616b8abd046e2f0c0c38bd1163e01f411092b5101a4b94079851917b611845db82cf31a22e5c2d3d8331749118658f87d12a760d1c2d34187846e2f0c58f87e30b961ab4980981303fa07fc5db9877098a0f940c38201258d061e4d6864d06b611845e987230cce061a28cc58f296508de2e58237176e52cc3288b1f05ae2af411087e3135a0d6c2d58bd1059a2e5c28c8bdb0fa20ed443792e530662e947f38fe1001e13c49d4451985ae040428c45ab85ae161e08085868a872f5c58f8bd926022edc3ea835b0a8e21dc40a886d2fa62af403d85a9302615842c7857917b62f543a8807b126621ec0f98b972902150a2d4cabd17b21f542cb8bd08b4f0d447f38ba48b4b188c5cb453185a62af2297c07b2cf113761648b9689a718ec21e44d1817a2c6a258d6d513a1027e27c86f31751019e033809e8943102c81c449b81e61c72242c4832145115625884dd161e159c588444f8aea3bf2226c60f12fa194a20ac01f141d104e929952c87e70abc01187dc8007000c35f43f1800651da1f5c0032aa90e8e00188188553000c41a41c380061ff209bc0031061032600188e88117191452440558192187c18c83f0808731e47a6400db00211241b4400b84b2593a002c60f0dd617da001ce2d001a00140218003083e16a42d281810a6222fc44183d70c06002c0e182ab1b11000e00580031a0d002e0018d1b000a003420f81810015000e00180650f6a070a001c0031c1900360018e0d1bf600146ce800d081e10bc6d9400d9b3a070c2788e310c2e16ac2508845055238ec70c92632c2100166ac8da71b3a00142778d58800b356402a841f1afa559c43e88af11123674002860f0386013400185ab0b4e16a40618e271c1a134c26881370c5600342e986db1b8e1ea422a85f71b5660ec70c4005800a38da02ac0051c6e346c002808b0006383421880548117346c0138e3680ab346c001808b00ca3832005c5a90b4a22f4ab34005800a070c104812126a1001668d827d1af9000e1f280050016000c02a83a31db221fc3f7887d07d6347c48c8e4887d71b9c1d180551a06000c00583e51db221fc3f7887d07ae17f472a8d6511e234a21d1c003000a36741d183eb1c9213bc6b243eb80aa0fac20887db111e22fc2d485a50a5d0fae1d180051b3a390c2778d5e8747015400183a3082639521d1c0550006104c6c380550826104400181c32ace21f43f783f32c26369202ac00b1bf5000e1d1800308ea002c0e185ab0b5237ec7168e3b0c06104420a8047004e0f4443e87ef00aa0fb2001c4750016070c2d585a70b52126c6fd8e2d1c32104400185cf0b9a113445a83ea800716ac2d385a90006225c1f68009089d0e8e6ce83a3090a1bbc71d86d30aef15dc2d980c30ffd15dec5e8f650aed16ce3c386388aef1ffc3078daf0bed12161d1800509090e8e0028e27082a009c00581c31b3a37ec7168411074638644a793df09ce33542418e30882b105400580051bf638b47138d1b0c0618a43f7887d121255b42418d5909d238c220ac00b082a380420c8d14882b10542088d22874716ac2d4860308f20e8c001888907da21f4b2b448583860aac72542a99b5a3672005cd9d1b5a001671680051bf6367430b800b090a22c444588b31132070c6ac88f11a360aa424a88452aee103cac18e36855336740e184f11c6216ac70c98692c2236c41548e3a890b00146d3400b800a61546d38d58800b16ac2d385a91c5a104424284d309a2001400544858b5616a445887f71116220c1f583ed0b9a3812005c00b0ba256841f6447f8b921ec43d741c39b3a16cc6ac84f51bd238c423f83cf090a34ec2d385a5038615da2d9cd9d0b66389c2738d3b08fe0f3c2d385a5090a38c40df857791a615da2d9cd3b08fe00fc6ce98550fee220c48d8e3b0c2619943c88a6f08f63864c8186d31c6e16cc716466588fe615445988d1079e34ec2d385a5090a615c718447f9a7636746fd84f708fe11d46ac8d9d0b4e169427884eb1c623914713447f937637ec23f8e2d1b3a185c20795751a36108c71b447f9bf6) (ReplayFast.packedGroup 6 0x3edc36d865127be1e440c382d70dda02445b186470c9a2d5455389831d7e0e4432e8877102a21b41948b710d5a273448686dd302611042a58b4d0ac2542c5ba479185ae194437680910e4a1cd47178ebe8db72d545bb86d10db619443c88b6288670ea4219951a8f231c8c39287350a921e4236dc6470c9a1f844c1868b0a021b745bd8763169a0ea4c3245ab859a2d8c16b80911db2260cb2887e10b56372436c92c712be1aa44ab8a068b570b5c04886d3207113164018e0f16f22ddc5bd8aa716aa2ccc1c989c3076505fe2f186671c7104e609c817f26021314abb86510c960b2436d818305a618ec3f28b7916ee2a9c599949d0d460994afa96f11a5e546a262c17f0fca1d1c3a2932d31a21c8430b84f717120bec176970882ff3edc0bf905709ee126e7e481c1863245920bfc1390c2a0c5c0a784ed0e8a10b427997ef313e3edcc0d917b114a45d48bc917d2302141c2d5413982fe55dc78a8f33002604e4c09982b26024f7cbe9953109ca13c42bc818703fe5aec6aa9565098a060c5aa8b7b154e2a545ba8b7309362dc209cc17f1e6604e439b8316827307040bf8f15002e3cccabb813909d61c2438784f105f603dc67095450c3645ec7a981830752487a09cc1c10e86277c39281388f2338bc8bd41c18fca05fcabb8f331e2a005cb178611038213c44ef8d55147a186c0858a8a83831f9416a89fd038234bc0c341c19d3e07020bfc7450c2e13dc27593b12aea0f8c278801500321e440bf87e50e8e1c8c30d81e51e2e061a0bfc7450e1e1bfc99687fd0f623edc8bd8fc90c3663ec1d88a5f0e5a061c4a18ec302fe174a3fed1f5265a1d1c50d8723027338bc09c47918e8a13c427b93b127be3f9c6f781871c5e070230ac79105ae040430a46ef83ca1bba30ac61524f24a943c881ad030e051c38a47918c2a1ff408095750f223d7434c86630ffe343c27d47ff8f223d943fe81011eba18541f180132aea0b2496b90388f2318543fe8101254a0aac06186af04261a1c0c387ff0fbe1c543c88d4c8fff1a1c3fe810104261854aba80c3207233e40a58f508ffb0aac153861505a60b2c3fe9575254a4fa4b2087ff2666084c38b817919b65944bd047ff8c2a0f8c00995751eba3d9469b92d702f25e823fec40f0e2e185404286990cc65d243fe8a010c720c423fec43d2ca240e23fbc6791a89010609080408fbb0c4c1868fd6851313cc14447db844e08845af47d5850e25aa336c92d2af237fa238d5271a7a11c2334c6690cda1c623e3c709048d1f064d78e2e8143028403647af820a1e8e14a82ac8f430a741be471d8e3a011401e8f608e3b3a1483c470b8186352a35ad6810d621ad44aa46f39e1e3c8c01d8f96885f089c21746ef8e2a061a2cac501265a16543a146718e4a244a260c709105618e2235c46b1a9e11b210bc52d042e598a219c7632c4910be3e88929144d0dbe3a982df071a0dba047ca151a61020e03d807f13f100860478b85012210bc27884f70042079437983db236e19c47a791b30912061a010c0830042584cbd9442f952e35bc04180212f65023e04180210e8a13dc3778fd68107023c21780850866012c06184c103fe081c04144c189823ea426246f983fe611a047c04b011e030c7bf88f51f5229d2047c04b011d1bce02589e51dc21bcc047cb65011d1bce01089e5009636d4bd9467189e219c2377d06906264592373d1b520d209ec8b242fd9fae5d1418982fd20811b6e27b83108d7f33fc0474183adea060c726467189ee1c5226ec78709b919966f18c631d79169616482a309790a2608082ab051226ac1ed8289810a4fa416b8f65317a01b430a828907fe0b2c47393e5087a626439685a48c8b1b149868f1c8c5335b415e8e708c3f1ec43dc87c12a26282a021c70f008504ae095941e86771e8cbb9406b8d06415c316806b04d20cec0bb93f90d06083412282c50c3e183c16686530e6e00149348629151213dc05846298c5a01ac134833b0d0635bc17d461f8c5a01ac134833b0d0645c230ccb5516f22a9cc6d8b708ba72d545bd89d716e911fe2bc847e8ba34c6c4be45cf967e363a2e6c7d906c5172e5c18527171905fe0bf81812309172609089e88b571dd466c45a99df242a413e922e8b4f0bbc37c82f28017002c18b45a5aca23a422c3c7e32792040225fcd8b009e1844c4084bf24d219c406185868b2746dc3ba91b28b0f3a840a04577a96e1dd476a44bfb10212fa0acc809103606fc24481588a8f1f8469a448b945e06ac245454384522afa11fcf131fca121c805402b847e00aa298c5770e163b7a28cc2c52f6113763c6850089af08bca70446184a224543d5832e800b1cc4333800487d318dc0378a2286a348a43bb922a85234af4148864f0c96252a148c43f087a0f746f341a782ca088403e81a6846f01cc21e4187830e08dc5ec87d3163e0fa4148890710f2151c26e429189ae061c2da823705220d4458f852917a614b45e183e908c226b4391834717b21f4c364863b2fd2146449784dd85a62eda26bc3e9030e0d4458f852d178614a45e9823717b21a6c3508f6a88c3193c38883dd00da18621f4c187046e2f6455e8351163e14a45e987230a5a2f0c2da8d7905220d1c3e989ad00f60fa45e885a90d424ad40798bb7102a263c3f28905059e1b2428c863b2fd10fa658f807b030e))) (q (ReplayFast.packedGroup 6 0x1c041b88eed11ca07c40d088051116146c00380c681fb01dc5aa801116ee087c5bd832916f24f044e18b3310de218cc0387a701160a1c3e6941103e6035e1b8962d1699032e03b8b5500222ddc10f8b7b05664f0443a88fb10e223bc1d481ab0ac2383c1948b790f9a260c85b92b30d8a1e9c31d877f0dfe274c30d80850521022e0088b77043e032c045822d01ae1584a3e83a881af04ac045c01100ee2d545bb821f16f62a9c045839326e5022e0088329154e022c03b8b5516ee2de410f8b7b0f9a15841d481ab02ce4f04c0392b3134221c443a89c30f4e2dc447788fb16661dfc3628cd30dfe18ec3a28f0313a6003c0a5855b0c36299421f84ed060d022e03b8b55073600447078b7706522de410f8b7b0f9a260c06b8b710d4203f455380f301fe0ea43bd877327824acc43b886f10ea205445580c9256a35042868b730dda35041f2808b07be0f7423440ff802201dc7078b5516ee0ca45bc892f2bf609fc4c740fd8022087c5bd80cb00ee2d545bb898301fe081c07d80fd072650d42b08e511a5503fe11683290022035c5b8821f16f2032c03b8b5516ee260c1658b3325d203745a192af125e21dc2b083a9115606ac96282150882224206bc21f019600445bb80d7045a03fc0998561075206ac695815d024e05ae3b886be8267035c095c07716aa00445bb80dd125d035e10f8b7b00ee2d541c9801106522a9c10f8b7b16f219d40dc80771c1e2d545bb87cd130226149e0937310e621dc43789c307521dcc420881510c62cccb168cd3169a093c7db80d70256046403c80751d760db41b88133034257c2095c1f3021e0dc4140803d1d75035ea08811503e603bc076807906e254dc14782e5283d032e03b8b5500222ddc1948b79043e2dec3e68981130a02cc065867501b62a9c06b8167278250549b9941110ee21bc59983a90ee607cc07780ed102a218c669962d022a056c5a680791fae0dc4a9b812b051d059e10f8b7b00ee0e4c5aa40d7954e01dc0088b77043e2dec1948b7916e21864a43877b3285032e00880771c1e2d541948b7901962dc435082b3216d032e059801116ee0ca45bc80cb1666072c06d8aa68197042435c8cd302ce08b406b80cb07d261ca0b3c011021201dc5aa8b771306034407081670ac231cc582892e82cf334c0088329154e584c05980771c1e2d545bb8b79043e2dec4c1839327824854959887710ea2dd440a88fb03560454362842305222d8a03bc2d300ee00445bb8aa704520ca410f8b7b16f20b245998c3d29f654d4991818716ea1584c48863280ef2d3410f8b7b00222ddc1948829030e08bc1c68aa704522de43e682c916661a8c078944b2a6a4c8c5ba85610356293c0f080b313d2056c2bf97a1102a18ec482889c80234c0410f8b7b27be061c5aa93f710e223bc43792e5072a5f4c553816700220d1c1948b790f9a1f0437f842f0f022dd43a980771699059e2b09812820715e4c0940038dfe1f34001407786522de4aee962d05050046081821f16f64f7c0c3930116aa4fdc43b886d105a0e540088b632fa660f45538981095e05c4c098b730ac2054c03b857916ea0b640ce93e102ce02e407783c282cf4fdc43b886d05b206749f084d5017205ac1e140778ac24f7c0c3821f16f64c045aa83952fa660f49f680768207087c5bd93df030e4c045aa93f710de4b941ca801116c65f4c553832916f21f345b886190d42165cafc80b30c7609dc51997b3097a0af459940778af22dd2001c63b0656000a008c01106c63eda008c0112fa60d8c5aa93df0272087c5bd8187072a103c0488cde80230d8c5aa97d3154e0ca45bc8347137a21d447d807700225f5203bc36316aa087c5bd93df030e0e541948b790f56190c6a1401186522de4321836316aa0d1cbe98aa706522de44de88731082103c376828504960d8c5aa97d3154e0ca45bc85ed16e2087c5bd93df030e0e5411381bb166604246a1869f0d361e9c33b86750f9a01dc3f189bd10de218c43b882d10e6216c44988790b6a26044c2953b119603b40088887118220e448d87010856109c1d785d30a660f9428385610206131c37485c505ba0b9c0fd8b4d052a11c2008c21f16f626044c28849002258dc0b38153288e2d0c2b68b4d0e4a4a9c5ba407780ee03bca9d43638fd60d8c9b3818686c75f4c553983d06522de410f8b7b0f9a0b24c088b3286571c4c39f42b3843e0e4c5bd4233a7be061a10fc9830fb2087c34986870466248caa0421f8e1e087c7db832916f210045b187d916aa32fc3cd973106c61d842b08b75169a0e149de887710de21d4436886311f6542ca038e7b08820274751865f16e2227c424828f06560acc5534283850e4c4c59942338c2a3d0210fc32916f2087c321840116c5087e10f834706522de4200835d05a61bb45a18aa705922ccc0788282843f1c3c98b993f030e2ddc10f832916f21f4c3ef8233154e10044ef8b630dda186cc088a592a3e2cccc178b7088031c3c2078717130635da194c2d51306100454087e108020ca416b81010db1098639191590fc22624130870d0f0a1402200c2d706521bb42d582d7154e151c5bb8b550fae0ca44c18139068e51744978597195e2dc43f098290e461c4427597e9080210ca2a3c5470652260c32386150b55191e3f386d90d521aac67745478652260c2c385468653) (q (ReplayFast.packedGroup 6 0x3d7200cc0a1195a0b5c03683e3003213f416b80a1195a01b495283e300323d945228a96811f4f9416b806d093a163c2c587e3011d14665d58ee5126225c21bcc3971a65033e06780438fb2010cbce979f0e4216cc3a1404381860de402144bb852a334a237c08525fd11b61b384a114f110c636985308477594c48442038242011c78f41c18382011c1019301004e3b5c4f586bf05b608ec074806118e64faa0e0c02713d612ec658843104064c0401382db2a1e152403185190d7e0704237846d0ece1f8c53441c18a3a55dc90681c08a93147410195770aee48342a482328aef32c421882032602009c16d950f131649c44bf82c68a9306e425d82032602009c16d851d2aee48342a49165260235fca9845498f4605e225dceef0407147425d8047040655dc2a48a61008208bc2e48a67039e1d04b7683191aa1152601384bb05b60a940618ed7001e14ce2838e4e8977009c28e85331dae12ea299c0270862024228ec027020255dc03685328977009c0489577040624b49068027018615242f5871f1a7e27aca8c963508de61fca8785af05b614743f285010976290c1db81328a9355dc101920d0c9e192c9a582ac8a3b193c1ae8725147a0cfc26686f118e1080e28e85490d7e018403182030e76133212cc3b704b1080e0138ed7040615222a1c6a30a85156e9a8829f0f96299c5b2454986221474abb80271dae346454b870519fa06a427c92a11135150e07885428a8f03cc35085428a3b14740e045339e3617c4bce85310fb21c843a141c18092146c0e0451daaee012465880470a3a1bbc00a80170a66151c0238027018626fc33484bc8a8f1cec2a88d628a67003c0138a570a6617ac2d2453385ea06920e0c1c11f91147601381008383070482b451b86b2001a286c22f09ae019c99844d58fbe08bc26a43dd87b60f72283c6b31aaa1adc4aa44fd8d0e37ca26ac2c90eb913061c9943487ff004c00e825d12250dde1648c1885131a843e994f6845b5944549413581420402093c4fb01f727f4a4e40a1810a0b2c05080fb087a594475240a1814204d41448a9701f6021421e812701861e1c3c680fb12be345a093c0fb05ae1ccc39c8ce5011d03ee07d837701f60b5c36a83fe81f703ec06187b30cc204ca07dc4c10c4e130416580fb01be127404293e92ee618341538cc50c96133469b8ac481f70b5c3cb860d0982640c04280c3054e1a6476f86630b0e135411680db1db65dcc9f4812713f603ec72844d585d25c34aee89a6898313046d78310898b036c41344c181861304325895489831e5c16b85f10c1a0bfc1ed879309f218acb5044b78aea26da25ac9391dcd125eca58f1c88e315ecc0944698e465ac2232c397075d10ce13f8277065d10be2e38f34884f086c05e87f683c308bc0d58a4f00ce0782200c3b9001d0fa69fb95d127c50f762c0988c875f1f3c48f9506873753b4400897686e315d4b2d839529150bae1758b58828315dc17140678186076c0e781d5009a51c4033824301b60d7c1b88cf3028208521c4c59323710dc63f082ab1a0a572a121c0670e6a0d7c02681d503b651c406181cf048603440ad86df1ee608546b4893f05b5028ec4880a280cf075403381db28e262443f283712d02042c44d4371b122028c033889a814700c47bb406783aa073c2e481db28e2030c02684f709de019c10a98910fca1c3c38487110e761ccc921843f0146394451283708147030c00e80a50146339c7ab8d390892147432b931b1471050606886de80cf07540e785c9018601340ed94710fe624fc0a0806706e31cec81c436d8662266a1b1c2ad035a01b21abca0517d10cae51781a909150ca63b48a9883270e5c0c942cf8bc20b3a0d3c52b034d0c1e10285e885cb030c27e42b388ca1bca148c7690f410a3e3288cb0850b1c3c2e642838da21a52140c04d0f51087e57185f6815f090405741cb84522c2a0d0c3571049067e20787f482cf030c6854133948e125a095c0c30df503fe7ce827b201103f67e480fd04f609d47c940fd9f4609b47d740dd8e2a26440c340d7a4d21eec9f940cb8aca12d203bc56f2e15016e3e791dc80231f3cb31400780222ddc10f80072a3601dc5aa8b7b00b6061a045c4f10e22130421f4007843e2dec03b8b550196022c1c48b4d052a2ccc00380111c1e2ddc1948b79125e4c2c61e80dd154d032e003807716aa0044a1a8b76800f022c143807716aa0e6c0088b7706522de410f8b7b0f9a15841d48007095e1a8493893f31eae4f443a584d9169a2dcc1c493c1256621dc43788ab10c603241b8850d03e612da003c21f16f600445bb83a901160a1c0dc80771c1e2d541948981130a001c3bd8773278221dc437881510c6032c06b8aa7098a58b45a6837103e606840cf81190066031c31a880481af087c0088b77075206ac2b098988197087c5bd80070ee61dec0088b77075206ac2b0989900ee2d540088b77278221bc4318877102a022c143821f16f60ca45bc8aa70d9a270c0f980d71665001e0b3801106522dc40658aa7043e2dec5bb83a90356158403b8b5516f21f349e09807256621c443a89c30f4e23bc47d8b330efe1b1437f863b1e06274c2ad8b730a92132407e85fb00ee2d540088b77278221bc431887311720ca45bc869d0d3e1e9c3d5821f16f60ea40458287037226044c2962d169a) (ReplayFast.packedGroup 6 0x2c433984dd1ad60ae4b7486ff2a3a2cfc082808922f502c6307802d00a60b6c01780a9000a194c3158737004e4cdc39d80b101f6174415c84eb1582173a07dc7310e76550a058c737005e02a401682db01be183c0028653089a129c256854b0f121742002c0df0186009c39b864b026a0f6c25384370c5e0012054c02f018600b416d802700a64cdc39d80a9016224d407d842d09e213acab98b3f098a363a07dc02d05b602c405480c30e6e192c3dd8005126a00bc0299337167e04d4013873b1d7e242c09240b18e621cecaa1873b005a0b6c01380b11d7e45ec01780532ae603ec27b82fc81f700b4029933705b600bc05480b10e76009c75f813501f604962ea90e121b103ee31c80270e7610dc317890a8163014c59f40a980a62cfc39b844d00a600b416d802f0c1e194c0549337004e18ac39d8ebf01f645ec3af84310e622b04c008a5b2a3a0d248b7861b09d6139c2a78e2481531cc439b873b2a861742017c0c3005a0b6c0138053266e1cc439b873b0c1e02c45488653089a3c6c2d192a70c561d8459f8ebf005e10c407d8125018602a448586f522c90496218873b0c1e58bc09c80a9024903ee39d917b083245d2017d17b005e486c20c84f720aa458418c8fc8805f5f4c06f917b01f61eb4c4f820503fa13bc2738d9906d213ac01740fb80da07e41c9910a8163030c01682db00a6183c325876505da18e4b84837d06fe0a9414181fb08dd014e01687310e6e1cec30796ab00a6192cb5c86f1048e26fc50a866701f60b6c01397d314fa05bc3b283292a26577415680df05d21c3c038872d016105be63089ef02de0d0a07dc7310e761cdc07d89c5068503ee39887370e7627bc96681fb297d02c61bd8ed080a71cc439d860f13fa0d0c0b7817303fa32c439b96ab005a4b3419d82da805f311c4b082d122d500b6398873b0c1e00b4058802f13fa24dc1a1820d058e0a54560402f8c1e1cec01680b10c721cc41ff82af0046192c17a80fb0f6a0b2401782130ec6014c27884f73026060c0ab916523660ea472f40538c1e1cec016805301630fcc1628dbe80a700b407d873b0e620ffc15780230c96014c06a86390e76084c3da9287016103560849268805f1cec39883ff05920b2c32582af00461cdc07280e701aa244c0178cb314561b2c11c40fb805a1cc439d813501f60cfc1628965055903ee09a86f1048e0ab2029c2af00461cc439b873b0c1e001433382c508e500b615780230e7603ec01687650a0e18e2016c0fb0c96183c01697df2a1e014c39887370e760a0c2ca40538e760b2c76b82af004614cc25e402d8c1e1cc4157802301f6192c17a82cb0e6e0b2402982c512ca60fc4f386390dd6007c3b182f709c660fc924873b081e2cfc8bd8ebf05363f240c0815722ce4584016912485370a7c0ad84bc80a703ec39d81350592183c39882af0046192c17a87370f8e25542838b3f2ae6334c4ca866722f63afc106841b1c121174029893f1b1d014e09a82c91f920a6c0c083df00a6001c0ab916288bb13ac21b441b8e621cec3d68521085a139c277890b0946060c00340fb8e7632c430780fa85fb3f240c0815705f90f267a281bd22c90dee8b5827920d90bd638383f30d150ac616a800e848b030c0278688832f03cc35092df27e1050e07989e281d3065c97640cf9aa24bb46f040af844202ba00bc01706f603a200bc5dd0562184423b80cf05ea4a846cd8016819f177430681430bb609146a382cd137e033a1bdc2bd059606cc30682ad08ee23ac202964e802f0f2400b40e98bba0ac49fc801f05ea004c23b815f2c9d005e3068017004a007c9fc95d5059603a415642b18bb6183431687610f29084e3b2932c84030b7c43285f2836f3efc95a41ad8ae25a8a0ccc0f1291d052ec6b8019077504063e7856f2a0902be07882b0811f15cc3618781252e1c04057408d8f3e1e9c364408983f23874036c9f30b960aec22e401980da1f8c00c808906461824980814a811301b43f3808f0402170a036c135020202240cc8019068e32b4771806d054e02340d682db02960abc27884f703ca1c5401a81b707a6084c1f1801719f60692109c67308ea1a5c249899711da084cbeb8bcd176a2f14b8089da8427106c109957d100a49944818a0884273c9477541b7811201b400c8101011a06640a341ad80320404044806d011a3b8c0cc83b9076e0b2418396510672148c0d684f109ee079438a83991de25c0c52a41ad86721cfa080c1ad0032040474741ad833240e20a3d79924410226348868f195a00640808199054e06b404880890b4257740a381b707a5051e0cc8019195a051c044c101012206b415582a705aa1a44347837b0c2a4a9438a82130e5a1f2459295dd07a6119c04442138122084a1bdc3d3036e57743968213a146489c13e8ef2836f0b5423641998da60064080873b02960d74bcf871900da28040cc87610be22a5c44d805118c9066600c81010e76168c7c4408f8202006633982d7054e028404782d30032003c771806d0926127434b93e90596552c0db84f70e76003c38a903907a623b40cc95e706f506de169800f042640e4af3889a83335ba4b8c83671762066429681b684270284169808f0032003c16b806d093a3b8c9f4954b05965dcc34b8cad0f161894ac398431be21494bca401981420b5c03680190426))))) (q (q (q (ReplayFast.packedGroup 6 0x40e418f80051f1d04ee042843680a302140508fbb06ae08fcb28831f08720014c644037814202141a882cb05a65dcc9f4829f006e527481c8735027601421abc0a1010a0a6c7dd92bb04de347214fc9fb053d0d461e7802286930f3c97e86030bfa00149164345807e384a1a1cb5100b90cfe1998fca85fb16049e842ed942e0312171c2d71e0a31fa15ccc8f192509960038155030d090e97e8005210108267f38725000a54fa0d8c3ad08fa3e42096c2d7000e303c63a8cb50d46272a07dc77906a101be031806f087902fe31b8cb2815317e4853405186be5dcc1a2402380460a6c05480bf01fe1cec028862d0d06226c09f83311ece1e7451f83568153008c14d80ff017e1cec7bf80191d4e37c4bca82ed0eee02a40d8889a81531cec00c812d00a2090c9ef80a91e2a01b439180fa8153090c279923d1efe006421680a90e4a04ec1a2412d89e61e6a07fc0ff017e003c1db80510d7e13dc00f8e8f010a00841dc88f519fa4de410483db28be156c16a883d0592318207fc3d3017e40e400c805101fe04fc97883310366368cadb94e90b5210f42f283e304ca23ac15e82c50dc2042c1dc8369063627fa07fc4f7113502fe02584fb1ade34b2025c0050621008e14d802305720a6c02580231efe34b4164800e813303fc7e4402385fa012c14d8023013200148548c3f20d102667468035055e40e415e903701320cfc84f81a525e206cc1718475093e125485185392121026681b82410032429c7ce8f292c6e02644238809067e427c1e2812d0ff201d402c80bf21122a1c97884f12c9d0cfe5328d5c8047008c19dc21f05d10bae198914a85d339e413e9008843f087c18c8ecc843f09f418c91b48047012c14d8005004605fe058817f04de0c7c77c417f863e440a011c62d058a18441578023059a27f439e87190eca05fc19884152b71051e27d800505e9049688f827d1d5902c673c8f9d04de3eaa025c0c30536012c17482fd0162051c81c8df1024a0a9400280190cd219442a889bf05b63b6c9f482eb0209051ec3780b1028e049421e414781620bf41528147043e4fa4ab0421fa66e0cc4aea801d0cd22d641514147b0de10f4058c0b10c2e2a5a058c2fd016240e40a380130675051e17e80b120720ce419f82a530de006406183e32d5a2a5c27584f1028e5a6438a84a92b2e5514b02821f07310cfe17e80b12072007419dd361034902c617e80c3000a0cec6f880b10dee09bc6b9433b8c222a44aea83390c4a007448786691b2e515a174c04b05d20bf654b82f7800a13ea17ad0a91df209e48c142e980960a6c1748005152d0bb67c790a885d3006481c9651034a0cc413293cd0bb20b1c15682e301be619c16d42e3887a49e2163c331076e0ee47aa42bf8c863bd2025c29b00960692140c2811a59012e0258f7f057e3a6435f8401003e2eb4b84873e857f3dfc69682b980960a0214dd0790536447415c91e304fa09ec8848edd22e60af474c955a85430a6c153911c8537463414d91e5003245cc1869078853741e48c682bf05423b743ea81210536019c9bc42bf861a45ca150d0790542479c002827d23c50ae600291e7054341e418d918c85373b0483c42839e5a27d2140c0630d7d09ce09f816e848f4efca7a9322843f170c37c85c48427580c5b04139800a28f2051c13906ba028c00281250e9e028c0bfc0052c9d05ce8158a82815328fc054416f80ce5aba051c0050145057e7668e8d02670c6c77c40a391361f9406180a30a164b3414f81fb03fa057c16494bf27f204cc266851882bf53a467688c50999028e09f80a32d5e006409dc0310559049609d873b024a2a5a0a0c6f71fae574c171413b824a001418b412589e601441698139024a0a04033829f02be101409d83db097e0b241db8a2082731f940028d55147a2eaa092d47500a23dfc00c873b06ba0ab4276866900620b5416483b7133a29dc99b8853313e081c15f8b5909221e6c1cc806d072e050207dc0c300a213b470a8521176639d2058d0e71f560c7488140a982ba17ba029c6790ade4e82017c1351eb900b600e80150d7d0016002873b1b19001639d8053000a4c5c054802d005e0d2c5a2402d805a00be1ac80a8805b1cdc002873b259a07fc0fd9317005a142c16987310c1e18ec05880910382192c06187090e1e04cc25a8667297e00ba058c0a900a602c400282d300a602a407d834b153d03ee31d802d01f6014c054854306962caa07dc02d00a64cdc07d873b11c103ee39d80c30e6e03ec099802d00a6001439d80a901f6049439b92cd03fe030c30786530b4618ac773412581864cdc39b860f15c6087c4df862b04e643dc20c895a81f71cdc002873b259a07fc0fd9317005a142c16987310c1e18ec2f18667297e03ecaa1802f818600bc2b08d6681f71ac493440b186962d1a054c73b22f61cdc00292cd03fa4c5c016850b00a64cdc398860f0152194c68483992a861cec8bd8cb100da0e5c88540a98e761cdc00292cd03f64c5c28582d30186014c398860f0e1e04cca5f957301523f249bc84ef09ea3afc0bf8917164601ec22a40a980a61cec00280c30e6e4b340fd8133297e55cc0448303063240fa044c73b22c900be4a2802f164e2e3c4148b4e805f0a84afd4005805a0b6c02987310e6e1cec307802f01525f4c0028a910ca611342d1862b0e96) (ReplayFast.packedGroup 6 0x5774a8985a0807300d485282a50071016607d838880a302ccb514035859a00d401c80350c76016405882e90162026423a863b00a200d403486bd0046049481c80ff008a0482058c09901ca18ec16a800f0501026602c863b013201040548023079e0a0c36040a983aa073c2e4409980b2014401a80690c76033416b86bd0132008c13e82e9024a13ec1e780450cb2019c33e896925a1026631d84a101b1016631d8035004609c41e7805906320a0c8734059806a18ec10f4051854a00d401cc03d004500d601a80850c76044c74680cd015241a40288f9d037a008cc5f842104ee0bb481284fb00f620cc01c909e80a3033401a80511f7613cc08e4051804641a406681131d1a01a405486bd0842242444088f7251619fc85484f5142100e653281a4806b18ec01a8039013227fa01cc039053623d40288e8c8073103c31d83cf28a609acb3740358c7600d474682d5019a3644058800f20ad00d6850863b00723e74039803500d20a9481b8659019a0b3405482d70d7a008c81c83cf0cfa55b420584750e82121443e90890f6e1fbc02c92d525ad00e631d80ff00d20a9481b8659019a0b5c35e829b007219f43a0896d090901a606690a700d2008a058c63b068e576a034c63b019a15f401e83cf0c7601a4166828280d3033413e8ef6807b044c034833b016200f407440b181d201a408982cd063e2754b2880b081d300141e78113059a021477c80e92e7659447c54069822602140978069000a3be468980e981d204b417a4069822601a409781130b5240e46d183d30602452c13e8eb4825f04bc089831b07a504be1e7803d025e0c6c0898df0825f044c1669651103900f60a286ff0c16021401e8113059a033435e814707aa0c6c440830911ee04bc99b8331226104be753928d025a04ba0a3c145079e044c0668085090e3e0c75380cd125a11d4166822d06721fc44874145822601a209dd22508224802096ca970062226a089c28f0562044a04cd0a10276105c04c40a98bfe02a2089c0cd0225048632c965114f219f2074c0cd0d7a48c477c897b224102160748f4f1e52048418680851e8904860908e6c8247001421a41219e5201cc13c8e870e763d12042c1210e760f3c7948e8f1e9e021470b83191e25048679481211e260c647a741219ec213dc074cf851e9e0c6c79440d781ae16240d580e928aa589426c81fd0f722a14a168b7f2a3903a60748a53024103a607485892d4e54440d580192fde1d1427094d927e61834249814502ba030caa58f59247a17dc04889868243048427796ac824316249ef81f90e1e01b437f97892a8a587cc00874b1aea19cc074c3511cc5035e2c484571eae035c25284ed0aa5037e0d5838329ba07f4a1640db8436089c5da40d9a6d6008a066c6850032030c5f740a181861ef204ac09500320bea04ac4f700320bfa01bc3970421009e572835b1549005e1368ea8801302542b08037004e01cc00b80090c760b2c16993e9019a5274c368a13046a036416880a081b3008c1e780731bb2486a066c023079e02542b08037004e01cc004863b05960b4c1a397d30142107c40e986d2f29028606c80a10d4630044978c148143028406684b118f9036616b979705c503360508b5318fa0614afd40a1af12196a04ac0090c76009c039801705960b4c01b82d7012a00643068126812b008c1e7892d095a04b4040800680130d4414d8027019a108405089b100e6005c1698037021a09f4bb78f29214e590cc3687c305da3a6c1a2908910fa06e40048095013640dc30e87ef21220fbc33783d3095e39947c340cd804e01cc16990a52ede13ec8da835f06020baa050c02700e6006427d406b861a46d2028c4232141005e013807305960144b289039002e037c0138073006e58bcb298027006e037cb17829b00720b5c78d80050c76005c15590a720d20a9416982cb019a036c0354051802e0aac8539069054a0b4c16580df019a036c0138073006e0b5c028863b2c5e001478d829b1d1200e4035c12d014212143679519197e0d9a028c02700e640e401b80db01be0b4c155801720d2009c03989ff1f0e429c06182cb019a03640358051004501ae09185170dbe28ba028c3cf090a1d040ec8d9e802f037c0138073006e008c13e83cf05960b4c09182ab00a261b400b938f09f648b4096830708fa120c28b80e90a9a489a00bc02705ae00dc028986d02460b4c1658023079e09f413c80df01b602cc039800513fa284c0359337002e06543928121103a0da48d84121883e5f4c291812d2dd20e64036837103f1014613780731be240e40028050823b3ca485384892145026647a9088804f008c08e8099079e00dcb248e8f0596048423a802709b634b403192d7038e564204cc11d004e0f3c01b81211d1e0b4c69689b11ade61b404c8a7905a26424443880b021a3d141e480c482770dac85041339d7e0c34766411d9d1a057c0028ecd05a61bfc0a390390602579c75a4037810a00dc21e986d207100de04280371d1a3b34002813281430a6c853906921521d042d6403786a20b2c042843f198a0014050906921520c7401b8f9c814309bc87380518636440a01bc03701b6036408e812310a500de1a88085006e00d416580a1081e043414d824300a20f54443880b02763ca47ce80c5037a41a209dc085059600dc09d96510162)) (q (ReplayFast.packedGroup 6 0x2470b437b818631aa1b8c0092e9d0c9e061832686db0024202436b801225121b3c0091c350d860048cd086af0024376434580120e1a19dc0091dad0ce60618764863f030c4df43098012504a183c0090dc90bee004865c85eb030c4ae42ed81862552175c0c312450ba600496d885c70024ac242df8186223216ec0092b650b6e061884285b3002416d4239801208e216bc00915610b56004894085a7002449e42d180122542165c00912990ac60048ae0853f002456f428f80122a82142c009159d0a0e0048ab485030024563427380122b52136c009159909ae0048ac884870024568423f80122b6211dc009155108d60048ae8845b0024559422380122b9210fc00915fd08760048aa48437002456b421180122be20ecc00915e907560048aca839f002457d41c780122b6a0dec00915ed06960048b08832b0024578418580122a720c0c009155d05ce0048aaa82bf002454f414b80122ae20a3c009158505160048a9a8277002455d413780122b72098c009162504be0048ad2825b0024583412580122a8a090c00915d504760048aee822f0024573411380122bca086c009161903fe0048aac81f7002457640e98b0a0782071c3f52a39036e3a180d9800a1d1a00bcea5000a036476380171d2d0366816817280af015c6ca40d7aa421572058c5df02dd02ae51793cd0155022607581f52b55016611480db27be31f202bc0050f49006e00d8bcd0112015c06c80b103f601641cb8ccf31ae0a9c99940b18112036400d8bcd00ae052c667839700b32db402c80b100365f3c044805701ae0b4c57e40d9811231a406c82dd05be27c462540d980b202c400d8bcd18d20e2c6638ccb255a219c41683cb16d9006e0448057003631a4a2f84d700ce142a00dc0d9196a022402b80590036079407187df327e26a400c805527621e6a071c01b00ae07940598b6d00b2331c0588ccb01b232d42b18ccf0f9e4d5492b8afc8037038c06c8cb50112015c1c68ccf327e006c35780671259038e02c8cc70162332c06c8cb50ac60d84044822f00ae51c4c4894e518950366044822f00ae02c46658059198e53cc1698b6d18d22bf426a8ccf0aca0e3406bd39d00f63b42044c0b1199601646638089199e15942608c7e811302c46658c7f00b21ca45e697cf072250d202bc00900b2331c0448ccf0ea202c466587cf0ac22bf41148057196a035cc6c9495197211042618c1701e2040423d802281af016466380b1199608a4a9a88dd102607cc06b811880af02c466580890ac2166c02b8c7f0d7650d202bc089199e2bf423a859b179a0164663819d0162332c1148a4b149a54d446b88dd11c6230c40982c92eca305c01183a101e204dc08b811900ae04c405a80b9276a0f1a044c0890b3a2f342cc8cb5021a02f4042870f080a2a5a06bc07b16d902c602c8cc727be2f34c0985610b1a163c65a8ccf01224c0463f4091843a0b641f4839509024fb202cc09101b202449ef8b6d01ae32d40448bcd016202f402c8c7e81af024406b80d9b056333a06bc089016231fc3e880911b6e32e4079893316d902c6bab80918122332c04c8ccf01ae022465a83af01622f32048cccb012231fc06b8099199e160406c8a53179903662b991b281af024463f80d7199e160c3af89a3262a2f3400c838b077631a40fd82a70701035e0488c7f0112332c0588bcd29f60e3c46b8c6925ca0b24aee8c17050e03c4a3095071972533c65a40b1812231fc2c281e10a15024604880990726333a04cc5830889024666592b3286a15840488099199e1ca45e689b9196a115cae384d9198214a45b640998122022466582290fae0ecc43b88df29f627845e680e3196902460448ccb04521f5c1d98877102a237c9598cb9290e02cc0488ccf29f627845e680d7196902463948ccb179a26e438b82848113002457e4059979a088c3e8876f07561aec1d9887700122bf425b8cb5282201640798cb880b3088c3e8876f07561aec1d98877105a2f3474e8db7199615ccc78858127a631a2022c1811fad00f61149493256900e60048090806b044c01183cf019a026435e80350e3a00f404480d8806b00d436b86d10132008c01c80cd05ae0a9402c8045214642a48539069206e03a44b6877719da42441b08680808b0a9404c80230d7a011405880ff22423e3c07d8659081611e409d867c81ff02c402c82a5023a0c6c01183cf01fe37c208ec023008a0f3c01c80cd05ae1af418d91b3222a25b432c8d510cf902c604c80cd016246da07fc40b188d03ee1668099007200d491582f5241e3e3c19c80a50932546448740e98132277206cd0a720d242a43bb83d88113033414d803d1f7500e601c802280b300d402580350e762a5a01cc145019a1584044809900b200e406c80350dae1b4406682b10132011435e83d911360db47534099800a00d2044c0890072011406c80cd0d7a3f5c805877b07b1022601c8035029e0c6454b87dd011100e606c8561019a1af48538a1100725e8c1ec403981320a9404c804d01b21af406690a720d22a3447c8885079e00d481b80050cb242a401c867b14c2360a06cc0cd0046120c85380cd0046120c8db8035000a02c618d9230813303341568035000a04b41884039819a429c30183cf04763a3201ac0cd006a00e485282ad236a0c3418c830122fe4024139914a80d3) (q (ReplayFast.packedGroup 6 0x10be01a8bea885b00d462b4423806a30b20d2c0350349065601a8194828f00d40a34421806a2efa20dc035194d106601a8b80882f00d45a34415806a2c9a209c035194504de01a8136826300d4098412f806a04ba096c0350259104601a8c50881700d461b4407806a2e82202c035174d0fa601a8b86878b00d453643bd806a29c21d6c03517ed0e9601a8998874700d462a439b806a28c21ccc03516bd0dc601a8c9c86db00d46114327806a335a18ac035171d0c4601a8caa85f700d467a42f9806a33c217ac03519ed0bce01a8ce885df00d462c42eb806a30ea086c03502190b9601a8c3281bf00d406f42d986620bba060c03501822d82166c035000e2e3433c8b8a855708e4429401d803a0974151429b85363a52154c2670eea3a5214dc77704cf3cd4133842e819b1754066426981020492123c73b087d08ce2b8849681df03bc08c415980ce3d9c0ac42319d9a09f48da420785b20af407382ac838700d4b1682d882f359249ef837082730a6c75f81391f92415c18c802082730c543ac4117890227b2088c7250fca04e43a3410780f60d640aa81070222088403d804318a6058c0c4881f25ca215c08b40af82aa02ba08bc46105923092057c0af1fad04460dc822100220e440d082fb03ea4f12083c397037201ec1bc80af89723b32008c007020e3edc0c381170022320c03d8221256a045c0578c8502ca01ec0e18810802300d41238011022e02bc642817927be061cc09816500f627342208fb7022215e46468c8727c6231c0e1c823024d05e608b807b044202bc642801118ea00e40d38c83008600d464588033022300c0e1921927be05e20e1c117015e321463a81a71906088401a8c8b0086200cc08950f180505e625d81791d99044609a858f04d102be0578039022e31d403f81070086250c76640af815e004494084c929ce0f940b88c83020e061c08b847f3056321c6469765119222a46a08c8b29660b342728b01316d041e9ef8010815f3104008811708fe321c00381071c5e08840b18233040e02bc0888c03038620341188863191a321c0c382ab050e0a54a238c5c846316440f241c3800e38bc08b8c4102c6004423f81070442321c0888c03022e18a495a8c8282230e7c07893df030e067415483a3109e216c23040af9882001c0b18e2f022e02cc0888c03015e068e408880d10b64b942304111802211fc0838117000e08840598111101a31047178233040e058c643839f05ca320c07981c3033a068c0c38c5d04621644a7042e5802211fc3144111822e0444079862919050aae0ce8c41073e045c46181c327c603cc2208e6f1905081e0b18206846760ac0084207822e08840a78189191a2084970801108fe321c0c9823283230f9426940118022041c08b8c890452064464192b51026237415592d3040e322c9cf854700460f9431d85b0840f045c39182293046081c646835f2a6a532464342ab822e32241148069175e16ec646856104d106466448107000e00d464587d303220fd46428fb7328906466448117000e00d464582a71806041c11482ab2cea024c46d81f510463edc0c842aba472045c01a8c8b020e4b4c3d687232f6e627c0ba84c92a3a321cadf81cb19a63234c1f97e88023041c0038117191208a463a852d008632343e780111bb623746418813023203c460182cd18ea3224645859f2a1d0a9e157817c848f1ae416c4051848e1104028850e8543110414ec0e70a1d09a65b38d9284c302cc105425f8cf215a424641599cea0eca066c3571d99010e0ac870f008632fc3ad87611f11010e00c80cd0085089e50d8501074a0a741754219871a0e6a048c56b0121081e328826083f704d42a8419f826a252202cc22700b105f601a82d882cf019c1b64159826a0b92095c03b02b1049e10c8e7e820f041c08b407d80fa05f206ec2070789035e33c9222818319e45af40a1882615fa04ac12b020901a600c82f900d2025417985e52e12033400c83ad0e89025609a8095003e01a413485d9019a006401c8126812b0a9c00c813500723a9409a8069019a00642d180052fde1fa2034c13500d200641044069862201a40668019000a1bc4153932d23ea286cc6882f5012a59943cc840705b1025612f82d881270ef4a964069819a00640348093026a3d743a2409380d200640504069819a04d40028613003247d415583271dbe55e403484f1254a185404a84eb03ca1c547b18ce1073101a630980cd000a00648fa8135064e55e47b282ab265a0a9c150816701ae29e4034866d01260302034c613019a55e415380050032139c2d080690abe0fa40fd863081af02148fa932d2ff61c8c3a387e501ae03041b494a081af5fec0cf860724d2100c10381ff041a61f406b971d01b9059e06695790d323d9400c91f50a16059c1f48a79033e5fec934825308063cbc43543e9b0021b9a188c01906210bc61278cd285df0bbc178801f2b890f8e3938d2081bf028c16c40c396de01ec10f40278186037a004c009004d0536061814c828700240a143d98012628a101c0c30405022e061808a84c3030c13043d5818629fa1e9c0c30d690f2e06189588793002425e43c78012271a1e2c0c3178d0eee0048a548767030c7b943ad80122722145c00905150eae0048cfc875300245f6438b80122c621c4c00914f50e1e004846686fb) (ReplayFast.packedGroup 6 0x9bc10340d389d610fa04fc069095902660348ef681230ee412c405d8c863a4a001c4b7120a249c9e540018002010c116400185ae026400380d303020004034809f00ba1dbc33c80910b42396c16481750005034ec15822d2602024604c800700ba03fc00081450122049204cc0990646060204cc001028a02640928391013e50d204cc099013f017407f8001028a159c2b68181305608b204cc09901a608b404f93d50301034e3b0949a813f0b5c16481850d460e84001409d87b6028c3f2943d13b208f41e998d106fa0cec1fb8a41021607ac14882ec8007017407f800106d60b5c3e9814531f2235c3f295fb2176000c4304099851e00040a28043045a4f54414818080bb0b5c04c822d0f9a01740c286a30a6e00040a282d305aa027c0c09301024a0f1c1ca93f7281e06ec43b886f0cee19e433a88ab25ca218c0038db7047603e4a3092c5050e0274aee94cb051e1d341f586e30335027e16b8099045a1f3402e81850d4600040a294fb11ae237497288fb013e20a414781b50ed60e0414380d325860adc0af827704ea0dda069c2d7030a1a8c12882b6813f00040a294050249017602e80990459017602e962d051d017602e821d0002051404f857505ae19e41c79755124a23ecbea82d680bb01740c0857905ae027c33c8001028a15d409c409f80ba0604238800680bb00040a2940505920492000c2d70002027c06993df00ba0ea4394822d024a0e4c0c0962d051e1d4c03b800727ae08ec35085890fa601a49e092b310ee21bc45583eb004e0a740b9844131cd027e06980010e5208b402e812507264f7c1d4818100d20b5c0c286a32782259c43b8585000e22ac1ee829d2d1a08ea02ec0010e5208b416b93df03021f4c1648a5331220614003815f0d4619e4547884a8003037406982d700d2000433c8949000d00069ef818101fe15943a882d700ba1bfc0d587e5013e60a4000863b211d027e07f805d0dfe034c3a893df030215940d58a3d02be0e7c3f282d70fa605cc38d81db03be166c1ed809e83bf1d449ef81810aca06ac02e86ff147a057c3f282d70fa6001c10c828f0352028c781837f041e0eea0edc69b07e106ae9ef8181024a0ea41c993fa8003034c07f805d0e061c049ef81810aca103c03482d305aa0b5c2828535117622fc3f78eed1106077c0d584af08d20fd439381ed0bce298c000803f07da3dbc90281db1fe507b637f81ed09ca13a489e830b1fd507b680c84ed23e5077e20784750b360f6c1e891f2835708ec9ef818101fe0b5c3e9818d000d01769ef81810aca0174034859b245101769ef81810aca1d4402e81e905ae1f4c3be892710da4e3426488df0b720ea40f7891d01a6001c353823b08d205cc28483e682eb1a8c0c240d381a60376394822c81a7100c48288ab11be10d40f683f9045e4f7c10e82d703021f4c03481752d2616e400385610aca03fc0d5802702e64ee411d80dd08ae034c0ef417587f21f9447f88ef086a07a49ef821d05ae06043e980690b6e149c0b98175000e19e4914858501fe1d443be86ff014660a20bacea10e4623f4431890510da08bc2cd802701fe4e3426492810a42057c102817506de50b41478d8101a6517a21ad3df043a060416b84350a4e05cc201890511be54d44d980ff004e001a21ad3df03022ebc46e88fb08070fe410e93df03020b5c1648a5103090fe60928729045a4f7c10e818107264acc4f094350a4e001c2b28173004e03fa1f3c0c90d460b240c243bb845e0b5c1648a05030a03ac425419180e606421bbc35d04810cfe99680052fdd03be03a80ee835b02f40d642df82c6068a028c0f30fa60142149c3e7052506be220850e81bb50dc3dd858903564ff422b942d035e03720efc2df03bd0b6e26180230882116c22c83cf292a15849bd40dd81ba0b6c26342df8ab213b425542bb89ee10fa120c0491d7d08f6c139825059e0b7a10fc397077508369219681133507c6106833e83cf0fe41e540f5829e03d20f1d30b11b2228485d869d0aae123209cc1352451012682b849b009200b46b7807302720f3c25c83ab03c60bfc27c867103cd068621a803881b708f4120903a81872dbc0618da1011233340618347262d030e0618089199a1f8c10f801b01b232044de8877105a4d9cc098bcf06d215840d081f129f903660449301199902260618b6f00361f4c10f82bb1bb6024c65d81f5285e087c0788c190d720d1c114801b2cea236c45c84030fca036466180db0e26022206cc72301b10aee20187e516de0aec391837708df0d1c051874686ef00e475f8b6f0036087c201835d189a188c1bb40d981b2277a201cda1190206fe5b78039018606fc75f43e1841605f21c1c47525210dee3d3808d1aae1b1a0dfc46f1d42006c3e9821f044200641a3892f255e232ca9d803d0ac221cc05981f501e232ec4118c190312053c0df8bcf2c321eb41c1872b080633242b18cb706f6140c255845905d90dee35c83e106f511be00d87d3068e330c0619944840f361488041cf8036073c9898c14806b00d4103401b806a006a0e0c035038111b601a87da88cf00d453b4071806a01c2230c03513f9074601a81d088bb00d42d1402f806a00ba22ac0352dc1095e01a825685af00d416b42b1806a0ac2226c0351815111601a8b3a887b00d464a4439806a2df2218c035184d)))) (q (q (ReplayFast.packedGroup 6 0x42cc29d40a181ce021203ac17d006a01d403c807b014a08a408580c9006614dc12b801500d2050c58d839912ea2d5ca9680a127ae23640768011114215bc33c848d091e078c22083cf025248e40f3853a8217042c01a40c9806a0324085c11300f62d82064c17d014a00cc06495090ae606e401a810b27ae00441d7962d070d042e0dc825702465a8c0f992e2819306e4092801102fa4f5c0644033806605f207ac2570622044c6068f492a5900ce019803501ea4f5c008810b024a052a085c07b09a103d600a80332dd20abc01a8537014a095c2e088d71146032403d810f16362d841cc8b57035a4fc400884411d6e21a417e8b4a819300d4052819502960d9c11a81250d420044afe827d0b0242ba019c0350a6e029412b8015037200cc1d482d105960654089962d053e0e743a980f508ea4f5c0628235100a170435099350fde222446b95f3019219dc33a8117114618f441d83cd096503d63a9819500220e3403b4033837200cc29b8257045201ec2e088dd11f62d841cc962d16961d4c07a8b5727ae00440ab807681eb08a435094f7326a0efc5e48116806b029412b80350452376c0be80f5062210f49eb80112d26236c46e8823102604640fa8f5b073103d6052810b006a05f408e82571bb608a4a96809311b607d44118139002216249eb8b5701ea062a09cc0a5006a54b446e8813022a008c03484872445047612b8ddb00d210845dc8bc127ae035e06b8010806b042c089814b02fa06540528015023a16249eb83a9046a1a84c9a95f30c7600d477e877b1d9900d6034800f006a287208ec0a52c5a0a7c3a98195002219e41c68dfc821702940dc810b032a044c1b38eaf11ba23ec0928011023a088c3218a512bfa09ac35093d70469049608981950372029495181c30689047620780a50216044c75788dd11f606e41b3819505960b4400a830708ea05f49eb82350d4264d44e886770cea18f408e83d110fa20ec1b0874d0e026282091d62d18bd04761ed858123d9042e0528257002a0c1c2e088dd10260454059802f0022040e01183cf01ff01a473140b58d3e0f0c3fd84cf106d029600a811d020631f420d80ff060e010c65487cd3022302452c8c930c8601fc0528011037228b451480691c82008c9eb84c306923284bec8441033a4f8c9c988c9119a02e405a8813105e4a3c07781532769040e08580151cbe04740818240821700545ae8347002a04740858c9301e603fc183841b00f60554a48835f273e20441f2882329ce06240b28c9a821703fc0dc8015083604740348b5d1cbe01ec120835f008632a471e800300225edc64d8165024e2084970819307ba3282001c7cd0cf215d4001410380f62d7207fc103002a106c5de872919521f3408e8b5d044201ec03480ff19264ad40db880d0cf2228c00893bf0b360a8207fc01516ba047403d8e5f04820d7c0078bbd0e5203fc0be4103802a106c5de872919521f3408e8b5d044201ec63e803914b260446498c0902060d7c07fcecd04b606a407f4103802a2d7408e803900f6397c75f40ff92420cc425d40dd9a4e35040c892b4819f0f9411b408b898605f2017c22904650056017801500aa088c02bc07b16a5015603f8268805f0c8c02a801530560044017863b0c86088c06180590f9a19e40db8c7727be2ed405e8f1d2906109c2ba880f102a300462d88a111de241414a848d0d8e11043d38655116e1df2017c01500aa0044c15802f0446030c05293df176900be00a80550022008cc1580cf005e02943228f1d16c2120c23c880d102a00e44618905011a2404652857908fe015c77e402f804600541e7802f0116181a017d82b0226004402a8679038200bc77b40cf80460154c1580cf038200bc9ef8011079e60ac5e086791aa5033e01180151dea022e0bc80690115029633c864481170f3cc63801080af14ac64f405580aa104c23f83710af2015c0088195002a006c03f982b06224f7c01c8399084214ac227405780aa104c00a801b032a36dc21e839908fe069c1b84055832a005400d807f30560c4401c846d07324f7c210856d033a0154295837106464f7c210982b062206540088f1d101a230c41f976480ab4f7c210982b0622065477e858d002202f41cb9392804b03ec6488b5b00f64e7a00ac0150646004200ac475026a1f8c02a93df004a0b7417180570b8654c43da81ff0116005418483d9087e10dc7e68bfb01b9005600a985d014a0f4c38588ed01b9022ec3d808b05da094c6a4405786a211d49ef802505c61ed49ef802508ea015c06786ff05c6005c104924a819f11d4020824680af015423a93df004a0b8c3f1835111aa10340208436804b0d449ef80550fc6040c23a813500ae54c490681ff2b7e05f4c3d8e710d721c946758667004a39d41768d0c80af01543f18103026a015c46a80ce81f31a840c640cf88ea48346bd846b038210da02bc475026a4834235812280ab040c02a84750e461f8c0b88c1300ae49cc09a8d5b2419015e23a87230fc605c4609813500ae033c233920c819f539c1af405580ae033c9ef8054819f1f8c1af94e702ee119c6e2405588ea0b7402b816f00ae05f408184750e461f8c0b88c13026a033c02a84e72d75033e3f182cf001e11d43918171182660ac09a927302d20c7c1f9832925a20e1c06740dd88ea070423392d10e82) (q (ReplayFast.packedGroup 6 0x9049cf8547001e552204bc72301c5021602180a5002200d41148257011a016c2b78085073203044b3944b0f4e2cbca15962d02ad02160528011006a08a4046805b11ba204c46d88230ade010c042825700f60d6492b8119016607d44e0814f19c5023601a8043006600546808b611cb2532403d835f0481021600882571222021423280bd016d021611482571c0616fc2108bc10cf2512c4b38b930f4e50acb168104806b00cc0528035024201562948000806b0294019803501f600fc11180430226005439181952a3a0fd41fd83a9046a1a844b3801107b6593453982ec806b00cc0528035007e088a01ac0350296067c01a814b0086044c0ca80a504ae00cc00a80110cf205f402a80f9046901560088751032a0ea400080770a520e34090829f25725edc12a82950dc100fe2968000806b02940218113002a0c1ca9a88d925c2064c0004033808602940198035007e01545dd8ca516b601ec0e24055814a095c00a80352dd200cc58185bd11ba204c01f8055010a10f4079948f0731021602a8311014a095c00a80352dd200cc58185bd11ae230c21093e300b311040454055807e029412b8015006a5ba40198b030b7a237440988d7114601a402a9487051207dc05984410142004202ac055011a00fc0528257002a00d4b748033160616f446e88fb1026235c46188db1126021404d97d50c8601fc21584871236016443e8e4727c502160528257002a00d4b748033160616f446e8813007e03bc03480850fde21f401192230cf2641a042c3ef11e618842584055a3fa05f40528015006a5ba401f808504ae00cc58185bd11ae228c6a0808d118601a402a8bb927c65d9422084c92fe2487c2d080a101ca5e5453097ba80ab02343a880a5006600d458180152dd2095c03484c30882264c90f92230b4219e424c8054811b00fc0528257002a00d4b748033160616f446e88fb11ae228c51d8a37178203d404b8c9f01aa350428a8c970996130c03484411326008c90f9223011a1d5c1a485a10c7a0e0a06ac0a501ea00d45e08257002a5ba40198b030b7a2374409803f01de23ec1f280d514b2376c693808900e6134a06ac3e5146e095c64b92390882264c04687550eae18fc31e86430781025e01f80350066029412b8015012e0f94a738b61069e14bc622409781ea095cb748b030b7a235c4518d41010a325cc0c8088810b01fca8f403f822606540528015006a00cc5818069007e00442d08679246900fe01980fb006a052c0528257002a5ba458185bd11ae230c08993e3088223649708069014202cc1b08d24806b00d40dc8033014a095c00a8069007e044c07d838b0b72235c461808501ce025c064c44101435a7c011409788ea1d4420793e103d20152042c0a504ae0054019803f071616e446e88fb11b2228408980fb012e01a400886790d8e05f434d86a1046a035422095bf04be0984669403f812e00cc052952d11ae237445188c3102600fc07a8ca5010a00443c181f7192e042435c8963014102de92b8b60814308a412b950b18ce5d9c5b0874b292207cca4a4085833e00d201fc0350066029401f819f0f0500fe04b80a52a5a237447d8075006a103c0dc8033007e028423a80e7016e03b40118df7010902dea9688dd102652445ad40a18452095ca96944b180e237447d801112ce0efc34d8c91014202cc92b8b5a814301a406a95bf055900fe04b80a52a5a237447d80750452204c07788d91142235c4618257289600d4207803300d202840088967077e1a6c34e817d00f202dc50c8023010a00fc04940b7802219e4a9688d71186103c06480b70176035422095bf2a160d341499122819319e47c640798cf208a44b3869f0d3a02cc152825f0202495424780db088e07cc03c899f27190286052806901ce11d43a88229081e06e402a4097806a103c0dc8033014a095c03481950622104c0e882290ea2025c05281950736028492b83988143004405282292a6a237440980ef081e02ec0118093aa6a235c461875108f6121c29e93e118da56ec3a440358066029412b8035012600443c180230b72235c46e88c3102623ec05081950622104c114807f0136046423d81f327c10286bea8679090e026c0894093806a00540dc8033014a11d405081d1071654b4321807f11b623740498893102623ec076842b01363444bea40a188ea00d40dc8033014a095c2dc88db11ba224c40988fb0142104c65280fb0c8601d403f809b012610ac076878e814302941c48475006a06e402c80a0813701fc08a4059814a095c2dc88dd1026236c4498059032a0c4403f8751256a046421e80eb03e603c40769495089a110435c84c707ca10a421286410f1d016605282570b72237447d88d71186190c52897d52be61a8402c82d10596044c062826b046a01d440288891dda114429e950b0992132c14f81210a3e12ea02cc6432be61a7435085b911ba23ec04688db112601fc049842b03e603b4a4a9459112a569a01ac015037200cc052825700d2088c02c8089031e31ec3a88035012f11d4073805480eb18fc33b86c480ab008c04283491bee025c04d9494806b006c03480d6806700d4019805500af01fc02b4055806600d402a8222806700d4052801500d200cc064810b00ea06540a583a9014200442b7930b0cf2236484788a104fa12342478441079e) (ReplayFast.packedGroup 6 0x4ad4ca281f50862108c0c492b9029e0952044c05700f605f49808039004602642418679090e280c205408780ae2cb45fe8359042d015e0be80012602090c036804304e6015c02c80890146021a044c5730aca0a0c5298284810f00040be9301048601b4043805700b204bc3e985bf11b6208cc68828102c60d4c0c48127029e3c34141405782fa010c1399301048604bc33c8967136615bc1a187ab0f4e236c37f807710b6028c52e828102c60d4c02b408782fa010c980824300da0004097808700b201d433c89670f5626cc2b783430146236c46e86ff10b623ec52e86c50502058c2194087806607540be80a300e650f2042c5730aca2c545298b36800706e461c807f0005020e1f289d881033e8c7d7826f1cf901fe61c8397173d01e61388fa680eb09cc03d8b3c80db08a4112800080b309b40038059030e05f405198d1020d01660be80592602308202cc26d02fa001c03d836d0fa6010c2858c250a3601f4ca28c0f183a1c8c0748c1f0aca072c4c784c901e65ac460d4057860a0cb202ac15906bd00fe14d97a0807b0a941e585a70c3e0ffa01dc2bd1d4900d66e08efe806701fc0408000804f1dbc166805b000d0096278843e80130024008802500020d6c3948131033e27dc096402580220094013801106b601ec394803300221f5c2da835b051621dc40a8873104601ec120822b037224cc01e80ef022a07d4076818900760d7c06381512f6e20141de83c50fd900ce49789f7007a158c179809705f5009e0088729004a14a41ad82f9033e27dc19340258e520c549b7819f000d0056000852903490026004801b0a5a149c000807f0832004401c8729062a00941aa835f125e53242b283e880130054004803f00aa06f2004c015002208ac000852d00121ca434681bf10ee237c4d981d9004e54d41084015802200540198347137a21cc411892f0ac201a43eb822b007200d4465953b016607d41af928103ca053c2768189013e39ac003403580220d1c49785b5006a0d5c0138729010500d649789f70ac601ec03f81bf249a2da2019c01100721f140198035004a01444fb807f011101461aa8010806b00e41ab80071d7e14b4bc9403380221f1401c85b5004e00940418355125d009600883551d7d005600885b500721ca4036801526de0e4c1aa8caf26e63afc0738024802b16d4008872900da0d1c4fb8caf137a21d447d807501ce00441a3892f0e5216d40dc8015004b040c0414015868e1f5c465953b01da1e3c0114011810a029401a8229008600cc00a802503f23404008805116b60e642b2932311ae237445188c3102603745ab819f01162d0458d4051808600540198d01006a029403d852919320dc42b29323131e235c0f980f311864f8402c82b88023010c00a8033004a34042318085014a00d4114825700221e0c028805b11ba204c077805700f614a492b811919320dc450f80bb012603c433c834d2902301202bc035014a08a4021801500660094680801100b6237440980ef11f6236445088d7118602143c1846300d22d6c1cc80c100ea4e841a180790c761bfc3a2800f07c23a52012c085014a00d4114804304ae00cc01280110f0616fc46e88fb00a2015c5b0839901824e841a197d50c761bfc5a987452f6e0d7a02bc4af014a00d411480430f06095c2df88dd11f6204c46b88c311b6216c008803300f614b492b811903e607d407880870992015c6528c7b0826301cbdb89670986310c3d595bf06a60bc41974087806a029411480430f06095c2df88dd102601ec08c80f1006614b428f84691ada300202bd38d0a8214fc1bd831080a308a43c182570b7e237440980ef11ae228c00880570046103c028807b24ae4ad405d8c91192e2864049405196b60e640fb8b56804b029401a82290086095c01980250ac201442df88d711ba228c4098057010e0e6406e8b56810f029401a82290086095c2df88dd1026235c461808500d201ec95a8119022a324464b81f3016603249f040578452015c95a8b570a5a31da028c0250b36158404280a5006a08a40218257095e08f402b85bf11ae2374461881311f603bc08c811503e601445b08b5b073225d44bc8b531636072c9f080750c865f5405c95f50cea02d42284051806a08f405282290ac2010c12b85bf11ba204c08a80b3023203c40f98085006601a4296808918f630043a882da804b02140528035008600cc00a8025047a00e402b808d1de5009604280350086005403480250072015c0118ef3079e35c40434025810a00d402180a500d20144124802500f6084a012c043014a074401a822904820d7ca7383e5273e00942b28c9680a308a412b85bf11ae2374461881300a201ec95a8119022a324464b81f3016606bc9f04051873201445ab408d831e14b41094085810a1604046872329920ec41af833e811b02340428581014a00d4114804304ae00cc00a806903f20f74647809b073225d44bc80510ae62c6c14e8441277e065c45388ad114618f40be8855102e23f4b1680a10c7e4ad4a43982d27b6055c5a586ff04fe19d4190832505ce04ac41b40a1814a00d404d8399002a0214034803303f20f741ed8c8f0b02023402885731636039c22f951128065acc26f831f1e5e1d149b4800f0551026e0528033010a005403481f907ba323c1ed8035045201ec294835906e2))) (q (ReplayFast.packedGroup 6 0x2daa00ac0230496093401c833b002a01cc1e78021061a0c641808241001e10041db80291b82001401b8047175a07c407b83c900af00e41ba83730a02085439782c105d205aa023c0791d9500de1e78039026a103c19d8cfb1e163f043e191491102201c7d882bd1d320b82014c039026a0cec382804706f900861e7824b049a00e409a840f067600b400a80211ade1c141d5897307ae221c4058029001e00dc023c545038100de0dc824b236a046c13895712afa430c872866f067900a60258dc280430f3c03980211fae0c4c1208029236a09c40d0986f21cd00a6051800e804300e41e48015804600e43da8065002a00142d84015802a01cc120833b001e1ed41db806100be00a402080a9140a3704b2780212e3d00a63da806500be00540398241001e0edc02380e710a63704b27802107c5005600a827b00d500560e08047000a0d1c0738ee8800301b40018009013e1584a34800106ca05f435187d300d24c2cafd88d725ca005422982b6802b0d1c001806904a209dcca282ad050e518400a40278a22066200ac35d043608fc11e81c68003000c00480690002005448288fd102a4b9402c8952802b002400080030fa601b4a2593232ab20054428881512a6122400380b306a20024000800300da1f4ca2593230ac2027a00ac0090002000c3e9955901e201a498992c1050e0ab40be80090002000c03687d3289601b42da804306ba2d24a7d802701ce2c5a004c17d002a00241a3834b0222105a004c01502fa010c18a87e50012000c01482410a1610541cb804b31a24cb46e890de8053010c18a87cf000203c420c83a506ba105c128816d0e3600a41a0885f10b221743d386a511be23bc42782b5006e10542328397011d00de03680e92a6a0fa200ac17d0012000c0368037002a06940218359026245ec02b835d028e04dc014885f01d2237c065810c806f05f4001806d00f6010c1ac824106ba016a004c00300da01d401b80110fae0d6c2fa83b510ee002440a8043033204c44958146806f1c8c03a800300da010c3f281cd00fa01dc02d8131026e037c3e782510e7e3a84b848063028e20a40aa80370562622c0864063808604c4074810d04020ac4031850c80b7066440988dd05be0bbca9a94fb00b60e8c2028a53082101f63f2872308dd01de391804b0e8e1f940be407582fa1c8c03e801b00ee10e4001806d0086073418a84171b52214446f953500b653ec1f48075000d01f6001800101e201b40198119102623740be80430fca0c54a9a94fb01460fa420a80e90e8d01de391800325720fd423497b702c207f420b817d000203c403687e501464b3439f8347034613aca26407594a61052031c7e501461c8c39f81a9297e08bc164844909ea077202cc9b52625015e1a3817a80a70b24001402f8fca018c14c400382fa015c980804300060bac03a8c39167a1f4c01780591c222e8c285834706ba085cca28bf9018630bc0b180e9186a158c1469257131e053c05980f319ba4ae4614402f82fa4c040218003187201b402b8b3d00ea037c017824102fa010c1ae8bf902c64c0461c82eb0fa66514617821701860f6c11e8c29256a4e7c40883e5104610ec3d6812708862e8a017c04300060d6459e400382fa037c0018059005e11140298b3500ee01f401c82bf166101f69808b39033e2c5404e8829165901de017800300b2037c0398033287a2cc2029c17d000601640179301167202140368057088a1f3406f8a590d4203cc5989629019e263a017c17d00ae01ec1ac824106ba000c1db805900864c0403b873300a62fd4017807f01ce166cb56923d1319014e001805900fa0f6c03e805700f60d6412080770e6605f41ae800300b24c0406f80870106014a043c17d04820d741108089047a058c5f8808b075901f602b835900fa1f3c0be807b0482000c1db805900723b341cb838d172a18140434089844201a411e8089011635c45cc8397015d022e0be80f3273e263c1f285730aca1eb421d951d08862e72044c22102fa10c495a88111026208c46e81272a6a101c52982e48107015c1ac807d0f9e088403d800300b2037c044808b0a52020c94c408b80ae01ec1ac807d0f9e0224001805901be0df47868379173501de0be805700f60d64120835d00060edc02c804326021f9406f982900a601fc3e7807d01120f6c03b4089b28a304203fc17d185600bc52986051ef630c2017c02f173d01de02b83590f9e01f406f817d0fca60a402b807b04820d74034994518225a0450683d50c020b840eb85eb075612e40f08ba880a70eb45fa8bf30f9a6512017c07f015d000e0be930101be015c0018445167219e4036805312ce26cc2b787ab11b60d0c42d86ff14ba2cac0178b151c22541c0fa8432805f037c0be8003088a19e49808b3900da15bc1a186ff14ba259c3d3807700d2142c046838d1659000e0be8043260201a43f280df00ae01ec044802f0cf2022c001822f0a160d740468bff09160e348e6408d845e06a42868a2f1d2a17241d58a568007022c0be930100ae01ec044802f0086000c5cf408b80ae01ec044802f0cf2088406f817d12ce26cc2b78e11131e1eac3d388db068607d403b885b0dfe29740458b9106a60cb4181828c8117142c1a3831d051900be110817d2602102c3e7802f00b6101c46d88dd0a16208c4098347291e) (q (ReplayFast.packedGroup 6 0xc8c0b3400580320024001804301460d7c00782a70022001422e83512c9e0cc40a08033018613fc2818f7507264a842b08013002e00b40038020801b006400480030086028c39e82a708ba0ab401180170e3262143b64007807a0ab2001c0070096000a003c0030146000c1a88135000e0a9c006806706c60f84018801f0e6a0d7c0ae83b2801b000c0038735002a00340268054801b000c39d81fb054e04d4015800c802b000c3258007026a0f84659804d02ce0c8c155400780061cec39e964f006e000c327835103923dd4b8f80290672089a001c003004a00540038049004e014a012c02509720052012c007002a0124001802f01fa0c3c0064007826a001a001c003026a00240288048800704d40218009054e3a940018ddf006a00940ad8c4e804b04d40048ddf054e0044021833f03060e4c1c88157004a2ca2001c03b000500de15780de806b082c001402d8976000a015c7af000500a61f98002804f0abc08f4025aece000a011c2c10005007e14b8002802f0a54001401586a210fa000c00120ad00260038e8f0086000400f8015002e0ee41db930106ba00cc74986430592000c19580091d020944216401f8086000400a8017260200cc766805d003700d41648008802b010c00b800701b2006c01183b707720d74164832b1d2a19e401f801f260213d422580151f961bc4a7786490c35008e0218001002e001c06c800d043e3a3200fc001002e001c50880d8802f005c00083512cdd005e0038017001a1ca406183930021005e0008043002e41a400080110066017422a40178086001c1b4800c801700047dd4007802e007c003833b001605bc1a8802880170cec07483b700161ed42e4806503a60d4428987230405002e0168a5719ba21ac1dc83b705920ab4a2b80a7146a002a003c0170972005c00387b5008201944ec4007802e007c1dc83b706a2008c1568025004e103c8408007005a32f4151809d081e42043358006804f0cec0f89709066a015c07b400780020acc7628efb07ae3c9c4408265000e061c47b8fa51f360de4a3340258676593c30083352e3e0ccc02b40238592007e0078016803b08840134017802e00dc00e802500ce0edc011843f048a13c400f84d701ee0052011c067076e10fc0378244803b005c0128067006e593c00e8022804b005c01582bb004a0792015c017006e03a41db8045004610fc00083db07be13b427985ef17ca48f40a483fd08d6409485390a52152427c851802b2121011600b8037076e0074b27815d008a10ec9b49249017e0e9a022d64f02ba13cc0378be4806f40e400b803700ce05f41af80e101a20cc419b825d029a034cb27403787c240e201ac2f5072e10ba011c0012f4200d40a0826704ee0c747c94017802e40e200ac0012f42379449d83030029007616382c3058a024200bc017003a0a940be804306be0cc412e843f0002013c04a9068803b0f8400bc35d294d005673982771f25004e000802320d50036834800180d2000400b800d000a0bfa006c00d0003000400b8015008a059c15680470e7619a401b8ded04de175c15e95d50c5a1a0c1f08cb3266e004c00e83b7140a214a023c001008a059c156824b002e011c01b830109ee016416483b70772018477d873313e202ac00084f7002a06c400380171d2a273c81487c3110e202c02d81b9018a55f403d8eb280b70054056818680b300040228047006e13dc0b382ad002205f41c2839304160a543878c6f2052005474a8487139d011600b9417008a1cec031400180e600040738017002a017c39d80a301be00dc6f6964f04de175c1618323047202c2000c01700e2000400b801500b201ac105805b0e7600dc0368dec80d70164000801501be10fa02fc00100b2016e00a843e80b30f6c000c017002a000417b82fe801b005c00a805900b5000600080e7054a0d44021800d01460b2402380610dfa04f4035400d80860a9400b805f001a011c39d8017113500060008073802e01c600a82ff00b6001402ccddf00e209e402c4071802a09ec13e8ebe8003005c00a80010e76028c01b8ded07c201b613785d68003017c02180c306a20ab4143800105920a54aa9804680030d1c00b800302fa4c044f880011892073c0238b6b04a2213418089a480d7005c765827d0089018e13e8eca80bf005c00a805f00c61cec4a38ded083e1242031c0150c0d018600b801501be00cc02383011c3e3ae420e8eb080bf00cc00b80151bda13dc022405b802a04ca02cc3012255011600b80151d9a0c641808e76806f005c3df4023808a3b3200bc023006e005c02c8023006e01a41058005062e04fc0ad96ae802f010c01180a300d2001401b8015002e016c09f8031055a334c026806714d601c46f8405b802a05fa00bc0150cca0c6c00b405983660b646b0833908c100f69ef8ed32a622c840fe82e30f5a34242044023804600dc164803c808f0054118403d803200dc00a835f06625e8418c8555007a04fc6d5816f0f4500f600a8058804700dc011813f00d21d146d58295055a00f4b574037806e0064023813f00b600c40b782ac80b700dc023817d07726344106404781be00dc0be82c7002a011c18c8059810209f41314047802a37c201bc03702fa011c921800531a1011e0be80a30e8900de18b8005004700543ee8fc90632377a010cb53286a) (ReplayFast.packedGroup 2 0x300720014000850b00864c0402980a31d4a377c127801b0d46001c06183970276007458e400780660afa000c00500a20002002c01900121cd4051835f000a001c0058067009a0564ae082aa8017006400480030086028c00782a708ba0d44156800b0046005c066871901fe1db2003c005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37951 : (runProg 6 (evenMask 217) (s37951,get4 s37951 0) p37951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,Z7150,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4478,(R (R Z7781 u40 40) u104 104),(R u79 Z745 79)⟩,⟨Z1808,Z5454,Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R Z6551 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3635,(R Z7254 u82 82),(R u20 Z161 20)⟩,⟨(R (R u20 Z991 20) u24 24),Z4692,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1934,Z5716,Z1934,Z1934⟩,⟨(R Z2778 u22 22),(R Z6748 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R (R Z7381 u40 40) u104 104),(R u79 Z340 79)⟩,⟨(R u26 Z1293 26),Z4868,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u106 Z2187 106),Z5956,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u26 Z2972 26),(R Z6877 u108 108),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z580,(R Z4085 u76 76),(R (R Z7671 u40 40) u104 104),Z580⟩,⟨(R Z1497 u94 94),(R Z5044 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u106 Z2379 106),(R Z6212 u82 82),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3200,(R (R Z7019 u40 40) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3433,(R Z7176 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),Z4530,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u15 Z763 15)⟩,⟨Z1834,Z5477,Z1834,Z1834⟩,⟨(R u49 Z2606 49),Z6616,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3672,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u65 Z225 65)⟩,⟨Z1064,(R Z4739 u76 76),Z1064,Z1064⟩,⟨Z1969,Z5743,Z1969,Z1969⟩,⟨(R u63 Z2814 63),(R Z6774 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3875,(R (R Z7473 u40 40) u104 104),(R u88 Z391 88)⟩,⟨(R u26 Z1310 26),(R Z4915 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2238 u108 108),Z6008,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6906 u82 82) u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4130,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5099,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2398,Z6272,Z2398,Z2398⟩,⟨(R u63 Z3233 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R (R Z7216 u82 82) u94 94),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4556,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5599,Z1871,Z1871⟩,⟨(R u20 Z2663 20),(R (R Z6652 u40 40) u104 104),(R u20 Z2663 20),(R u20 Z2663 20)⟩⟩,⟨⟨Z269,Z3732,Z7294,Z269⟩,⟨(R u88 Z1159 88),Z4764,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2025 u104 104),Z5776,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2880 u40 40),(R Z6824 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3975 u76 76),Z7604,(R u65 Z441 65)⟩,⟨Z1390,(R Z4981 u76 76),Z1390,Z1390⟩,⟨Z2318,(R Z6084 u108 108),Z2318,Z2318⟩,⟨(R u124 Z3119 124),Z6970,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z690,Z4180,(R (R Z7724 u94 94) u108 108),Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2479 u40 40),Z6416,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3257 127),Z7105,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R Z7237 u82 82),(R u65 Z116 65)⟩,⟨Z962,Z4618,Z962,Z962⟩,⟨Z1907,Z5658,Z1907,Z1907⟩,⟨(R u113 Z2727 113),(R Z6714 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3763,Z7342,(R u86 Z290 86)⟩,⟨(R u26 Z1238 26),Z4846,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u106 Z2116 106),Z5811,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2926 49),Z6844,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z512,Z4036,(R Z7634 u94 94),Z512⟩,⟨Z1447,(R Z5011 u76 76),Z1447,Z1447⟩,⟨Z2348,(R Z6152 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4358,(R (R Z7750 u40 40) u104 104),(R Z720 u94 94)⟩,⟨(R u106 Z1756 106),Z5178,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2529 113),(R Z6496 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7127 u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R (R Z7155 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4498,(R (R Z7799 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1814,Z5460,Z1814,Z1814⟩,⟨(R u49 Z2550 49),Z6568,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3642,(R (R (R Z7258 u40 40) u82 82) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1037,Z4700,Z1037,Z1037⟩,⟨Z1944,Z5721,Z1944,Z1944⟩,⟨(R u86 Z2789 86),(R Z6754 u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3841,Z7392,(R u79 Z346 79)⟩,⟨(R u26 Z1297 26),Z4891,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2192,(R Z5964 u82 82),Z2192,Z2192⟩,⟨(R u124 (R u106 Z2994 106) 124),(R Z6884 u82 82),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨Z586,(R Z4092 u76 76),(R Z7688 u94 94),Z586⟩,⟨Z1504,(R Z5050 u76 76),Z1504,Z1504⟩,⟨Z2383,(R Z6227 u82 82),Z2383,Z2383⟩,⟨Z3209,Z7026,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7184 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4537,(R (R Z7828 u40 40) u104 104),(R u15 Z767 15)⟩,⟨(R Z1843 u40 40),Z5487,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2622 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z233 65)⟩,⟨(R u86 Z1112 86),(R Z4743 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z1974 u104 104),Z5749,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2834 127),Z6778,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3879,Z7574,Z406⟩,⟨Z1362,(R Z4920 u76 76),Z1362,Z1362⟩,⟨Z2249,Z6019,Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4148,(R Z7709 u94 94),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5127,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6300,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3240 63),(R Z7057 u94 94),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R Z7221 u82 82),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4576,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,Z5613,Z1885,Z1885⟩,⟨Z2679,Z6663,Z2679,Z2679⟩⟩,⟨⟨(R Z273 u22 22),Z3738,Z7304,(R Z273 u22 22)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4802,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6829 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3998,(R (R Z7614 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u26 Z1395 26),(R Z4990 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2328,Z6118,Z2328,Z2328⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z6982 u94 94),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z695,Z4322,(R Z7728 u94 94),Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5152,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2504 u104 104),(R (R Z6424 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u65 Z127 65)⟩,⟨(R Z967 u84 84),Z4634,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1917,Z5669,Z1917,Z1917⟩,⟨(R u113 Z2739 113),Z6721,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z295,Z3769,(R (R Z7348 u94 94) u108 108),Z295⟩,⟨Z1273,Z4851,Z1273,Z1273⟩,⟨(R u106 Z2169 106),Z5836,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2935,(R Z6851 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u15 Z529 15),(R Z4052 u76 76),(R (R Z7638 u94 94) u108 108),(R u15 Z529 15)⟩,⟨Z1464,(R Z5016 u76 76),Z1464,Z1464⟩,⟨Z2356,(R Z6172 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3165 127),Z6999,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4432,Z7757,(R u15 Z726 15)⟩,⟨Z1783,Z5186,Z1783,Z1783⟩,⟨(R u113 Z2533 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),Z7133,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,Z7162,(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4514,Z7806,(R u79 Z753 79)⟩,⟨Z1820,Z5467,Z1820,Z1820⟩,⟨(R u113 Z2570 113),Z6580,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3649,(R (R (R Z7265 u40 40) u82 82) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1048 u22 22),Z4712,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1955,Z5727,Z1955,Z1955⟩,⟨(R u86 Z2795 86),(R Z6760 u82 82),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3848,(R Z7423 u94 94),(R Z374 u24 24)⟩,⟨(R u26 Z1301 26),Z4900,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2199,(R Z5986 u94 94),Z2199,Z2199⟩,⟨(R u124 (R u106 Z3005 106) 124),Z6892,(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨Z590,(R Z4104 u76 76),(R (R Z7692 u94 94) u108 108),Z590⟩,⟨(R u26 Z1512 26),Z5089,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u106 Z2387 106),Z6244,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3220,Z7034,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R (R Z7191 u82 82) u94 94),Z35⟩,⟨(R u79 Z788 79),Z4541,(R (R Z7832 u40 40) u104 104),(R u79 Z788 79)⟩,⟨Z1854,Z5499,Z1854,Z1854⟩,⟨(R u113 Z2633 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z244,Z3699,(R (R Z7284 u82 82) u108 108),Z244⟩,⟨Z1141,(R Z4748 u76 76),Z1141,Z1141⟩,⟨Z1990,Z5756,Z1990,Z1990⟩,⟨(R u127 Z2846 127),Z6808,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3886,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u1 Z421 1)⟩,⟨Z1369,(R Z4956 u76 76),Z1369,Z1369⟩,⟨(R Z2264 u42 42),Z6040,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 Z3099 124),(R Z6916 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4158,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u79 Z658 79)⟩,⟨Z1629,Z5135,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6323 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z7069,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R Z7226 u82 82),(R u65 Z70 65)⟩,⟨(R u20 Z922 20),Z4586,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1894,Z5622,Z1894,Z1894⟩,⟨(R u124 Z2690 124),Z6672,(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨(R u86 Z281 86),Z3745,(R (R Z7325 u40 40) u104 104),(R u86 Z281 86)⟩,⟨(R u88 Z1218 88),Z4809,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2104 u42 42),Z5792,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2892 88),(R Z6835 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u26 Z462 26),Z4007,Z7622,(R u26 Z462 26)⟩,⟨Z1400,(R Z5001 u76 76),Z1400,Z1400⟩,⟨Z2339,(R Z6128 u94 94),Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R Z6986 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z704,Z4332,(R (R Z7734 u40 40) u104 104),Z704⟩,⟨(R Z1733 u42 42),Z5157,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2511 49),Z6444,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R Z7118 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R (R Z7246 u82 82) u94 94),Z139⟩,⟨(R u20 Z974 20),Z4639,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1922,Z5704,Z1922,Z1922⟩,⟨Z2750,Z6729,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z308 15),Z3793,(R Z7352 u94 94),(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),Z4856,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2179 106),Z5861,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2947 113),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4074 u76 76),(R Z7642 u94 94),(R u79 Z551 79)⟩,⟨Z1471,(R Z5021 u76 76),Z1471,Z1471⟩,⟨Z2363,(R Z6188 u82 82),Z2363,Z2363⟩,⟨Z3182,Z7008,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z731 15),Z4454,(R Z7761 u108 108),(R u15 Z731 15)⟩,⟨Z1789,Z5435,Z1789,Z1789⟩,⟨(R u113 Z2537 113),(R Z6530 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z7140 u108 108),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3403,Z7168,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4521,Z7813,(R u15 Z759 15)⟩,⟨Z1827,Z5472,Z1827,Z1827⟩,⟨(R Z2593 u82 82),(R (R Z6603 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z200 1),Z3665,(R Z7269 u82 82),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),Z4728,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1959,Z5738,Z1959,Z1959⟩,⟨Z2800,Z6766,Z2800,Z2800⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3866,(R Z7441 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1305 26),(R Z4909 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2214,Z5996,Z2214,Z2214⟩,⟨(R u63 Z3036 63),Z6898,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4111 u76 76),(R Z7697 u94 94),(R u15 Z620 15)⟩,⟨(R Z1524 u22 22),Z5094,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u106 Z2391 106),Z6260,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3227 u94 94),(R Z7044 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R Z7199 u82 82),(R u1 Z39 1)⟩,⟨(R Z810 u76 76),Z4550,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1867 u104 104),Z5505,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2645,(R (R Z6644 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨Z258,Z3719,(R Z7288 u82 82),Z258⟩,⟨(R Z1153 u24 24),Z4757,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2015,Z5765,Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6815,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z429,Z3939,(R Z7587 u94 94),Z429⟩,⟨Z1376,(R Z4962 u76 76),Z1376,Z1376⟩,⟨Z2300,Z6068,Z2300,Z2300⟩,⟨(R u124 Z3110 124),(R (R Z6925 u40 40) u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z671,Z4172,(R (R (R Z7717 u40 40) u94 94) u104 104),Z671⟩,⟨(R u88 Z1650 88),Z5140,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2475 u40 40),Z6402,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3253 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R Z7232 u82 82),(R u1 Z92 1)⟩,⟨(R u20 Z926 20),Z4604,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1900,Z5651,Z1900,Z1900⟩,⟨(R u49 Z2707 49),(R Z6688 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3759,(R Z7332 u94 94),(R u86 Z285 86)⟩,⟨(R u88 Z1228 88),Z4830,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2110 106),Z5806,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2906 u104 104),Z6839,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z481 u42 42),Z4018,Z7628,(R Z481 u42 42)⟩,⟨(R u26 (R u20 Z1408 20) 26),(R Z5006 u76 76),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2343,(R (R Z6143 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6990 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,Z4348,(R Z7743 u108 108),Z712⟩,⟨(R Z1737 u42 42),Z5162,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2525 113),Z6460,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7122 u94 94),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3619,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u20 Z153 20)⟩,⟨(R u20 Z984 20),Z4678,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1930,Z5711,Z1930,Z1930⟩,⟨Z2767,(R (R Z6741 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z320 15),Z3816,(R (R Z7370 u40 40) u104 104),(R u15 Z320 15)⟩,⟨(R u26 Z1289 26),Z4863,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5874,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u113 Z2956 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4079 u76 76),(R (R Z7667 u40 40) u104 104),(R Z562 u76 76)⟩,⟨Z1493,(R Z5026 u76 76),Z1493,Z1493⟩,⟨(R u106 Z2375 106),(R Z6204 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3196,Z7012,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z741 15),Z4470,Z7774,(R u15 Z741 15)⟩,⟨Z1798,Z5442,Z1798,Z1798⟩,⟨(R u49 Z2542 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z7151,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4482,Z7786,(R u79 Z746 79)⟩,⟨Z1809,Z5455,Z1809,Z1809⟩,⟨(R u49 Z2547 49),(R Z6552 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z163,Z3637,(R Z7255 u82 82),Z163⟩,⟨(R (R u20 Z995 20) u24 24),Z4694,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1941,Z5717,Z1941,Z1941⟩,⟨(R Z2779 u22 22),(R Z6751 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R (R Z7382 u40 40) u104 104),(R u79 Z341 79)⟩,⟨(R u26 Z1294 26),Z4870,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5959,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u26 Z2983 26),Z6878,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z581,(R Z4086 u76 76),(R (R Z7672 u40 40) u104 104),Z581⟩,⟨Z1499,(R Z5046 u76 76),Z1499,Z1499⟩,⟨(R u106 Z2380 106),(R (R Z6216 u82 82) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3201,(R (R Z7020 u40 40) u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z7177 u82 82) u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4532,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u15 Z764 15)⟩,⟨Z1838,Z5478,Z1838,Z1838⟩,⟨(R u49 Z2608 49),Z6624,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z226 65)⟩,⟨Z1075,(R Z4740 u76 76),Z1075,Z1075⟩,⟨(R Z1971 u104 104),Z5744,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2815 63),Z6775,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3876,(R Z7481 u108 108),(R u88 Z393 88)⟩,⟨(R u26 Z1311 26),(R Z4916 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2240 u108 108),(R Z6011 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6907 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4138,(R Z7706 u94 94),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5101,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2401,Z6280,Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z7050 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R Z7217 u82 82),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4560,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z5603,Z1873,Z1873⟩,⟨(R u20 Z2666 20),(R Z6655 u108 108),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R Z270 u22 22),Z3733,(R Z7296 u94 94),(R Z270 u22 22)⟩,⟨(R u88 Z1161 88),Z4765,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2027 u104 104),Z5778,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),Z6825,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3976 u76 76),(R Z7607 u108 108),(R u65 Z446 65)⟩,⟨Z1392,(R Z4982 u76 76),Z1392,Z1392⟩,⟨Z2319,Z6092,Z2319,Z2319⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z6971 u94 94),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z691,Z4186,(R (R Z7725 u94 94) u108 108),Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5148,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6420,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3258 127),Z7106,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R (R Z7238 u82 82) u94 94),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),Z4620,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,Z5659,Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z6715,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z291,Z3764,(R Z7343 u94 94),Z291⟩,⟨(R u26 Z1239 26),Z4848,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2135,Z5813,Z2135,Z2135⟩,⟨(R u49 Z2927 49),Z6846,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4038,(R Z7635 u94 94),(R u15 Z518 15)⟩,⟨Z1452,(R Z5012 u76 76),Z1452,Z1452⟩,⟨Z2350,Z6156,Z2350,Z2350⟩,⟨(R u127 Z3162 127),Z6995,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4366,(R (R Z7751 u40 40) u104 104),(R Z721 u94 94)⟩,⟨Z1761,Z5179,Z1761,Z1761⟩,⟨(R u113 Z2530 113),(R Z6497 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7129,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R (R Z7156 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z4500,(R (R Z7800 u40 40) u104 104),(R u79 Z750 79)⟩,⟨Z1815,Z5461,Z1815,Z1815⟩,⟨(R u49 Z2551 49),Z6572,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3644,(R Z7259 u82 82),(R Z189 u76 76)⟩,⟨Z1038,Z4706,Z1038,Z1038⟩,⟨(R Z1945 u40 40),Z5722,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u86 Z2792 86),(R Z6755 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z349,Z3842,Z7395,Z349⟩,⟨(R u26 Z1298 26),Z4894,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2193,Z5968,Z2193,Z2193⟩,⟨(R u106 Z2997 106),Z6888,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z587,(R Z4098 u76 76),(R Z7689 u94 94),Z587⟩,⟨(R u26 Z1506 26),(R Z5051 u76 76),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2384,(R Z6228 u82 82),Z2384,Z2384⟩,⟨Z3211,(R Z7027 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,(R Z7185 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),Z4538,(R (R Z7829 u40 40) u104 104),(R u15 Z768 15)⟩,⟨(R Z1844 u40 40),Z5495,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2623 113),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R (R Z7278 u82 82) u108 108),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4745 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1975,Z5751,Z1975,Z1975⟩,⟨(R u127 Z2837 127),Z6780,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,Z7575,(R u1 Z414 1)⟩,⟨Z1363,(R Z4953 u76 76),Z1363,Z1363⟩,⟨Z2251,Z6028,Z2251,Z2251⟩,⟨(R u127 Z3061 127),(R Z6911 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4152,(R Z7710 u94 94),(R u79 Z648 79)⟩,⟨Z1606,Z5128,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6312,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R (R Z7222 u82 82) u108 108),(R u65 Z65 65)⟩,⟨(R u26 (R u20 Z878 20) 26),Z4577,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1886,Z5614,Z1886,Z1886⟩,⟨(R u124 Z2681 124),Z6667,(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨Z275,Z3739,(R Z7321 u94 94),Z275⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4803,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2095,Z5783,Z2095,Z2095⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6831 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z4002,(R (R Z7615 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z4991 u76 76),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2329,Z6120,Z2329,Z2329⟩,⟨Z3124,(R Z6983 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z696,Z4326,(R Z7729 u94 94),Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5153,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6428,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),Z7112,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3604,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u65 Z128 65)⟩,⟨Z969,Z4636,Z969,Z969⟩,⟨Z1918,Z5671,Z1918,Z1918⟩,⟨(R u113 Z2743 113),Z6723,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z300,Z3771,(R Z7349 u94 94),Z300⟩,⟨Z1274,Z4853,Z1274,Z1274⟩,⟨(R u106 Z2170 106),Z5853,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2940 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4062 u76 76),(R Z7639 u94 94),(R u15 Z530 15)⟩,⟨Z1465,(R Z5017 u76 76),Z1465,Z1465⟩,⟨Z2357,(R Z6176 u82 82),Z2357,Z2357⟩,⟨(R u127 Z3166 127),Z7001,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4434,Z7758,(R u15 Z727 15)⟩,⟨Z1786,Z5187,Z1786,Z1786⟩,⟨(R u113 Z2534 113),(R Z6512 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),Z7135,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7163 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),Z4516,Z7807,(R u79 Z754 79)⟩,⟨Z1821,Z5468,Z1821,Z1821⟩,⟨(R u113 Z2572 113),Z6588,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3654,(R Z7266 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨Z1049,Z4718,Z1049,Z1049⟩,⟨Z1956,Z5728,Z1956,Z1956⟩,⟨(R u86 Z2797 86),(R Z6761 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z375 u40 40),Z3854,(R Z7436 u94 94),(R Z375 u40 40)⟩,⟨(R u26 Z1302 26),Z4902,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2204,(R Z5988 u94 94),Z2204,Z2204⟩,⟨Z3018,(R (R Z6894 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z591,(R Z4106 u76 76),(R Z7693 u94 94),Z591⟩,⟨(R u26 Z1513 26),Z5091,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2388,Z6248,Z2388,Z2388⟩,⟨Z3224,(R Z7037 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R Z7192 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z4542,(R Z7836 u108 108),(R u79 Z792 79)⟩,⟨Z1860,Z5500,Z1860,Z1860⟩,⟨(R u113 Z2634 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z247,Z3701,(R (R Z7285 u82 82) u108 108),Z247⟩,⟨Z1142,(R Z4750 u76 76),Z1142,Z1142⟩,⟨(R Z1998 u40 40),Z5757,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2847 127),Z6810,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3915,(R (R Z7583 u94 94) u108 108),(R u1 Z423 1)⟩,⟨Z1370,(R Z4957 u76 76),Z1370,Z1370⟩,⟨(R (R Z2265 u42 42) u60 60),Z6052,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u124 Z3101 124),Z6919,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4166,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z5137,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6328,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3564,(R (R Z7227 u82 82) u94 94),(R Z87 u82 82)⟩,⟨(R u20 Z923 20),Z4588,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1896,Z5624,Z1896,Z1896⟩,⟨(R Z2696 u84 84),(R Z6676 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z282,Z3746,(R Z7327 u108 108),Z282⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4810,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2105 u42 42),Z5802,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u88 Z2898 88),(R Z6836 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u26 Z465 26),Z4008,(R Z7623 u108 108),(R u26 Z465 26)⟩,⟨(R u20 Z1402 20),(R Z5002 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2340,Z6132,Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R (R Z6987 u94 94) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z706,Z4334,Z7739,Z706⟩,⟨(R Z1734 u42 42),Z5159,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2518 49),Z6448,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7119 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7247 u82 82) u94 94),Z141⟩,⟨(R u20 Z978 20),Z4646,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1923,Z5706,Z1923,Z1923⟩,⟨Z2753,(R Z6731 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3794,(R (R Z7355 u40 40) u104 104),(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),Z4858,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2180 106),Z5865,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2952 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4076 u76 76),(R (R Z7645 u40 40) u104 104),(R u79 Z555 79)⟩,⟨Z1490,(R Z5023 u76 76),Z1490,Z1490⟩,⟨Z2364,(R (R Z6192 u82 82) u94 94),Z2364,Z2364⟩,⟨Z3185,(R (R Z7009 u40 40) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z732 15),Z4456,Z7764,(R u15 Z732 15)⟩,⟨Z1791,Z5437,Z1791,Z1791⟩,⟨(R u113 Z2538 113),(R Z6532 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7143,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7172,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4522,Z7815,(R u15 Z760 15)⟩,⟨Z1828,Z5473,Z1828,Z1828⟩,⟨Z2594,(R (R Z6604 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3666,(R Z7270 u82 82),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),(R Z4733 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1960,Z5739,Z1960,Z1960⟩,⟨Z2806,Z6767,Z2806,Z2806⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3868,(R Z7443 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1306 26),(R Z4910 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2215,(R (R Z6003 u40 40) u104 104),Z2215,Z2215⟩,⟨(R u63 Z3037 63),(R Z6901 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4112 u76 76),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5096,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u106 Z2392 106),Z6264,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R Z3228 u94 94),(R Z7045 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,(R Z7200 u82 82),(R u1 Z40 1)⟩,⟨Z811,Z4551,Z811,Z811⟩,⟨(R Z1868 u108 108),Z5507,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2647,(R (R Z6647 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨Z260,Z3725,(R Z7290 u82 82),Z260⟩,⟨(R Z1154 u24 24),Z4758,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2019,Z5767,Z2019,Z2019⟩,⟨Z2855,Z6817,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z3958,(R (R Z7590 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1381,(R Z4963 u76 76),Z1381,Z1381⟩,⟨Z2312,(R (R Z6075 u40 40) u104 104),Z2312,Z2312⟩,⟨(R u124 Z3112 124),Z6929,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z679,Z4174,(R (R Z7718 u94 94) u108 108),Z679⟩,⟨(R Z1655 u94 94),Z5143,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2476 u40 40),(R Z6406 u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3254 127),Z7101,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R (R Z7233 u82 82) u108 108),(R u1 Z103 1)⟩,⟨Z943,Z4606,Z943,Z943⟩,⟨Z1901,Z5653,Z1901,Z1901⟩,⟨(R u49 Z2712 49),Z6693,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3760,(R (R Z7336 u40 40) u104 104),(R u86 Z287 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4832,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2112 106),Z5807,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2912,Z6840,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z492 106),Z4028,Z7631,(R u106 Z492 106)⟩,⟨(R u20 Z1411 20),(R Z5007 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2344,(R (R Z6144 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6991 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z715,Z4350,Z7744,Z715⟩,⟨(R u106 Z1749 106),Z5164,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2526 113),Z6464,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R (R Z7123 u94 94) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3620,(R Z7251 u82 82),(R u20 Z158 20)⟩,⟨(R u20 Z985 20),Z4680,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1931,Z5712,Z1931,Z1931⟩,⟨Z2774,(R Z6743 u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u79 Z328 79)⟩,⟨(R u26 Z1290 26),Z4864,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5910 u94 94),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u113 Z2958 113),(R Z6869 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,(R Z4080 u76 76),(R (R (R Z7668 u40 40) u104 104) u108 108),Z567⟩,⟨(R Z1494 u94 94),(R Z5028 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2376,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2376,Z2376⟩,⟨Z3197,Z7014,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z742 79),Z4472,Z7775,(R u79 Z742 79)⟩,⟨Z1799,Z5443,Z1799,Z1799⟩,⟨(R u49 Z2543 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7147 u108 108),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R (R (R Z7153 u40 40) u104 104) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4492,Z7792,(R u79 Z747 79)⟩,⟨Z1812,Z5458,Z1812,Z1812⟩,⟨(R u49 Z2548 49),Z6556,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z174,Z3639,(R Z7256 u82 82),Z174⟩,⟨(R (R u20 Z996 20) u24 24),Z4696,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1942,Z5719,Z1942,Z1942⟩,⟨(R u86 Z2783 86),(R Z6752 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R Z7389 u108 108),(R u79 Z343 79)⟩,⟨(R u26 Z1295 26),Z4872,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2189,(R Z5962 u82 82),Z2189,Z2189⟩,⟨(R (R Z2986 u42 42) u60 60),Z6881,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z583,(R Z4087 u76 76),(R Z7678 u108 108),Z583⟩,⟨(R u26 Z1501 26),(R Z5047 u76 76),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u106 Z2381 106),(R Z6220 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3203,(R (R Z7021 u40 40) u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4534,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u15 Z765 15)⟩,⟨(R Z1840 u40 40),Z5480,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2610 49),Z6628,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4741 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1972 u104 104),Z5746,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2824 63),Z6776,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3877,(R Z7567 u94 94),(R u88 Z396 88)⟩,⟨(R u26 Z1314 26),(R Z4917 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2241,(R Z6012 u108 108),Z2241,Z2241⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6908 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4142,(R (R Z7707 u94 94) u108 108),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5118,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6283,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7051 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R Z7218 u82 82),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4568,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1879,Z5607,Z1879,Z1879⟩,⟨(R Z2668 u60 60),(R Z6656 u108 108),(R Z2668 u60 60),(R Z2668 u60 60)⟩⟩,⟨⟨(R Z271 u22 22),Z3735,Z7299,(R Z271 u22 22)⟩,⟨(R u88 Z1162 88),Z4767,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2028 u104 104),Z5779,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6826,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3978,Z7609,(R u65 Z447 65)⟩,⟨Z1393,(R Z4987 u76 76),Z1393,Z1393⟩,⟨Z2321,Z6100,Z2321,Z2321⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z6975 u40 40) u104 104),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z692,Z4188,(R (R Z7726 u94 94) u108 108),Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5149,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6422 u40 40) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3259 127),(R Z7107 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R (R Z7239 u82 82) u94 94),(R u65 Z118 65)⟩,⟨(R Z965 u84 84),Z4628,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1912,Z5660,Z1912,Z1912⟩,⟨(R u113 Z2732 113),Z6719,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3765,(R Z7345 u94 94),(R u86 Z292 86)⟩,⟨(R u26 Z1241 26),Z4849,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u106 Z2167 106),Z5815,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2929 49),Z6847,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z519 15),Z4046,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u15 Z519 15)⟩,⟨Z1453,(R Z5013 u76 76),Z1453,Z1453⟩,⟨Z2351,Z6159,Z2351,Z2351⟩,⟨(R u127 Z3163 127),(R Z6996 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4422,(R (R Z7752 u40 40) u104 104),(R Z722 u94 94)⟩,⟨Z1765,Z5180,Z1765,Z1765⟩,⟨(R u113 Z2531 113),(R Z6500 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7130 u40 40) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R (R Z7157 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),Z4502,(R (R Z7801 u40 40) u104 104),(R u79 Z751 79)⟩,⟨Z1817,Z5463,Z1817,Z1817⟩,⟨(R u113 Z2568 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3645,(R (R Z7260 u82 82) u108 108),(R Z190 u84 84)⟩,⟨(R Z1044 u22 22),Z4708,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1948 u40 40),Z5724,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2793,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2793,Z2793⟩⟩,⟨⟨Z353,Z3845,Z7396,Z353⟩,⟨(R u26 Z1299 26),Z4895,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2197,Z5980,Z2197,Z2197⟩,⟨(R u124 Z3002 124),Z6889,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z588,(R Z4100 u76 76),(R (R (R Z7690 u40 40) u94 94) u104 104),Z588⟩,⟨(R u26 Z1507 26),(R Z5053 u76 76),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u106 Z2385 106),(R Z6232 u82 82),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3214,(R Z7029 u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R Z7186 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4539,(R (R Z7830 u40 40) u104 104),(R u79 Z786 79)⟩,⟨Z1847,Z5496,Z1847,Z1847⟩,⟨(R u113 Z2624 113),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3688,(R Z7282 u82 82),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4746 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z1976 u104 104),Z5753,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6786 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,Z7577,(R u1 Z415 1)⟩,⟨Z1364,(R Z4954 u76 76),Z1364,Z1364⟩,⟨Z2260,Z6032,Z2260,Z2260⟩,⟨(R u127 Z3062 127),(R Z6914 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4154,(R Z7711 u94 94),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),Z5129,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6316,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7063 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,(R Z7224 u82 82),(R u65 Z66 65)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4579,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1892,Z5616,Z1892,Z1892⟩,⟨(R u124 Z2684 124),Z6668,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u86 Z276 86),Z3741,Z7322,(R u86 Z276 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4804,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2096,Z5785,Z2096,Z2096⟩,⟨Z2886,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2886,Z2886⟩⟩,⟨⟨Z455,Z4005,(R (R Z7617 u40 40) u104 104),Z455⟩,⟨(R u26 Z1397 26),(R Z4993 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2330,Z6124,Z2330,Z2330⟩,⟨(R u63 Z3125 63),(R Z6984 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z697,Z4328,(R Z7730 u94 94),Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5154,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6432 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7113 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R (R Z7244 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R u20 Z972 20),Z4637,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1919,Z5676,Z1919,Z1919⟩,⟨(R u113 Z2744 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3773,(R Z7350 u94 94),(R u15 Z302 15)⟩,⟨Z1280,Z4854,Z1280,Z1280⟩,⟨(R u106 Z2171 106),Z5856,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2943 113),(R Z6858 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4064 u76 76),(R Z7640 u94 94),(R u15 Z531 15)⟩,⟨Z1469,(R Z5018 u76 76),Z1469,Z1469⟩,⟨Z2358,(R Z6184 u82 82),Z2358,Z2358⟩,⟨Z3175,(R (R Z7002 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),Z4448,(R Z7759 u108 108),(R u15 Z728 15)⟩,⟨Z1787,Z5189,Z1787,Z1787⟩,⟨(R u113 Z2535 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7137,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,(R Z7164 u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),Z4518,(R Z7810 u108 108),(R u79 Z757 79)⟩,⟨Z1822,Z5469,Z1822,Z1822⟩,⟨(R u113 Z2573 113),Z6596,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z194,Z3661,(R (R Z7267 u82 82) u108 108),Z194⟩,⟨(R u86 Z1051 86),Z4720,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1957,Z5729,Z1957,Z1957⟩,⟨(R u86 Z2798 86),(R Z6762 u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3855,(R (R (R Z7437 u40 40) u94 94) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1303 26),(R Z4906 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2210,Z5991,Z2210,Z2210⟩,⟨(R u63 Z3030 63),Z6895,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z618,(R Z4108 u76 76),(R Z7694 u94 94),Z618⟩,⟨Z1516,Z5092,Z1516,Z1516⟩,⟨Z2389,(R Z6252 u94 94),Z2389,Z2389⟩,⟨(R Z3225 u94 94),(R (R Z7042 u82 82) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R Z7194 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),Z4544,(R Z7844 u108 108),(R u79 Z793 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5502,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2635 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z249,Z3703,(R (R Z7286 u82 82) u108 108),Z249⟩,⟨(R Z1150 u24 24),Z4753,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2001 u40 40),Z5758,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6811 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3927,(R Z7584 u94 94),(R u1 Z424 1)⟩,⟨Z1371,(R Z4958 u76 76),Z1371,Z1371⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6060 u94 94),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3106 124),Z6920,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z660 79),Z4168,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z5138,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2454,Z6336,Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R Z7096 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z7229 u82 82),Z88⟩,⟨(R u20 Z924 20),Z4590,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1897,Z5644,Z1897,Z1897⟩,⟨Z2700,(R Z6679 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z283 86),Z3756,Z7329,(R u86 Z283 86)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4812,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2107 u42 42),Z5803,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2900 88),(R Z6837 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u26 Z471 26),Z4012,(R Z7624 u108 108),(R u26 Z471 26)⟩,⟨(R u26 (R u20 Z1405 20) 26),(R Z5003 u76 76),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2341,Z6136,Z2341,Z2341⟩,⟨(R u63 Z3136 63),(R Z6988 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z708,Z4338,(R (R Z7741 u40 40) u104 104),Z708⟩,⟨Z1735,Z5160,Z1735,Z1735⟩,⟨(R u49 Z2520 49),(R Z6452 u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3273 63),(R Z7120 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3617,(R Z7248 u82 82),(R u20 Z147 20)⟩,⟨(R u20 Z979 20),Z4674,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1924,Z5708,Z1924,Z1924⟩,⟨Z2755,Z6732,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z315 15),Z3810,Z7361,(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),Z4859,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2181 106),Z5867,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2953 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4077 u76 76),(R (R Z7653 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1491,(R Z5024 u76 76),Z1491,Z1491⟩,⟨Z2368,(R Z6196 u82 82),Z2368,Z2368⟩,⟨Z3194,Z7010,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z735 15),Z4458,Z7766,(R u15 Z735 15)⟩,⟨Z1796,Z5439,Z1796,Z1796⟩,⟨(R u113 Z2539 113),Z6536,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3323,Z7144,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R Z7173 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4524,(R (R Z7822 u40 40) u104 104),(R u15 Z761 15)⟩,⟨Z1832,Z5475,Z1832,Z1832⟩,⟨(R u49 Z2597 49),Z6608,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,(R Z7271 u82 82),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),(R Z4736 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1967,Z5740,Z1967,Z1967⟩,⟨(R u63 Z2808 63),(R Z6768 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3873,(R (R Z7446 u40 40) u104 104),(R u88 Z382 88)⟩,⟨(R u26 Z1307 26),(R Z4911 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2236 u108 108),(R (R Z6004 u40 40) u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3042 u60 60),(R Z6904 u82 82),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4118 u76 76),(R (R Z7700 u94 94) u108 108),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5097,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u106 Z2393 106),(R (R Z6266 u40 40) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3229 u94 94),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7201 u82 82),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4552,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5589,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u20 Z2654 20),(R (R Z6648 u40 40) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z262,Z3726,(R Z7291 u82 82),Z262⟩,⟨(R u88 Z1156 88),Z4759,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2022,Z5774,Z2022,Z2022⟩,⟨Z2859,(R Z6818 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),(R Z3973 u76 76),Z7595,(R u65 Z437 65)⟩,⟨Z1388,(R Z4965 u76 76),Z1388,Z1388⟩,⟨Z2316,(R (R Z6076 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u124 Z3115 124),(R Z6935 u94 94),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z688,Z4176,(R Z7722 u94 94),Z688⟩,⟨Z1659,Z5144,Z1659,Z1659⟩,⟨Z2477,(R Z6408 u94 94),Z2477,Z2477⟩,⟨(R u127 Z3255 127),(R Z7102 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,(R Z7234 u82 82),(R u1 Z104 1)⟩,⟨Z960,Z4608,Z960,Z960⟩,⟨Z1905,Z5654,Z1905,Z1905⟩,⟨(R u49 Z2717 49),Z6696,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z288,Z3761,(R Z7338 u108 108),Z288⟩,⟨Z1235,Z4835,Z1235,Z1235⟩,⟨(R u106 Z2113 106),Z5808,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2920 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4030,Z7632,(R u106 Z503 106)⟩,⟨(R u124 Z1427 124),(R Z5008 u76 76),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6992,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4354,Z7746,(R Z718 u94 94)⟩,⟨(R u106 Z1752 106),Z5167,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2527 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),(R Z7124 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z159,Z3632,(R (R Z7252 u82 82) u108 108),Z159⟩,⟨(R u20 Z986 20),Z4684,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1932,Z5713,Z1932,Z1932⟩,⟨(R Z2776 u22 22),Z6745,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R (R Z7379 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R u26 Z1291 26),Z4865,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5930,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2961,(R Z6874 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z569,(R Z4081 u76 76),(R (R Z7669 u40 40) u104 104),Z569⟩,⟨(R Z1495 u94 94),(R Z5033 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2377,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2377,Z2377⟩,⟨Z3198,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z743 79),Z4474,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u79 Z743 79)⟩,⟨Z1800,Z5444,Z1800,Z1800⟩,⟨(R u49 Z2544 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7148,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R (R Z7154 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4494,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u79 Z748 79)⟩,⟨Z1813,Z5459,Z1813,Z1813⟩,⟨(R u49 Z2549 49),Z6564,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z180,Z3641,(R Z7257 u82 82),Z180⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨Z1943,Z5720,Z1943,Z1943⟩,⟨(R u86 Z2788 86),(R (R Z6753 u82 82) u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R Z7391 u108 108),(R u79 Z344 79)⟩,⟨(R u26 Z1296 26),Z4873,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2191,(R Z5963 u82 82),Z2191,Z2191⟩,⟨(R u124 Z2992 124),Z6882,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z585,(R Z4088 u76 76),(R Z7679 u108 108),Z585⟩,⟨Z1503,(R Z5048 u76 76),Z1503,Z1503⟩,⟨Z2382,(R Z6223 u82 82),Z2382,Z2382⟩,⟨Z3208,Z7025,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,(R (R Z7183 u82 82) u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4536,(R (R Z7827 u40 40) u104 104),(R u15 Z766 15)⟩,⟨(R Z1841 u40 40),Z5485,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2621 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3683,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4742 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z1973 u104 104),Z5747,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2826 63),Z6777,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3878,(R (R Z7571 u40 40) u104 104),(R Z401 u104 104)⟩,⟨Z1341,(R Z4918 u76 76),Z1341,Z1341⟩,⟨Z2247,Z6016,Z2247,Z2247⟩,⟨(R u127 Z3056 127),(R Z6909 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4146,(R Z7708 u94 94),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5124,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6292,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7055,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4572,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1880,Z5611,Z1880,Z1880⟩,⟨(R u124 Z2678 124),Z6660,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R Z272 u22 22),Z3737,(R (R Z7300 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1181,Z4800,Z1181,Z1181⟩,⟨Z2029,Z5780,Z2029,Z2029⟩,⟨(R (R Z2883 u24 24) u40 40),Z6828,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3990,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z449 65)⟩,⟨Z1394,(R Z4988 u76 76),Z1394,Z1394⟩,⟨Z2326,(R Z6104 u82 82),Z2326,Z2326⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6978,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z694,Z4318,(R Z7727 u94 94),Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5151,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2503 u108 108),(R (R Z6423 u40 40) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3260 127),Z7109,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R (R Z7240 u82 82) u94 94),(R u65 Z126 65)⟩,⟨(R Z966 u84 84),Z4630,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1913,Z5662,Z1913,Z1913⟩,⟨(R u113 Z2738 113),(R Z6720 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3767,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u86 Z293 86)⟩,⟨(R u26 Z1242 26),Z4850,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u106 Z2168 106),Z5834,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2932 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4050 u76 76),(R Z7637 u94 94),(R u15 Z524 15)⟩,⟨Z1455,(R Z5015 u76 76),Z1455,Z1455⟩,⟨Z2352,Z6168,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6997,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4426,(R (R Z7753 u40 40) u104 104),(R Z723 u94 94)⟩,⟨Z1770,Z5183,Z1770,Z1770⟩,⟨(R u113 Z2532 113),(R Z6504 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R Z7132 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3393,(R Z7158 u108 108),(R u1 Z15 1)⟩,⟨(R u79 Z752 79),Z4510,(R (R Z7802 u40 40) u104 104),(R u79 Z752 79)⟩,⟨Z1818,Z5464,Z1818,Z1818⟩,⟨(R u113 Z2569 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3647,(R Z7264 u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1046 u22 22),Z4710,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1950 u40 40),Z5726,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u86 Z2794 86),(R (R Z6759 u82 82) u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z354,Z3847,(R Z7412 u94 94),Z354⟩,⟨(R u26 Z1300 26),Z4897,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2198,Z5982,Z2198,Z2198⟩,⟨(R u124 (R u106 Z3003 106) 124),Z6891,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨Z589,(R Z4102 u76 76),(R Z7691 u94 94),Z589⟩,⟨Z1510,(R Z5055 u76 76),Z1510,Z1510⟩,⟨(R u106 Z2386 106),Z6243,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3217,Z7032,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R Z7187 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z4540,(R (R Z7831 u40 40) u104 104),(R u79 Z787 79)⟩,⟨Z1848,Z5498,Z1848,Z1848⟩,⟨(R u113 Z2632 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R (R Z7283 u82 82) u108 108),(R u65 Z239 65)⟩,⟨Z1129,(R Z4747 u76 76),Z1129,Z1129⟩,⟨Z1977,Z5755,Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6807 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3885,(R Z7578 u94 94),(R u1 Z420 1)⟩,⟨Z1366,(R Z4955 u76 76),Z1366,Z1366⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6036 u82 82),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u127 Z3063 127),(R Z6915 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4156,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),Z5134,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6320,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z7065,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,(R Z7225 u82 82),(R u65 Z68 65)⟩,⟨Z917,Z4580,Z917,Z917⟩,⟨Z1893,Z5621,Z1893,Z1893⟩,⟨(R u124 Z2687 124),Z6669,(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨Z277,Z3742,Z7324,Z277⟩,⟨(R u88 Z1217 88),Z4808,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2102,Z5787,Z2102,Z2102⟩,⟨(R u88 Z2889 88),(R (R Z6834 u94 94) u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z459,Z4006,(R Z7618 u108 108),Z459⟩,⟨(R u20 Z1399 20),(R Z4999 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2338,(R Z6126 u94 94),Z2338,Z2338⟩,⟨(R u63 Z3126 63),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z702,Z4330,Z7733,Z702⟩,⟨Z1712,Z5156,Z1712,Z1712⟩,⟨(R u49 Z2510 49),Z6436,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z7114,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R (R Z7245 u82 82) u94 94),(R u65 Z130 65)⟩,⟨(R u20 Z973 20),Z4638,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1920,Z5679,Z1920,Z1920⟩,⟨(R u113 Z2745 113),Z6728,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3774,(R Z7351 u94 94),(R u15 Z305 15)⟩,⟨(R Z1282 u90 90),Z4855,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2172 106),Z5859,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2946 113),Z6861,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4070 u76 76),(R Z7641 u94 94),(R u79 Z550 79)⟩,⟨Z1470,(R Z5020 u76 76),Z1470,Z1470⟩,⟨Z2362,(R Z6186 u82 82),Z2362,Z2362⟩,⟨Z3177,Z7007,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z729 15),Z4450,(R Z7760 u108 108),(R u15 Z729 15)⟩,⟨Z1788,Z5191,Z1788,Z1788⟩,⟨(R u113 Z2536 113),(R Z6520 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R (R Z7138 u40 40) u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7166 u108 108),(R u65 Z21 65)⟩,⟨Z758,Z4520,(R Z7811 u108 108),Z758⟩,⟨Z1826,Z5470,Z1826,Z1826⟩,⟨(R u113 Z2575 113),Z6600,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3663,(R Z7268 u82 82),(R u1 Z199 1)⟩,⟨(R u86 Z1052 86),Z4726,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1958,Z5731,Z1958,Z1958⟩,⟨(R u86 Z2799 86),(R Z6763 u82 82),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3861,(R Z7440 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1304 26),(R Z4908 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2211,Z5992,Z2211,Z2211⟩,⟨(R u63 Z3031 63),(R Z6896 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4110 u76 76),(R Z7695 u94 94),(R u15 Z619 15)⟩,⟨(R u26 Z1519 26),Z5093,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2390,Z6256,Z2390,Z2390⟩,⟨(R Z3226 u94 94),(R Z7043 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z794 79),Z4549,Z7851,(R u79 Z794 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5503,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2636 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z251,Z3716,(R Z7287 u82 82),Z251⟩,⟨(R Z1151 u24 24),Z4756,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2002 u40 40),Z5760,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),(R Z6813 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3934,(R Z7585 u94 94),(R u1 Z426 1)⟩,⟨Z1375,(R Z4961 u76 76),Z1375,Z1375⟩,⟨Z2295,Z6064,Z2295,Z2295⟩,⟨(R u124 Z3108 124),(R Z6921 u94 94),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z669,Z4170,(R (R (R Z7716 u40 40) u94 94) u104 104),Z669⟩,⟨(R u88 Z1649 88),Z5139,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2467,Z6348,Z2467,Z2467⟩,⟨(R u127 Z3252 127),Z7098,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R (R (R Z7231 u40 40) u82 82) u104 104),(R u1 Z90 1)⟩,⟨(R u20 Z925 20),Z4600,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1899,Z5647,Z1899,Z1899⟩,⟨(R u49 Z2706 49),(R Z6684 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z284,Z3758,Z7331,Z284⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4828,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2108 u42 42),Z5804,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u88 Z2903 88),(R Z6838 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u26 Z476 26),Z4014,(R Z7626 u108 108),(R u26 Z476 26)⟩,⟨(R u26 Z1406 26),(R Z5004 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2342,(R (R Z6142 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3138 63),(R Z6989 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z710,Z4346,Z7742,Z710⟩,⟨(R Z1736 u42 42),Z5161,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2524 49),Z6458,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z148,Z3618,(R Z7249 u82 82),Z148⟩,⟨(R u20 Z980 20),Z4676,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1929,Z5709,Z1929,Z1929⟩,⟨Z2764,Z6735,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z318 15),Z3813,(R (R Z7363 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1287,Z4862,Z1287,Z1287⟩,⟨(R u106 Z2182 106),Z5870,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2955 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4078 u76 76),(R (R Z7660 u40 40) u104 104),(R u79 Z557 79)⟩,⟨Z1492,(R Z5025 u76 76),Z1492,Z1492⟩,⟨(R Z2370 u42 42),(R Z6200 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3195,(R Z7011 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z736 15),Z4466,Z7773,(R u15 Z736 15)⟩,⟨Z1797,Z5440,Z1797,Z1797⟩,⟨(R u113 Z2540 113),Z6540,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R (R Z7145 u40 40) u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R Z7175 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4529,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u15 Z762 15)⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨(R u49 Z2598 49),(R Z6612 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z221 65)⟩,⟨Z1063,(R Z4738 u76 76),Z1063,Z1063⟩,⟨Z1968,Z5742,Z1968,Z1968⟩,⟨(R u63 Z2811 63),(R (R Z6772 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3874,(R (R Z7471 u40 40) u104 104),(R u88 Z385 88)⟩,⟨(R u26 Z1308 26),(R Z4912 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2237 u108 108),Z6007,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6905 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4120 u76 76),(R Z7704 u94 94),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5098,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2394,(R (R Z6268 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u63 Z3232 63),(R Z7047 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3508,(R Z7215 u82 82),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4554,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5598,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u20 Z2660 20),(R (R Z6651 u40 40) u104 104),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R Z268 u22 22),Z3729,(R Z7292 u82 82),(R Z268 u22 22)⟩,⟨(R u88 Z1158 88),Z4763,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2024 u104 104),Z5775,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,(R (R Z6822 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z440 65),(R Z3974 u76 76),Z7596,(R u65 Z440 65)⟩,⟨Z1389,(R Z4980 u76 76),Z1389,Z1389⟩,⟨Z2317,Z6080,Z2317,Z2317⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z6960 u94 94),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨Z689,Z4178,(R (R Z7723 u94 94) u108 108),Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5145,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2478 u40 40),Z6412,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),Z7104,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R Z7235 u82 82),(R u65 Z115 65)⟩,⟨Z961,Z4610,Z961,Z961⟩,⟨Z1906,Z5655,Z1906,Z1906⟩,⟨(R u49 Z2719 49),Z6712,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3762,Z7340,(R u86 Z289 86)⟩,⟨(R u26 Z1236 26),Z4838,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u106 Z2115 106),Z5810,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2921 49),(R Z6843 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4034,(R Z7633 u94 94),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5009 u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2347,(R Z6151 u108 108),Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6993,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,Z4356,(R (R (R Z7749 u40 40) u104 104) u108 108),Z719⟩,⟨(R u106 Z1753 106),Z5168,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2528 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R Z7125 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3633,(R Z7253 u82 82),(R u20 Z160 20)⟩,⟨(R u20 Z990 20),Z4690,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1933,Z5714,Z1933,Z1933⟩,⟨(R Z2777 u22 22),Z6747,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3827,(R (R Z7380 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R u26 Z1292 26),Z4867,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5934 u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2965,(R Z6875 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z579,(R Z4084 u76 76),(R (R Z7670 u40 40) u104 104),Z579⟩,⟨(R Z1496 u94 94),(R Z5042 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2378,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2378,Z2378⟩,⟨Z3199,(R (R Z7018 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z744 79),Z4476,(R (R Z7779 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1801,Z5450,Z1801,Z1801⟩,⟨(R u49 Z2545 49),Z6548,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3335,Z7149,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37951 ok37951)
